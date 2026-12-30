"""
Zero-dependency Python Client SDK for the 4-Programmer Argon-10 Distributed Cluster.
Detects live Python/WASM updates via headers, downloads `.tar.gz` bundles safely,
and wraps atomic proposal, claim, lease extension, and verified commit RPCs.
"""

from __future__ import annotations

import io
import json
import socket
import tarfile
import urllib.error
import urllib.request
from pathlib import Path
from typing import Any, Callable, Dict, List, Optional, Tuple


class ClusterClientError(RuntimeError):
    """General HTTP/transport error communicating with the coordinator server."""

    def __init__(self, status_code: int, message: str, payload: Optional[Dict[str, Any]] = None) -> None:
        super().__init__(f"HTTP {status_code}: {message}")
        self.status_code = int(status_code)
        self.payload = payload or {}


class DuplicateExperimentError(ClusterClientError):
    """Raised when the 3-layer deduplication firewall rejects a duplicate proposal (HTTP 409)."""


class CodeUpdateRequiredError(ClusterClientError):
    """Raised when the coordinator blocks claiming because local Python/WASM code is stale (HTTP 426)."""


class Argon10ClusterClient:
    """Thread-safe HTTP client for programmers and autonomous AI agents."""

    def __init__(
        self,
        base_url: str,
        programmer_id: str,
        agent_id: str = "agent-1",
        worker_id: Optional[str] = None,
        client_code_hash: str = "",
        client_code_seq: int = 1,
        device_info: str = "cpu",
        timeout_sec: float = 20.0,
        on_update_available: Optional[Callable[[Dict[str, Any]], None]] = None,
    ) -> None:
        self.base_url = base_url.rstrip("/")
        self.programmer_id = str(programmer_id)
        self.agent_id = str(agent_id)
        self.worker_id = str(worker_id or f"{programmer_id}:{agent_id}")
        self.hostname = socket.gethostname()
        self.device_info = str(device_info)
        self.client_code_hash = str(client_code_hash)
        self.client_code_seq = int(client_code_seq)
        self.timeout_sec = float(timeout_sec)
        self.on_update_available = on_update_available
        self.last_update_notice: Optional[Dict[str, Any]] = None

    def _headers(self) -> Dict[str, str]:
        return {
            "Content-Type": "application/json",
            "X-Argon10-Client-Code-Hash": self.client_code_hash,
            "X-Argon10-Client-Code-Seq": str(self.client_code_seq),
        }

    def _inspect_update_headers(self, headers: Any) -> None:
        upd = headers.get("X-Argon10-Update-Available", "0")
        srv_hash = headers.get("X-Argon10-Code-Hash", "")
        srv_seq = int(headers.get("X-Argon10-Code-Seq", "0") or 0)
        if upd == "1" or (self.client_code_hash and srv_hash and srv_hash != self.client_code_hash):
            notice = {
                "update_available": True,
                "server_code_hash": srv_hash,
                "server_code_seq": srv_seq,
                "client_code_hash": self.client_code_hash,
                "client_code_seq": self.client_code_seq,
            }
            self.last_update_notice = notice
            if self.on_update_available is not None:
                self.on_update_available(notice)
        else:
            self.last_update_notice = None

    def _request_json(
        self,
        method: str,
        path: str,
        body: Optional[Dict[str, Any]] = None,
        allow_status: Tuple[int, ...] = (),
    ) -> Tuple[int, Dict[str, Any]]:
        url = f"{self.base_url}{path}"
        data = json.dumps(body).encode("utf-8") if body is not None else None
        req = urllib.request.Request(url, data=data, headers=self._headers(), method=method)
        try:
            with urllib.request.urlopen(req, timeout=self.timeout_sec) as resp:
                self._inspect_update_headers(resp.headers)
                raw = resp.read().decode("utf-8")
                return resp.status, (json.loads(raw) if raw else {})
        except urllib.error.HTTPError as exc:
            self._inspect_update_headers(exc.headers)
            raw = exc.read().decode("utf-8", errors="replace")
            try:
                payload = json.loads(raw) if raw else {}
            except json.JSONDecodeError:
                payload = {"raw": raw}
            if exc.code in allow_status:
                return exc.code, payload
            msg = str(payload.get("message") or payload.get("error") or payload.get("reason_code") or exc.reason)
            if exc.code == 409:
                raise DuplicateExperimentError(exc.code, msg, payload) from exc
            if exc.code == 426:
                raise CodeUpdateRequiredError(exc.code, msg, payload) from exc
            raise ClusterClientError(exc.code, msg, payload) from exc

    def set_code_version(self, code_hash: str, code_seq: int) -> None:
        self.client_code_hash = str(code_hash)
        self.client_code_seq = int(code_seq)
        self.last_update_notice = None

    def get_state(self, event_limit: int = 40) -> Dict[str, Any]:
        _, data = self._request_json("GET", f"/api/state?event_limit={int(event_limit)}")
        return data

    def get_code_manifest(self) -> Dict[str, Any]:
        _, data = self._request_json("GET", "/api/code/manifest")
        return data

    def check_python_updates(self) -> Dict[str, Any]:
        manifest = self.get_code_manifest()
        avail = bool(manifest["code_hash"] != self.client_code_hash)
        return {
            "update_available": avail,
            "client_code_seq": self.client_code_seq,
            "server_code_seq": manifest["version_seq"],
            "server_code_hash": manifest["code_hash"],
            "changed_files": manifest.get("changed_files", []),
            "note": manifest.get("note", ""),
        }

    def sync_code_bundle(self, dest_dir: str | Path) -> Dict[str, Any]:
        """Download `/api/code/bundle.tar.gz`, safely extract it (no path traversal), and update local version."""
        dest = Path(dest_dir).resolve()
        dest.mkdir(parents=True, exist_ok=True)
        url = f"{self.base_url}/api/code/bundle.tar.gz"
        req = urllib.request.Request(url, headers=self._headers(), method="GET")
        with urllib.request.urlopen(req, timeout=max(self.timeout_sec, 60.0)) as resp:
            blob = resp.read()
            srv_hash = resp.headers.get("X-Argon10-Code-Hash", "")
            srv_seq = int(resp.headers.get("X-Argon10-Code-Seq", "0") or 0)

        extracted: List[str] = []
        with tarfile.open(fileobj=io.BytesIO(blob), mode="r:gz") as tf:
            for member in tf.getmembers():
                target = (dest / member.name).resolve()
                if not str(target).startswith(str(dest) + "/") and target != dest:
                    raise ClusterClientError(400, f"Unsafe tar member path rejected: {member.name}")
                if member.isfile():
                    target.parent.mkdir(parents=True, exist_ok=True)
                    src = tf.extractfile(member)
                    if src is not None:
                        target.write_bytes(src.read())
                        extracted.append(member.name)

        manifest_path = dest / "CODE_MANIFEST.json"
        if manifest_path.is_file():
            m = json.loads(manifest_path.read_text(encoding="utf-8"))
            srv_hash = str(m.get("code_hash", srv_hash))
            srv_seq = int(m.get("version_seq", srv_seq))

        self.set_code_version(srv_hash, srv_seq)
        return {
            "synced": True,
            "dest_dir": str(dest),
            "version_seq": srv_seq,
            "code_hash": srv_hash,
            "extracted_count": len(extracted),
            "bytes_downloaded": len(blob),
        }

    def heartbeat(self, active_experiment_id: Optional[str] = None) -> Dict[str, Any]:
        _, data = self._request_json(
            "POST",
            "/api/presence/heartbeat",
            {
                "worker_id": self.worker_id,
                "programmer_id": self.programmer_id,
                "agent_id": self.agent_id,
                "hostname": self.hostname,
                "device_info": self.device_info,
                "client_code_hash": self.client_code_hash,
                "client_code_seq": self.client_code_seq,
                "active_experiment_id": active_experiment_id,
            },
        )
        return data

    def propose_experiment(self, proposal: Dict[str, Any], raise_on_duplicate: bool = False) -> Tuple[int, Dict[str, Any]]:
        body = dict(proposal)
        body.setdefault("proposer_programmer", self.programmer_id)
        body.setdefault("proposer_agent", self.agent_id)
        allow = () if raise_on_duplicate else (409,)
        return self._request_json("POST", "/api/experiments/propose", body, allow_status=allow)

    def claim_next(
        self,
        lease_ttl_sec: float = 60.0,
        allowed_kinds: Optional[List[str]] = None,
        raise_on_stale_code: bool = False,
    ) -> Tuple[int, Dict[str, Any]]:
        allow = () if raise_on_stale_code else (426,)
        body: Dict[str, Any] = {
            "worker_id": self.worker_id,
            "programmer_id": self.programmer_id,
            "agent_id": self.agent_id,
            "hostname": self.hostname,
            "device_info": self.device_info,
            "client_code_hash": self.client_code_hash,
            "client_code_seq": self.client_code_seq,
            "lease_ttl_sec": float(lease_ttl_sec),
        }
        if allowed_kinds is not None:
            body["allowed_kinds"] = list(allowed_kinds)
        return self._request_json("POST", "/api/experiments/claim", body, allow_status=allow)

    def extend_lease(self, experiment_id: str, fencing_token: int, lease_ttl_sec: float = 60.0) -> Tuple[int, Dict[str, Any]]:
        return self._request_json(
            "POST",
            f"/api/experiments/{experiment_id}/lease_heartbeat",
            {
                "worker_id": self.worker_id,
                "fencing_token": int(fencing_token),
                "lease_ttl_sec": float(lease_ttl_sec),
            },
            allow_status=(409,),
        )

    def complete_experiment(
        self,
        experiment_id: str,
        fencing_token: int,
        result: Dict[str, Any],
        raise_on_stale_token: bool = False,
    ) -> Tuple[int, Dict[str, Any]]:
        allow = () if raise_on_stale_token else (409, 426)
        return self._request_json(
            "POST",
            f"/api/experiments/{experiment_id}/complete",
            {
                "worker_id": self.worker_id,
                "fencing_token": int(fencing_token),
                "client_code_hash": self.client_code_hash,
                "client_code_seq": self.client_code_seq,
                "result": result,
            },
            allow_status=allow,
        )

    def fail_experiment(
        self,
        experiment_id: str,
        fencing_token: int,
        error_msg: str,
        requeue: bool = False,
    ) -> Tuple[int, Dict[str, Any]]:
        return self._request_json(
            "POST",
            f"/api/experiments/{experiment_id}/fail",
            {
                "worker_id": self.worker_id,
                "fencing_token": int(fencing_token),
                "error_msg": str(error_msg),
                "requeue": bool(requeue),
            },
            allow_status=(409,),
        )

    def rescan_code(self, note: str = "", force_bump: bool = False) -> Dict[str, Any]:
        _, data = self._request_json(
            "POST",
            "/api/code/rescan",
            {"note": note, "force_bump": bool(force_bump)},
        )
        return data

    def verify_or_heal_ledger(self, inject_tamper_idx: Optional[int] = None, auto_heal: bool = True) -> Dict[str, Any]:
        _, data = self._request_json(
            "POST",
            "/api/ledger/verify_or_heal",
            {"inject_tamper_idx": inject_tamper_idx, "auto_heal": bool(auto_heal)},
        )
        return data
