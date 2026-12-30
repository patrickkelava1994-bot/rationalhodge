"""
Canonical experiment proposal schema, projective polynomial/parameter normalizer,
deterministic 64D FAISS sketch derivation, and live Python/WASM code manifest watcher.
"""

from __future__ import annotations

import hashlib
import io
import json
import math
import re
import tarfile
import threading
import time
from dataclasses import dataclass, field
from fractions import Fraction
from pathlib import Path
from typing import Any, Dict, List, Optional, Sequence, Tuple

ALLOWED_EXPERIMENT_KINDS = frozenset(
    {
        "argon10_rung_routing",
        "grassmann_cfm_polish",
        "oblique_composite_deflation",
        "zero_oracle_wasm_cert",
        "symbolic_rational_pathfinder",
        "apu_infinite_pattern_cert",
        "signed_liaison_degree_descent",
        "gorenstein_biliaison_lll_descent",
        "rank2_hassett_antithesis_seam",
        "custom_hodge_probe",
    }
)

DEFAULT_TEAM_SEATS: List[Dict[str, Any]] = [
    {"seat_idx": 0, "programmer_id": "pat", "display_name": "Pat", "role": "Lead Architect"},
    {"seat_idx": 1, "programmer_id": "dev-2", "display_name": "Dev-2", "role": "Geometry & Lean"},
    {"seat_idx": 2, "programmer_id": "dev-3", "display_name": "Dev-3", "role": "Neural & CUDA"},
    {"seat_idx": 3, "programmer_id": "dev-4", "display_name": "Dev-4", "role": "WASM & Harness"},
]

COSMETIC_KEYS = frozenset(
    {
        "proposer_programmer",
        "proposer_agent",
        "title",
        "priority",
        "notes",
        "submitted_at",
        "tags",
        "client_request_id",
        "allow_near_duplicate",
        "min_code_seq",
    }
)


class ProposalValidationError(ValueError):
    """Raised when a submitted experiment proposal fails schema or range validation."""


_TERM_VAR_RE = re.compile(r"([a-zA-Z][a-zA-Z0-9_]*)(?:\^(\d+))?")


def _round_nested(obj: Any, digits: int = 10) -> Any:
    if isinstance(obj, bool) or obj is None or isinstance(obj, int):
        return obj
    if isinstance(obj, float):
        if not math.isfinite(obj):
            raise ProposalValidationError(f"Non-finite float in proposal: {obj!r}")
        val = round(obj, digits)
        return 0.0 if val == 0.0 else val
    if isinstance(obj, str):
        return obj.strip()
    if isinstance(obj, list):
        return [_round_nested(x, digits) for x in obj]
    if isinstance(obj, tuple):
        return [_round_nested(x, digits) for x in obj]
    if isinstance(obj, dict):
        return {str(k): _round_nested(v, digits) for k, v in sorted(obj.items(), key=lambda kv: str(kv[0]))}
    raise ProposalValidationError(f"Unsupported value type in proposal params: {type(obj).__name__}")


def canonicalize_polynomial_str(poly_str: str) -> str:
    """
    Canonicalize a multivariate rational/integer polynomial string modulo nonzero scalar
    multiplication (projective equivalence `[F] = [c * F]` in `P(H^0(P^n, O(d)))`):
      - Parses `+` / `-` separated additive terms like `3*x0^4 - 6*x1^4 + 3*x2^4`
      - Combines like monomials using exact `Fraction` arithmetic
      - Clears denominators via LCM, divides by integer GCD
      - Forces the lexicographically smallest (or canonical sorted) nonzero term positive
      - Returns deterministic sorted monomial string (or `"0"` if identically zero)
    """
    raw = str(poly_str).strip()
    if not raw:
        raise ProposalValidationError("target_variety.poly must be a non-empty string.")
    s = raw.replace(" ", "").replace("**", "^").replace("−", "-")
    # Split on + or - while preserving signs
    s = s.replace("-", "+-")
    parts = [p for p in s.split("+") if p]
    if not parts:
        return "0"

    monoms: Dict[Tuple[Tuple[str, int], ...], Fraction] = {}
    for part in parts:
        sign = 1
        tok = part
        while tok.startswith("-"):
            sign = -sign
            tok = tok[1:]
        if not tok:
            raise ProposalValidationError(f"Malformed polynomial term in {poly_str!r}")
        factors = [f for f in tok.split("*") if f]
        coeff = Fraction(sign)
        exps: Dict[str, int] = {}
        for fac in factors:
            # Handle numeric factor possibly glued to variables, e.g., 2x0^4 or 3/2
            m_num = re.match(r"^(\d+(?:/\d+)?)(.*)$", fac)
            if m_num:
                num_str, rest = m_num.group(1), m_num.group(2)
                coeff *= Fraction(num_str)
                fac = rest
            if not fac:
                continue
            pos = 0
            while pos < len(fac):
                mv = _TERM_VAR_RE.match(fac, pos)
                if not mv:
                    raise ProposalValidationError(f"Unsupported polynomial syntax {fac!r} in {poly_str!r}")
                var_name = mv.group(1)
                exp_val = int(mv.group(2)) if mv.group(2) is not None else 1
                if exp_val < 0:
                    raise ProposalValidationError(f"Negative exponent not allowed in {poly_str!r}")
                if exp_val > 0:
                    exps[var_name] = exps.get(var_name, 0) + exp_val
                pos = mv.end()
        key = tuple(sorted(exps.items()))
        monoms[key] = monoms.get(key, Fraction(0)) + coeff

    nonzero = {k: v for k, v in monoms.items() if v != 0}
    if not nonzero:
        return "0"

    # Clear denominators to integers
    lcm_den = 1
    for v in nonzero.values():
        lcm_den = math.lcm(lcm_den, v.denominator)
    int_monoms: Dict[Tuple[Tuple[str, int], ...], int] = {k: int(v * lcm_den) for k, v in nonzero.items()}

    # Divide by GCD of absolute integer coefficients
    g = math.gcd(*[abs(v) for v in int_monoms.values()])
    if g > 1:
        int_monoms = {k: v // g for k, v in int_monoms.items()}

    # Sort canonically: total degree descending, then graded lexicographic monomial key
    sorted_keys = sorted(
        int_monoms.keys(),
        key=lambda k: (-sum(e for _, e in k), tuple((v, -e) for v, e in k)),
    )
    if int_monoms[sorted_keys[0]] < 0:
        int_monoms = {k: -v for k, v in int_monoms.items()}

    rendered: List[str] = []
    for idx, k in enumerate(sorted_keys):
        c = int_monoms[k]
        var_part = "*".join(f"{v}^{e}" if e != 1 else v for v, e in k)
        abs_c = abs(c)
        if not var_part:
            term = str(abs_c)
        elif abs_c == 1:
            term = var_part
        else:
            term = f"{abs_c}*{var_part}"
        if idx == 0:
            rendered.append(term if c > 0 else f"-{term}")
        else:
            rendered.append(f"+{term}" if c > 0 else f"-{term}")
    return "".join(rendered)


def canonicalize_composite_weights(weights: Sequence[float]) -> List[float]:
    """Projectively normalize composite cycle weights `(alpha_1, alpha_2, ...)`."""
    if not isinstance(weights, (list, tuple)) or len(weights) == 0:
        raise ProposalValidationError("weights must be a non-empty list of finite numbers.")
    vals: List[float] = []
    for w in weights:
        if isinstance(w, bool) or not isinstance(w, (int, float)) or not math.isfinite(float(w)):
            raise ProposalValidationError(f"Invalid composite weight: {w!r}")
        vals.append(float(w))
    pivot = next((v for v in vals if abs(v) > 1e-12), None)
    if pivot is None:
        return [0.0 for _ in vals]
    normed = [round(v / pivot, 10) for v in vals]
    return [0.0 if v == 0.0 else v for v in normed]


def _canonicalize_params_for_kind(experiment_kind: str, params: Dict[str, Any]) -> Dict[str, Any]:
    clean = _round_nested(dict(params), digits=10)
    if experiment_kind == "oblique_composite_deflation":
        # Normalize weights projectively and order symmetric component pairs canonically
        w_raw = clean.get("weights")
        c_raw = clean.get("components")
        if w_raw is not None:
            w_list = [float(x) for x in w_raw]
            if c_raw is not None and isinstance(c_raw, list) and len(c_raw) == len(w_list):
                paired = []
                for comp, wt in zip(c_raw, w_list):
                    if isinstance(comp, dict) and "poly" in comp:
                        comp = dict(comp)
                        comp["poly"] = canonicalize_polynomial_str(str(comp["poly"]))
                    paired.append((json.dumps(comp, sort_keys=True, separators=(",", ":")), comp, wt))
                paired.sort(key=lambda item: item[0])
                clean["components"] = [item[1] for item in paired]
                clean["weights"] = canonicalize_composite_weights([item[2] for item in paired])
            else:
                clean["weights"] = canonicalize_composite_weights(w_list)
        if "rank_z1" in clean:
            clean["rank_z1"] = int(clean["rank_z1"])
        if "ker_z2" in clean:
            clean["ker_z2"] = int(clean["ker_z2"])
    elif experiment_kind == "grassmann_cfm_polish":
        if "ambient_n" in clean:
            clean["ambient_n"] = int(clean["ambient_n"])
        if "subspace_k" in clean:
            clean["subspace_k"] = int(clean["subspace_k"])
        if "n_flow_steps" in clean:
            clean["n_flow_steps"] = int(clean["n_flow_steps"])
        if "polish_iters" in clean:
            clean["polish_iters"] = int(clean["polish_iters"])
    elif experiment_kind == "zero_oracle_wasm_cert":
        fuel = clean.get("fuel_budget", 1024)
        if isinstance(fuel, bool) or not isinstance(fuel, (int, float)):
            raise ProposalValidationError("fuel_budget must be an integer.")
        fuel_i = int(fuel)
        if not (16 <= fuel_i <= 1_000_000):
            raise ProposalValidationError(f"fuel_budget out of range [16, 1000000]: {fuel_i}")
        clean["fuel_budget"] = fuel_i
    elif experiment_kind == "argon10_rung_routing":
        if "n_samples" in clean:
            clean["n_samples"] = int(clean["n_samples"])
        if "hidden_dim" in clean:
            clean["hidden_dim"] = int(clean["hidden_dim"])
    if "fuel_budget" in clean:
        fuel_i = int(clean["fuel_budget"])
        if not (16 <= fuel_i <= 1_000_000):
            raise ProposalValidationError(f"fuel_budget out of range [16, 1000000]: {fuel_i}")
        clean["fuel_budget"] = fuel_i
    return clean


def derive_feature_sketch_64(canonical_payload: Dict[str, Any], explicit: Optional[Sequence[float]] = None) -> List[float]:
    """Return a unit-norm 64D float vector for FAISS-style near-duplicate checking."""
    if explicit is not None:
        if not isinstance(explicit, (list, tuple)) or len(explicit) != 64:
            raise ProposalValidationError("feature_sketch_64 must have exact length 64.")
        vec = [float(v) for v in explicit]
        if not all(math.isfinite(v) for v in vec):
            raise ProposalValidationError("feature_sketch_64 contains non-finite values.")
    else:
        raw_bytes = json.dumps(canonical_payload, sort_keys=True, separators=(",", ":")).encode("utf-8")
        digest = hashlib.shake_256(raw_bytes).digest(64 * 4)
        vec = []
        for i in range(64):
            u = int.from_bytes(digest[i * 4:(i + 1) * 4], "big")
            # Map uniformly onto [-1, 1]
            vec.append((u / 2147483647.5) - 1.0)
    norm = math.sqrt(sum(v * v for v in vec))
    if norm < 1e-12:
        vec = [1.0] + [0.0] * 63
        norm = 1.0
    return [round(v / norm, 8) for v in vec]


@dataclass
class ExperimentProposal:
    """Validated, canonicalized experiment proposal accepted by the cluster queue."""

    experiment_kind: str
    target_variety: Dict[str, Any]
    canonical_params: Dict[str, Any]
    canonical_dedup_hash: str
    canonical_json: str
    feature_sketch_64: List[float]
    title: str
    proposer_programmer: str
    proposer_agent: str
    priority: int = 50
    min_code_seq: int = 1
    allow_near_duplicate: bool = False
    notes: str = ""
    raw_metadata: Dict[str, Any] = field(default_factory=dict)

    def to_summary_dict(self) -> Dict[str, Any]:
        return {
            "experiment_kind": self.experiment_kind,
            "target_variety": self.target_variety,
            "canonical_params": self.canonical_params,
            "canonical_dedup_hash": self.canonical_dedup_hash,
            "title": self.title,
            "proposer_programmer": self.proposer_programmer,
            "proposer_agent": self.proposer_agent,
            "priority": self.priority,
            "min_code_seq": self.min_code_seq,
        }


def canonicalize_proposal(raw: Dict[str, Any]) -> ExperimentProposal:
    """Validate an incoming proposal dict and compute its canonical quotient dedup hash."""
    if not isinstance(raw, dict):
        raise ProposalValidationError("Proposal payload must be a JSON object.")

    kind = str(raw.get("experiment_kind", "")).strip()
    if kind not in ALLOWED_EXPERIMENT_KINDS:
        raise ProposalValidationError(
            f"Invalid experiment_kind {kind!r}. Must be one of {sorted(ALLOWED_EXPERIMENT_KINDS)}."
        )

    proposer_prog = str(raw.get("proposer_programmer", "")).strip()
    if not proposer_prog:
        raise ProposalValidationError("proposer_programmer is required.")
    proposer_agent = str(raw.get("proposer_agent", "agent-default")).strip() or "agent-default"
    title = str(raw.get("title", f"{kind}-job")).strip() or f"{kind}-job"

    priority_raw = raw.get("priority", 50)
    if isinstance(priority_raw, bool) or not isinstance(priority_raw, (int, float)):
        raise ProposalValidationError("priority must be an integer in [1, 100].")
    priority = int(priority_raw)
    if not (1 <= priority <= 100):
        raise ProposalValidationError(f"priority out of range [1, 100]: {priority}")

    min_code_seq = int(raw.get("min_code_seq", 1))
    if min_code_seq < 1:
        raise ProposalValidationError("min_code_seq must be >= 1.")

    tv_raw = raw.get("target_variety")
    if not isinstance(tv_raw, dict):
        raise ProposalValidationError("target_variety must be a JSON object.")
    target_variety = _round_nested(dict(tv_raw), digits=10)
    if "poly" in target_variety and target_variety["poly"] is not None:
        target_variety["poly"] = canonicalize_polynomial_str(str(target_variety["poly"]))
    if "dim" in target_variety:
        target_variety["dim"] = int(target_variety["dim"])
    if "degree" in target_variety:
        target_variety["degree"] = int(target_variety["degree"])

    params_raw = raw.get("params", {})
    if not isinstance(params_raw, dict):
        raise ProposalValidationError("params must be a JSON object.")
    canonical_params = _canonicalize_params_for_kind(kind, params_raw)

    # Strip all cosmetic metadata before hashing so equivalent proposals always collide!
    core_payload = {
        "experiment_kind": kind,
        "target_variety": target_variety,
        "params": canonical_params,
    }
    canonical_json = json.dumps(core_payload, sort_keys=True, separators=(",", ":"))
    dedup_hash = hashlib.sha256(canonical_json.encode("utf-8")).hexdigest()

    explicit_sketch = raw.get("feature_sketch_64")
    sketch_64 = derive_feature_sketch_64(core_payload, explicit=explicit_sketch)

    allow_near_dup = bool(raw.get("allow_near_duplicate", False))
    notes = str(raw.get("notes", "")).strip()
    meta = {k: raw[k] for k in raw if k in COSMETIC_KEYS}

    return ExperimentProposal(
        experiment_kind=kind,
        target_variety=target_variety,
        canonical_params=canonical_params,
        canonical_dedup_hash=dedup_hash,
        canonical_json=canonical_json,
        feature_sketch_64=sketch_64,
        title=title,
        proposer_programmer=proposer_prog,
        proposer_agent=proposer_agent,
        priority=priority,
        min_code_seq=min_code_seq,
        allow_near_duplicate=allow_near_dup,
        notes=notes,
        raw_metadata=meta,
    )


class CodeManifestWatcher:
    """
    Tracks SHA-256 hashes of `argon10_manifold/*.py`, `argon10_wasm_dual_sandbox/*.wasm`,
    and `argon10_distributed_cluster/*.py` so coworkers immediately know when Python updates
    are available, and streams a downloadable `.tar.gz` bundle to sync them cleanly.
    """

    def __init__(
        self,
        workspace_root: Optional[Path] = None,
        extra_files: Optional[Sequence[Path]] = None,
    ) -> None:
        self.workspace_root = Path(workspace_root or Path(__file__).resolve().parent.parent).resolve()
        self.extra_files: List[Path] = [Path(p).resolve() for p in (extra_files or [])]
        self._lock = threading.RLock()
        self._version_seq = 0
        self._last_files: Dict[str, str] = {}
        self._last_hash: str = ""
        self._last_changed: List[str] = []
        self._last_note: str = "Initial cluster code manifest"
        self._last_updated_at: float = time.time()
        self._synthetic_revision: int = 0
        self.scan(note="Initial cluster code manifest")

    def _collect_tracked_paths(self) -> List[Tuple[str, Path]]:
        items: List[Tuple[str, Path]] = []
        globs = [
            ("argon10_neural_manifold/argon10_manifold", "*.py"),
            ("argon10_wasm_dual_sandbox", "*.wasm"),
            ("argon10_distributed_cluster", "*.py"),
        ]
        for rel_dir, pattern in globs:
            d = self.workspace_root / rel_dir
            if d.is_dir():
                for fp in sorted(d.glob(pattern)):
                    if fp.is_file():
                        items.append((f"{rel_dir}/{fp.name}", fp))
        for fp in self.extra_files:
            if fp.is_file():
                try:
                    rel = str(fp.relative_to(self.workspace_root))
                except ValueError:
                    rel = f"extra/{fp.name}"
                items.append((rel, fp))
        items.sort(key=lambda kv: kv[0])
        return items

    @staticmethod
    def _sha256_file(fp: Path) -> str:
        h = hashlib.sha256()
        with fp.open("rb") as fh:
            for chunk in iter(lambda: fh.read(65536), b""):
                h.update(chunk)
        return h.hexdigest()

    def scan(self, note: str = "", force_bump: bool = False) -> Dict[str, Any]:
        """Re-hash tracked Python/WASM files; bump `version_seq` whenever content changes."""
        with self._lock:
            files_map: Dict[str, str] = {}
            for rel, fp in self._collect_tracked_paths():
                files_map[rel] = self._sha256_file(fp)
            if force_bump:
                self._synthetic_revision += 1
            meta_bytes = json.dumps(
                {"files": files_map, "synthetic_revision": self._synthetic_revision},
                sort_keys=True,
                separators=(",", ":"),
            ).encode("utf-8")
            combined_hash = hashlib.sha256(meta_bytes).hexdigest()

            changed: List[str] = []
            if self._last_files:
                all_keys = sorted(set(self._last_files.keys()) | set(files_map.keys()))
                for k in all_keys:
                    if self._last_files.get(k) != files_map.get(k):
                        changed.append(k)
            else:
                changed = sorted(files_map.keys())

            bumped = False
            if combined_hash != self._last_hash or self._version_seq == 0:
                self._version_seq += 1
                self._last_files = files_map
                self._last_hash = combined_hash
                self._last_changed = changed if changed else (["<synthetic-release-bump>"] if force_bump else [])
                self._last_note = note or ("Detected updated Python/WASM files" if self._version_seq > 1 else "Initial manifest")
                self._last_updated_at = time.time()
                bumped = True
            return {
                "bumped": bumped,
                "version_seq": self._version_seq,
                "code_hash": self._last_hash,
                "changed_files": list(self._last_changed),
                "note": self._last_note,
                "updated_at": self._last_updated_at,
                "file_count": len(self._last_files),
            }

    def get_manifest(self) -> Dict[str, Any]:
        with self._lock:
            return {
                "version_seq": self._version_seq,
                "code_hash": self._last_hash,
                "changed_files": list(self._last_changed),
                "note": self._last_note,
                "updated_at": self._last_updated_at,
                "file_count": len(self._last_files),
                "files": dict(self._last_files),
            }

    def build_tar_gz_bundle(self) -> bytes:
        """Build an in-memory `.tar.gz` bundle of tracked Python packages for coworker sync."""
        with self._lock:
            buf = io.BytesIO()
            with tarfile.open(fileobj=buf, mode="w:gz") as tf:
                for rel, fp in self._collect_tracked_paths():
                    if rel.endswith(".py") or rel.endswith(".wasm"):
                        data = fp.read_bytes()
                        info = tarfile.TarInfo(name=rel)
                        info.size = len(data)
                        info.mtime = int(fp.stat().st_mtime)
                        info.mode = 0o644
                        tf.addfile(info, io.BytesIO(data))
                manifest_bytes = json.dumps(self.get_manifest(), indent=2, sort_keys=True).encode("utf-8")
                minfo = tarfile.TarInfo(name="CODE_MANIFEST.json")
                minfo.size = len(manifest_bytes)
                minfo.mtime = int(time.time())
                minfo.mode = 0o644
                tf.addfile(minfo, io.BytesIO(manifest_bytes))
            return buf.getvalue()
