# Argon-10 Distributed Hodge Orchestrator Cluster (4 Programmers + Multi-Agent Safe)

Concurrent-safe coordinator server, Python client SDK, isolated worker engine, and live dashboard designed for a **4-programmer team** (`pat`, `dev-2`, `dev-3`, `dev-4`) running multiple AI agents simultaneously on Argon-10 / Grassmannian / Zero-Oracle WASM Hodge experiments.

## Core Guarantees
- **3-Layer Deduplication Firewall** (`protocol.py` + `server.py`):
  1. Exact canonical quotient `SHA-256` hash (`UNIQUE` constraint inside SQLite `WAL` `BEGIN IMMEDIATE`).
  2. Algebraic invariance: projective polynomial normalization (`3*x0^4 - 6*x1^4` == `-x0^4 + 2*x1^4`), swapped/rescaled composite-cycle weight normalization, and cosmetic metadata stripping (`proposer`, `title`, `priority`, `notes`).
  3. `TorchFAISSWitnessIndex` 64D cosine near-duplicate rejection (`tau = 0.9995`).
- **Disjoint Leases & Monotonic Fencing Tokens** (Lean 4 proved in `DistributedLeaseFencingAndDedupLedgerBridge.lean`):
  - Expired leases are automatically reaped and re-queued with `fencing_token + 1`.
  - Any stalled "zombie" worker attempting to commit with an older token receives `HTTP 409 STALE_FENCING_TOKEN`.
- **Live Python / WASM Update Notifications & Claim Gate**:
  - `CodeManifestWatcher` tracks `SHA-256` hashes of `argon10_manifold/*.py`, `argon10_wasm_dual_sandbox/*.wasm`, and `argon10_distributed_cluster/*.py`.
  - Every HTTP response carries `X-Argon10-Code-Hash`, `X-Argon10-Code-Seq`, and `X-Argon10-Update-Available`.
  - Stale workers are blocked from claiming (`HTTP 426 CODE_UPDATE_REQUIRED`) until they run `sync-code` (or auto-sync).
- **Tamper-Evident Self-Healing Ledger**:
  - Every `VERIFIED` experiment is sealed into `Shake512BidirectionalWitnessLedger` (`SHAKE-256` forward/backward chain + `SHA3-512` seal + 64B neighbor XOR parity).

## Quickstart for 4 Programmers (LAN / Tailscale)

### 1. Start the Coordinator Server + Live Dashboard (Host Machine)
```bash
python3 -m argon10_distributed_cluster serve --host 0.0.0.0 --port 8765 --db ./cluster.sqlite
```
Open `http://<host-ip>:8765/` in every programmer's browser to see who is online, live queue status, duplicate rejections, and Python update alerts.

### 2. Start Workers (Each Programmer / AI Agent)
```bash
# Programmer 2 (with auto Python bundle sync)
python3 -m argon10_distributed_cluster worker --url http://<host-ip>:8765 --programmer dev-2 --agent cuda-a --device "RTX-4090" --auto-sync-dir ./synced_bundle

# Manual update sync
python3 -m argon10_distributed_cluster sync-code --url http://<host-ip>:8765 --dest ./synced_bundle

# CLI presence & queue check
python3 -m argon10_distributed_cluster status --url http://<host-ip>:8765
```

### 3. Accepted Experiment Proposal Format
```json
{
  "experiment_kind": "grassmann_cfm_polish",
  "title": "O(6) canonicalized Gr(6,21) polish seed-101",
  "priority": 80,
  "proposer_programmer": "dev-2",
  "proposer_agent": "agent-geo-1",
  "target_variety": {
    "family": "quartic_fourfold",
    "dim": 4,
    "degree": 4,
    "poly": "x0^4 + x1^4 + x2^4 + x3^4 + x4^4 + x5^4"
  },
  "params": {
    "ambient_n": 21,
    "subspace_k": 6,
    "n_flow_steps": 12,
    "polish_iters": 15,
    "seed": 101
  }
}
```
Supported `experiment_kind` values: `argon10_rung_routing`, `grassmann_cfm_polish`, `oblique_composite_deflation`, `zero_oracle_wasm_cert`, `custom_hodge_probe`.
