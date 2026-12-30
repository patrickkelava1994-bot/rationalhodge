"""
In-memory (optional SQLite) device-safe 512-slot Spiking Cascade Interruption
& 8-Atomic Delta Codebook.

Fixes the legacy CPU/CUDA mismatch by keeping all delta projections and buffer
updates strictly on ``self.codebook_embeddings.device``.
"""

from __future__ import annotations

from collections import Counter, deque
from typing import Any, Deque, Dict, Optional

import torch
import torch.nn as nn
import torch.nn.functional as F

SIGNAL_ATOMICS_CATALOG: Dict[int, Dict[str, str]] = {
    0: {"name": "IMPULSE_SPIKE", "role": "Sharp suprathreshold action potential crossing V_th."},
    1: {"name": "RAMP_EXCITATION", "role": "Monotonic depolarizing ramp building toward threshold."},
    2: {"name": "STEP_PLATEAU", "role": "Sustained tonic firing plateau across a coherent cluster."},
    3: {"name": "AVALANCHE_BURST", "role": "Multi-spike cascade burst across high-gain transitions."},
    4: {"name": "REFRACTORY_DIP", "role": "Post-spike hyperpolarization reset preventing self-loop."},
    5: {"name": "OSCILLATORY_CHATTER", "role": "Sign-alternating oscillation; triggers interruption."},
    6: {"name": "SUBTHRESHOLD_DRIFT", "role": "Stagnant low-rate drift; triggers rescue kick."},
    7: {"name": "PHASE_QUENCH", "role": "Rapid firing collapse requiring mode reset."},
}


class SpikingCascadeInterruptionAndDeltaCodebook(nn.Module):
    """
    Decomposes spiking trajectories into 1st/2nd-order deltas
    ``[d1_V, d2_V, d1_nu, d2_nu, d_phi, noise_sigma]``, classifies them into 8 Signal
    Atomics, quantizes into a 512-slot learned Delta Codebook (64 slots/atomic), and
    interrupts stalled ``SUBTHRESHOLD_DRIFT`` or ``OSCILLATORY_CHATTER`` regimes.

    Purely in-memory with zero disk or network I/O.
    Exact 9 tensors match ``spiking_delta_codebook.*``.
    """

    def __init__(self, num_buckets: int = 512, dim: int = 64) -> None:
        super().__init__()
        self.num_buckets = int(num_buckets)
        self.dim = int(dim)
        self.buckets_per_atomic = self.num_buckets // 8

        self.delta_encoder = nn.Linear(6, self.dim)
        self.codebook_embeddings = nn.Parameter(
            F.normalize(torch.randn(self.num_buckets, self.dim) * 0.15, p=2, dim=-1)
        )
        self.register_buffer("bucket_frequencies", torch.zeros(self.num_buckets, dtype=torch.float32))
        self.register_buffer("bucket_reward_ema", torch.full((self.num_buckets,), 0.5, dtype=torch.float32))
        self.register_buffer("bucket_mean_delta6", torch.zeros((self.num_buckets, 6), dtype=torch.float32))

        self.macro_num_buckets = 128
        self.macro_codebook_embeddings = nn.Parameter(
            F.normalize(torch.randn(self.macro_num_buckets, self.dim) * 0.15, p=2, dim=-1)
        )
        self.register_buffer("macro_bucket_frequencies", torch.zeros(self.macro_num_buckets, dtype=torch.float32))
        self.register_buffer("macro_bucket_reward_ema", torch.full((self.macro_num_buckets,), 0.5, dtype=torch.float32))

        self.prev_V = 0.0
        self.prev2_V = 0.0
        self.prev_nu = 0.42
        self.prev2_nu = 0.42
        self.prev_phi = 0.50

        self.total_signals_processed = 0
        self.total_cascade_interruptions = 0
        self.total_subthreshold_rescues = 0
        self.total_chatter_interrupts = 0
        self.atomic_counts: Counter = Counter()
        self.recent_events: Deque[Dict[str, Any]] = deque(maxlen=64)

    def reset_history(self) -> None:
        self.prev_V = 0.0
        self.prev2_V = 0.0
        self.prev_nu = 0.42
        self.prev2_nu = 0.42
        self.prev_phi = 0.50

    @staticmethod
    def classify_signal_atomic(
        nu_t: float,
        d1_V: float,
        d2_V: float,
        d1_nu: float,
        prev_d1_V: float,
        d_phi: float,
    ) -> int:
        if nu_t < 0.16 and abs(d1_nu) < 0.02:
            return 6  # SUBTHRESHOLD_DRIFT
        if d1_V * prev_d1_V < -0.008:
            return 5  # OSCILLATORY_CHATTER
        if d1_nu < -0.16:
            return 7  # PHASE_QUENCH
        if d1_V < -0.12:
            return 4  # REFRACTORY_DIP
        if nu_t >= 0.72 and d_phi > 0.15:
            return 3  # AVALANCHE_BURST
        if d1_nu > 0.18 and d2_V > 0.10:
            return 0  # IMPULSE_SPIKE
        if abs(d1_nu) <= 0.04 and nu_t >= 0.45:
            return 2  # STEP_PLATEAU
        return 1  # RAMP_EXCITATION

    @torch.no_grad()
    def observe_and_interrupt(
        self,
        *,
        V_membrane: float,
        siegert_nu: float,
        attn_phi: float,
        noise_sigma: float = 0.25,
        admitted_hit: bool = False,
    ) -> Dict[str, Any]:
        prev_d1_V = self.prev_V - self.prev2_V
        d1_V = float(V_membrane) - self.prev_V
        d2_V = float(V_membrane) - 2.0 * self.prev_V + self.prev2_V
        d1_nu = float(siegert_nu) - self.prev_nu
        d2_nu = float(siegert_nu) - 2.0 * self.prev_nu + self.prev2_nu
        d_phi = float(attn_phi) - self.prev_phi

        self.prev2_V, self.prev_V = self.prev_V, float(V_membrane)
        self.prev2_nu, self.prev_nu = self.prev_nu, float(siegert_nu)
        self.prev_phi = float(attn_phi)

        atomic_id = self.classify_signal_atomic(siegert_nu, d1_V, d2_V, d1_nu, prev_d1_V, d_phi)
        dev = self.codebook_embeddings.device
        dt = self.codebook_embeddings.dtype
        delta6 = torch.tensor([d1_V, d2_V, d1_nu, d2_nu, d_phi, float(noise_sigma)], device=dev, dtype=dt)

        proj_64 = F.normalize(self.delta_encoder(delta6), p=2, dim=-1)
        lo = atomic_id * self.buckets_per_atomic
        hi = lo + self.buckets_per_atomic
        sub_cb = F.normalize(self.codebook_embeddings[lo:hi], p=2, dim=-1)
        bucket_id = lo + int(torch.argmax(torch.mv(sub_cb, proj_64)).item())

        self.bucket_frequencies[bucket_id] += 1.0
        rew = 1.0 if admitted_hit else 0.35
        self.bucket_reward_ema[bucket_id] = 0.90 * self.bucket_reward_ema[bucket_id] + 0.10 * rew
        self.bucket_mean_delta6[bucket_id] = 0.90 * self.bucket_mean_delta6[bucket_id] + 0.10 * delta6

        self.total_signals_processed += 1
        self.atomic_counts[atomic_id] += 1

        interrupted = False
        kick_vec: Optional[torch.Tensor] = None
        if atomic_id in (5, 6, 7):
            interrupted = True
            self.total_cascade_interruptions += 1
            if atomic_id == 6:
                self.total_subthreshold_rescues += 1
            elif atomic_id == 5:
                self.total_chatter_interrupts += 1
            # Inject highest-reward IMPULSE_SPIKE codeword
            best_imp = int(torch.argmax(self.bucket_reward_ema[: self.buckets_per_atomic]).item())
            kick_vec = F.normalize(self.codebook_embeddings[best_imp], p=2, dim=-1)

        event = {
            "atomic_id": atomic_id,
            "atomic_name": SIGNAL_ATOMICS_CATALOG[atomic_id]["name"],
            "bucket_id": bucket_id,
            "interrupted": interrupted,
            "kick_vector": kick_vec,
        }
        self.recent_events.append({k: v for k, v in event.items() if k != "kick_vector"})
        return event

    def get_snapshot(self) -> Dict[str, Any]:
        occupied = int((self.bucket_frequencies > 0).sum().item())
        return {
            "num_buckets": self.num_buckets,
            "occupied_buckets": occupied,
            "total_signals_processed": self.total_signals_processed,
            "total_cascade_interruptions": self.total_cascade_interruptions,
            "total_subthreshold_rescues": self.total_subthreshold_rescues,
            "total_chatter_interrupts": self.total_chatter_interrupts,
            "atomic_counts": {
                SIGNAL_ATOMICS_CATALOG[int(k)]["name"]: int(v) for k, v in self.atomic_counts.items()
            },
        }
