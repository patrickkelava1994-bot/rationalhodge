"""Offline end-to-end architecture demonstration for Argon-10 Neural Manifold."""

from __future__ import annotations

import json
import torch

from argon10_manifold import (
    Argon10ManifoldNetwork,
    LearnableWindowConjunctiveSiegertMoE,
    build_cl33_bivector_gens_64,
    cayley_retract_so64,
    transfinite_fp,
    transfinite_oplus_p,
)


def main() -> None:
    torch.manual_seed(42)
    net = Argon10ManifoldNetwork(vocab_size=4096, dim=64, spiking_mode="proper_spiking")
    summary = net.architecture_summary()

    # Generic offline text + graph + candidates pass (zero network calls)
    nodes = torch.randn(12, 64)
    edges = torch.tensor([[0, 1, 2, 3, 4, 5, 6, 7], [1, 2, 3, 4, 5, 6, 7, 0]], dtype=torch.long)
    cands = torch.randn(4, 64)

    out = net(
        query_text="siegert fokker planck contraction and hexeract resolvent",
        context_texts=[
            "exact leibniz boundary adjoint eliminates clamp dead zones",
            "six dimensional hypercube laplacian resolvent via fast walsh hadamard",
            "detached reset spiking neuron prevents negative bptt jacobian flips",
        ],
        candidate_embs=cands,
        node_features=nodes,
        edge_index=edges,
    )

    # Compact SO(64) Cayley & non-compact (1, 5) f_p checks
    import numpy as np

    gens = build_cl33_bivector_gens_64()
    Omega = np.tensordot(np.random.default_rng(7).standard_normal(15) * 0.25, gens, axes=(0, 0))
    R = cayley_retract_so64(Omega, eta=0.35)
    so64_err = float(np.linalg.norm(R.T @ R - np.eye(64), ord="fro"))
    fp_err = abs(transfinite_oplus_p(5.0, transfinite_fp(5.0, 0.73), transfinite_fp(5.0, -0.41)) - transfinite_fp(5.0, 0.32))

    # Proper binary spiking conjunctive MoE rational lock-in
    moe = LearnableWindowConjunctiveSiegertMoE(n_experts=16, denom_D=32, mode="proper_spiking")
    lock = moe.run_lockin([25, -31, 13, -19, 29, -7], n_steps=160)

    print(json.dumps({
        "total_params": summary["total_params"],
        "total_buffers": summary["total_buffers"],
        "submodule_count": len(summary["submodules"]),
        "h_fused_shape": list(out["h_fused"].shape),
        "binary_spike_count": int(out["binary_spikes"].sum().item()),
        "binary_integrality_err": float((out["binary_spikes"] * (1.0 - out["binary_spikes"])).abs().max().item()),
        "fast_spike_count": int(out["fast_spikes"].sum().item()),
        "graph_pde_static_residual": round(float(out["graph_pde_residual"].item()), 6),
        "cascade_event": out["cascade_atomic_event"]["atomic_name"],
        "so64_cayley_err": so64_err,
        "fp_group_err": fp_err,
        "moe_lockin": {
            "locked_exact": lock["locked_exact"],
            "recovered_p_int": lock["recovered_p_int"],
            "hard_max_width": round(lock["hard_max_width"], 6),
            "poisoned_silenced": lock["poisoned_silenced"],
            "armijo_accepted": lock["armijo_accepted"],
            "cone_certified": lock["cone_certified"],
        },
    }, indent=2))


if __name__ == "__main__":
    main()
