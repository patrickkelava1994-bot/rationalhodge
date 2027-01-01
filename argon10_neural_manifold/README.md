# Argon-10 Neural Manifold (Standalone Package)

A clean, self-contained, **100% offline** PyTorch implementation of the **Argon-10** neural manifold architecture — all **18 canonical submodules**, both **continuous** and **proper discrete binary spiking (`S_t ∈ {0, 1}`)** LIF-Siegert somas, the **6D Clifford Hexeract `Q₆`**, the **4-PDE Graph Solver Zoo**, **Detached Fourier/Mellin Concentric Hyperzoom**, **512-slot Spiking Cascade Interruption & Delta Codebook**, **Certified Hybrid Compact × Non-Compact Backpropagation**, and **Hard Conjunctive Rational Lock-In MoE** — paired with **8 Lean 4 kernel-verified theorems** (`[propext, Classical.choice, Quot.sound]` only, zero `sorry`).

> **Zero online dependencies:** Contains zero web-crawling, HTTP, socket, Tor, or domain-fetching code and bundles no private checkpoints or crawled data. Accepts raw strings (via an offline Blake2b/SHA-1 hash tokenizer), token IDs, or continuous PyTorch tensors, plus arbitrary graph structures `(node_features, edge_index)`.

---

## Architecture Overview

```mermaid
flowchart TD
    IN["Input: Raw Text / Token IDs / Continuous Tensors"] --> TOK["OfflineCodebookTokenizer + Embedding (4096×64)"]
    TOK --> SCAN["ConvolutionalCombinatoricsManifoldScanner (S₃ × 3 dilations = 18 branches)"]
    SCAN --> ATTN["WindowedCrossSelfAttentionBypass (Cross + Self Attn)"]
    ATTN --> LSTM["LSTMCell (64D Recurrent State) + Ignore Gate"]
    LSTM --> SOMA["Dendritic-Siegert Soma (Continuous or Proper {0,1} LIF + Detached Reset)"]
    ATTN --> ZIP["Zipper Gate κ(t): Coherent (Snake) vs. Innovation (C∞ Cayley-Padé)"]
    ZIP --> SOMA
    SOMA --> RING["Detached Trajectory Ring Buffer (1×64×64)"]
    RING -. "sg(...) zero grad leak" .-> HYP["ConcentricHyperzoomGuidanceSpace (Fourier / Mellin / Line Bank)"]
    HYP --> INC["IncidenceResolventDiscoveryModule (Rota–Fubini / Möbius (I−zH)⁻¹)"]
    INC --> HEX["CompactifiedHypercubeResolventCoupling (6D Hexeract Q₆, 64V/192E FWHT)"]
    HEX --> FUSE["h_fused = (1−κ)(0.65 h_soma + 0.35 h_hex) + κ h_bypass"]
    FUSE -. "sg(...)" .-> ZOOM["AsymmetricConcatCoordinator (2-pass Seq + Graph Zoom, 0.15× hook)"]
    FUSE --> AR["DualPDEHexeractAutoregressiveController (Outer 6D PDE + Line-Integral + Inner S¹ AR)"]
    GRAPH["Optional Graph (N×64, edge_index)"] --> ZOO["StandaloneMultiGraphPDEZoo (Poisson, 6D Hex, Cahn–Hilliard, Eikonal)"]
    GRAPH -. "sg(...)" .-> ZOOM
    SOMA -. "binary spikes / ν / V" .-> CB["SpikingCascadeInterruptionAndDeltaCodebook (512-slot, 8 atomics)"]
    FUSE --> HEADS["Generic Heads: Policy (2) · Halting Steps (1) · Candidate Scorer (198→64→1)"]
    ZOOM --> HEADS
    AR --> HEADS
```

---

## 18 Canonical Submodules

| # | Attribute | Mathematical Operator | Key Shapes |
|---:|---|---|---|
| 1 | `codebook_embed` | Offline embedding table | `(4096, 64)` |
| 2 | `combinatoric_scanner` | `S₃` 6-perm × dilations `(1, 2, 4)` depthwise conv + warp + bit-ignore gate | `(N_w, W_l, 64)` → `(N_w, W_l, 64)` |
| 3 | `attn_bypass` | Query-to-window multihead cross-attn + inter-window self-attn | `(1, L_q, 64), (N_w, W_l, 64)` → `(1, 64)` |
| 4 | `concentric_guidance` | Detached Fourier / inverse-Fourier / Mellin hyperzoom (`@torch.no_grad()`) | `(1, T, 64)` → `(1, T, 64)` |
| 5 | `incidence_resolvent` | Rota–Fubini (`z > 0`) / Möbius (`z < 0`) poset chain `(I − zH)⁻¹` | `(1, T, 64)` → `(1, 64)` |
| 6 | `hexeract_6d` | 6D Clifford Hexeract `Q₆` (`edge_exact` 192E linear solve or exact `axis_fwht` 6-axis spectrum) | `(1, 64)` → `(1, 64)` |
| 7 | `dendritic_soma` | Excitatory/Inhibitory dendrites + Siegert / Snake / `C∞` Cayley–Padé `[2/2]` (or Proper `{0,1}` LIF) | `(1, 134)` → `(1, 64)` |
| 8 | `lstm_cell` | Recurrent manifold memory cell | `(1, 70)` → `(1, 64)` |
| 9 | `zipper_gate` | Coherent-vs-innovation gate `κ(t) ∈ (0, 1)⁶⁴` | `(1, 128)` → `(1, 64)` |
| 10 | `ignore_neuron` | Telemetry-conditioned validity gate | `(1, 6)` → `(1, 1)` |
| 11 | `traj_ring_buffer` | Detached trajectory ring history buffer | `(1, 64, 64)` |
| 12 | `nav_policy_head` | Generic 2-way policy logits | `(1, 64)` → `(1, 2)` |
| 13 | `link_scorer_head` | Generic candidate scoring MLP (`[h, q, c, feat5, cos]`) | `(M, 198)` → `(M,)` |
| 14 | `iter_to_unique_head` | Halting / steps-to-target estimate | `(1, 64)` → `(1,)` |
| 15 | `asymmetric_concat_zoom` | 2-pass macro→micro seq + graph polar-Mellin zoom with veto | `[h_main.detach(), h_zoom]` `(1, 128)` |
| 16 | `hexeract_line_integral_autoregressor` | Outer 6D PDE + arc-length line-integral bound + inner `S¹` 3-step AR | `(64,)` → `(64,)` |
| 17 | `multi_graph_pde_zoo` | 4 Graph PDEs: Poisson–Helmholtz, 6D Hexeract, Cahn–Hilliard, Eikonal | `(N, 64), (2, E)` → `(N,)` |
| 18 | `spiking_delta_codebook` | Device-safe in-memory 512-slot 8-atomic cascade interruption codebook | `delta₆` → atomic event |
| + | `fast_spike_synapse` | Optional transient `{0, 1}` LIF fast synapse (`spiking_mode="proper_spiking"`) | `(1, 64)` → `(1, 32)` |

---

## Key Mathematical & Numerical Upgrades

1. **Exact Log-Space + Leibniz FTC Siegert Adjoint (`argon10_manifold/siegert.py`)**:
   4-panel × 32-node Gauss–Legendre forward evaluation of `log(erfcx(-z))` eliminates float64 overflow/clamp dead zones across all of ℝ. Exact analytical boundary derivatives differentiate all 7 inputs `(Upsilon, Gamma, V_th, V_reset, tau_m, tau_syn, t_ref)`.
2. **Underflow-Free Log-Rate Silent-Neuron Wake-Up (`ExactCertifiedSiegertLogRateFn`)**:
   Uses the exact ratio `exp(log(1 − ν) − log I + log_erfcx_neg(z))` so deeply hyperpolarized silent neurons (`u = −3.8, Γ = 0.08, z ≈ 36.7`) receive strictly positive wake-up gradients instead of underflowing to `0.0`.
3. **Detached-Reset Contractive Proper Binary `{0, 1}` LIF (`argon10_manifold/soma.py`)**:
   - Forward spikes are strictly Boolean (`S_t ∈ {0, 1}`, `|S(1 − S)| = 0`).
   - Contractive drive `v_cand = α·v + (1 − α)·u + β·α·tanh(u − v)` + detached reset `v_mem = v_cand - S.detach()·ΔV` guarantee `0 < (1 − β)α ≤ J_mem ≤ α < 1` across any BPTT horizon `T` (eliminating negative Jacobian sign flips).
   - `C∞` hyperbolic Cayley–Padé `[2/2]` removes the `|u|` origin kink.
4. **Exact Regular-Module `Cl(3,3)` vs. Compact `SO(64)` & Claim Boundaries (`argon10_manifold/moe_optimizer.py`)**:
   - Regular-module `Cl(3,3)`: 6 exact generators `Γ₀..Γ₅` (`η = (+1,+1,+1,-1,-1,-1)`), split bilinear form `G` of signature `(32, 32)`, 15 `spin(3,3)` bivectors `B_{ij} = ½ Γ_i Γ_j` (`BᵀG + GB = 0`), and split Cayley retraction `RᵀGR = G`.
   - Separate compact `SO(64)`: Euclidean `Cl(6,0)` skew-symmetric generators (`Bᵀ = -B`) and orthogonal Cayley retraction `RᵀR = I₆₄`.
   - Non-compact `(1, p)`: exact sigmoid group homomorphism `f_p(x) ⊕_p f_p(dx) = f_p(x + dx)`.
   - `select_transfinite_horizon_K_star` uses a scalar harmonic-tail prefix proxy `w_K * g_base` (not an independently derived infinite-horizon PDE adjoint); Armijo–PL convergence is conditional on Armijo + PL; graph-PDE `static_residual` certifies only the static screened Poisson–Helmholtz branch.
   - `ThreeBlockHexeractHodgeOperatorSurrogate` (`hodge_operator.py`) embeds `R¹⁴¹ ↔ R⁶⁴ ⊕ R⁶⁴ ⊕ R¹³` losslessly to learn a numerical surrogate `A_θ` for the exact rational `21×141` Griffiths variation matrix `M_Δ`, which remains the sole mathematical source of truth.

---

## Companion Lean 4 Proofs (`lean/`)

Both modules compile with zero `sorry`, zero `sorryAx`, zero `native_decide`, zero warnings, and axioms strictly `[propext, Classical.choice, Quot.sound]`:

| Lean Module | Theorem | What It Certifies |
|---|---|---|
| `CertifiedArgon10SiegertAdjointMoEBridge.lean` | `siegert_exact_leibniz_boundary_adjoint_positivity_and_smooth_pade` | Strict positivity of Leibniz Siegert adjoint & uniform `≥ 1` smooth Padé denominator |
| `CertifiedArgon10SiegertAdjointMoEBridge.lean` | `transfinite_truncation_infinite_adjoint_certified_descent_cone` | Telescoping tail `r/(K+r)` & certified `∞`-Cone descent `⟨g_∞, −g_K⟩ ≤ −½‖g_K‖²` |
| `CertifiedArgon10SiegertAdjointMoEBridge.lean` | `hybrid_compact_noncompact_cayley_orthogonality_and_fp_group_law` | Exact `RᵀR = I` Cayley orthogonality & `(1, p)` `f_p` group law |
| `CertifiedArgon10SiegertAdjointMoEBridge.lean` | `calabiyau_sextic_picard_fuchs_and_dwork_conormal_socle_expansion` | 5th-order CY sextic Picard–Fuchs operator & Dwork `S/J_G^m` socle expansion |
| `CertifiedProperSpikingSiegertBridge.lean` | `proper_binary_heaviside_spike_boolean_idempotence_and_psc_bounds` | `S ∈ {0,1}`, `S² = S`, `S(1−S) = 0`, PSC ∈ `[0, 1]` |
| `CertifiedProperSpikingSiegertBridge.lean` | `detached_reset_lif_jacobian_positivity_and_banach_contraction` | Legacy sign flip `1 − ΔV·dν/du < 0` vs. contractive `0 < J_mem^T ≤ α_leak^T` |
| `CertifiedProperSpikingSiegertBridge.lean` | `silent_spiking_neuron_leibniz_surrogate_wakeup_guarantee` | Finite-step wake-up of any hyperpolarized silent neuron |
| `CertifiedProperSpikingSiegertBridge.lean` | `spiking_moe_binary_consensus_hard_conjunctive_lockin` | Binary-spike consensus + hard conjunctive exact rational lock-in |

---

## Exact finite B-hypergraph solver

`argon10_manifold.BHypergraphEngine` packages the MIT-licensed WST
Layer-2 upgrade as a reusable Python module. It removes the old WASM
node/arc layout limits and 16-bit weight truncation, preserves the
suite's additive and max-bottleneck cost models, validates references,
and cross-checks its Dijkstra result against an independent fixpoint
solver. The existing Argon-10 network and dendritic soma are unchanged;
the hypergraph engine is an additional component, not a claim that the
network proves Hodge algebraicity.

```python
from argon10_manifold import BHyperarcSpec, BHypergraphEngine

nodes = [
    {"id": "base", "status": 1, "base_cost": 2},
    {"id": "target", "status": 3, "is_target": True, "is_infinite": True},
]
arcs = [BHyperarcSpec("close", ["base"], "target", 200_000, "example")]
result = BHypergraphEngine().solve_and_verify(nodes, arcs)
assert result["dist"]["target"] == 200_002
```

Inputs must be finite iterables. Generators are accepted, but a truly
infinite stream cannot be materialized or solved. `is_infinite` is a
graph annotation used by the legacy certificate semantics; it is not a
mathematical proof of an infinite-to-finite reduction.

---

## Quickstart

```bash
cd argon10_neural_manifold
pip install -e .
python3 examples/quickstart_architecture_demo.py
python3 -m unittest discover -s tests -v
```

```python
import torch
from argon10_manifold import Argon10ManifoldNetwork, LearnableWindowConjunctiveSiegertMoE

net = Argon10ManifoldNetwork(vocab_size=4096, dim=64, spiking_mode="proper_spiking")
print(net.architecture_summary()["total_params"])

# Generic offline text + graph + candidates forward pass (zero network calls)
out = net(
    query_text="hypercube resolvent spectral stability",
    context_texts=[
        "six dimensional hypercube laplacian resolvent via fast walsh hadamard",
        "detached reset leaky integrate and fire with siegert surrogate",
    ],
    candidate_embs=torch.randn(5, 64),
    node_features=torch.randn(10, 64),
    edge_index=torch.tensor([[0, 1, 2, 3, 4], [1, 2, 3, 4, 0]], dtype=torch.long),
)
assert out["h_fused"].shape == (1, 64)
assert out["binary_spikes"].shape == (1, 64)  # strictly in {0, 1}

# Exact hard conjunctive rational lock-in MoE
moe = LearnableWindowConjunctiveSiegertMoE(n_experts=16, denom_D=32, mode="proper_spiking")
res = moe.run_lockin([25, -31, 13, -19, 29, -7], n_steps=160)
assert res["locked_exact"] is True
```

### Legacy Checkpoint Hydration

If you have a local `argon_neural_checkpoint.pt`, hydrate all **199/199** `net_state_dict` tensors while ignoring any crawler metadata:

```python
stats = net.load_legacy_checkpoint("path/to/argon_neural_checkpoint.pt")
print(stats)  # loaded_keys: 199, unexpected_keys: []
```

## License

MIT License — see [LICENSE](LICENSE).
