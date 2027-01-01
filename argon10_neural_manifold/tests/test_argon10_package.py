"""Comprehensive offline unit test suite for ``argon10_neural_manifold``."""

from __future__ import annotations

import ast
import itertools
from pathlib import Path
import unittest

import numpy as np
import torch

from argon10_manifold import (
    BHyperarcSpec,
    BHypergraphEngine,
    CL33_SIGNATURE,
    Argon10HodgeRungRouter,
    Argon10ManifoldNetwork,
    CompactifiedHypercubeResolventCoupling,
    ConeGuardedPlasticityController,
    ExactCertifiedSiegertLogRateFn,
    ExactCertifiedSiegertRateFn,
    GrassmannianConditionalFlowMatcher,
    HardConcreteSelectiveBlindnessGate,
    HypergraphInputError,
    INF_DIST,
    LearnableWindowConjunctiveSiegertMoE,
    Shake512BidirectionalWitnessLedger,
    SiegertPadeGaborActivationBank,
    SplicedContinuumFeatureBackbone,
    ThreeBlockHexeractHodgeOperatorSurrogate,
    TorchFAISSWitnessIndex,
    oblique_annihilator_deflate,
    build_cl33_bivector_gens_64,
    build_cl33_gamma_gens_64,
    build_cl33_split_metric_64,
    build_so64_skew_bivector_gens_64,
    cayley_retract_so64,
    cayley_retract_spin33,
    certified_siegert_surrogate_spike,
    transfinite_fp,
    transfinite_oplus_p,
)

PKG_ROOT = Path(__file__).resolve().parent.parent / "argon10_manifold"
LEGACY_CKPT = Path("/home/pat/workspace/weather9_balanced_depth_fork/argon_neural_checkpoint.pt")
FORBIDDEN_IMPORTS = {"urllib", "requests", "socket", "http", "httpx", "aiohttp", "stem", "pysocks"}


class TestArgon10Package(unittest.TestCase):
    def test_b_hypergraph_engine_removes_layout_and_weight_caps(self) -> None:
        nodes = [
            {"id": "n0", "status": 1, "base_cost": 2},
            *(
                {
                    "id": f"n{i}",
                    "status": 3,
                    "is_target": i == 4999,
                    "is_infinite": i == 4999,
                }
                for i in range(1, 5000)
            ),
        ]
        arcs = (
            BHyperarcSpec(
                f"a{i}",
                [f"n{i - 1}"],
                f"n{i}",
                70_000 if i % 1000 == 0 else 3,
                "cap-regression",
            )
            for i in range(1, 5000)
        )
        result = BHypergraphEngine().solve_and_verify(iter(nodes), arcs)
        self.assertEqual(len(result["dist"]), 5000)
        self.assertEqual(result["dist"]["n4999"], 294_987)
        self.assertEqual(result["max_target_cost"], 294_987)
        self.assertEqual(result["cert_infinite_collapsed_to_finite"], 1)

    def test_b_hypergraph_engine_normalizes_one_shot_tails_and_rejects_bad_inputs(self) -> None:
        nodes = [
            {"id": "base", "status": 1, "base_cost": 10},
            {"id": "target", "status": 3, "is_target": True, "is_infinite": True},
        ]
        arcs = [
            {
                "arc_id": "large-weight",
                "tails": (tail for tail in ["base"]),
                "head": "target",
                "weight": 200_000,
                "source_module": "regression",
            }
        ]
        engine = BHypergraphEngine()
        result = engine.solve_and_verify(nodes, arcs)
        self.assertEqual(result["dist"]["target"], 200_010)
        self.assertEqual(result["finite_closure"]["nodes_reached"], 2)

        with self.assertRaises(HypergraphInputError):
            engine.solve_and_verify(nodes, arcs, cost_model=True)
        with self.assertRaises(HypergraphInputError):
            engine.solve_and_verify(
                [{"id": "bad", "status": True}],
                [],
            )
        with self.assertRaises(HypergraphInputError):
            engine.solve_and_verify(
                nodes,
                [
                    BHyperarcSpec("duplicate", ["base"], "target", 1, "test"),
                    BHyperarcSpec("duplicate", ["base"], "target", 2, "test"),
                ],
            )

    def test_b_hypergraph_engine_cost_models_and_refuted_tails(self) -> None:
        nodes = [
            {"id": "a", "status": 1, "base_cost": 2},
            {"id": "b", "status": 1, "base_cost": 7},
            {"id": "blocked", "status": 2},
            {"id": "sum", "status": 3},
            {"id": "max", "status": 3},
            {"id": "never", "status": 3},
        ]
        arcs = [
            BHyperarcSpec("sum", ["a", "b"], "sum", 3, "test"),
            BHyperarcSpec("max", ["a", "b"], "max", 3, "test"),
            BHyperarcSpec("blocked", ["a", "blocked"], "never", 1, "test"),
        ]
        engine = BHypergraphEngine()
        additive = engine.solve_and_verify(nodes, arcs, cost_model=0)
        bottleneck = engine.solve_and_verify(nodes, arcs, cost_model=1)
        self.assertEqual(additive["dist"]["sum"], 12)
        self.assertEqual(bottleneck["dist"]["max"], 10)
        self.assertEqual(additive["dist"]["never"], INF_DIST)

    def test_zero_network_or_crawler_imports(self) -> None:
        for py_file in sorted(PKG_ROOT.glob("*.py")):
            tree = ast.parse(py_file.read_text(encoding="utf-8"), filename=str(py_file))
            for node in ast.walk(tree):
                if isinstance(node, ast.Import):
                    for alias in node.names:
                        top = alias.name.split(".")[0]
                        self.assertNotIn(top, FORBIDDEN_IMPORTS, f"{py_file.name} imports {alias.name}")
                elif isinstance(node, ast.ImportFrom) and node.module:
                    top = node.module.split(".")[0]
                    self.assertNotIn(top, FORBIDDEN_IMPORTS, f"{py_file.name} imports from {node.module}")

    def test_siegert_7input_gradcheck(self) -> None:
        u = torch.tensor(0.35, dtype=torch.float64, requires_grad=True)
        g = torch.tensor(0.45, dtype=torch.float64, requires_grad=True)
        vth = torch.tensor(0.40, dtype=torch.float64, requires_grad=True)
        vres = torch.tensor(-0.35, dtype=torch.float64, requires_grad=True)
        tm = torch.tensor(0.04, dtype=torch.float64, requires_grad=True)
        ts = torch.tensor(0.008, dtype=torch.float64, requires_grad=True)
        tr = torch.tensor(0.03, dtype=torch.float64, requires_grad=True)
        self.assertTrue(torch.autograd.gradcheck(ExactCertifiedSiegertRateFn.apply, (u, g, vth, vres, tm, ts, tr), eps=1e-6, atol=1e-6))
        self.assertTrue(torch.autograd.gradcheck(ExactCertifiedSiegertLogRateFn.apply, (u, g, vth, vres, tm, ts, tr), eps=1e-6, atol=1e-6))

    def test_silent_neuron_wakeup_from_deep_hyperpolarization(self) -> None:
        u = torch.full((16,), -3.8, dtype=torch.float64)
        g = torch.full((16,), 0.08, dtype=torch.float64)
        vth = torch.full((16,), 0.35, dtype=torch.float64)
        vres = torch.full((16,), -0.35, dtype=torch.float64)
        tm = torch.full((16,), 0.04, dtype=torch.float64)
        ts = torch.full((16,), 0.008, dtype=torch.float64)
        tr = torch.full((16,), 0.03, dtype=torch.float64)
        max_bin_err = 0.0
        for _ in range(25):
            uv = u.detach().clone().requires_grad_(True)
            log_nu = ExactCertifiedSiegertLogRateFn.apply(uv, g, vth, vres, tm, ts, tr)
            spk = certified_siegert_surrogate_spike(uv, vth, log_nu)
            spk.sum().backward()
            max_bin_err = max(max_bin_err, float((spk.detach() * (1.0 - spk.detach())).abs().max().item()))
            self.assertGreater(float(uv.grad.min().item()), 0.0)
            u = uv.detach() + 0.012 * torch.clamp(uv.grad.detach(), max=25.0)
        self.assertEqual(max_bin_err, 0.0)
        self.assertEqual(int((u >= vth).sum().item()), 16)

    def test_detached_reset_lif_jacobian_strictly_positive_and_contractive(self) -> None:
        D = 64
        alpha_leak = torch.tensor(np.linspace(0.35, 0.78, D), dtype=torch.float64)
        gamma_t = torch.cat([torch.full((32,), 0.06, dtype=torch.float64), torch.full((32,), 5.2, dtype=torch.float64)])
        vth = torch.full((D,), 0.25, dtype=torch.float64)
        vres = torch.full((D,), -1.25, dtype=torch.float64)
        gap = vth - vres
        u = torch.full((D,), 0.30, dtype=torch.float64)
        v_prev = torch.zeros(D, dtype=torch.float64, requires_grad=True)
        v_cand = alpha_leak * v_prev + (1.0 - alpha_leak) * u + 0.18 * alpha_leak * torch.tanh(u - v_prev)
        rate = ExactCertifiedSiegertRateFn.apply(v_cand, gamma_t, vth, vres, torch.full((D,), 0.03), torch.full((D,), 0.002), torch.full((D,), 0.01))
        spk = certified_siegert_surrogate_spike(v_cand, vth, rate)
        v_next = v_cand - spk.detach() * gap
        jac = torch.autograd.grad(v_next.sum(), v_prev)[0]
        self.assertTrue(bool((jac > 0.0).all().item()))
        self.assertTrue(bool((jac <= alpha_leak + 1e-12).all().item()))

    def test_end_to_end_forward_backward_both_modes_and_no_leak(self) -> None:
        for mode in ("continuous", "proper_spiking"):
            torch.manual_seed(11)
            net = Argon10ManifoldNetwork(vocab_size=4096, dim=64, spiking_mode=mode)
            nodes = torch.randn(8, 64)
            edges = torch.tensor([[0, 1, 2, 3, 4], [1, 2, 3, 4, 0]], dtype=torch.long)
            cands = torch.randn(3, 64)
            out = net(
                query_text="clifford hexeract resolvent",
                context_texts=["six dimensional hypercube laplacian", "siegert neuron dynamics"],
                candidate_embs=cands,
                node_features=nodes,
                edge_index=edges,
            )
            self.assertEqual(out["h_fused"].shape, (1, 64))
            self.assertEqual(out["candidate_scores"].shape, (3,))
            self.assertIsNotNone(out["graph_pde_potential"])
            self.assertIsNotNone(out["cascade_atomic_event"])
            if mode == "proper_spiking":
                spk = out["binary_spikes"]
                self.assertEqual(float((spk * (1.0 - spk)).abs().max().item()), 0.0)
            # Zero gradient leak from subordinate Zoom back into Main h_fused!
            leak_grads = torch.autograd.grad(
                out["h_fused"].sum(),
                list(net.asymmetric_concat_zoom.parameters()),
                retain_graph=True,
                allow_unused=True,
            )
            self.assertTrue(all(g is None for g in leak_grads))
            loss = out["h_fused"].pow(2).sum() + out["policy_logits"].sum() + out["candidate_scores"].sum()
            loss.backward()

    def test_audit1_fwht_vs_exact_edge_resolvent(self) -> None:
        torch.manual_seed(17)
        x = torch.randn(4, 64, dtype=torch.float64)
        eye = torch.eye(64, dtype=torch.float64)

        # 1. Isotropic weights: axis_fwht matches exact matrix solve
        iso = CompactifiedHypercubeResolventCoupling(channels=64, resolvent_mode="axis_fwht").double()
        with torch.no_grad():
            iso.raw_axis_conductance.fill_(0.35)
        y_fwht, _ = iso(x)
        L_iso, _ = iso.build_weighted_laplacian()
        eta_iso = torch.nn.functional.softplus(iso.raw_eta)
        y_exact = torch.linalg.solve(eye + eta_iso * L_iso, x.t()).t()
        self.assertLess(float((y_fwht - y_exact).abs().max().item()), 1e-13)

        # 2. Axis-anisotropic (shared per axis): exact bit-mask FWHT matches matrix solve
        aniso = CompactifiedHypercubeResolventCoupling(channels=64, resolvent_mode="axis_fwht").double()
        g_target = torch.tensor([0.15, 0.45, 0.90, 1.35, 2.10, 0.05], dtype=torch.float64)
        with torch.no_grad():
            aniso.raw_axis_conductance.copy_(torch.log(torch.expm1(g_target)))
        y_a_fwht, _ = aniso(x)
        L_a, _ = aniso.build_weighted_laplacian()
        eta_a = torch.nn.functional.softplus(aniso.raw_eta)
        y_a_exact = torch.linalg.solve(eye + eta_a * L_a, x.t()).t()
        self.assertLess(float((y_a_fwht - y_a_exact).abs().max().item()), 1e-13)

        # 3. 192 distinct edge weights: edge_exact matches (I + eta L)^{-1} x exactly
        edge = CompactifiedHypercubeResolventCoupling(channels=64, resolvent_mode="edge_exact").double()
        with torch.no_grad():
            edge.raw_edge_conductance.copy_(torch.randn(192, dtype=torch.float64))
        self.assertFalse(edge.is_axis_shared_exact())
        y_e, _ = edge(x)
        L_e, _ = edge.build_weighted_laplacian()
        eta_e = torch.nn.functional.softplus(edge.raw_eta)
        y_e_ref = torch.linalg.solve(eye + eta_e * L_e, x.t()).t()
        self.assertLess(float((y_e - y_e_ref).abs().max().item()), 1e-13)

        # 4. Single-edge perturbation regression: FWHT guard MUST raise ValueError
        edge_shared = CompactifiedHypercubeResolventCoupling(channels=64, resolvent_mode="edge_exact").double()
        self.assertTrue(edge_shared.is_axis_shared_exact())
        _y_ok, _ = edge_shared.forward_exact_axis_fwht(x)
        with torch.no_grad():
            edge_shared.raw_edge_conductance[17] += 0.75
        self.assertFalse(edge_shared.is_axis_shared_exact())
        with self.assertRaises(ValueError):
            edge_shared.forward_exact_axis_fwht(x)

    def test_audit2_cl33_generators_and_so64_separation(self) -> None:
        gammas = build_cl33_gamma_gens_64()
        G = build_cl33_split_metric_64()
        bivs = build_cl33_bivector_gens_64()
        I64 = np.eye(64)
        self.assertEqual(gammas.shape, (6, 64, 64))
        self.assertEqual(bivs.shape, (15, 64, 64))
        self.assertEqual(int(np.sum(np.diag(G) > 0)), 32)
        self.assertEqual(int(np.sum(np.diag(G) < 0)), 32)

        # All 36 Clifford anticommutation relations
        for i in range(6):
            for j in range(6):
                anti = gammas[i] @ gammas[j] + gammas[j] @ gammas[i]
                target = (2.0 * CL33_SIGNATURE[i] * I64) if i == j else np.zeros((64, 64))
                self.assertLess(float(np.linalg.norm(anti - target, ord="fro")), 1e-13)

        # All 15 bivectors preserve split bilinear form G: B^T G + G B = 0
        pairs = list(itertools.combinations(range(6), 2))
        pair_map = {(i, j): idx for idx, (i, j) in enumerate(pairs)}
        def get_B(a: int, b: int) -> np.ndarray:
            if a == b:
                return np.zeros((64, 64))
            return bivs[pair_map[(a, b)]] if a < b else -bivs[pair_map[(b, a)]]

        for idx_b in range(15):
            self.assertLess(float(np.linalg.norm(bivs[idx_b].T @ G + G @ bivs[idx_b], ord="fro")), 1e-13)

        # All 105 spin(3,3) Lie bracket relations [B_ij, B_kl]
        eta = CL33_SIGNATURE
        for p1 in range(15):
            i, j = pairs[p1]
            for p2 in range(p1 + 1, 15):
                k, l = pairs[p2]
                comm = bivs[p1] @ bivs[p2] - bivs[p2] @ bivs[p1]
                rhs = (
                    (eta[j] if j == k else 0.0) * get_B(i, l)
                    - (eta[i] if i == k else 0.0) * get_B(j, l)
                    - (eta[j] if j == l else 0.0) * get_B(i, k)
                    + (eta[i] if i == l else 0.0) * get_B(j, k)
                )
                self.assertLess(float(np.linalg.norm(comm - rhs, ord="fro")), 1e-13)

        # Split-signature Cayley retraction preserves G: R^T G R = G
        rng = np.random.default_rng(1)
        Omega_split = np.tensordot(rng.standard_normal(15) * 0.25, bivs, axes=(0, 0))
        R_split = cayley_retract_spin33(Omega_split, eta=0.35)
        self.assertLess(float(np.linalg.norm(R_split.T @ G @ R_split - G, ord="fro")), 1e-12)

        # Separate compact SO(64) Euclidean skew generators preserve I_64: R^T R = I_64
        gens_so = build_so64_skew_bivector_gens_64()
        Omega_so = np.tensordot(rng.standard_normal(15) * 0.25, gens_so, axes=(0, 0))
        R_so = cayley_retract_so64(Omega_so, eta=0.35)
        self.assertLess(float(np.linalg.norm(R_so.T @ R_so - I64, ord="fro")), 1e-13)

    def test_three_block_hodge_surrogate_roundtrip_and_operator_matrix(self) -> None:
        torch.manual_seed(99)
        model = ThreeBlockHexeractHodgeOperatorSurrogate().double()
        x = torch.randn(7, 141, dtype=torch.float64)
        b0, b1, b2 = model.split_141_to_blocks(x)
        x_rec = model.merge_blocks_to_141(b0, b1, b2)
        self.assertLess(float((x - x_rec).abs().max().item()), 1e-15)
        A = model.effective_operator_matrix()
        self.assertEqual(A.shape, (21, 141))
        y_mod = model(x)
        y_mat = x @ A.t()
        self.assertLess(float((y_mod - y_mat).abs().max().item()), 1e-13)

    def test_hybrid_cayley_fp_and_moe_lockin(self) -> None:
        gens = build_so64_skew_bivector_gens_64()
        Omega = np.tensordot(np.random.default_rng(1).standard_normal(15) * 0.25, gens, axes=(0, 0))
        R = cayley_retract_so64(Omega, eta=0.35)
        self.assertLess(float(np.linalg.norm(R.T @ R - np.eye(64), ord="fro")), 1e-13)
        self.assertLess(abs(transfinite_oplus_p(5.0, transfinite_fp(5.0, 0.73), transfinite_fp(5.0, -0.41)) - transfinite_fp(5.0, 0.32)), 1e-14)
        moe = LearnableWindowConjunctiveSiegertMoE(n_experts=16, denom_D=32, mode="proper_spiking")
        res = moe.run_lockin([25, -31, 13, -19, 29, -7], n_steps=160)
        self.assertTrue(res["locked_exact"])
        self.assertEqual(res["poisoned_silenced"], 8)
        self.assertEqual(res["raster_binary_integrality_err"], 0.0)

    @unittest.skipUnless(LEGACY_CKPT.is_file(), "local legacy checkpoint not present")
    def test_legacy_checkpoint_199_key_hydration(self) -> None:
        net_cont = Argon10ManifoldNetwork(vocab_size=4096, dim=64, spiking_mode="continuous")
        st_c = net_cont.load_legacy_checkpoint(LEGACY_CKPT)
        self.assertEqual(st_c["total_ckpt_keys"], 199)
        self.assertEqual(st_c["loaded_keys"], 199)
        self.assertEqual(st_c["missing_keys"], [])
        self.assertEqual(st_c["unexpected_keys"], [])

        net_spk = Argon10ManifoldNetwork(vocab_size=4096, dim=64, spiking_mode="proper_spiking")
        st_s = net_spk.load_legacy_checkpoint(LEGACY_CKPT)
        self.assertEqual(st_s["total_ckpt_keys"], 199)
        self.assertEqual(st_s["loaded_keys"], 199)
        self.assertEqual(st_s["unexpected_keys"], [])

    def test_siegert_pade_gabor_gradients_and_q16_lut(self) -> None:
        torch.manual_seed(2026)
        act = SiegertPadeGaborActivationBank()
        u = torch.linspace(-2.5, 2.5, 33, dtype=torch.float32, requires_grad=True)
        y = act(u)
        loss = (y * torch.sin(u * 0.7 + 0.2) + y.pow(2) * 0.1).sum()
        loss.backward()
        self.assertIsNotNone(u.grad)
        self.assertTrue(bool(torch.isfinite(u.grad).all().item()))
        for name, param in act.named_parameters():
            self.assertIsNotNone(param.grad, f"Missing gradient on {name}")
            self.assertTrue(bool(torch.isfinite(param.grad).all().item()), f"Non-finite grad on {name}")
            self.assertGreater(float(param.grad.abs().item()), 0.0, f"Zero grad on {name}")
        lut = act.export_q16_lut(u_min=-4.0, u_max=4.0, num_entries=256)
        self.assertEqual(len(lut), 256)
        self.assertTrue(all(isinstance(v, int) and -(1 << 30) <= v <= (1 << 30) for v in lut))

    def test_cone_guarded_plasticity_accepts_spd_and_trips_on_cheat(self) -> None:
        torch.manual_seed(77)
        ctrl = ConeGuardedPlasticityController(dim=32, init_scale=0.08, mu_skew=0.05)
        g_true = torch.randn(32, dtype=torch.float32)
        ok_res = ctrl.apply_with_cone_guard(g_true, c_cone=0.15)
        self.assertTrue(ok_res["cone_ok"])
        self.assertFalse(ok_res["trigger_sanity_reset"])
        self.assertGreater(ok_res["cos_sim"], 0.0)

        cheat_res = ctrl.apply_with_cone_guard(g_true, c_cone=0.15, unsafe_override=-2.0 * g_true)
        self.assertFalse(cheat_res["cone_ok"])
        self.assertTrue(cheat_res["trigger_sanity_reset"])
        self.assertLess(cheat_res["cos_sim"], 0.0)

        zero_res = ctrl.apply_with_cone_guard(torch.zeros(32), c_cone=0.15)
        self.assertTrue(zero_res["cone_ok"])

    def test_hodge_rung_router_forward(self) -> None:
        torch.manual_seed(13)
        for use_spg in (True, False):
            router = Argon10HodgeRungRouter(in_dim=32, hidden_dim=64, use_spg_activation=use_spg)
            x = torch.randn(8, 32, dtype=torch.float32)
            out = router(x)
            self.assertEqual(out["rung_logits"].shape, (8, 3))
            self.assertEqual(out["blind_cone_logits"].shape, (8, 2))
            loss = out["rung_logits"].pow(2).sum() + out["blind_cone_logits"].pow(2).sum()
            loss.backward()
            for p in router.parameters():
                self.assertIsNotNone(p.grad)
                self.assertTrue(bool(torch.isfinite(p.grad).all().item()))

    def test_grassmann_cayley_flow_projector_invariance(self) -> None:
        torch.manual_seed(2026)
        cfm = GrassmannianConditionalFlowMatcher(n=21, k=6, cond_dim=16, hidden_dim=64).double()
        U0, _ = torch.linalg.qr(torch.randn(2, 21, 6, dtype=torch.float64))
        U1, _ = torch.linalg.qr(torch.randn(2, 21, 6, dtype=torch.float64))
        P0 = U0 @ U0.transpose(-1, -2)
        P1 = U1 @ U1.transpose(-1, -2)
        t = torch.tensor([[0.25], [0.75]], dtype=torch.float64)
        Om_tgt = cfm.double_bracket_target(t, P0, P1)
        self.assertLess(float((Om_tgt + Om_tgt.transpose(-1, -2)).abs().max().item()), 1e-13)
        P_next = cfm.cayley_step(P0, Om_tgt, dt=0.1)
        self.assertLess(float((P_next - P_next.transpose(-1, -2)).abs().max().item()), 1e-12)
        self.assertLess(float((P_next @ P_next - P_next).abs().max().item()), 1e-12)
        tr_err = float((P_next.diagonal(dim1=-2, dim2=-1).sum(-1) - 6.0).abs().max().item())
        self.assertLess(tr_err, 1e-12)

    def test_oblique_annihilator_deflate_zero_weight(self) -> None:
        torch.manual_seed(9)
        Q_full, _ = torch.linalg.qr(torch.randn(90, 90, dtype=torch.float64))
        U1_l = Q_full[:, :15]
        U2_l = Q_full[:, 15:30]
        V_full, _ = torch.linalg.qr(torch.randn(21, 21, dtype=torch.float64))
        V1_r = V_full[:, :15]
        V2_r = V_full[:, 15:] # 6D true kernel target for B2!
        # Give B2 a 15D random orthogonal right subspace V2_span with ker = V2_r
        V2_span, _ = torch.linalg.qr(torch.randn(21, 21, dtype=torch.float64))
        true_ker = V2_span[:, 15:]
        B1 = U1_l @ torch.diag(torch.linspace(1.0, 2.5, 15, dtype=torch.float64)) @ V1_r.t()
        B2 = U2_l @ torch.diag(torch.linspace(1.0, 2.5, 15, dtype=torch.float64)) @ V2_span[:, :15].t()
        A = 1.7 * B1 - 3.1 * B2
        ker_rows, _sv = oblique_annihilator_deflate(A, B1, rank_Z1=15, ker_Z2=6)
        orth_err = float((ker_rows @ V2_span[:, :15]).abs().max().item())
        self.assertLess(orth_err, 1e-13)
        sv_ov = torch.linalg.svdvals(ker_rows @ true_ker).clamp(0.0, 1.0)
        chord = float(torch.sqrt(torch.clamp(1.0 - sv_ov.pow(2), min=0.0)).norm().item())
        self.assertLess(chord, 1e-6)

    def test_hard_blindness_exact_zero_and_spliced_detached_guidance(self) -> None:
        torch.manual_seed(55)
        gate = HardConcreteSelectiveBlindnessGate(dim=16, init_logit=0.0)
        with torch.no_grad():
            gate.log_alpha[:8].fill_(-4.0)
            gate.log_alpha[8:].fill_(4.0)
        x = torch.randn(4, 16, requires_grad=True)
        out = gate(x)
        self.assertEqual(float(out["masked_x"][:, :8].abs().max().item()), 0.0)
        self.assertEqual(out["blinded_fraction"], 0.5)
        out["masked_x"].sum().backward()
        self.assertTrue(bool(torch.isfinite(gate.log_alpha.grad).all().item()))

        bb = SplicedContinuumFeatureBackbone(in_dim=16, hidden_dim=32, guide_dim=8)
        g = torch.randn(4, 8, requires_grad=True)
        y = bb(x.detach(), detached_guidance=g)
        y.sum().backward()
        self.assertIsNone(g.grad)
        wf = bb.sample_spliced_waveforms(torch.linspace(-2.0, 2.0, 17))
        self.assertEqual(len(wf["fused"]), 17)

    def test_gpu_faiss_index_and_shake512_ledger_heal(self) -> None:
        idx = TorchFAISSWitnessIndex(dim=32, device="cpu")
        torch.manual_seed(3)
        vecs = torch.randn(10, 32)
        idx.add(vecs, [{"id": i} for i in range(10)])
        res = idx.search(vecs[4] + 0.02 * torch.randn(32), top_k=1, tau_match=0.85)
        self.assertEqual(int(res["indices"][0, 0].item()), 4)
        self.assertTrue(bool(res["matched_mask"][0].item()))

        ledger = Shake512BidirectionalWitnessLedger(payload_bytes=64)
        originals = [f"witness_record_{i}_exact_Q".encode("utf-8") for i in range(12)]
        for i, b in enumerate(originals):
            ledger.append(b, label=f"r{i}")
        self.assertTrue(ledger.verify_chain()["chain_valid"])
        saved = ledger.records[5]["payload"]
        ledger.tamper_record(5, b"EVIL_ORACLE_SPOOF_BYTES")
        self.assertFalse(ledger.verify_chain()["chain_valid"])
        self.assertTrue(ledger.heal_single_record(5))
        self.assertEqual(ledger.records[5]["payload"], saved)

    def test_symbolic_q_pade_reverse_autograd_beyond_float64_underflow(self) -> None:
        from fractions import Fraction
        from argon10_manifold import SymbolicQLinearPadeNet, SymbolicQScalar

        # Exact Q vs IEEE-754 float64 catastrophic cancellation at (1 + 1e-30) - 1!
        net_q = SymbolicQLinearPadeNet(in_dim=2, hidden_dim=2, out_dim=1, b1=[0, 0], b2=[0])
        net_fp = net_q.to_torch_float64()
        eps_q = Fraction(1, 10**30)
        y_q = net_q.forward_exact_q([eps_q, Fraction(0)])[0]
        diff_q = (SymbolicQScalar(1) + y_q) - SymbolicQScalar(1)
        loss_q = Fraction(1, 2) * diff_q * diff_q
        loss_q.backward()
        self.assertGreater(abs(net_q.W1[0][0].grad), 0)
        self.assertGreater(abs(loss_q.data), 0)

        x_fp = torch.tensor([1e-30, 0.0], dtype=torch.float64)
        y_fp = net_fp(x_fp)[0]
        diff_fp = (1.0 + y_fp) - 1.0
        loss_fp = 0.5 * diff_fp * diff_fp
        loss_fp.backward()
        self.assertEqual(float(net_fp.lin1.weight.grad[0, 0].item()), 0.0)

    def test_symbolic_quadratic_field_arithmetic_and_autograd(self) -> None:
        from fractions import Fraction
        from argon10_manifold import SymbolicAlgebraicNode, SymbolicQuadraticQ

        rt2 = SymbolicQuadraticQ(0, 1, d=2)
        # (1 + sqrt(2)) / (1 + sqrt(2)) == 1 exact, ((sqrt(2))^2 - 2) == 0 exact!
        z = SymbolicQuadraticQ(1, 1, d=2)
        self.assertEqual(z / z, SymbolicQuadraticQ(1, 0, d=2))
        self.assertTrue((rt2 * rt2 - 2).is_exact_zero())

        # Symbolic autograd on f(x) = (x^2 - 2)^2 at x = sqrt(2): f == 0, f' == 0 exactly!
        x = SymbolicAlgebraicNode(rt2)
        f = (x ** 2 - 2) ** 2
        f.backward()
        self.assertTrue(f.data.is_exact_zero())
        self.assertTrue(x.grad.is_exact_zero())

        # Nonzero exact slope on g(x) = (x - 1)^2 at x = sqrt(2): g' = 2*(sqrt(2) - 1) = -2 + 2*sqrt(2)
        x2 = SymbolicAlgebraicNode(rt2)
        g = (x2 - 1) ** 2
        g.backward()
        self.assertEqual(g.data, SymbolicQuadraticQ(3, -2, d=2))
        self.assertEqual(x2.grad, SymbolicQuadraticQ(-2, 2, d=2))
        self.assertEqual(x2.grad.a, Fraction(-2))
        self.assertEqual(x2.grad.b, Fraction(2))

    def test_monotonic_clock_thermostat_unsticks_saddle_and_irrational_sqrt2_trap(self) -> None:
        from fractions import Fraction
        from argon10_manifold import MonotonicClockThermostat, ToleranceFloorRationalPathfinder

        thm = MonotonicClockThermostat(base_temp=0.02, spike_temp=0.5, reheat_growth=0.4, stall_threshold=4)
        ticks = [thm.tick(1.0) for _ in range(5)]
        self.assertEqual([t["clock_tick"] for t in ticks], [1, 2, 3, 4, 5])
        self.assertTrue(ticks[4]["reheated"])
        self.assertGreater(ticks[4]["temperature"], 0.5)
        self.assertGreater(thm.effective_siegert_gamma(0.1), 0.1)

        # P(x) = (x^2 - 2) * (7x - 3) = 7x^3 - 3x^2 - 14x + 6
        # Starting at x0 = 1.45 traps naive float GD at irrational sqrt(2) (~1.41421356)!
        pf = ToleranceFloorRationalPathfinder(repulsion_weight=2.0, default_radius=0.35)
        res = pf.optimize_polynomial_with_rational_detour(
            coeffs=[Fraction(6), Fraction(-14), Fraction(-3), Fraction(7)],
            x0_float=1.45,
            max_denom=1000,
            tol_fp=1e-6,
            max_ticks=400,
            stall_threshold=8,
            seed=2026,
        )
        self.assertTrue(res["found_exact_rational"], f"Failed to escape sqrt(2) trap: {res}")
        self.assertEqual(res["exact_root_str"], "3/7")
        self.assertEqual(res["exact_q_residual"], "0/1")
        self.assertGreaterEqual(res["tabu_puddles_avoided"], 1)
        self.assertGreater(res["thermal_reheats"], 0)
        self.assertEqual(res["quenched_temp"], 0.0)

    def test_rational_schubert_chart_cracks_ill_conditioned_sl6z_shear(self) -> None:
        from fractions import Fraction
        from argon10_manifold import RationalSchubertChart

        # Exact sparse rank-4 system over Z^6 with extreme non-orthogonal integer shear!
        A_base = [
            [1, 0, 2, 0, -1, 3],
            [0, 1, -1, 3, 2, -2],
            [1, 1, 1, 3, 1, 1],
            [2, -1, 5, -3, -4, 8],
        ]
        # Build unimodular upper/lower integer shears pushing cond(A) >> 10^6
        S = [[1 if i == j else 0 for j in range(6)] for i in range(6)]
        shears = [(0, 1, 5), (1, 2, -6), (2, 3, 7), (3, 4, -8), (4, 5, 9), (5, 0, 4)]
        for r_i, c_i, k_v in shears:
            new_row = [S[r_i][j] + k_v * S[c_i][j] for j in range(6)]
            S[r_i] = new_row
        # Multiply A_sheared = A_base * S (exact integer entries, huge condition number!)
        A_sheared = [[sum(A_base[i][t] * S[t][j] for t in range(6)) for j in range(6)] for i in range(4)]

        # Make rank 4 explicitly (swap last two rows for genuine independent 4x6 system)
        A_base_full = [
            [1, 0, 2, 0, -1, 3],
            [0, 1, -1, 3, 2, -2],
            [0, 0, 1, 1, -1, 2],
            [0, 0, 0, 1, 2, -1],
        ]
        A_sheared_full = [[sum(A_base_full[i][t] * S[t][j] for t in range(6)) for j in range(6)] for i in range(4)]
        out = RationalSchubertChart.solve_exact_Q_kernel_schubert(A_sheared_full)
        self.assertEqual(out["kernel_dim_k"], 2)
        self.assertTrue(out["all_exact_zero"])
        self.assertEqual(out["exact_q_zero_entries"], 8)
        self.assertEqual(len(out["pivot_rows"]), 2)

        # Verify symbolic Gauss-Newton step solves J * delta = -r exactly
        delta = RationalSchubertChart.symbolic_gauss_newton_step_Q(
            [[Fraction(3), Fraction(1)], [Fraction(1), Fraction(2)]],
            [Fraction(-7), Fraction(-4)],
        )
        self.assertEqual(delta, [Fraction(2), Fraction(1)])

    def test_rational_interval_excludes_subtolerance_false_zero(self) -> None:
        from fractions import Fraction
        from argon10_manifold import RationalInterval

        # Enclose sqrt(2) around 14142/10000 +/- 1/10000 and prove x^2 - 2 != 0 strictly!
        iv = RationalInterval(Fraction(14141, 10000), Fraction(141415, 100000))
        res_iv = iv.square() - RationalInterval(2)
        self.assertFalse(res_iv.contains_zero())
        self.assertTrue(res_iv.certify_nonzero())
        # Zero-containing interval must NOT certify nonzero
        iv_zero = RationalInterval(Fraction(-1, 1000), Fraction(1, 1000))
        self.assertTrue(iv_zero.contains_zero())
        self.assertFalse(iv_zero.certify_nonzero())

    def test_interval_cover_decider_sat_exact_q(self) -> None:
        from fractions import Fraction
        from argon10_manifold import IntervalCoverHaltingDecider

        # (x^2 - 2)(7x - 3) = 7x^3 - 3x^2 - 14x + 6 on [-2, 2]
        res = IntervalCoverHaltingDecider.decide_polynomial_on_interval(
            [Fraction(6), Fraction(-14), Fraction(-3), Fraction(7)],
            lo=Fraction(-2),
            hi=Fraction(2),
            max_denom=1000,
        )
        self.assertEqual(res["verdict"], "DECIDED_SAT_EXACT_Q")
        self.assertEqual(res["exact_root"], "3/7")
        self.assertEqual(res["exact_q_residual"], "0/1")

    def test_interval_cover_decider_unsat_global_cover(self) -> None:
        from fractions import Fraction
        from argon10_manifold import IntervalCoverHaltingDecider

        # x^4 - 2x^2 + 3 = (x^2 - 1)^2 + 2 >= 2 > 0 everywhere
        res = IntervalCoverHaltingDecider.decide_polynomial_on_interval(
            [Fraction(3), Fraction(0), Fraction(-2), Fraction(0), Fraction(1)],
            lo=Fraction(-3),
            hi=Fraction(3),
            max_denom=1000,
        )
        self.assertEqual(res["verdict"], "DECIDED_UNSAT_GLOBAL_COVER")
        self.assertGreaterEqual(res["pruned_unsat_boxes"], 1)

    def test_farey_cauchy_decider_refutes_sqrt2_up_to_height_10000(self) -> None:
        from fractions import Fraction
        from argon10_manifold import IntervalCoverHaltingDecider

        # x^2 - 2 on [1, 2]: contains NO rational root with denominator <= 10,000!
        res = IntervalCoverHaltingDecider.decide_polynomial_on_interval(
            [Fraction(-2), Fraction(0), Fraction(1)],
            lo=Fraction(1),
            hi=Fraction(2),
            max_denom=10000,
        )
        self.assertEqual(res["verdict"], "DECIDED_NO_RATIONAL_ROOT_UP_TO_HEIGHT")
        self.assertEqual(res["pruned_farey_boxes"], 1)
        self.assertLess(res["nodes_visited"], 120)
        self.assertLessEqual(res["max_depth_seen"], res["a_priori_max_depth"])

    def test_sl6z_unimodular_norm_reduce_recovers_scrambled_quartics(self) -> None:
        import numpy as np
        from argon10_manifold import sl6z_unimodular_norm_reduce
        from argon10_manifold.symbolic_pathfinder import _apply_sl6_to_poly4_np

        rng = np.random.default_rng(777)
        hits = 0
        for _ in range(4):
            G0 = rng.normal(size=126)
            G0 /= np.linalg.norm(G0)
            A = np.eye(6, dtype=np.int64)
            for _s in range(3):
                a, b = rng.choice(6, size=2, replace=False)
                A[a] += int(rng.choice([-1, 1])) * A[b]
            G_scr = _apply_sl6_to_poly4_np(G0, A)
            red = sl6z_unimodular_norm_reduce(G_scr, max_steps=30, two_step_lookahead=True)
            self.assertEqual(red["det_U"], 1)
            self.assertLessEqual(red["norm_end"], red["norm_start"])
            prod = A @ red["U_sl6_int"]
            is_perm = bool(
                np.all(np.sum(np.abs(prod) > 0, axis=0) == 1)
                and np.all(np.sum(np.abs(prod) > 0, axis=1) == 1)
            )
            if is_perm:
                hits += 1
        self.assertEqual(hits, 4)

    def test_finite_gate_quotient_router_collapses_diverse_inputs_to_bounded_dags(self) -> None:
        from fractions import Fraction
        from argon10_manifold import FINITE_GATE_CATALOG, FiniteGateQuotientRouter

        router = FiniteGateQuotientRouter()
        # Feed 50 diverse inputs (linear Q systems, rational/irrational polynomials, and unknown strata!)
        for i in range(20):
            r = router.route_and_execute(
                {
                    "problem_type": "linear_schubert_kernel",
                    "A_rows": [[1, i + 1, 2, -1], [0, 1, -(i % 5 + 1), 3]],
                }
            )
            self.assertEqual(r["verdict"], "DECIDED_EXACT_Q_KERNEL")
            self.assertTrue(r["always_halts"])
            self.assertTrue(r["result"]["all_exact_zero"])
        for i in range(20):
            r = router.route_and_execute(
                {
                    "problem_type": "univariate_poly_decide",
                    "coeffs": [Fraction(-(i + 1)), Fraction(i + 2)],
                    "lo": Fraction(-5),
                    "hi": Fraction(5),
                    "max_denom": 200,
                }
            )
            self.assertEqual(r["verdict"], "DECIDED_SAT_EXACT_Q")
            self.assertTrue(r["always_halts"])
        for i in range(10):
            r = router.route_and_execute({"problem_type": f"unseen_exotic_hodge_stratum_{i}"})
            self.assertEqual(r["verdict"], "NOVEL_STRATUM_NEEDS_NEW_GATE")
            self.assertTrue(r["always_halts"])

        # 50 diverse inputs collapsed strictly onto <= len(FINITE_GATE_CATALOG) == 5 gate combinations!
        self.assertLessEqual(len(router.routed_counts), len(FINITE_GATE_CATALOG))
        self.assertEqual(sum(router.routed_counts.values()), 50)

    def test_bounded_tape_pigeonhole_cycle_detector_decides_non_halting_loop(self) -> None:
        from argon10_manifold import FiniteGateQuotientRouter

        # Non-halting finite-tape transition: x -> (x + 3) mod 7 (period 7)
        cyc = FiniteGateQuotientRouter.execute_bounded_state_machine(
            lambda s: (s + 3) % 7,
            s0=0,
            max_states=64,
        )
        self.assertEqual(cyc["verdict"], "DECIDED_CYCLE_DETECTED")
        self.assertEqual(cyc["cycle_period"], 7)

        # Halting finite transition: countdown to None
        hlt = FiniteGateQuotientRouter.execute_bounded_state_machine(
            lambda s: None if s <= 0 else s - 1,
            s0=5,
            max_states=64,
        )
        self.assertEqual(hlt["verdict"], "DECIDED_HALTED")
        self.assertEqual(hlt["steps"], 6)

    def test_apu_enforces_memoryless_invariance_and_catches_hidden_state_cheat(self) -> None:
        from argon10_manifold import (
            APUViolationError,
            AccessProtectionUnitEnvelope,
            GraftedGateValue,
        )

        # Honest memoryless transducer passes
        def honest(xs):
            t = xs[0]
            return (t * t + GraftedGateValue.const(1),)

        apu_ok = AccessProtectionUnitEnvelope(honest, max_gates=64, expected_b_in=1, expected_b_out=1)
        out = apu_ok.assert_memoryless_invariance((GraftedGateValue.param(3),), distractor_input=(GraftedGateValue.param(9),))
        self.assertEqual(out[0].val, 10)

        # Cheating stateful transducer accumulates hidden call count -> MUST be blocked!
        hidden = {"calls": 0}

        def cheater(xs):
            hidden["calls"] += 1
            return (xs[0] + GraftedGateValue.const(hidden["calls"]),)

        apu_bad = AccessProtectionUnitEnvelope(cheater, max_gates=64, expected_b_in=1, expected_b_out=1)
        with self.assertRaises(APUViolationError) as ctx:
            apu_bad.assert_memoryless_invariance((GraftedGateValue.param(3),))
        self.assertEqual(ctx.exception.reason_code, "HIDDEN_PERSISTENT_MEMORY_DETECTED")

    def test_apu_sos_denominator_guard_prevents_pole_blowup_and_blocks_unsafe_div(self) -> None:
        from fractions import Fraction
        from argon10_manifold import (
            APUViolationError,
            AccessProtectionUnitEnvelope,
            GraftedGateValue,
        )

        def sos_fn(xs):
            t = xs[0]
            return (GraftedGateValue.pade_sos_div(t * t + 3, [t, t - 1]),)

        apu_sos = AccessProtectionUnitEnvelope(sos_fn, max_gates=64, require_pole_free_sos=True)
        for sample in [Fraction(-1000, 3), Fraction(0), Fraction(1, 2), Fraction(9999, 7)]:
            y = apu_sos.execute((GraftedGateValue.param(sample),))[0]
            self.assertTrue(y.pole_free_sos)
            # |N / (1 + Q^2)| <= |N| everywhere on Q
            self.assertLessEqual(abs(y.val), abs(sample * sample + 3))

        def unsafe_fn(xs):
            t = xs[0]
            return (GraftedGateValue.unsafe_raw_div(t + 1, t - 5),)

        apu_unsafe = AccessProtectionUnitEnvelope(unsafe_fn, max_gates=64, require_pole_free_sos=True)
        with self.assertRaises(APUViolationError) as ctx:
            apu_unsafe.execute((GraftedGateValue.param(2),))
        self.assertEqual(ctx.exception.reason_code, "POTENTIAL_POLE_BLOWUP")

    def test_gate_grafted_shadow_certifies_infinite_rational_family_from_D_plus_1_samples(self) -> None:
        from fractions import Fraction
        from argon10_manifold import (
            AccessProtectionUnitEnvelope,
            GraftedGateValue,
            InfiniteContextPatternCertifier,
        )

        # Learned memoryless Padé-SOS transducer computing y(t) = (t^2 + 2t + 3) / (1 + t^2)
        def learned_transducer(xs):
            t = xs[0]
            num = t * t + 2 * t + 3
            return (GraftedGateValue.pade_sos_div(num, [t]),)

        def input_family(t_param):
            return (t_param,)

        # Algebraic identity residual: y(t) * (1 + t^2) - (t^2 + 2t + 3) == 0 for ALL t in Q
        def residual_fn(xs, ys):
            t = xs[0]
            y = ys[0]
            denom = 1 + t * t
            return y * denom - (t * t + 2 * t + 3)

        apu = AccessProtectionUnitEnvelope(learned_transducer, max_gates=256, expected_b_in=1, expected_b_out=1)
        cert = InfiniteContextPatternCertifier.certify_1d_rational_family(
            apu,
            input_family,
            residual_fn,
            input_deg_t=1,
        )
        self.assertEqual(cert["verdict"], "INFINITE_CONTEXT_PATTERN_CERTIFIED")
        self.assertTrue(cert["certified_infinite_family"])
        self.assertEqual(cert["samples_required_and_checked"], cert["D_graft"] + 1)

        # Stress-check 200 out-of-sample extreme rationals (huge, tiny, negative)
        out_of_sample_ts = [Fraction((k * 997) - 50000, (k % 37) + 1) for k in range(1, 200)] + [
            Fraction(99991, 37)
        ]
        self.assertEqual(len(out_of_sample_ts), 200)
        for t_ext in out_of_sample_ts:
            in_k = input_family(GraftedGateValue.param(t_ext, deg_t=1))
            out_k = apu.execute(in_k)
            res_k = residual_fn(in_k, out_k)
            self.assertEqual(res_k.val, Fraction(0))

    def test_gate_grafted_certifier_catches_pattern_deviation_and_branch_flip(self) -> None:
        from fractions import Fraction
        from argon10_manifold import (
            AccessProtectionUnitEnvelope,
            GraftedGateValue,
            InfiniteContextPatternCertifier,
            RationalInterval,
        )

        # Case A: Hidden pattern deviation vanishing at t=0,1,2,3 but nonzero at t=4!
        # Residual degree is D_graft = 4, so D_graft + 1 = 5 samples MUST catch it!
        def sneaky_residual(xs, ys):
            t = xs[0]
            defect = t * (t - 1) * (t - 2) * (t - 3)
            return ys[0] - (t * t) + defect

        apu_sq = AccessProtectionUnitEnvelope(lambda xs: (xs[0] * xs[0],), max_gates=64)
        rep_dev = InfiniteContextPatternCertifier.certify_1d_rational_family(
            apu_sq,
            lambda t: (t,),
            sneaky_residual,
            input_deg_t=1,
        )
        self.assertEqual(rep_dev["verdict"], "REFUTED_PATTERN_DEVIATION")
        self.assertFalse(rep_dev["certified_infinite_family"])
        self.assertEqual(rep_dev["witness_t"], "4")

        # Case B: Threshold branch crossing inside context_interval [0, 2] MUST be caught!
        def gated_fn(xs):
            t = xs[0]
            g = GraftedGateValue.guarded_threshold_gate(t, threshold=Fraction(1), hi_val=1, lo_val=0)
            return (g,)

        apu_gate = AccessProtectionUnitEnvelope(gated_fn, max_gates=64)
        rep_flip = InfiniteContextPatternCertifier.certify_1d_rational_family(
            apu_gate,
            lambda t: (t,),
            lambda xs, ys: ys[0] - 1,
            input_deg_t=1,
            context_interval=(Fraction(0), Fraction(2)),
            family_interval_fn=lambda iv: not (iv - RationalInterval(1)).contains_zero(),
        )
        self.assertEqual(rep_flip["verdict"], "REFUTED_BRANCH_FLIP")
        self.assertFalse(rep_flip["certified_infinite_family"])

    def test_forced_output_hilbert_burch_cofactor_bandwidth_267_to_175m_exact_q(self) -> None:
        from fractions import Fraction
        from argon10_manifold import (
            HODGE_TRANSDUCTION_BANDWIDTH_SPEC,
            compute_hilbert_burch_2x4_minors_exact_q,
            verify_forced_output_cofactor_memory_exact_q,
        )
        from argon10_manifold.apu_transducer import _MUL_2_2

        self.assertEqual(HODGE_TRANSDUCTION_BANDWIDTH_SPEC["B_in_total_q_registers"], 267)
        self.assertEqual(HODGE_TRANSDUCTION_BANDWIDTH_SPEC["B_out_per_component_q_registers"], 175)
        self.assertEqual(HODGE_TRANSDUCTION_BANDWIDTH_SPEC["S_persist_internal_state_registers"], 0)

        # Concrete full-P^5 2x4 linear Hilbert-Burch matrix M (48 registers)
        # [ z0  z1  z2  z3 ]
        # [ z1  z2  z4  z5 ]
        M_48 = [Fraction(0)] * 48
        entries = [
            (0, 0, 0, 1), (0, 1, 1, 1), (0, 2, 2, 1), (0, 3, 3, 1),
            (1, 0, 1, 1), (1, 1, 2, 1), (1, 2, 4, 1), (1, 3, 5, 1),
        ]
        for r, c, v, val in entries:
            M_48[(r * 4 + c) * 6 + v] = Fraction(val)

        minors = compute_hilbert_burch_2x4_minors_exact_q(M_48)
        self.assertEqual(len(minors), 6)

        # Build explicit forced-output degree-2 cofactors Lambda_126 (6 x 21)
        Lambda_126 = [Fraction(0)] * 126
        for k in range(6):
            Lambda_126[k * 21 + ((k * 3) % 21)] = Fraction(k + 1, 2 if k % 2 == 0 else 1)

        # Construct G_126 = sum_{k=0}^5 Lambda_k * Delta_k(M) in S^4(Q^6)
        G_126 = [Fraction(0)] * 126
        for k in range(6):
            for i in range(21):
                li = Lambda_126[k * 21 + i]
                if li == 0:
                    continue
                for j in range(21):
                    dj = minors[k][j]
                    if dj != 0:
                        G_126[_MUL_2_2[i][j]] += li * dj

        ver = verify_forced_output_cofactor_memory_exact_q(
            G_126,
            [{"M_48": M_48, "Lambda_126": Lambda_126, "alpha": Fraction(3, 5)}],
        )
        self.assertTrue(ver["verified"])
        self.assertEqual(ver["B_in_expected"], 267)
        self.assertEqual(ver["B_out_used"], 175)
        self.assertEqual(ver["S_persist_registers"], 0)
        self.assertEqual(ver["component_reports"][0]["exact_q_monomials_matched"], 126)

        # Single-register tamper in cofactor memory MUST be caught immediately!
        Lambda_bad = list(Lambda_126)
        Lambda_bad[0] += Fraction(1, 1000000)
        ver_bad = verify_forced_output_cofactor_memory_exact_q(
            G_126,
            [{"M_48": M_48, "Lambda_126": Lambda_bad, "alpha": Fraction(3, 5)}],
        )
        self.assertFalse(ver_bad["verified"])

    def test_quartic_artinian_729_poincare_spectrum_matches_combinatorial_identities(self) -> None:
        from argon10_manifold import (
            HODGE_TRANSDUCTION_BANDWIDTH_SPEC,
            QUARTIC_ARTINIAN_729_SPECTRUM,
            projective_degree_carrier_dim,
        )

        # Expand (1 + t + t^2)^6 explicitly
        poly = [1]
        for _ in range(6):
            nxt = [0] * (len(poly) + 2)
            for i, c in enumerate(poly):
                nxt[i] += c
                nxt[i + 1] += c
                nxt[i + 2] += c
            poly = nxt
        spec = QUARTIC_ARTINIAN_729_SPECTRUM["graded_dims"]
        self.assertEqual(tuple(poly), spec)
        self.assertEqual(sum(spec), 729)
        self.assertEqual(sum(spec), 3**6)
        self.assertEqual(spec, tuple(reversed(spec)))
        self.assertEqual(spec[6], 141)
        self.assertEqual(projective_degree_carrier_dim(5, 2), 21)
        self.assertEqual(projective_degree_carrier_dim(5, 3), 56)
        self.assertEqual(projective_degree_carrier_dim(5, 4), 126)
        self.assertEqual(
            projective_degree_carrier_dim(5, 4) + spec[6],
            HODGE_TRANSDUCTION_BANDWIDTH_SPEC["B_in_total_q_registers"],
        )

    def test_depth_subspace_saturation_detects_exact_krylov_plateau_over_q(self) -> None:
        from fractions import Fraction
        from argon10_manifold import CombinatorialRedundancyAnalyzer

        # Operator in Q^6 whose orbit starting from e0 has minimal polynomial degree 3
        # (cycles on coordinates 0->1->2->0 while leaving 3,4,5 untouched!)
        def step(v):
            return [v[2], v[0] + v[1], v[1], v[3], v[4], v[5]]

        v = [Fraction(1), Fraction(0), Fraction(0), Fraction(0), Fraction(0), Fraction(0)]
        layers = []
        for _ in range(10):
            layers.append([v])
            v = step(v)

        rep = CombinatorialRedundancyAnalyzer.detect_depth_subspace_saturation_exact_q(layers)
        self.assertEqual(rep["delta_info_ranks"], [1, 1, 1, 0, 0, 0, 0, 0, 0, 0])
        self.assertEqual(rep["final_rank"], 3)
        self.assertEqual(rep["L_star"], 2)
        self.assertEqual(rep["redundant_depths"], [3, 4, 5, 6, 7, 8, 9])
        self.assertTrue(rep["is_saturated_after_L_star"])
        self.assertLessEqual(rep["L_star"], rep["theoretical_max_steps"])

    def test_width_jacobian_redundancy_detects_nonlinear_syzygies_beyond_B_in(self) -> None:
        from fractions import Fraction
        from argon10_manifold import CombinatorialRedundancyAnalyzer

        # Nonlinear rational transformer layer mapping B_in = 3 -> M = 7 heads
        def layer_sym(xs):
            x0, x1, x2 = xs
            u0 = x0 * x0 + x1
            u1 = (x1 * x2) / (1 + x0 * x0)
            u2 = x0 + 2 * x2
            return [u0, u1, u2, u0 + u1, u0 * u2, 2 * u1 - u2, u0 + u1 + u2]

        probe = [Fraction(2, 1), Fraction(3, 1), Fraction(5, 1)]
        rep = CombinatorialRedundancyAnalyzer.detect_width_jacobian_redundancy_exact_q(layer_sym, probe)
        self.assertEqual(rep["B_in"], 3)
        self.assertEqual(rep["width_M"], 7)
        self.assertEqual(rep["algebraic_rank_r"], 3)
        self.assertEqual(rep["redundancy_dim"], 4)
        self.assertTrue(rep["has_forced_redundancy"])
        self.assertTrue(rep["all_syzygies_exact_zero"])
        self.assertEqual(len(rep["exact_q_syzygy_nullvectors"]), 4)

        # Verify every syzygy vector c annihilates J^T c == 0/1 identically in exact Q
        J = rep["exact_q_jacobian"]
        for c in rep["exact_q_syzygy_nullvectors"]:
            self.assertTrue(any(ci != 0 for ci in c))
            for j in range(3):
                dot = sum(J[i][j] * c[i] for i in range(7))
                self.assertEqual(dot, Fraction(0))

    def test_prune_apu_transducer_compresses_redundant_heads_with_zero_rank_loss(self) -> None:
        from fractions import Fraction
        from argon10_manifold import (
            AccessProtectionUnitEnvelope,
            CombinatorialRedundancyAnalyzer,
            GraftedGateValue,
        )

        def layer_sym(xs):
            x0, x1, x2 = xs
            u0 = x0 * x0 + x1
            u1 = (x1 * x2) / (1 + x0 * x0)
            u2 = x0 + 2 * x2
            return [u0, u1, u2, u0 + u1, u0 * u2, 2 * u1 - u2, u0 + u1 + u2]

        def layer_apu(xs):
            x0, x1, x2 = xs
            u0 = x0 * x0 + x1
            u1 = GraftedGateValue.pade_sos_div(x1 * x2, [x0])
            u2 = x0 + 2 * x2
            return (u0, u1, u2, u0 + u1, u0 * u2, 2 * u1 - u2, u0 + u1 + u2)

        apu = AccessProtectionUnitEnvelope(layer_apu, max_gates=512, expected_b_in=3, expected_b_out=7)
        probe = [Fraction(2, 1), Fraction(3, 1), Fraction(5, 1)]
        pruned = CombinatorialRedundancyAnalyzer.prune_apu_transducer_redundant_channels(apu, layer_sym, probe)
        self.assertEqual(pruned["original_width"], 7)
        self.assertEqual(pruned["pruned_width"], 3)
        self.assertEqual(pruned["preserved_rank"], 3)
        self.assertEqual(len(pruned["pruned_redundant_channels"]), 4)
        self.assertTrue(pruned["all_syzygies_exact_zero"])
        self.assertGreater(pruned["compression_ratio"], 2.0)

        # Confirm pruned APU preserves memoryless invariance and pole-free SOS guarantee
        out = pruned["pruned_apu"].execute(tuple(GraftedGateValue.param(x) for x in probe))
        self.assertEqual(len(out), 3)
        self.assertTrue(all(g.pole_free_sos for g in out))

    def test_primitive_z_northcott_normalizer_bijective_projective_invariance(self) -> None:
        from fractions import Fraction
        from argon10_manifold import PrimitiveZNorthcottNormalizer

        v1 = [Fraction(-3, 4), Fraction(1, 2), Fraction(5, 6)]
        v2 = [x * Fraction(-17, 5) for x in v1]
        n1 = PrimitiveZNorthcottNormalizer.normalize_projective_q_vector(v1)
        n2 = PrimitiveZNorthcottNormalizer.normalize_projective_q_vector(v2)
        self.assertEqual(n1["prim_int_vec"], [9, -6, -10])
        self.assertEqual(n1["prim_int_vec"], n2["prim_int_vec"])
        self.assertEqual(n1["weil_height_H"], 10)
        self.assertEqual(n2["weil_height_H"], 10)
        self.assertFalse(n1["is_zero"])

    def test_multiprime_hadamard_signature_oracle_matches_exact_q_rank_on_ill_conditioned_sl6z(self) -> None:
        from argon10_manifold import MultiPrimeHadamardSignatureOracle, RationalSchubertChart

        # Build rank-4 4x6 matrix scrambled by 10 unimodular SL_6(Z) shears
        S = [[1 if i == j else 0 for j in range(6)] for i in range(6)]
        for r_i, c_i, k_v in [
            (0, 1, 11), (1, 2, -13), (2, 3, 17), (3, 4, -19), (4, 5, 23),
            (5, 0, 7), (0, 2, 19), (1, 3, -11), (2, 4, 13), (3, 5, -7),
        ]:
            S[r_i] = [S[r_i][j] + k_v * S[c_i][j] for j in range(6)]
        A_base = [
            [1, 0, 2, 0, -1, 3],
            [0, 1, -1, 3, 2, -2],
            [0, 0, 1, 1, -1, 2],
            [0, 0, 0, 1, 2, -1],
        ]
        A_sheared = [[sum(A_base[i][t] * S[t][j] for t in range(6)) for j in range(6)] for i in range(4)]

        sig = MultiPrimeHadamardSignatureOracle.extract_exact_q_signature(A_sheared)
        ref = RationalSchubertChart.solve_exact_Q_kernel_schubert(A_sheared)
        self.assertTrue(sig["hadamard_certified"])
        self.assertEqual(sig["rank_q"], 6 - ref["kernel_dim_k"])
        self.assertEqual(sig["rank_q"], 4)
        self.assertEqual(len(sig["pivot_cols"]), 4)
        self.assertEqual(len(sig["free_cols"]), 2)

    def test_tbi_below_minimum_prime_signature_collision_vs_hadamard_sufficiency(self) -> None:
        from argon10_manifold import DEFAULT_MODULAR_PRIMES, MultiPrimeHadamardSignatureOracle

        p0, p1 = DEFAULT_MODULAR_PRIMES[0], DEFAULT_MODULAR_PRIMES[1]
        # 2x2 primitive-row integer matrix with det = p0 * p1 != 0 -> collides to rank 1 mod p0 and mod p1!
        M = [[p0 * p1 + 1, 1], [1, 1]]
        sig_low = MultiPrimeHadamardSignatureOracle.extract_exact_q_signature(M, max_primes_override=2)
        self.assertFalse(sig_low["hadamard_certified"])
        self.assertEqual(sig_low["rank_q"], 1)  # collision due to insufficient resolution!

        sig_full = MultiPrimeHadamardSignatureOracle.extract_exact_q_signature(M)
        self.assertTrue(sig_full["hadamard_certified"])
        self.assertEqual(sig_full["rank_q"], 2)
        self.assertEqual(sig_full["pivot_cols"], (0, 1))

    def test_rational_split_signature_instant_transducer_time_and_recursive_tom_switching(self) -> None:
        from fractions import Fraction
        from argon10_manifold import (
            AccessProtectionUnitEnvelope,
            GraftedGateValue,
            RationalSplitSignatureInstantTransducer,
            RecursiveToMEpistemicMask,
        )

        # Three strata: 0 (wrong y=t), 1 (wrong y=t+1), 2 (correct y=(t^2+1)/(1+t^2))
        s0 = {
            "name": "wrong_linear",
            "apu_circuit": AccessProtectionUnitEnvelope(lambda xs: (xs[0],), max_gates=64),
            "residual_fn": lambda xs, ys: ys[0] * (1 + xs[0] * xs[0]) - (xs[0] * xs[0] + 1),
        }
        s1 = {
            "name": "wrong_shift",
            "apu_circuit": AccessProtectionUnitEnvelope(lambda xs: (xs[0] + 1,), max_gates=64),
            "residual_fn": lambda xs, ys: ys[0] * (1 + xs[0] * xs[0]) - (xs[0] * xs[0] + 1),
        }
        s2 = {
            "name": "exact_pade_sos",
            "apu_circuit": AccessProtectionUnitEnvelope(
                lambda xs: (GraftedGateValue.pade_sos_div(xs[0] * xs[0] + 1, [xs[0]]),),
                max_gates=64,
            ),
            "residual_fn": lambda xs, ys: ys[0] * (1 + xs[0] * xs[0]) - (xs[0] * xs[0] + 1),
        }

        # Deliberately bias neural priority toward wrong strata first (0 -> 1 -> 2)
        router = RationalSplitSignatureInstantTransducer(
            [s0, s1, s2],
            neural_priority_fn=lambda _x, _m: [10.0, 5.0, 1.0],
        )
        x_same = [Fraction(3, 7)]
        mask = RecursiveToMEpistemicMask.fresh(3)

        r0 = router.step_instant_halt(x_same, tom_mask=mask)
        self.assertEqual(r0["verdict"], "STRATUM_REFUTED_TOM_UPDATED")
        self.assertEqual(r0["refuted_stratum"], 0)
        self.assertEqual(r0["S_persist_registers"], 0)

        r1 = router.step_instant_halt(x_same, tom_mask=r0["next_tom_mask"])
        self.assertEqual(r1["verdict"], "STRATUM_REFUTED_TOM_UPDATED")
        self.assertEqual(r1["refuted_stratum"], 1)

        r2 = router.step_instant_halt(x_same, tom_mask=r1["next_tom_mask"])
        self.assertEqual(r2["verdict"], "CERTIFIED_EXACT_Q_INSTANT_HALT")
        self.assertEqual(r2["selected_stratum"], 2)
        self.assertEqual(r2["exact_q_residual"], "0/1")
        self.assertEqual(r2["output_q"], ["1"])
        self.assertEqual(r2["clock_tick"], 2)

    def test_schubert_chart_semantic_atlas_retains_same_or_switches_to_alternate_algorithm(self) -> None:
        from fractions import Fraction
        from argon10_manifold import SchubertChartSemanticAtlas

        # Parametric 2x3 matrix A(t):
        #   [ t,  1,  2 ]
        #   [ 0,  1, -1 ]
        # For t != 0, primary chart (0, 1) is invertible -> SAME algorithm retained!
        # At t == 0, primary chart (0, 1) is singular -> SWITCHES to (1, 2) and retains 0/1 residual!
        atlas = SchubertChartSemanticAtlas(primary_pivots=(0, 1))

        for t_val in [Fraction(3, 5), Fraction(-7, 2), Fraction(11, 13)]:
            A_gen = [[t_val, Fraction(1), Fraction(2)], [Fraction(0), Fraction(1), Fraction(-1)]]
            res = atlas.solve_with_semantic_retention(A_gen)
            self.assertTrue(res["semantic_correctness_retained"])
            self.assertTrue(res["same_algorithm_retained"])
            self.assertFalse(res["switched_to_alternate_algorithm"])
            self.assertEqual(res["chart_used"], (0, 1))
            self.assertEqual(res["kernel_dim_k"], 1)

        A_deg = [[Fraction(0), Fraction(1), Fraction(2)], [Fraction(0), Fraction(1), Fraction(-1)]]
        res_deg = atlas.solve_with_semantic_retention(A_deg)
        self.assertTrue(res_deg["semantic_correctness_retained"])
        self.assertFalse(res_deg["same_algorithm_retained"])
        self.assertTrue(res_deg["switched_to_alternate_algorithm"])
        self.assertEqual(res_deg["chart_used"], (1, 2))
        self.assertEqual(res_deg["kernel_dim_k"], 1)
        self.assertEqual(res_deg["U_Q"], [[Fraction(1)], [Fraction(0)], [Fraction(0)]])

    def test_multivariate_rational_grid_certifies_all_qd_inputs(self) -> None:
        from fractions import Fraction
        from argon10_manifold import (
            AccessProtectionUnitEnvelope,
            GraftedGateValue,
            certify_multivariate_rational_stratum_grid,
        )

        # 2-variable nonlinear Padé-SOS transducer: z(x, y) = (x^2 + xy + 2) / (1 + x^2 + y^2)
        def fn_2var(xs):
            x, y = xs
            return (GraftedGateValue.pade_sos_div(x * x + x * y + 2, [x, y]),)

        def res_2var(xs, zs):
            x, y = xs
            z = zs[0]
            return z * (1 + x * x + y * y) - (x * x + x * y + 2)

        apu = AccessProtectionUnitEnvelope(fn_2var, max_gates=256, expected_b_in=2, expected_b_out=1)
        cert = certify_multivariate_rational_stratum_grid(apu, n_vars=2, residual_fn=res_2var)
        self.assertEqual(cert["verdict"], "INFINITE_QD_GRID_CERTIFIED")
        self.assertTrue(cert["certified_all_qd"])

        # Stress-check 100 out-of-sample arbitrary-height rational pairs in Q^2
        for i in range(1, 11):
            for j in range(1, 11):
                xv = Fraction(i * 997 - 5000, j + 3)
                yv = Fraction(j * 613 - 2500, i + 7)
                in_pt = (GraftedGateValue.param(xv), GraftedGateValue.param(yv))
                out_pt = apu.execute(in_pt)
                self.assertEqual(res_2var(in_pt, out_pt).val, Fraction(0))

    def test_quartic_fourfold_chern_self_intersection_and_liaison_discriminant_invariance(self) -> None:
        from argon10_manifold import (
            LiaisonSurfaceRecord,
            SignedVirtualCycleLiaisonPeeler,
            quartic_surface_self_intersection_and_discriminant,
        )

        cases = [
            (4, 0, 0, 24, 4, 0),    # CI K3
            (1, -3, 9, 3, 7, 27),   # P^2
            (2, -4, 8, 4, 10, 36),  # Q_2
            (3, -5, 8, 4, 15, 51),  # S(1,2)
            (4, -6, 8, 4, 20, 64),  # S(2,2)
        ]
        for d, hk, ksq, e, exp_s, exp_delta in cases:
            out = quartic_surface_self_intersection_and_discriminant(d, hk, ksq, e)
            self.assertEqual(out["self_int"], exp_s)
            self.assertEqual(out["discriminant_delta"], exp_delta)
            rec = LiaisonSurfaceRecord("test", d, exp_s, exp_delta, 1, ())
            linked = SignedVirtualCycleLiaisonPeeler.link_surface(rec, k_ci=max(d, 2))
            self.assertEqual(linked.discriminant_delta, exp_delta)

    def test_exact_q_macaulay_colon_ideal_recovers_residual_surface_generators(self) -> None:
        from fractions import Fraction
        from argon10_manifold import ExactQProjectiveColonLiaisonEngine

        # In P^3 (z0, z1, z2, z3):
        # Complete intersection I_CI = (z0, z1*z2) (a union of two lines L1: z0=z1=0 and L2: z0=z2=0).
        # Macaulay colon (I_CI : I_{L1})_1 must equal span{z2} (exact residual line L2)!
        eng = ExactQProjectiveColonLiaisonEngine(n_vars=4)
        f_z0 = [Fraction(0)] * 4
        f_z0[eng.index_of(1, (1, 0, 0, 0))] = Fraction(1)
        f_z1z2 = [Fraction(0)] * 10
        f_z1z2[eng.index_of(2, (0, 1, 1, 0))] = Fraction(1)
        f_z1 = [Fraction(0)] * 4
        f_z1[eng.index_of(1, (0, 1, 0, 0))] = Fraction(1)

        res = eng.colon_ideal_degree_basis_exact_q(
            ci_gens=[(1, f_z0), (2, f_z1z2)],
            target_z_gens=[(1, f_z0), (1, f_z1)],
            query_deg=1,
        )
        self.assertTrue(res["hadamard_certified"])
        self.assertTrue(res["all_exact_zero_nullspace"])
        # Degree-1 part of (z0, z2) in P^3 has dimension 2: span{z0, z2}!
        self.assertEqual(res["colon_dim_q"], 2)
        idx_z0 = eng.index_of(1, (1, 0, 0, 0))
        idx_z2 = eng.index_of(1, (0, 0, 1, 0))
        expected_basis = [
            [Fraction(1 if i == idx_z0 else 0) for i in range(4)],
            [Fraction(1 if i == idx_z2 else 0) for i in range(4)],
        ]
        self.assertEqual(res["colon_basis_q"], expected_basis)

    def test_signed_virtual_cycle_liaison_peeler_deflates_degree_60_cancellation_monotonically(self) -> None:
        from argon10_manifold import SignedVirtualCycleLiaisonPeeler

        # Inflate P^2 (d=1, Delta=27) and Q_2 (d=2, Delta=36) past degree 60 via CI links!
        base_p2 = {"name": "P2", "deg_s": 1, "h_dot_k": -3, "k_sq": 9, "euler_e": 3}
        base_q2 = {"name": "Q2", "deg_s": 2, "h_dot_k": -4, "k_sq": 8, "euler_e": 4}
        pos_hi, neg_hi = SignedVirtualCycleLiaisonPeeler.build_inflated_signed_liaison_pair(
            base_p2, base_q2, link_schedule_k_ci=[2, 5, 11, 23]
        )
        self.assertGreater(pos_hi.deg, 50)
        self.assertGreater(neg_hi.deg, 50)
        self.assertEqual(pos_hi.discriminant_delta, 27)
        self.assertEqual(neg_hi.discriminant_delta, 36)

        peel = SignedVirtualCycleLiaisonPeeler.peel_signed_pair_to_minimal_floor(pos_hi, neg_hi)
        self.assertTrue(peel["strict_monotone_descent"])
        self.assertTrue(peel["delta_invariant_all_steps"])
        self.assertTrue(peel["net_signed_deg_mod4_preserved"])
        self.assertTrue(peel["reached_minimal_floor"])
        self.assertEqual(peel["deg_pos_end"], 1)
        self.assertEqual(peel["deg_neg_end"], 2)
        self.assertLess(peel["deg_sum_end"], peel["deg_sum_start"])

    def test_discriminant_to_degree_frontier_separates_multi_component_weights_from_sqrt_delta_floor(self) -> None:
        from argon10_manifold import scan_discriminant_to_degree_frontier

        scan = scan_discriminant_to_degree_frontier(max_coeff=6)
        self.assertEqual(len(scan["canonical_surfaces"]), 5)
        # Regime A grows |Delta| > 3000 while component degree stays capped at 4
        self.assertGreater(scan["regime_a_max_delta"], 3000)
        self.assertEqual(scan["regime_a_max_component_deg"], 4)
        # Regime B smooth rational scrolls peak at d=10, Delta=100
        self.assertEqual(scan["regime_b_peak_delta"], 100)
        self.assertEqual(scan["regime_b_peak_deg"], 10)
        # Regime C quadratic envelope enforces d_min >= ceil(sqrt(Delta / 3))
        for pt in scan["regime_c_quadratic_envelope"]:
            self.assertEqual(pt["d_min_lower_bound"], pt["deg_s"])

    def test_gorenstein_non_ci_link_discriminant_shift_and_ci_vanishing(self) -> None:
        from argon10_manifold import gorenstein_non_ci_link_transition

        # CI link on P^2 (d=1, s=7, Delta=27) with k_CI=1 (d_G=4, s_G=4, iota=1) has zero shift!
        ci_tr = gorenstein_non_ci_link_transition(1, 7, 4, 4, 1)
        self.assertTrue(ci_tr["is_ci_invariant"])
        self.assertEqual(ci_tr["delta_shift"], 0)
        self.assertEqual(ci_tr["delta_after"], 27)
        self.assertEqual(ci_tr["deg_after"], 3)

        # Non-CI Gorenstein chain matching Lean Theorem 6: Delta = 115 -> 64 -> 27 -> 0
        s1 = gorenstein_non_ci_link_transition(5, 35, 9, 73, 44)
        self.assertTrue(s1["is_strict_delta_drop"])
        self.assertEqual(s1["delta_before"], 115)
        self.assertEqual(s1["delta_after"], 64)
        s2 = gorenstein_non_ci_link_transition(s1["deg_after"], s1["self_int_after"], 5, 27, 20)
        self.assertTrue(s2["is_strict_delta_drop"])
        self.assertEqual(s2["delta_after"], 27)
        s3 = gorenstein_non_ci_link_transition(s2["deg_after"], s2["self_int_after"], 5, 11, 7)
        self.assertTrue(s3["is_strict_delta_drop"])
        self.assertEqual(s3["delta_after"], 0)

    def test_non_ci_determinantal_hilbert_burch_colon_link_exact_q(self) -> None:
        from argon10_manifold import verify_non_ci_determinantal_colon_link_exact_q

        cert = verify_non_ci_determinantal_colon_link_exact_q()
        self.assertTrue(cert["is_non_ci_hilbert_burch"])
        self.assertEqual(cert["num_minimal_quadric_generators"], 3)
        self.assertEqual(cert["colon_deg1_dim_q"], 1)
        self.assertEqual(cert["colon_deg2_dim_q"], 5)
        self.assertTrue(cert["recovers_exact_x3_plane"])
        self.assertTrue(cert["certified_ok"])

    def test_exact_q_hodge_lattice_lll_peeler_collapses_scrambled_rank4_gram(self) -> None:
        from argon10_manifold import ExactQHodgeLatticeLLLPeeler

        # Start from canonical 4x4 positive-definite Gram matrix with small diagonals (27..64)
        G0 = [
            [27, 6, 4, 2],
            [6, 36, 8, 5],
            [4, 8, 51, 10],
            [2, 5, 10, 64],
        ]
        # Scramble with a unimodular SL_4(Z) matrix T (det = 1) -> max diag > 50,000
        T = [
            [1, 0, 0, 0],
            [30, 1, 0, 0],
            [19, 22, 1, 0],
            [16, 25, 14, 1],
        ]
        def mm(A, B):
            return [[sum(A[i][k] * B[k][j] for k in range(4)) for j in range(4)] for i in range(4)]
        Tt = [[T[j][i] for j in range(4)] for i in range(4)]
        G_scr = mm(mm(T, G0), Tt)

        peeler = ExactQHodgeLatticeLLLPeeler()
        res = peeler.peel_high_delta_vector(G_scr, [1, 0, 0, 1])
        self.assertTrue(res["is_unimodular"])
        self.assertTrue(res["det_preserved"])
        self.assertTrue(res["congruence_exact"])
        self.assertTrue(res["norm_preserved"])
        self.assertGreater(res["max_diag_before"], 50000)
        self.assertLessEqual(res["max_diag_after"], 100)

    def test_argon10_gorenstein_delta_move_router_drops_2d_potential_to_anchor(self) -> None:
        from argon10_manifold import Argon10GorensteinDeltaMoveRouter, classify_rank2_hassett_quartic_discriminant

        router = Argon10GorensteinDeltaMoveRouter(d_cap=200, seed=42)
        res = router.route_2d_descent(start_deg=25, start_self_int=250, max_steps=6)
        self.assertTrue(res["strict_lex_potential_descent"])
        self.assertTrue(res["used_gorenstein_delta_drop"])
        self.assertTrue(res["reached_canonical_anchor"])
        self.assertEqual(res["end_delta"], 0)
        self.assertLess(res["end_delta"], res["start_delta"])
        self.assertTrue(classify_rank2_hassett_quartic_discriminant(0)["has_known_algebraic_seed"])
        self.assertTrue(classify_rank2_hassett_quartic_discriminant(64)["has_known_algebraic_seed"])
        self.assertFalse(classify_rank2_hassett_quartic_discriminant(115)["has_known_algebraic_seed"])

    def test_non_overlap_inward_spiral_union_cutoff_dichotomy(self) -> None:
        from fractions import Fraction
        from argon10_manifold import (
            analyze_non_overlap_spiral_union_cutoff,
            scan_non_overlap_spiral_union_regimes,
        )

        # P^2 (d=1, s=7, Delta=27) inside k_CI=1 link (d'=3) requires negative nu = -6 < 0!
        r_p2_ci = analyze_non_overlap_spiral_union_cutoff(1, 7, 3, 9, nu_overlap=0)
        self.assertEqual(r_p2_ci["ci_required_nu_exact_q"], Fraction(-6))
        self.assertTrue(r_p2_ci["strict_delta_drop_at_nu"])

        # S(2,2) (d=4, s=20, Delta=64): drops at d'=7, reverses at d'=8!
        r_s22_7 = analyze_non_overlap_spiral_union_cutoff(4, 20, 7, 30, nu_overlap=0)
        r_s22_8 = analyze_non_overlap_spiral_union_cutoff(4, 20, 8, 32, nu_overlap=0)
        self.assertTrue(r_s22_7["strict_delta_drop_at_nu"])
        self.assertFalse(r_s22_8["strict_delta_drop_at_nu"])
        self.assertEqual(r_s22_8["delta_shift_peeling_s"], 0)
        self.assertGreaterEqual(r_s22_8["min_positive_nu_for_drop"], 1)

        scan = scan_non_overlap_spiral_union_regimes(max_deg_partner=16)
        self.assertEqual(
            scan["cutoffs"],
            {"P2_plane": 13, "Q2_quadric": 8, "S12_cubic_scroll": 8, "S22_quartic_scroll": 7},
        )

    def test_thesis_antithesis_exact_bijective_involution_z3(self) -> None:
        from argon10_manifold import antithesis_accrete_step_exact_z, thesis_peel_step_exact_z

        for st in ((1, 250001, 1299), (-191, 9233, -21), (17, 500, 42)):
            for q in (-7, -1, 4, 192):
                peeled = thesis_peel_step_exact_z(1, 7, q, st)
                self.assertEqual(antithesis_accrete_step_exact_z(1, 7, q, peeled), st)
                accreted = antithesis_accrete_step_exact_z(1, 7, q, st)
                self.assertEqual(thesis_peel_step_exact_z(1, 7, q, accreted), st)

    def test_rank2_quantization_and_castelnuovo_ghost_zone(self) -> None:
        from argon10_manifold import quantize_rank2_hodge_lattice_cone

        res = quantize_rank2_hodge_lattice_cone(d0=1, s0=250001, c0_castelnuovo=27, a_range=(-2, 6), b_range=(-2, 2))
        self.assertEqual(res["delta0"], 1000003)
        self.assertTrue(res["quantization_exact"])
        self.assertEqual(res["intermediate_delta_violations"], 0)
        self.assertGreater(res["ghost_zone_count"], 0)
        for pt in res["points"]:
            if pt["in_castelnuovo_ghost_zone"]:
                self.assertGreaterEqual(pt["k_min_ci_lift"], 1)
                self.assertGreaterEqual(
                    27 * pt["deg_after_ci_lift"] ** 2,
                    pt["delta"],
                )

    def test_codim2_hassett_sqrt_tape_million_orphan(self) -> None:
        from argon10_manifold import synthesize_codim2_hassett_sqrt_tape_exact_z

        tape = synthesize_codim2_hassett_sqrt_tape_exact_z(d0=1, s0=250001, max_hops=12)
        self.assertEqual(tape["delta0"], 1000003)
        self.assertEqual(tape["hop_count"], 2)
        self.assertEqual(tape["anchor_name"], "P2_plane")
        self.assertEqual(tape["final_delta"], 27)
        self.assertTrue(tape["reached_canonical_anchor"])
        self.assertTrue(tape["all_gram_pd"])
        self.assertTrue(tape["all_involution_exact"])
        self.assertTrue(tape["all_sqrt_bound_ok"])
        self.assertTrue(tape["all_lll_unimodular"])
        self.assertEqual(tape["hops"][0]["delta_after"], 451)
        self.assertEqual(tape["hops"][0]["q_plane_mult"], 192)
        self.assertEqual(tape["hops"][1]["delta_after"], 27)
        self.assertEqual(tape["hops"][1]["q_plane_mult"], 4)

    def test_argon10_antithesis_accretion_tm_reconstructs_million_orphan(self) -> None:
        from argon10_manifold import Argon10AntithesisAccretionTM

        tm = Argon10AntithesisAccretionTM(c0_castelnuovo=27, seed=42)
        rec = tm.reconstruct_from_cohomology(d0=1, s0=250001, max_hops=12)
        self.assertTrue(rec["exact_reconstruction_ok"])
        self.assertTrue(rec["strict_delta_accretion_halted"])
        self.assertEqual(rec["hop_count"], 2)
        self.assertEqual(rec["accretion_trace"][0]["delta"], 27)
        self.assertEqual(rec["accretion_trace"][1]["delta"], 451)
        self.assertEqual(rec["accretion_trace"][2]["delta"], 1000003)
        self.assertGreaterEqual(rec["max_ghost_k_lift"], 1)
        self.assertGreaterEqual(rec["max_min_seam_carrier_e"], 7)

    def test_point_pinch_vs_curve_seam_macaulay_exact_q_and_carrier_scan(self) -> None:
        from argon10_manifold import (
            scan_hassett_k3_vs_orphan_carrier_growth,
            verify_point_pinch_vs_curve_seam_macaulay_exact_q,
        )

        seam = verify_point_pinch_vs_curve_seam_macaulay_exact_q()
        self.assertTrue(seam["certified_ok"])
        self.assertEqual(seam["point_pinch"]["depth"], 1)
        self.assertEqual(seam["point_pinch"]["cm_defect"], 1)
        self.assertFalse(seam["point_pinch"]["is_cohen_macaulay"])
        self.assertEqual(seam["curve_seam"]["depth"], 2)
        self.assertEqual(seam["curve_seam"]["cm_defect"], 0)
        self.assertTrue(seam["curve_seam"]["is_cohen_macaulay"])
        self.assertTrue(seam["curve_seam"]["smoothing_jacobian_all_rank2"])

        scan = scan_hassett_k3_vs_orphan_carrier_growth(max_delta=200, c0_castelnuovo=27)
        self.assertGreater(scan["realizable_count"], 90)
        self.assertEqual(scan["bucket_counts"]["canonical_anchor"], 5)

    def test_universal_finite_floor_closure_all_six_and_115(self) -> None:
        from argon10_manifold import Argon10AntithesisAccretionTM

        tm = Argon10AntithesisAccretionTM(c0_castelnuovo=27, seed=42)
        for d0, s0, exp_delta in [
            (1, 1, 3), (0, 1, 4), (2, 2, 4), (1, 2, 7),
            (0, 2, 8), (2, 3, 8), (1, 3, 11), (0, 3, 12), (2, 4, 12),
            (1, 29, 115),
        ]:
            rec = tm.reconstruct_from_cohomology(d0=d0, s0=s0, max_hops=12)
            self.assertEqual(rec["delta0"], exp_delta)
            self.assertTrue(rec["reached_canonical_anchor"], f"Failed anchor for Δ={exp_delta}")
            self.assertTrue(rec["exact_reconstruction_ok"], f"Failed exact inverse for ({d0},{s0})")
            self.assertTrue(rec["tape"]["all_gram_pd"])
            self.assertTrue(rec["tape"]["all_involution_exact"])
            self.assertTrue(rec["tape"]["all_lll_unimodular"])


if __name__ == "__main__":
    unittest.main()
