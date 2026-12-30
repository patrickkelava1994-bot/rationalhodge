"""Comprehensive offline unit test suite for ``argon10_neural_manifold``."""

from __future__ import annotations

import ast
from pathlib import Path
import unittest

import numpy as np
import torch

from argon10_manifold import (
    Argon10ManifoldNetwork,
    ExactCertifiedSiegertLogRateFn,
    ExactCertifiedSiegertRateFn,
    LearnableWindowConjunctiveSiegertMoE,
    build_cl33_bivector_gens_64,
    cayley_retract_so64,
    certified_siegert_surrogate_spike,
    transfinite_fp,
    transfinite_oplus_p,
)

PKG_ROOT = Path(__file__).resolve().parent.parent / "argon10_manifold"
LEGACY_CKPT = Path("/home/pat/workspace/weather9_balanced_depth_fork/argon_neural_checkpoint.pt")
FORBIDDEN_IMPORTS = {"urllib", "requests", "socket", "http", "httpx", "aiohttp", "stem", "pysocks"}


class TestArgon10Package(unittest.TestCase):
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

    def test_hybrid_cayley_fp_and_moe_lockin(self) -> None:
        gens = build_cl33_bivector_gens_64()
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


if __name__ == "__main__":
    unittest.main()
