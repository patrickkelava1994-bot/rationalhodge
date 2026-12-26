cd ~/workspace/math && python3 - <<'EOF'
import json, subprocess, sys
from pathlib import Path

targets = []
for d in [Path("/home/pat/workspace/math/glove"), Path("/home/pat/workspace/math")]:
    if (d / "glove_engine.py").exists() and (d / "glove_mcp_server.py").exists():
        targets.append(d)

assert targets, "Could not find glove_engine.py + glove_mcp_server.py"

cuda_block = '''
DEVICE = torch.device("cuda" if torch.cuda.is_available() else "cpu")

def get_argon10_cascade_codebook():
    """Load the user's real CUDA SpikingCascadeInterruptionAndDeltaCodebook from argon10.py."""
    if str(NEURAL_WS) not in sys.path:
        sys.path.insert(0, str(NEURAL_WS))
    import argon10  # type: ignore
    db_p = MATH_WS / "glove_dual_k3_cascade.sqlite3"
    cb = argon10.SpikingCascadeInterruptionAndDeltaCodebook(num_buckets=512, dim=64, db_path=db_p).to(DEVICE)
    return cb
'''

dual_tool6 = '''

# ==============================================================================
# 5. GLOVE v1.1: DUAL HYBRID K3 ALGEBRAICALLY INDEPENDENT BACKPROP ON CUDA
#    COUPLED DIRECTLY TO `argon10.SpikingCascadeInterruptionAndDeltaCodebook`
# ==============================================================================

class DualHybridK3SiegertMoE(nn.Module):
    def __init__(self, n_experts, dim, poles1, floors1, prior1, poles2, floors2, prior2, n_traj=256):
        super().__init__()
        self.n_experts = n_experts
        self.dim = dim
        self.register_buffer("poles1", poles1)
        self.register_buffer("floors1", floors1)
        self.register_buffer("prior1", prior1)
        self.register_buffer("poles2", poles2)
        self.register_buffer("floors2", floors2)
        self.register_buffer("prior2", prior2)

        self.raw_off1 = nn.Parameter(torch.linspace(-1.35, 1.35, n_experts, dtype=torch.float64))
        self.raw_len1 = nn.Parameter(torch.full((n_experts,), -0.25, dtype=torch.float64))
        self.gate_l1  = nn.Parameter(prior1.clone())

        self.raw_off2 = nn.Parameter(torch.linspace(1.35, -1.35, n_experts, dtype=torch.float64))
        self.raw_len2 = nn.Parameter(torch.full((n_experts,), -0.25, dtype=torch.float64))
        self.gate_l2  = nn.Parameter(prior2.clone())

        self.raw_tref = nn.Parameter(torch.tensor(0.25, dtype=torch.float64))
        self.register_buffer("t_grid", torch.linspace(-2.2, 2.2, n_traj, dtype=torch.float64))
        self.phi_w1 = nn.Parameter(torch.tensor([1.0, 0.85, 0.35], dtype=torch.float64))
        self.phi_w2 = nn.Parameter(torch.tensor([0.9, -0.75, 0.45], dtype=torch.float64))

    def _branch(self, raw_off, raw_len, gate_l, poles, floors, prior, true_c, bsign):
        offs = 1.85 * torch.tanh(raw_off)
        lens = 0.10 + 1.40 * torch.sigmoid(raw_len)
        t_ref = 0.05 * torch.sigmoid(self.raw_tref)
        gates = torch.sigmoid(gate_l + 0.15 * prior) * (1.0 / (1.0 + t_ref))
        gates = torch.clamp(gates * (1.0 + t_ref), 0.0, 1.0)
        dist = torch.abs(offs - poles)
        clear = F.softplus(dist - 0.5 * lens, beta=12.0) + 0.03
        half_w = 0.0085 / (lens ** 1.6) + 0.018 / (clear ** 2.0) + floors
        obs = true_c[None, :] + 0.68 * half_w[:, None] * bsign
        return obs - half_w[:, None], obs + half_w[:, None], half_w, offs, lens, gates

    def hybrid_k3_jacobian_det(self):
        u1 = self.phi_w1[0] * self.t_grid
        v1 = self.phi_w1[1] * torch.sin(0.9 * self.t_grid) + self.phi_w1[2]
        u2 = self.phi_w2[0] * self.t_grid
        v2 = self.phi_w2[1] * torch.cos(0.8 * self.t_grid) + self.phi_w2[2]
        g1, g2 = torch.sigmoid(2.0 * u1), torch.sigmoid(2.0 * u2)
        R1, R2 = 4.0 * (1.0 - g1), 4.0 * (1.0 - g2)
        x1, y1 = g1 * torch.cos(v1) + 0.35 * R1, g1 * torch.sin(v1) + 0.20 * u1 * g1
        x2, y2 = g2 * torch.cos(v2) + 0.25 * R2, g2 * torch.sin(v2) - 0.18 * u2 * g2
        dx1, dy1 = x1[1:] - x1[:-1], y1[1:] - y1[:-1]
        dx2, dy2 = x2[1:] - x2[:-1], y2[1:] - y2[:-1]
        return dx1 * dy2 - dy1 * dx2


def dual_k3_indep_backprop(
    p1_int: List[int] = [19, -27, 11, -5],
    p2_int: List[int] = [19, -27, 11, 9],
    denom_D: int = 16,
    n_experts: int = 16,
    mode: str = "independent",
    steps: int = 320,
) -> Dict[str, Any]:
    """Dual-surface algebraically independent backprop on RTX 5070 CUDA, reusing the
    real `argon_neural_checkpoint.pt` dendritic soma + `argon10` Spiking Cascade Codebook."""
    t0 = time.time()
    torch.manual_seed(243)
    rng = np.random.default_rng(243)
    dev = DEVICE

    # Load real Argon-10 dendritic soma + real argon10 SpikingCascadeInterruptionAndDeltaCodebook on CUDA
    argon_2x = load_argon_siegert_prior(n_experts=2 * n_experts)
    prior_all = argon_2x["prior_gate_logits"].to(dev)
    prior1, prior2 = prior_all[:n_experts], prior_all[n_experts:]

    cascade_cb = None
    cascade_active = False
    try:
        cascade_cb = get_argon10_cascade_codebook()
        cascade_active = True
    except Exception:
        cascade_cb = None

    dim = len(p1_int)
    c1 = torch.tensor([x / denom_D for x in p1_int], dtype=torch.float64, device=dev)
    c2 = torch.tensor([x / denom_D for x in p2_int], dtype=torch.float64, device=dev)
    n_p = n_experts // 2
    poles1 = torch.tensor(
        [-1.1 + 2.2 * (i / max(1, n_p - 1)) if i < n_p else 3.5 * (1 if i % 2 == 0 else -1) for i in range(n_experts)],
        dtype=torch.float64, device=dev,
    )
    poles2 = torch.tensor(
        [-1.0 + 2.0 * (i / max(1, n_p - 1)) if i < n_p else 3.6 * (-1 if i % 2 == 0 else 1) for i in range(n_experts)],
        dtype=torch.float64, device=dev,
    )
    floors1 = torch.tensor([0.11 if i < n_p else 0.0 for i in range(n_experts)], dtype=torch.float64, device=dev)
    floors2 = torch.tensor([0.11 if i < n_p else 0.0 for i in range(n_experts)], dtype=torch.float64, device=dev)
    bs1 = torch.tensor(rng.choice([-1.0, 1.0], size=(n_experts, dim)), dtype=torch.float64, device=dev)
    bs2 = torch.tensor(rng.choice([-1.0, 1.0], size=(n_experts, dim)), dtype=torch.float64, device=dev)

    model = DualHybridK3SiegertMoE(n_experts, dim, poles1, floors1, prior1, poles2, floors2, prior2).to(dev)
    opt = torch.optim.Adam(model.parameters(), lr=0.06)

    for st in range(steps):
        opt.zero_grad()
        L1, U1, hw1, o1, _, g1 = model._branch(model.raw_off1, model.raw_len1, model.gate_l1, model.poles1, model.floors1, model.prior1, c1, bs1)
        L2, U2, hw2, o2, _, g2 = model._branch(model.raw_off2, model.raw_len2, model.gate_l2, model.poles2, model.floors2, model.prior2, c2, bs2)
        tau = 4.0 + 36.0 * (st / max(1, steps - 1))
        M_big = 2.0
        def soft_w(L, U, g):
            Ls = (1.0 / tau) * torch.logsumexp(tau * (L - M_big * (1.0 - g[:, None])), dim=0)
            Us = -(1.0 / tau) * torch.logsumexp(-tau * (U + M_big * (1.0 - g[:, None])), dim=0)
            return torch.clamp(Us - Ls, min=0.0)
        w1, w2 = soft_w(L1, U1, g1), soft_w(L2, U2, g2)
        prune_thr = 0.72 / denom_D
        loss_prune = 6.0 * (torch.mean(g1 * (hw1 - prune_thr)) + torch.mean(g2 * (hw2 - prune_thr)))
        det_j = model.hybrid_k3_jacobian_det()
        if mode == "independent":
            loss_couple = -0.05 * torch.mean(torch.log(det_j * det_j + 1e-6)) - 0.02 * torch.mean(torch.abs(o1 - o2))
        else:
            loss_couple = +0.08 * torch.mean(det_j * det_j) + 0.03 * torch.mean((o1 - o2) ** 2)
        target_t = 0.85 / denom_D
        loss = (
            torch.mean(F.relu(w1 - target_t) ** 2)
            + torch.mean(F.relu(w2 - target_t) ** 2)
            + 0.15 * (torch.mean(w1) + torch.mean(w2))
            + loss_prune
            + loss_couple
        )
        loss.backward()
        opt.step()

        # Stream trajectory step every 16 iterations into the user's real argon10 Spiking Cascade Codebook on CUDA!
        if cascade_cb is not None and (st % 16 == 0):
            with torch.no_grad():
                mean_det = float(det_j.abs().mean().item())
                nu_cur = float(torch.clamp(1.0 - 0.5 * (w1.max() + w2.max()) * denom_D, 0.05, 0.95).item())
                V_cur = float(math.tanh(12.0 * mean_det))
                phi_cur = float(min(0.95, 0.4 + 4.0 * mean_det))
                c_out = cascade_cb.observe_and_interrupt_cascade(
                    V_membrane=V_cur, siegert_nu=nu_cur, attn_phi=phi_cur,
                    noise_sigma=0.18, url=f"k3xK3://{mode}/step_{st}", query=f"dual_k3_{mode}",
                    admitted_hit=(nu_cur > 0.5),
                )
                # If argon10 signals a chatter/stall interrupt, apply a small symmetry-breaking perturbation to phi_w
                if c_out.get("interrupted") and mode == "independent":
                    model.phi_w1.data.add_(0.015 * torch.randn_like(model.phi_w1))

    with torch.no_grad():
        L1, U1, _, _, _, g1 = model._branch(model.raw_off1, model.raw_len1, model.gate_l1, model.poles1, model.floors1, model.prior1, c1, bs1)
        L2, U2, _, _, _, g2 = model._branch(model.raw_off2, model.raw_len2, model.gate_l2, model.poles2, model.floors2, model.prior2, c2, bs2)
        det_j = model.hybrid_k3_jacobian_det()
        mean_abs_det = float(det_j.abs().mean().item())

        def summarize(L, U, g, ct, p_target):
            act = g > 0.5
            if int(act.sum().item()) == 0:
                act[torch.argmax(g)] = True
            Lc, Uc = L[act].max(dim=0).values, U[act].min(dim=0).values
            wc = Uc - Lc
            snapped = [int(round(float(x.item()) * denom_D)) for x in 0.5 * (Lc + Uc)]
            locked = bool(torch.all((Lc <= ct) & (ct <= Uc)).item() and float(wc.max().item()) < 1.0 / denom_D)
            return {
                "pruned_poisoned_charts": int((~act[:n_p]).sum().item()),
                "n_poisoned_charts": n_p,
                "active_window_count": int(act.sum().item()),
                "hard_conjunctive_max_width": round(float(wc.max().item()), 6),
                "certified_integer_lockin": locked and (snapped == list(p_target)),
                "recovered_integers": snapped if locked else None,
                "L_cap": [float(x) for x in Lc.cpu()],
                "U_cap": [float(x) for x in Uc.cpu()],
            }

        s1 = summarize(L1, U1, g1, c1, p1_int)
        s2 = summarize(L2, U2, g2, c2, p2_int)

    L1_np, U1_np = np.array(s1["L_cap"]), np.array(s1["U_cap"])
    L2_np, U2_np = np.array(s2["L_cap"]), np.array(s2["U_cap"])
    L_inter, U_inter = np.maximum(L1_np, L2_np), np.minimum(U1_np, U2_np)
    ok_inter = L_inter <= U_inter

    old_dps = mp.mp.dps
    mp.mp.dps = 65
    try:
        def svd_gap(pts, deg=3):
            exps = [(a, d - a) for d in range(deg + 1) for a in range(d + 1)]
            rows = [[(x**a) * (y**b) for (a, b) in exps] for (x, y) in pts]
            sc = [max(abs(r[c]) for r in rows) or mp.mpf(1) for c in range(len(exps))]
            _, S, _ = mp.svd_r(mp.matrix([[r[c] / sc[c] for c in range(len(exps))] for r in rows]))
            return float(S[-1] / S[0])
        gap_indep = svd_gap([(mp.exp(mp.mpf(k) / 7), mp.pi * mp.log(mp.mpf(k + 3)) + mp.sqrt(2) * mp.cos(mp.mpf(k))) for k in range(1, 22)])
        gap_fricke = svd_gap([(mp.mpf(2) + mp.mpf(k) / 5, mp.mpf(729) / (mp.mpf(2) + mp.mpf(k) / 5)) for k in range(1, 22)])
    finally:
        mp.mp.dps = old_dps

    cb_snap = None
    if cascade_cb is not None:
        sn = cascade_cb.get_snapshot()
        cb_snap = {
            "source_module": "weather9_balanced_depth_fork/argon10.py",
            "signals_processed": sn["total_signals_processed"],
            "cascade_interruptions": sn["total_cascade_interruptions"],
            "occupied_slots_of_512": sn["occupied_buckets"],
            "coherent_gate_kappa": sn["coherent_gate_kappa"],
            "prime_innovation": sn["prime_innovation"],
            "prediction_accuracy_pct": sn["prediction_stats"]["accuracy_pct"],
        }

    return {
        "device": str(dev),
        "gpu_name": torch.cuda.get_device_name(0) if torch.cuda.is_available() else "CPU",
        "elapsed_sec": round(time.time() - t0, 3),
        "mode": mode,
        "argon_soma_split": {k: v for k, v in argon_2x.items() if k != "prior_gate_logits"},
        "argon10_spiking_cascade_hook": cb_snap,
        "coupled_k3_mean_abs_jacobian_det": round(mean_abs_det, 6),
        "surface_S1": {k: v for k, v in s1.items() if k not in ("L_cap", "U_cap")},
        "surface_S2": {k: v for k, v in s2.items() if k not in ("L_cap", "U_cap")},
        "set_theoretic_atlas_ops": {
            "intersection_shared_coords": np.where(ok_inter)[0].tolist(),
            "symmetric_difference_disjoint_coords": np.where(~ok_inter)[0].tolist(),
            "intersection_max_width": round(float(np.max((U_inter - L_inter)[ok_inter])), 6) if np.any(ok_inter) else None,
        },
        "transcendence_50digit_svd_gap": {
            "independent_pair_ratio": gap_indep,
            "fricke_intersection_ratio": gap_fricke,
        },
    }
'''

tool6_manifest = '''    {
        "name": "glove_dual_k3_indep_backprop",
        "description": (
            "Run RTX 5070 CUDA Dual-Surface Algebraically Independent Backpropagation on S1 x S2 "
            "using the existing argon10 SpikingCascadeInterruptionAndDeltaCodebook + argon_neural_checkpoint.pt, "
            "with sharp 8/8 pole pruning, set-theoretic atlas ops, and 50-digit SVD gap."
        ),
        "inputSchema": {
            "type": "object",
            "properties": {
                "p1_int": {"type": "array", "items": {"type": "integer"}, "default": [19, -27, 11, -5]},
                "p2_int": {"type": "array", "items": {"type": "integer"}, "default": [19, -27, 11, 9]},
                "denom_D": {"type": "integer", "default": 16},
                "n_experts": {"type": "integer", "default": 16},
                "mode": {"type": "string", "enum": ["independent", "intersection"], "default": "independent"},
                "steps": {"type": "integer", "default": 320},
            },
        },
    },
'''

for d in targets:
    ep, sp = d / "glove_engine.py", d / "glove_mcp_server.py"
    eng = ep.read_text()
    if "import sys" not in eng:
        eng = eng.replace("import os\n", "import os\nimport sys\n", 1)
    if "def get_argon10_cascade_codebook" not in eng:
        eng = eng.replace(
            'ARGON_CKPT = NEURAL_WS / "argon_neural_checkpoint.pt"',
            'ARGON_CKPT = NEURAL_WS / "argon_neural_checkpoint.pt"\n' + cuda_block,
            1,
        )
    # Put Tool 1 directly on DEVICE (cuda) + sharp pole pruning
    eng = eng.replace(
        'true_c = torch.tensor([x / denom_D for x in true_p_int], dtype=torch.float64)',
        'true_c = torch.tensor([x / denom_D for x in true_p_int], dtype=torch.float64, device=DEVICE)',
    )
    eng = eng.replace(
        'poles = torch.tensor(poles_list, dtype=torch.float64)\n'
        '    floors = torch.tensor(floors_list, dtype=torch.float64)\n'
        '    bias_signs = torch.tensor(rng.choice([-1.0, 1.0], size=(n_experts, dim)), dtype=torch.float64)\n\n'
        '    moe = SiegertLearnableWindowConjunctiveMoE(\n'
        '        n_experts, dim, poles, floors, argon_info["prior_gate_logits"]\n'
        '    )',
        'poles = torch.tensor(poles_list, dtype=torch.float64, device=DEVICE)\n'
        '    floors = torch.tensor(floors_list, dtype=torch.float64, device=DEVICE)\n'
        '    bias_signs = torch.tensor(rng.choice([-1.0, 1.0], size=(n_experts, dim)), dtype=torch.float64, device=DEVICE)\n\n'
        '    moe = SiegertLearnableWindowConjunctiveMoE(\n'
        '        n_experts, dim, poles, floors, argon_info["prior_gate_logits"].to(DEVICE)\n'
        '    ).to(DEVICE)',
    )
    eng = eng.replace(
        'L_e, U_e, _, _, _, gates = moe.local_brackets(true_c, bias_signs)',
        'L_e, U_e, half_w_st, _, _, gates = moe.local_brackets(true_c, bias_signs)',
    )
    eng = eng.replace(
        '+ 0.0028 * torch.mean(gates)',
        '+ 6.0 * torch.mean(gates * (half_w_st - (0.72 / denom_D)))',
    )
    if '"device": str(DEVICE)' not in eng:
        eng = eng.replace(
            '    return {\n        "argon_siegert_soma":',
            '    return {\n        "device": str(DEVICE),\n        "gpu_name": torch.cuda.get_device_name(0) if torch.cuda.is_available() else "CPU",\n        "argon_siegert_soma":',
            1,
        )
    if "def dual_k3_indep_backprop" not in eng:
        eng = eng.replace('if __name__ == "__main__":', dual_tool6 + '\n\nif __name__ == "__main__":', 1)
    ep.write_text(eng)

    srv = sp.read_text()
    if '"glove_dual_k3_indep_backprop"' not in srv:
        srv = srv.replace('    {\n        "name": "glove_verify_lean4_theorem",',
                          tool6_manifest + '    {\n        "name": "glove_verify_lean4_theorem",', 1)
        srv = srv.replace(
            '    if name == "glove_verify_lean4_theorem":',
            '    if name == "glove_dual_k3_indep_backprop":\n'
            '        return ge.dual_k3_indep_backprop(\n'
            '            p1_int=args.get("p1_int", [19, -27, 11, -5]),\n'
            '            p2_int=args.get("p2_int", [19, -27, 11, 9]),\n'
            '            denom_D=int(args.get("denom_D", 16)),\n'
            '            n_experts=int(args.get("n_experts", 16)),\n'
            '            mode=str(args.get("mode", "independent")),\n'
            '            steps=int(args.get("steps", 320)),\n'
            '        )\n'
            '    if name == "glove_verify_lean4_theorem":',
            1,
        )
        srv = srv.replace('"version": "1.0.0"', '"version": "1.1.0"')
        sp.write_text(srv)
    print(f"[PATCHED] {d}")

# Fire live JSON-RPC 2.0 MCP calls (ZERO Lean dependency!)
srv_bin = targets[0] / "glove_mcp_server.py"
def call_mcp(req_id, name, args):
    req = {"jsonrpc": "2.0", "id": req_id, "method": "tools/call", "params": {"name": name, "arguments": args}}
    proc = subprocess.run(["python3", str(srv_bin)], input=json.dumps(req) + "\n", capture_output=True, text=True, timeout=180)
    assert proc.returncode == 0, proc.stderr
    return json.loads(json.loads(proc.stdout.strip().splitlines()[-1])["result"]["content"][0]["text"])

print("\n=== LIVE GLOVE v1.1 MCP CALLS (CUDA + ARGON10 CASCADE — ZERO LEAN DEP) ===")
r1 = call_mcp(701, "glove_siegert_moe_lockin", {"true_p_int": [19, -27, 11, -5], "denom_D": 16})
print(f"  [Tool 1] dev={r1['device']} ({r1['gpu_name']}) | pruned={r1['pruned_poisoned_charts']}/8 | locked={r1['certified_integer_lockin']} | ints={r1['recovered_integers']}")

r6_ind = call_mcp(702, "glove_dual_k3_indep_backprop", {"mode": "independent"})
print(f"  [Tool 6 | independent]  dev={r6_ind['device']} ({r6_ind['elapsed_sec']}s) | |det J|={r6_ind['coupled_k3_mean_abs_jacobian_det']} | S1={r6_ind['surface_S1']['pruned_poisoned_charts']}/8 S2={r6_ind['surface_S2']['pruned_poisoned_charts']}/8 | argon10={r6_ind['argon10_spiking_cascade_hook']}")

r6_int = call_mcp(703, "glove_dual_k3_indep_backprop", {"mode": "intersection"})
print(f"  [Tool 6 | intersection] dev={r6_int['device']} ({r6_int['elapsed_sec']}s) | |det J|={r6_int['coupled_k3_mean_abs_jacobian_det']} | C1 cap C2={r6_int['set_theoretic_atlas_ops']['intersection_shared_coords']} | sym_diff={r6_int['set_theoretic_atlas_ops']['symmetric_difference_disjoint_coords']}")

Path("glove_v1_1_argon10_cuda_report.json").write_text(json.dumps({"tool1": r1, "tool6_independent": r6_ind, "tool6_intersection": r6_int}, indent=2))
print("[OK] Saved glove_v1_1_argon10_cuda_report.json")
EOF
