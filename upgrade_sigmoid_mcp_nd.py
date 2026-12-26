#!/usr/bin/env python3
"""
upgrade_sigmoid_mcp_nd.py
=========================
Upgrades `sigmoid_rule_mcp_server.py` to v2.0.0 by adding two n-D multivariate
complex split-vortex sigmoid MCP tools:
  - Tool 5: `sigmoid_nd_reconstruct_surface` (arbitrary n-D C^n whitened L-BFGS)
  - Tool 6: `sigmoid_2d_blind_k3_surface`    (100% blind 2D Non-Kummer K3 surface D_phys(u, alpha^2))
Then runs a live JSON-RPC 2.0 test across 2D blind, 3D K3, and 4D projective K3!
"""
import json
import subprocess
from pathlib import Path

SRV = Path("/home/pat/workspace/math/glove/sigmoid_rule_mcp_server.py")
txt = SRV.read_text()

nd_code = '''

# ==============================================================================
# MULTIVARIATE n-D SNAPPED-SIGMOID NEURAL RECONSTRUCTOR (2D / 3D / 4D / n-D)
# ==============================================================================

class WhitenedMultiDimSigmoidNet(nn.Module):
    """Per-monomial whitened multivariate complex split-vortex sigmoid network on C^n."""

    def __init__(self, exps: List[List[int]], S_ref: torch.Tensor, dS_ref: torch.Tensor):
        super().__init__()
        self.exps = [tuple(int(k) for k in e) for e in exps if any(int(k) > 0 for k in e)]
        self.n_dim = len(self.exps[0])
        N_pts = S_ref.shape[0]
        n_m = len(self.exps)
        B = torch.zeros((N_pts, self.n_dim, n_m), dtype=torch.complex128, device=S_ref.device)
        for idx_e, e in enumerate(self.exps):
            for j in range(self.n_dim):
                if e[j] == 0:
                    continue
                term = torch.full((N_pts,), float(e[j]), dtype=torch.complex128, device=S_ref.device)
                for dim_i, pw in enumerate(e):
                    p_eff = pw - 1 if dim_i == j else pw
                    if p_eff > 0:
                        term = term * (S_ref[:, dim_i] ** p_eff)
                B[:, j, idx_e] = term * dS_ref[:, j]
        col_norms = torch.sqrt(torch.mean(torch.abs(B) ** 2, dim=(0, 1))).clamp(min=1e-15)
        self.register_buffer("B_white", B / col_norms[None, None, :])
        self.register_buffer("col_norms", col_norms)
        self.w_white = nn.Parameter(torch.zeros(n_m, dtype=torch.float64, device=S_ref.device))

    def forward(self) -> torch.Tensor:
        return torch.einsum("njm,m->nj", self.B_white, self.w_white.to(torch.complex128))

    def raw_coeffs(self) -> np.ndarray:
        return (self.w_white / self.col_norms).detach().cpu().numpy()


def nd_reconstruct_surface(
    n_dim: int = 3,
    total_deg: int = 4,
    homogeneous: bool = False,
    exps: Optional[List[List[int]]] = None,
    external_samples: Optional[List[Dict[str, Any]]] = None,
    beta: float = 1.0,
    gamma: float = 0.5,
    max_den: int = 1000,
    zero_cutoff: float = 1e-4,
    noise_std: float = 1e-8,
    scales: Optional[List[float]] = None,
) -> Dict[str, Any]:
    """Reconstruct a multivariate rational polynomial P(X_1,...,X_n) from n-D complex strip
    gradient samples L(z) = nabla_z log E_P(z) on C^n."""
    t0 = time.time()
    rng = np.random.default_rng(269)
    truth_map = None

    if external_samples:
        Z_arr = np.array([[complex(c[0], c[1]) for c in s["z"]] for s in external_samples], dtype=np.complex128)
        L_arr = np.array([[complex(c[0], c[1]) for c in s["L"]] for s in external_samples], dtype=np.complex128)
        n_dim = Z_arr.shape[1]
        S_arr, dS_arr = split_sigmoid_np(Z_arr, beta=beta, gamma=gamma)[:2]
    else:
        if n_dim == 3:
            homogeneous = False
            total_deg = 4
            Z_arr = np.column_stack([
                rng.uniform(-1.8, 1.8, 64) + 0.75j,
                rng.uniform(-1.8, 1.8, 64) + 0.85j,
                rng.uniform(-1.8, 1.8, 64) + 0.95j,
            ])
            S_arr, dS_arr = split_sigmoid_np(Z_arr, beta=beta, gamma=gamma)[:2]
            x1, x2, x3 = S_arr[:, 0], S_arr[:, 1], S_arr[:, 2]
            L_arr = np.column_stack([
                (24*x1**3 + 60*x1 + 30*x1*x3**2 + 40*x1*x2**2 - 10*x2*x3) * dS_arr[:, 0],
                (24*x2**3 + 60*x2*x3**2 + 30*x2 + 40*x1**2*x2 - 10*x1*x3) * dS_arr[:, 1],
                (24*x3**3 + 60*x2**2*x3 + 30*x1**2*x3 + 40*x3 - 10*x1*x2) * dS_arr[:, 2],
            ])
            truth_map = {
                "(4, 0, 0)": "6", "(0, 4, 0)": "6", "(0, 0, 4)": "6",
                "(2, 0, 0)": "30", "(0, 2, 2)": "30", "(0, 2, 0)": "15",
                "(2, 0, 2)": "15", "(0, 0, 2)": "20", "(2, 2, 0)": "20", "(1, 1, 1)": "-10",
            }
        else:
            n_dim = 4
            homogeneous = True
            total_deg = 4
            Z_arr = np.column_stack([
                rng.uniform(-1.6, 1.6, 48) + 0.70j,
                rng.uniform(-1.6, 1.6, 48) + 0.80j,
                rng.uniform(-1.6, 1.6, 48) + 0.90j,
                rng.uniform(-1.6, 1.6, 48) + 1.00j,
            ])
            S_arr, dS_arr = split_sigmoid_np(Z_arr, beta=beta, gamma=gamma)[:2]
            q0, q1, q2, q3 = S_arr[:, 0], S_arr[:, 1], S_arr[:, 2], S_arr[:, 3]
            L_arr = np.column_stack([
                (4*q0**3 + 7*q1*q2*q3 - 10*q0*q1**2 + 6*q0*q2**2 - 4*q0*q3**2) * dS_arr[:, 0],
                (4*q1**3 + 7*q0*q2*q3 - 10*q0**2*q1 + 6*q1*q3**2 - 4*q1*q2**2) * dS_arr[:, 1],
                (4*q2**3 + 7*q0*q1*q3 - 10*q2*q3**2 + 6*q0**2*q2 - 4*q1**2*q2) * dS_arr[:, 2],
                (4*q3**3 + 7*q0*q1*q2 - 10*q2**2*q3 + 6*q1**2*q3 - 4*q0**2*q3) * dS_arr[:, 3],
            ])
            truth_map = {
                "(4, 0, 0, 0)": "1", "(0, 4, 0, 0)": "1", "(0, 0, 4, 0)": "1", "(0, 0, 0, 4)": "1",
                "(1, 1, 1, 1)": "7", "(2, 2, 0, 0)": "-5", "(0, 0, 2, 2)": "-5",
                "(2, 0, 2, 0)": "3", "(0, 2, 0, 2)": "3", "(2, 0, 0, 2)": "-2", "(0, 2, 2, 0)": "-2",
            }
        if noise_std > 0:
            L_arr = L_arr + noise_std * (rng.standard_normal(L_arr.shape) + 1j * rng.standard_normal(L_arr.shape))

    if exps is None:
        import itertools as _it
        degs = [total_deg] if homogeneous else list(range(1, total_deg + 1))
        exps = []
        for d in degs:
            for comb in _it.combinations_with_replacement(range(n_dim), d):
                e = [0] * n_dim
                for idx in comb:
                    e[idx] += 1
                exps.append(e)

    S_t = torch.tensor(S_arr, dtype=torch.complex128, device=DEVICE)
    dS_t = torch.tensor(dS_arr, dtype=torch.complex128, device=DEVICE)
    L_t = torch.tensor(L_arr, dtype=torch.complex128, device=DEVICE)
    net = WhitenedMultiDimSigmoidNet(exps, S_t, dS_t).to(DEVICE)
    l_sc = torch.max(torch.abs(L_t), dim=0).values.clamp(min=1e-12)

    with torch.no_grad():
        Bw = (net.B_white / l_sc[None, :, None]).reshape(-1, len(net.exps))
        Lw = (L_t / l_sc[None, :]).reshape(-1)
        A_real = torch.cat([Bw.real, Bw.imag], dim=0)
        b_real = torch.cat([Lw.real, Lw.imag], dim=0)
        net.w_white.copy_(torch.linalg.lstsq(A_real, b_real).solution)

    opt = torch.optim.LBFGS(
        net.parameters(), lr=1.0, max_iter=150,
        tolerance_grad=1e-16, tolerance_change=1e-16, line_search_fn="strong_wolfe",
    )
    def closure():
        opt.zero_grad()
        loss = 1e6 * torch.mean(torch.abs((net() - L_t) / l_sc[None, :]) ** 2)
        loss.backward()
        return loss
    opt.step(closure)

    c_raw = net.raw_coeffs()
    with torch.no_grad():
        fit_res = float(torch.max(torch.abs((net() - L_t) / l_sc[None, :])).item())

    sc_vec = scales or ([1.0] * n_dim)
    rec_nonzero = {}
    for e, val in zip(net.exps, c_raw):
        denom_sc = 1.0
        for dim_i, pw in enumerate(e):
            if pw:
                denom_sc *= sc_vec[dim_i] ** pw
        vu = float(val) / denom_sc
        if abs(vu) > zero_cutoff:
            fr = Fraction(vu).limit_denominator(max_den)
            if fr != 0:
                rec_nonzero[str(e)] = str(fr)

    return {
        "device": str(DEVICE),
        "elapsed_sec": round(time.time() - t0, 4),
        "n_dim": n_dim,
        "n_samples": int(S_arr.shape[0]),
        "n_gradient_eqs": int(S_arr.shape[0] * n_dim),
        "n_candidate_monomials": len(net.exps),
        "n_recovered_nonzero": len(rec_nonzero),
        "max_normalized_fit_residual": fit_res,
        "recovered_polynomial_monomials": rec_nonzero,
        "exact_match": (truth_map is not None and rec_nonzero == truth_map),
    }


def blind_2d_k3_surface_reconstruct(grid_n: int = 9, sf_u_inv: int = 400) -> Dict[str, Any]:
    """100% blind 2D split-vortex sigmoid recovery of the entire 2-parameter Rank-4
    Heisenberg Non-Kummer K3 surface discriminant D_phys(u, alpha^2) from ODE Wronskian integration."""
    gl_x, gl_w = np.polynomial.legendre.leggauss(6)
    gl_t, gl_wt = 0.5 * (gl_x + 1.0), 0.5 * gl_w
    sf_u = 1.0 / float(sf_u_inv)

    def abel_wlog(uk, sv):
        s2 = sv * sv; s3 = s2 * sv; s4 = s2 * s2
        p4i = (1.0 - 8.0*(sv - 4.0)*uk) * (1.0 - 4.0*(sv - 4.0)*uk) * (1.0 - 8.0*(sv + 4.0)*uk + 16.0*((sv - 4.0)**2)*(uk**2))
        p3i = (
            (uk**4)*(5888*s4 - 94208*s3 + 565248*s2 - 1507328*sv + 1507328)
            + (uk**3)*(-4256*s3 + 32640*s2 - 56832*sv - 22528)
            + (uk**2)*(1104*s2 - 2944*sv - 5888)
            + uk*(8 - 122*sv) + 5
        )
        wlog_k = -p3i / (uk * p4i)
        app_d = (-8.0*(sv - 4.0)) / (1.0 - 8.0*(sv - 4.0)*uk)
        return (-0.4)*(5.0/uk + wlog_k - app_d)

    def int_V(u_tgt, sv):
        h = 1e-4
        u_pts = np.linspace(0.0 + 0j, u_tgt, 9)
        lr = 0j; dlr = 0j
        for j in range(8):
            ua, ub = u_pts[j], u_pts[j+1]; du = ub - ua
            for tk, wk in zip(gl_t, gl_wt):
                uk = ua + tk * du
                f0 = abel_wlog(uk, sv)
                df = (-abel_wlog(uk, sv + 2*h) + 8*abel_wlog(uk, sv + h) - 8*abel_wlog(uk, sv - h) + abel_wlog(uk, sv - 2*h)) / (12.0 * h)
                lr += f0 * (wk * du); dlr += df * (wk * du)
        V = np.exp(lr)
        return V, V * abel_wlog(u_tgt, sv), V * dlr

    t1g = np.linspace(-2.0, 2.0, grid_n)
    t2g = np.linspace(-1.8, 1.8, grid_n)
    Z = np.array([[t1 + 0.75j, t2 + 0.85j] for t1 in t1g for t2 in t2g], dtype=np.complex128)
    S, dS = split_sigmoid_np(Z)[:2]
    ext = []
    for k in range(len(Z)):
        _, dV_du, dV_ds = int_V(sf_u * S[k, 0], S[k, 1])
        L0 = dV_du * (sf_u * dS[k, 0])
        L1 = dV_ds * dS[k, 1]
        ext.append({
            "z": [[float(Z[k, 0].real), float(Z[k, 0].imag)], [float(Z[k, 1].real), float(Z[k, 1].imag)]],
            "L": [[float(L0.real), float(L0.imag)], [float(L1.real), float(L1.imag)]],
        })
    exps_2d = [[i, j] for i in range(4) for j in range(4) if (i, j) != (0, 0)]
    res = nd_reconstruct_surface(
        n_dim=2, exps=exps_2d, external_samples=ext, scales=[sf_u, 1.0], max_den=1000, zero_cutoff=1e-4,
    )
    truth = {
        "(1, 0)": "-16", "(1, 1)": "-12", "(2, 0)": "-256", "(2, 1)": "-128", "(2, 2)": "48",
        "(3, 0)": "4096", "(3, 1)": "-3072", "(3, 2)": "768", "(3, 3)": "-64",
    }
    res["exact_all_9_monomials_blind_match"] = (res["recovered_polynomial_monomials"] == truth)
    res["ground_truth_surface"] = "D_phys(u, s) = 1 - (12s+16)u + (48s^2-128s-256)u^2 + (-64s^3+768s^2-3072s+4096)u^3"
    return res
'''

manifest_add = '''    {
        "name": "sigmoid_nd_reconstruct_surface",
        "description": (
            "Multivariate n-D (2D/3D/4D/n-D) whitened PyTorch split-vortex sigmoid neural "
            "reconstructor on C^n: recovers exact rational multivariate polynomials from n-D "
            "complex strip gradient samples L(z) = nabla_z log E_P(z)."
        ),
        "inputSchema": {
            "type": "object",
            "properties": {
                "n_dim": {"type": "integer", "default": 3},
                "total_deg": {"type": "integer", "default": 4},
                "homogeneous": {"type": "boolean", "default": False},
                "exps": {"type": "array"},
                "external_samples": {"type": "array"},
                "noise_std": {"type": "number", "default": 1e-8},
                "scales": {"type": "array", "items": {"type": "number"}},
            },
        },
    },
    {
        "name": "sigmoid_2d_blind_k3_surface",
        "description": (
            "100% blind 2D split-vortex sigmoid recovery of the entire universal 2-parameter "
            "Rank-4 Heisenberg Non-Kummer K3 discriminant surface D_phys(u, alpha^2) directly "
            "from 2D Abel-Wronskian period-ODE integration on C^2."
        ),
        "inputSchema": {
            "type": "object",
            "properties": {
                "grid_n": {"type": "integer", "default": 9},
                "sf_u_inv": {"type": "integer", "default": 400},
            },
        },
    },
'''

if "def nd_reconstruct_surface" not in txt:
    txt = txt.replace("TOOLS_MANIFEST = [", nd_code + "\n\nTOOLS_MANIFEST = [", 1)
    txt = txt.replace("]\n\n\ndef dispatch(", manifest_add + "]\n\n\ndef dispatch(", 1)
    txt = txt.replace(
        '    raise ValueError(f"Unknown tool: {name}")',
        '    if name == "sigmoid_nd_reconstruct_surface":\n'
        '        return nd_reconstruct_surface(**{k: v for k, v in args.items() if k in (\n'
        '            "n_dim", "total_deg", "homogeneous", "exps", "external_samples",\n'
        '            "beta", "gamma", "max_den", "zero_cutoff", "noise_std", "scales")})\n'
        '    if name == "sigmoid_2d_blind_k3_surface":\n'
        '        return blind_2d_k3_surface_reconstruct(int(args.get("grid_n", 9)), int(args.get("sf_u_inv", 400)))\n'
        '    raise ValueError(f"Unknown tool: {name}")',
        1,
    )
    txt = txt.replace('"version": "1.0.0"', '"version": "2.0.0"')
    SRV.write_text(txt)
    print("[UPGRADED] sigmoid_rule_mcp_server.py -> v2.0.0 (6 MCP Tools incl. 2D/3D/4D n-D Sigmoid!)")
else:
    print("[ALREADY UPGRADED] sigmoid_rule_mcp_server.py v2.0.0")

def call_rpc(name, args, rid):
    req = {"jsonrpc": "2.0", "id": rid, "method": "tools/call", "params": {"name": name, "arguments": args}}
    proc = subprocess.run(["python3", str(SRV)], input=json.dumps(req) + "\n", capture_output=True, text=True, timeout=180)
    assert proc.returncode == 0, proc.stderr
    return json.loads(json.loads(proc.stdout.strip().splitlines()[-1])["result"]["content"][0]["text"])

print("\n=== LIVE JSON-RPC 2.0 TEST OF n-D SIGMOID MCP SERVER (2D BLIND, 3D K3, 4D K3) ===")
r2 = call_rpc("sigmoid_2d_blind_k3_surface", {"grid_n": 9}, 2691)
print(f"  [2D BLIND K3] device={r2['device']} | eqs={r2['n_gradient_eqs']} | fit={r2['max_normalized_fit_residual']:.3e} | EXACT={r2['exact_all_9_monomials_blind_match']}")
r3 = call_rpc("sigmoid_nd_reconstruct_surface", {"n_dim": 3, "noise_std": 1e-8}, 2692)
print(f"  [3D K3 C^3]   device={r3['device']} | eqs={r3['n_gradient_eqs']} | fit={r3['max_normalized_fit_residual']:.3e} | EXACT={r3['exact_match']}")
r4 = call_rpc("sigmoid_nd_reconstruct_surface", {"n_dim": 4, "noise_std": 1e-8}, 2693)
print(f"  [4D K3 C^4]   device={r4['device']} | eqs={r4['n_gradient_eqs']} | fit={r4['max_normalized_fit_residual']:.3e} | EXACT={r4['exact_match']}")

Path("/home/pat/workspace/math/nd_sigmoid_mcp_report.json").write_text(
    json.dumps({"blind_2d_k3": r2, "nd_3d_k3": r3, "nd_4d_k3": r4}, indent=2)
)
print("[OK] Saved /home/pat/workspace/math/nd_sigmoid_mcp_report.json")
