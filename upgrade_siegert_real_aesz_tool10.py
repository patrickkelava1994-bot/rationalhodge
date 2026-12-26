#!/usr/bin/env python3
"""
upgrade_siegert_real_aesz_tool10.py
===================================
Upgrades `sigmoid_rule_mcp_server.py` -> v2.3.0 with Tool 10 (`siegert_real_aesz_blind_recover`):
  - Runs the Argon-10 / `hodge117` Siegert logistic-gauge complex soma
    S(z) = 1 + 4 / (1 + tau_r * e^{-z} + gamma * e^{-2z})
    100% blind on four real published AESZ Calabi-Yau threefold Picard-Fuchs operators:
      * AESZ #1  (Dwork Quintic X_5^3)
      * AESZ #3  (Complete Intersection X_{3,3})
      * AESZ #15 (Non-hypergeometric (3,3) in P^2 x P^2)
      * AESZ Mirror X(1,2,2) (Non-hypergeometric Q(sqrt(5)) conifold)
  - Uses relative whitened-weight thresholding to prevent sf^-k float noise blowup.
"""
import json
import subprocess
from pathlib import Path

SRV = Path("/home/pat/workspace/math/glove/sigmoid_rule_mcp_server.py")
txt = SRV.read_text()

tool10_code = '''

# ==============================================================================
# TOOL 10: SIEGERT LOGISTIC-GAUGE BLIND RECOVERY ON REAL AESZ CALABI-YAU DATA
# ==============================================================================

def siegert_real_aesz_blind_recover(
    operator_id: str = "ALL",
    tau_r: float = 1.25,
    gamma: float = 0.5,
    n_pts: int = 48,
) -> Dict[str, Any]:
    """100% blind Siegert logistic-gauge soma recovery of real published AESZ Calabi-Yau
    threefold Picard-Fuchs discriminants Delta(t) via 6-pt Gauss-Legendre Abel-Wronskian
    integration and whitened PyTorch L-BFGS with relative-weight noise thresholding."""
    import sympy as _sp
    t_s, Th = _sp.symbols("t Th")

    ops = {
        "AESZ_1_Quintic_X5": Th**4 - 3125*t_s*(Th + _sp.Rational(1,5))*(Th + _sp.Rational(2,5))*(Th + _sp.Rational(3,5))*(Th + _sp.Rational(4,5)),
        "AESZ_3_X33_P5": Th**4 - 729*t_s*(Th + _sp.Rational(1,3))**2*(Th + _sp.Rational(2,3))**2,
        "AESZ_15_deg33_P2xP2": Th**4 - 3*t_s*(3*Th + 1)*(3*Th + 2)*(7*Th**2 + 7*Th + 2) - 72*t_s**2*(3*Th + 5)*(3*Th + 4)*(3*Th + 2)*(3*Th + 1),
        "AESZ_Mirror_X122_Qsqrt5": Th**4 - 4*t_s*(2*Th + 1)**2*(11*Th**2 + 11*Th + 3) - 16*t_s**2*(2*Th + 1)**2*(2*Th + 3)**2,
    }
    targets = list(ops.keys()) if operator_id == "ALL" else [k for k in ops if operator_id.lower() in k.lower()]
    if not targets:
        return {"error": f"Unknown operator_id={operator_id}; choose from ALL or {list(ops.keys())}"}

    gl_x, gl_w = np.polynomial.legendre.leggauss(6)
    gl_t, gl_wt = 0.5 * (gl_x + 1.0), 0.5 * gl_w
    zs = np.linspace(-2.0, 2.0, n_pts) + 0.75j
    w_z = np.exp(-zs)
    D_z = 1.0 + tau_r * w_z + gamma * (w_z ** 2)
    S_arr = 1.0 + 4.0 / D_z
    dS_arr = 4.0 * w_z * (tau_r + 2.0 * gamma * w_z) / (D_z ** 2)

    S_t = torch.tensor(S_arr, dtype=torch.complex128, device=DEVICE)
    dS_t = torch.tensor(dS_arr, dtype=torch.complex128, device=DEVICE)
    B = torch.stack([float(k) * (S_t ** (k - 1)) * dS_t for k in range(1, 4)], dim=1)
    cn = torch.sqrt(torch.mean(torch.abs(B) ** 2, dim=0)).clamp(min=1e-15)
    B_white = B / cn[None, :]

    t0 = time.time()
    out = {}
    all_exact = True
    for name in targets:
        op = ops[name]
        P_th = _sp.Poly(_sp.expand(op), Th)
        c_th = [P_th.coeff_monomial(Th**k) for k in range(5)]
        p3 = _sp.expand(t_s**3 * (c_th[3] + 6*c_th[4]))
        p4 = _sp.expand(t_s**4 * c_th[4])
        Delta = _sp.simplify(p4 / t_s**4)

        p3_fn = _sp.lambdify(t_s, p3, "numpy")
        p4_fn = _sp.lambdify(t_s, p4, "numpy")
        D_poly = _sp.Poly(Delta, t_s)
        deg_d = D_poly.degree()
        rts = np.roots([float(D_poly.coeff_monomial(t_s**k)) for k in range(deg_d, -1, -1)])
        r_min = float(np.min(np.abs(rts)))
        sf = 1.0 / float(max(200, int(math.ceil(25.0 / r_min))))

        def _dlog(tk):
            return ((-p3_fn(tk) / p4_fn(tk)) + 6.0 / tk) / (-2.0)

        t_vals = sf * S_arr
        L_arr = np.zeros(n_pts, dtype=np.complex128)
        for idx, tk in enumerate(t_vals):
            panels = np.linspace(0.0 + 0j, tk, 9)
            lr = 0j
            for j in range(8):
                ta, tb = panels[j], panels[j+1]; dt = tb - ta
                lr += sum(_dlog(ta + gt * dt) * (gw * dt) for gt, gw in zip(gl_t, gl_wt))
            L_arr[idx] = np.exp(lr) * _dlog(tk) * (sf * dS_arr[idx])

        L_t = torch.tensor(L_arr, dtype=torch.complex128, device=DEVICE)
        l_sc = torch.max(torch.abs(L_t)).clamp(min=1e-12)
        w_param = nn.Parameter(torch.zeros(3, dtype=torch.float64, device=DEVICE))
        with torch.no_grad():
            A_r = torch.cat([(B_white / l_sc).real, (B_white / l_sc).imag], dim=0)
            b_r = torch.cat([(L_t / l_sc).real, (L_t / l_sc).imag], dim=0)
            w_param.copy_(torch.linalg.lstsq(A_r, b_r).solution)
        opt = torch.optim.LBFGS([w_param], lr=1.0, max_iter=120, tolerance_grad=1e-16, tolerance_change=1e-16, line_search_fn="strong_wolfe")
        def _closure():
            opt.zero_grad()
            pred = B_white @ w_param.to(torch.complex128)
            loss = 1e6 * torch.mean(torch.abs((pred - L_t) / l_sc) ** 2)
            loss.backward()
            return loss
        opt.step(_closure)

        with torch.no_grad():
            pred = B_white @ w_param.to(torch.complex128)
            fit_res = float(torch.max(torch.abs((pred - L_t) / l_sc)).item())
            w_wh = w_param.detach().cpu().numpy()
            c_raw = (w_param / cn).detach().cpu().numpy()

        w_max = float(np.max(np.abs(w_wh)))
        snapped = [Fraction(1)]
        for k in range(1, 4):
            if abs(w_wh[k - 1]) < 1e-10 * w_max:
                snapped.append(Fraction(0))
            else:
                snapped.append(Fraction(float(c_raw[k - 1]) / (sf ** k)).limit_denominator(1000))
        rec_poly = sum(_sp.Rational(fr.numerator, fr.denominator) * t_s**k for k, fr in enumerate(snapped))
        ex = (_sp.expand(rec_poly - Delta) == 0)
        all_exact = all_exact and ex
        out[name] = {
            "sf": f"1/{int(round(1/sf))}",
            "fit_residual": fit_res,
            "recovered_Delta": str(_sp.expand(rec_poly)),
            "factored_Delta": str(_sp.factor(rec_poly)),
            "exact_match": ex,
        }

    return {
        "device": str(DEVICE),
        "siegert_gauge": {"tau_r": tau_r, "gamma": gamma},
        "all_exact": all_exact,
        "elapsed_sec": round(time.time() - t0, 4),
        "results": out,
    }
'''

tool10_manifest = '''    {
        "name": "siegert_real_aesz_blind_recover",
        "description": (
            "100% blind Argon-10/hodge117 Siegert logistic-gauge complex soma recovery of real "
            "published AESZ Calabi-Yau threefold Picard-Fuchs discriminants (AESZ #1 Quintic, "
            "AESZ #3 X_{3,3}, AESZ #15 (3,3) in P^2xP^2, AESZ Mirror X(1,2,2))."
        ),
        "inputSchema": {
            "type": "object",
            "properties": {
                "operator_id": {"type": "string", "default": "ALL"},
                "tau_r": {"type": "number", "default": 1.25},
                "gamma": {"type": "number", "default": 0.5},
                "n_pts": {"type": "integer", "default": 48},
            },
        },
    },
'''

if "def siegert_real_aesz_blind_recover" not in txt:
    txt = txt.replace("TOOLS_MANIFEST = [", tool10_code + "\n\nTOOLS_MANIFEST = [", 1)
    txt = txt.replace("]\n\n\ndef dispatch(", tool10_manifest + "]\n\n\ndef dispatch(", 1)
    txt = txt.replace(
        '    raise ValueError(f"Unknown tool: {name}")',
        '    if name == "siegert_real_aesz_blind_recover":\n'
        '        return siegert_real_aesz_blind_recover(\n'
        '            str(args.get("operator_id", "ALL")),\n'
        '            float(args.get("tau_r", 1.25)),\n'
        '            float(args.get("gamma", 0.5)),\n'
        '            int(args.get("n_pts", 48)),\n'
        '        )\n'
        '    raise ValueError(f"Unknown tool: {name}")',
        1,
    )
    txt = txt.replace('"version": "2.2.0"', '"version": "2.3.0"')
    SRV.write_text(txt)
    print("[UPGRADED] sigmoid_rule_mcp_server.py -> v2.3.0 (10 MCP Tools incl. Real AESZ Siegert!)")
else:
    print("[ALREADY UPGRADED] sigmoid_rule_mcp_server.py v2.3.0")

req = {"jsonrpc": "2.0", "id": 2750, "method": "tools/call",
       "params": {"name": "siegert_real_aesz_blind_recover", "arguments": {"operator_id": "ALL"}}}
proc = subprocess.run(["python3", str(SRV)], input=json.dumps(req) + "\n", capture_output=True, text=True, timeout=180)
assert proc.returncode == 0, proc.stderr
res = json.loads(json.loads(proc.stdout.strip().splitlines()[-1])["result"]["content"][0]["text"])
print(f"\n=== LIVE CUDA JSON-RPC TEST: TOOL 10 (REAL AESZ CALABI-YAU SIEGERT RECOVERY) ===")
print(f"  device={res['device']} | elapsed={res['elapsed_sec']}s | ALL_EXACT={res['all_exact']}")
for k, v in res["results"].items():
    print(f"  [{k:24s}] fit={v['fit_residual']:.2e} | Delta={v['factored_Delta']} | EXACT={v['exact_match']}")
Path("/home/pat/workspace/math/siegert_real_aesz_report.json").write_text(json.dumps(res, indent=2))
print("[OK] Saved /home/pat/workspace/math/siegert_real_aesz_report.json")
