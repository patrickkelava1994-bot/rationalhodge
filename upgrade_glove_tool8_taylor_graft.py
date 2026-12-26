#!/usr/bin/env python3
"""
upgrade_glove_tool8_taylor_graft.py
===================================
Upgrades GLOVE MCP Server to v1.4.0 by registering Tool 8:
  `glove_taylor_transcendence_graft_reconstruct`
Supports:
  - mode='graft_strip': Reconstructs P(x, y_obs, g_trans) = 0 from truncated Taylor series,
    validates out-of-order tail, and strips the transcendence graft.
  - mode='picard_fuchs_dfinite': Recovers exact global Picard-Fuchs ODE L(u, theta) = 0
    and exact singular discriminant Delta(u) from pure Taylor coefficients of transcendental
    Non-Kummer K3 periods (mod-p nullspace + exact rational reconstruction + full tail proof).
"""
import json
import subprocess
from pathlib import Path

targets = [
    d for d in [Path("/home/pat/workspace/math/glove"), Path("/home/pat/workspace/math")]
    if (d / "glove_engine.py").exists() and (d / "glove_mcp_server.py").exists()
]
assert targets, "glove_engine.py + glove_mcp_server.py not found"

tool8_engine = '''

# ==============================================================================
# 7. GLOVE v1.4: TAYLOR + TRANSCENDENCE-GRAFT & D-FINITE PICARD-FUCHS (TOOL 8)
# ==============================================================================

def _nullspace_mod_p(rows: List[List[int]], p: int) -> List[List[int]]:
    m, n = len(rows), len(rows[0])
    A = [[x % p for x in r] for r in rows]
    piv_cols = []
    r = 0
    for c in range(n):
        piv = next((i for i in range(r, m) if A[i][c] != 0), None)
        if piv is None:
            continue
        A[r], A[piv] = A[piv], A[r]
        inv = pow(A[r][c], p - 2, p)
        A[r] = [(x * inv) % p for x in A[r]]
        for i in range(m):
            if i != r and A[i][c] != 0:
                f = A[i][c]
                A[i] = [(A[i][j] - f * A[r][j]) % p for j in range(n)]
        piv_cols.append(c)
        r += 1
    free_cols = [c for c in range(n) if c not in piv_cols]
    basis = []
    for fc in free_cols:
        v = [0] * n
        v[fc] = 1
        for i, pc in enumerate(piv_cols):
            v[pc] = (-A[i][fc]) % p
        basis.append(v)
    return basis


def _rat_recon_mod_p(a: int, p: int) -> Optional[Fraction]:
    r0, r1 = p, a % p
    t0, t1 = 0, 1
    bound = int(math.isqrt(p // 2))
    while r1 > bound:
        q = r0 // r1
        r0, r1 = r1, r0 - q * r1
        t0, t1 = t1, t0 - q * t1
    if abs(t1) <= bound and t1 != 0:
        if t1 < 0:
            r1, t1 = -r1, -t1
        return Fraction(r1, t1)
    return None


def taylor_transcendence_graft_reconstruct(
    mode: str = "picard_fuchs_dfinite",
    taylor_coeffs: Optional[List[str]] = None,
    graft_coeffs: Optional[List[str]] = None,
    max_order: int = 4,
    max_deg_u: int = 4,
    deg_x: int = 1,
    deg_yg: int = 2,
) -> Dict[str, Any]:
    """Tool 8: Reconstruct exact global algebraic polynomials through a transcendence graft
    (`mode='graft_strip'`) OR exact global Picard-Fuchs differential operators + discriminants
    from pure truncated Taylor series of Non-Kummer K3 periods (`mode='picard_fuchs_dfinite'`)."""
    if mode == "picard_fuchs_dfinite":
        if taylor_coeffs is None:
            # Default: Heisenberg-smoothed Non-Kummer K3 period c_m = C(2m, m) * T_m^2
            cs = []
            for m in range(48):
                Tm = sum(math.factorial(m) // (math.factorial(a) ** 2 * math.factorial(m - 2 * a)) for a in range(m // 2 + 1))
                cs.append(math.comb(2 * m, m) * (Tm ** 2))
        else:
            cs = [int(Fraction(s)) for s in taylor_coeffs]

        P_MOD = 1000000000000000003
        for order in range(1, max_order + 1):
            for deg_u in range(1, max_deg_u + 1):
                monoms = [(i, k) for i in range(deg_u + 1) for k in range(order + 1)]
                n_m = len(monoms)
                n_rows = n_m + 5
                if deg_u + n_rows >= len(cs):
                    continue
                rows = [
                    [((r - i) ** k * cs[r - i]) % P_MOD for (i, k) in monoms]
                    for r in range(deg_u, deg_u + n_rows)
                ]
                ns = _nullspace_mod_p(rows, P_MOD)
                if not ns:
                    continue
                v = ns[0]
                if not all(
                    sum(v[c] * (((r - i) ** k * cs[r - i]) % P_MOD) for c, (i, k) in enumerate(monoms)) % P_MOD == 0
                    for r in range(deg_u + n_rows, len(cs))
                ):
                    continue
                rats = [_rat_recon_mod_p(x, P_MOD) for x in v]
                if any(x is None for x in rats):
                    continue
                lcm_d = 1
                for fr in rats:
                    lcm_d = math.lcm(lcm_d, fr.denominator)
                iv = [int(fr * lcm_d) for fr in rats]
                g = math.gcd(*[abs(x) for x in iv if x != 0])
                iv = [x // g for x in iv]
                if next(x for x in iv if x != 0) < 0:
                    iv = [-x for x in iv]
                exact_tail_ok = all(
                    sum(iv[c] * ((r - i) ** k) * cs[r - i] for c, (i, k) in enumerate(monoms)) == 0
                    for r in range(deg_u, len(cs))
                )
                if exact_tail_ok:
                    disc_coeffs = {
                        i: iv[c] for c, (i, k) in enumerate(monoms) if k == order and iv[c] != 0
                    }
                    terms = [
                        f"{iv[c]:+d}*u^{i}*theta^{k}"
                        for c, (i, k) in enumerate(monoms) if iv[c] != 0
                    ]
                    disc_str = " ".join(f"{cf:+d}*u^{pw}" for pw, cf in sorted(disc_coeffs.items())).lstrip("+")
                    return {
                        "mode": mode,
                        "reconstructed": True,
                        "order": order,
                        "deg_u": deg_u,
                        "n_fit_terms": deg_u + n_rows,
                        "n_tail_verified": len(cs) - (deg_u + n_rows),
                        "exact_integer_tail_zero": True,
                        "picard_fuchs_operator": " ".join(terms).lstrip("+") + " = 0",
                        "discriminant_Delta_u": disc_str,
                    }
        return {"mode": mode, "reconstructed": False, "reason": "No D-finite operator within (max_order, max_deg_u)"}

    # mode == "graft_strip": Modified Hermite-Pade on y_obs(x) + transcendental graft g(x)
    old_dps = mp.mp.dps
    mp.mp.dps = 60
    try:
        if taylor_coeffs is None or graft_coeffs is None:
            def _b_alg(x):
                Ax, Bx, Cx = x + 2, -(3 * x + 5), x + 2
                return (-Bx + mp.sqrt(Bx ** 2 - 4 * Ax * Cx)) / (2 * Ax)
            y_t = mp.taylor(lambda x: _b_alg(x) + mp.mpf("0.5") * mp.log(1 + x / 3), 0, 26)
            g_t = mp.taylor(lambda x: mp.log(1 + x / 3), 0, 26)
        else:
            y_t = [mp.mpf(s) for s in taylor_coeffs]
            g_t = [mp.mpf(s) for s in graft_coeffs]
        N_chk = min(len(y_t), len(g_t)) - 1
        N_fit = max(6, int(N_chk * 0.7))

        def _tmul(a, b, N):
            res = [mp.mpf(0)] * (N + 1)
            for i in range(min(len(a), N + 1)):
                for j in range(min(len(b), N + 1 - i)):
                    res[i + j] += a[i] * b[j]
            return res

        def _tpow(a, k, N):
            res = [mp.mpf(0)] * (N + 1); res[0] = mp.mpf(1)
            base = a[: N + 1] + [mp.mpf(0)] * max(0, N + 1 - len(a))
            for _ in range(k):
                res = _tmul(res, base, N)
            return res

        monoms = [(i, j, k) for j in range(deg_yg + 1) for k in range(deg_yg + 1 - j) for i in range(deg_x + 1)]
        ypows = [_tpow(y_t, j, N_chk) for j in range(deg_yg + 1)]
        gpows = [_tpow(g_t, k, N_chk) for k in range(deg_yg + 1)]
        cols = []
        for (i, j, k) in monoms:
            prod = _tmul(ypows[j], gpows[k], N_chk)
            col = [mp.mpf(0)] * (N_chk + 1)
            for r in range(N_chk + 1 - i):
                col[r + i] = prod[r]
            cols.append(col)
        n_m = len(monoms)
        M = mp.matrix([[cols[c][r] for c in range(n_m)] for r in range(N_fit + 1)])
        _, S, V = mp.svd_r(M)
        mi = min(range(len(S)), key=lambda idx: abs(S[idx]))
        v = [V[mi, c] for c in range(n_m)]
        piv = max(range(n_m), key=lambda c: abs(v[c]))
        vn = [x / v[piv] for x in v]
        fit_r = float(max(abs(sum(vn[c] * cols[c][r] for c in range(n_m))) for r in range(N_fit + 1)))
        tail_r = float(max(abs(sum(vn[c] * cols[c][r] for c in range(n_m))) for r in range(N_fit + 1, N_chk + 1)))
        rats = []
        for val in vn:
            if abs(val) < mp.mpf("1e-22"):
                rats.append(Fraction(0))
            else:
                rel = mp.pslq([val, mp.mpf(1)], tol=mp.mpf("1e-22"), maxcoeff=10**7)
                rats.append(Fraction(-rel[1], rel[0]) if rel and rel[0] != 0 else None)
        poly_s = None
        if all(r is not None for r in rats):
            lcm_d = 1
            for r in rats: lcm_d = math.lcm(lcm_d, r.denominator)
            iv = [int(r * lcm_d) for r in rats]
            g_d = math.gcd(*[abs(x) for x in iv if x != 0])
            iv = [x // g_d for x in iv]
            if next(x for x in iv if x != 0) < 0: iv = [-x for x in iv]
            poly_s = " ".join(f"{c:+d}*x^{i}*y^{j}*g^{k}" for c, (i, j, k) in zip(iv, monoms) if c != 0).lstrip("+") + " = 0"
        return {
            "mode": mode,
            "reconstructed": (poly_s is not None) and (tail_r < 1e-30),
            "graft_polynomial": poly_s,
            "fit_residual": fit_r,
            "out_of_order_tail_residual": tail_r,
            "algebraic_through_graft_verified": tail_r < 1e-30,
        }
    finally:
        mp.mp.dps = old_dps
'''

tool8_manifest = '''    {
        "name": "glove_taylor_transcendence_graft_reconstruct",
        "description": (
            "GLOVE v1.4 Taylor + Transcendence-Graft Reconstructor. "
            "In mode='graft_strip', reconstructs P(x, y_obs, g_trans) = 0 from local Taylor series "
            "and strips the transcendence graft. In mode='picard_fuchs_dfinite', recovers exact "
            "global Picard-Fuchs ODEs L(u, theta) = 0 and exact singular discriminants Delta(u) "
            "from pure Taylor coefficients of transcendental Non-Kummer K3 periods."
        ),
        "inputSchema": {
            "type": "object",
            "properties": {
                "mode": {"type": "string", "enum": ["picard_fuchs_dfinite", "graft_strip"], "default": "picard_fuchs_dfinite"},
                "taylor_coeffs": {"type": "array", "items": {"type": "string"}},
                "graft_coeffs": {"type": "array", "items": {"type": "string"}},
                "max_order": {"type": "integer", "default": 4},
                "max_deg_u": {"type": "integer", "default": 4},
                "deg_x": {"type": "integer", "default": 1},
                "deg_yg": {"type": "integer", "default": 2},
            },
        },
    },
'''

for d in targets:
    ep, sp = d / "glove_engine.py", d / "glove_mcp_server.py"
    eng = ep.read_text()
    if "def taylor_transcendence_graft_reconstruct" not in eng:
        eng = eng.replace('if __name__ == "__main__":', tool8_engine + '\n\nif __name__ == "__main__":', 1)
        ep.write_text(eng)

    srv = sp.read_text()
    if '"glove_taylor_transcendence_graft_reconstruct"' not in srv:
        srv = srv.replace(
            '    {\n        "name": "glove_verify_lean4_theorem",',
            tool8_manifest + '    {\n        "name": "glove_verify_lean4_theorem",',
            1,
        )
        srv = srv.replace(
            '    if name == "glove_verify_lean4_theorem":',
            '    if name == "glove_taylor_transcendence_graft_reconstruct":\n'
            '        return ge.taylor_transcendence_graft_reconstruct(\n'
            '            mode=str(args.get("mode", "picard_fuchs_dfinite")),\n'
            '            taylor_coeffs=args.get("taylor_coeffs"),\n'
            '            graft_coeffs=args.get("graft_coeffs"),\n'
            '            max_order=int(args.get("max_order", 4)),\n'
            '            max_deg_u=int(args.get("max_deg_u", 4)),\n'
            '            deg_x=int(args.get("deg_x", 1)),\n'
            '            deg_yg=int(args.get("deg_yg", 2)),\n'
            '        )\n'
            '    if name == "glove_verify_lean4_theorem":',
            1,
        )
        srv = srv.replace('"version": "1.3.0"', '"version": "1.4.0"')
        sp.write_text(srv)
    print(f"[UPGRADED -> GLOVE v1.4.0 (8 Tools)] {d}")

srv_bin = targets[0] / "glove_mcp_server.py"
def call_rpc(payload):
    proc = subprocess.run(["python3", str(srv_bin)], input=json.dumps(payload) + "\n", capture_output=True, text=True, timeout=120)
    assert proc.returncode == 0, proc.stderr
    return json.loads(proc.stdout.strip().splitlines()[-1])

# Live JSON-RPC 2.0 Test 1: Heisenberg Non-Kummer K3 Picard-Fuchs recovery!
r1 = call_rpc({"jsonrpc": "2.0", "id": 881, "method": "tools/call",
               "params": {"name": "glove_taylor_transcendence_graft_reconstruct",
                          "arguments": {"mode": "picard_fuchs_dfinite"}}})
o1 = json.loads(r1["result"]["content"][0]["text"])
print("\n[MCP Tool 8 | Heisenberg Non-Kummer K3 Picard-Fuchs]:")
print("  order/deg_u  :", o1.get("order"), "/", o1.get("deg_u"), "| exact_tail_zero =", o1.get("exact_integer_tail_zero"))
print("  Discriminant :", o1.get("discriminant_Delta_u"))

# Live JSON-RPC 2.0 Test 2: Transcendence-Graft Stripping!
r2 = call_rpc({"jsonrpc": "2.0", "id": 882, "method": "tools/call",
               "params": {"name": "glove_taylor_transcendence_graft_reconstruct",
                          "arguments": {"mode": "graft_strip"}}})
o2 = json.loads(r2["result"]["content"][0]["text"])
print("\n[MCP Tool 8 | Transcendence-Graft Stripping]:")
print("  Graft Poly   :", o2.get("graft_polynomial"))
print("  Tail Check   :", o2.get("out_of_order_tail_residual"), "| verified =", o2.get("algebraic_through_graft_verified"))

Path("glove_v1_4_tool8_report.json").write_text(json.dumps({"heisenberg_pf": o1, "graft_strip": o2}, indent=2))
print("[OK] Saved glove_v1_4_tool8_report.json")
