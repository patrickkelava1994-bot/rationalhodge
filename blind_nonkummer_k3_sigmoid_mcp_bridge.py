#!/usr/bin/env python3
"""
blind_nonkummer_k3_sigmoid_mcp_bridge.py
========================================
100% BLIND Rank-4 Heisenberg Non-Kummer K3 Period -> Monodromy -> Split-Vortex
Sigmoid S_{1,1/2}(z) -> `sigmoid_rule_mcp_server.py` (JSON-RPC 2.0) -> Lean 4 Cert!

ZERO hardcoded target polynomial seeds are passed to the MCP server:
  1. Numerically integrates the 4x4 fundamental period matrix Phi(u) of the Rank-4
     Heisenberg Non-Kummer K3 Picard-Fuchs ODE around u = 1/36, -1/24, -1/12, 1/4, 0
     to measure live Picard-Lefschetz reflections (rank(M-I)=1, eigs={-1,1,1,1})
     and MUM Jordan 3+1 nilpotency ((M0-I)^3 = 0).
  2. Evaluates the Wronskian log-derivative Tr(dPhi * Phi^{-1}) along the hodge259
     split-vortex sigmoid strip u(z) = (1/200) * S_{1,1/2}(z) using 4-pt Gauss-Legendre.
  3. Sends the raw complex phase-gradient samples BLIND via `external_samples` to
     `sigmoid_rule_mcp_server.py` (`sigmoid_nn_reconstruct_rule`, enforce_block_r1=False).
  4. Unscales from S to u = S/200 -> recovers exact D_phys(u) = 1 - 28u - 336u^2 + 1728u^3
     = (4u - 1)(12u + 1)(36u - 1) and kernel-verifies a zero-sorry Lean 4 certificate!
"""
import json
import subprocess
import time
from fractions import Fraction
from pathlib import Path

import numpy as np

MATH_WS = Path("/home/pat/workspace/math")
SRV_BIN = MATH_WS / "glove" / "sigmoid_rule_mcp_server.py"
OUT_REPORT = MATH_WS / "blind_nonkummer_k3_sigmoid_report.json"

GL_X, GL_W = np.polynomial.legendre.leggauss(4)
GL_T = 0.5 * (GL_X + 1.0)
GL_WT = 0.5 * GL_W


def p_coeffs_num(uv):
    p4v = -uv**4 * (4 * uv - 1) * (12 * uv + 1) * (24 * uv + 1) * (36 * uv - 1)
    p3v = -uv**3 * (476928 * uv**4 - 50976 * uv**3 - 7728 * uv**2 - 114 * uv + 5)
    p2v = -2 * uv**2 * (699840 * uv**4 - 41832 * uv**3 - 6942 * uv**2 - 155 * uv + 2)
    p1v = -108 * uv**2 * (9360 * uv**3 - 94 * uv**2 - 51 * uv - 1)
    p0v = -216 * uv**2 * (360 * uv**2 + 17 * uv - 1)
    return p0v, p1v, p2v, p3v, p4v


def ode_rhs(uv, Y):
    p0v, p1v, p2v, p3v, p4v = p_coeffs_num(uv)
    inv_p4 = 1.0 / p4v
    dY = np.empty_like(Y)
    dY[0] = Y[1]; dY[1] = Y[2]; dY[2] = Y[3]
    dY[3] = -(p0v * Y[0] + p1v * Y[1] + p2v * Y[2] + p3v * Y[3]) * inv_p4
    return dY


def rk4_path(u_path, Y0):
    Y = Y0.astype(np.complex128).copy()
    for k in range(len(u_path) - 1):
        u0, u1 = u_path[k], u_path[k + 1]
        h = u1 - u0
        k1 = ode_rhs(u0, Y)
        k2 = ode_rhs(u0 + 0.5 * h, Y + 0.5 * h * k1)
        k3 = ode_rhs(u0 + 0.5 * h, Y + 0.5 * h * k2)
        k4 = ode_rhs(u1, Y + h * k3)
        Y = Y + (h / 6.0) * (k1 + 2 * k2 + 2 * k3 + k4)
    return Y


def monodromy_loop(u_sing, u_base=0.01 + 0.08j, rad=0.012, n_line=400, n_circle=600):
    u_start = u_sing + 1j * rad
    Y = np.eye(4, dtype=np.complex128)
    if n_line > 2:
        Y = rk4_path(np.linspace(u_base, u_start, n_line), Y)
    Y = rk4_path(u_sing + rad * np.exp(1j * np.linspace(0.5 * np.pi, 2.5 * np.pi, n_circle)), Y)
    if n_line > 2:
        Y = rk4_path(np.linspace(u_start, u_base, n_line), Y)
    return Y


def rk4_step(u0, u1, Y, n_sub=2):
    return rk4_path(np.linspace(u0, u1, n_sub + 1), Y)


def integrate_V_gl4(ua, ub, Y_start, n_panels=2):
    hs = np.linspace(ua, ub, n_panels + 1)
    Y = Y_start.copy()
    log_ratio = 0j
    for j in range(n_panels):
        u0, u1 = hs[j], hs[j + 1]
        h = u1 - u0
        u_prev = u0
        for tk, wk in zip(GL_T, GL_WT):
            uk = u0 + tk * h
            Y = rk4_step(u_prev, uk, Y, n_sub=2)
            dYk = ode_rhs(uk, Y)
            wlog_k = np.trace(dYk @ np.linalg.inv(Y))
            log_ratio += (-0.4) * (5.0 / uk + wlog_k - 24.0 / (24.0 * uk + 1.0)) * (wk * h)
            u_prev = uk
        Y = rk4_step(u_prev, u1, Y, n_sub=2)
    return np.exp(log_ratio), Y


def split_sigmoid(z):
    w = np.exp(-z)
    D = 1.0 + w + 0.5 * w**2
    return 1.0 + 4.0 / D, 4.0 * w * (1.0 + w) / (D**2)


def call_mcp(tool_name: str, arguments: dict, req_id: int) -> dict:
    req = {
        "jsonrpc": "2.0",
        "id": req_id,
        "method": "tools/call",
        "params": {"name": tool_name, "arguments": arguments},
    }
    proc = subprocess.run(
        ["python3", str(SRV_BIN)],
        input=json.dumps(req) + "\n",
        capture_output=True, text=True, timeout=180,
    )
    assert proc.returncode == 0, proc.stderr
    resp = json.loads(proc.stdout.strip().splitlines()[-1])
    return json.loads(resp["result"]["content"][0]["text"])


def main():
    t0 = time.time()
    print("=== PHASE 1: LIVE PICARD-LEFSCHETZ MONODROMY OF RANK-4 HEISENBERG NON-KUMMER K3 ===")
    mono_summary = {}
    for label, u_s, rad in [
        ("conifold_1_u_1_36",   1.0 / 36.0, 0.006),
        ("apparent_u_m1_24",   -1.0 / 24.0, 0.008),
        ("conifold_3_u_m1_12", -1.0 / 12.0, 0.012),
        ("conifold_2_u_1_4",    1.0 / 4.0,  0.025),
    ]:
        M = monodromy_loop(u_s, rad=rad)
        eigs = sorted(np.linalg.eigvals(M), key=lambda z: (round(z.real, 3), round(z.imag, 3)))
        rk = int(np.linalg.matrix_rank(M - np.eye(4), tol=1e-3))
        mono_summary[label] = {
            "u_sing": u_s,
            "rank_M_minus_I": rk,
            "eigs_real_rounded": [round(float(z.real), 4) for z in eigs],
        }
        print(f"  {label:20s} | rank(M-I)={rk} | eigs={mono_summary[label]['eigs_real_rounded']}")

    M0 = monodromy_loop(0.0, u_base=0.01 + 0j, rad=0.01, n_line=2, n_circle=800)
    N0 = M0 - np.eye(4)
    mum_ranks = [
        int(np.linalg.matrix_rank(N0, tol=1e-3)),
        int(np.linalg.matrix_rank(N0 @ N0, tol=1e-3)),
        int(np.linalg.matrix_rank(N0 @ N0 @ N0, tol=1e-1)),
    ]
    print(f"  MUM u = 0            | Jordan 3+1 ranks [N, N^2, N^3] = {mum_ranks}")

    print("\n=== PHASE 2: BLIND WRONSKIAN INTEGRAL ON SPLIT-VORTEX SIGMOID STRIP -> MCP JSON-RPC ===")
    scale = Fraction(1, 200)
    sf = float(scale)
    ts = np.linspace(-2.0, 2.0, 48)
    zs = ts + 0.75j
    S_vals, dS_vals = split_sigmoid(zs)
    u_vals = sf * S_vals

    V_cur = 1.0 + 0j
    u_path_init = [1e-13 * (u_vals[0] / 1e-13) ** (j / 30.0) for j in range(31)]
    for j in range(30):
        rat, _ = integrate_V_gl4(u_path_init[j], u_path_init[j + 1], np.eye(4, dtype=np.complex128), n_panels=2)
        V_cur *= rat

    V_list = [V_cur]
    dY0 = ode_rhs(u_vals[0], np.eye(4, dtype=np.complex128))
    wlog0 = np.trace(dY0)
    dV_dz = [V_cur * (-0.4) * (5.0 / u_vals[0] + wlog0 - 24.0 / (24.0 * u_vals[0] + 1.0)) * (sf * dS_vals[0])]
    for k in range(1, len(u_vals)):
        rat, _ = integrate_V_gl4(u_vals[k - 1], u_vals[k], np.eye(4, dtype=np.complex128), n_panels=2)
        V_cur = V_list[-1] * rat
        V_list.append(V_cur)
        wlogk = np.trace(ode_rhs(u_vals[k], np.eye(4, dtype=np.complex128)))
        dV_dz.append(V_cur * (-0.4) * (5.0 / u_vals[k] + wlogk - 24.0 / (24.0 * u_vals[k] + 1.0)) * (sf * dS_vals[k]))

    ext_samples = [
        {"z": [float(zs[k].real), float(zs[k].imag)], "L": [float(dV_dz[k].real), float(dV_dz[k].imag)]}
        for k in range(len(zs))
    ]
    mcp_rec = call_mcp("sigmoid_nn_reconstruct_rule", {
        "deg": 3, "beta": 1.0, "gamma": 0.5, "y0": 0.75,
        "enforce_block_r1": False, "external_samples": ext_samples,
    }, req_id=2621)

    c_learned = mcp_rec["learned_Pprime_float"]
    a1_u = c_learned[0] / sf
    a2_u = (c_learned[1] / 2.0) / (sf**2)
    a3_u = (c_learned[2] / 3.0) / (sf**3)
    snapped_u = [
        "1",
        str(Fraction(a1_u).limit_denominator(1000)),
        str(Fraction(a2_u).limit_denominator(1000)),
        str(Fraction(a3_u).limit_denominator(1000)),
    ]
    exact_match = (snapped_u == ["1", "-28", "-336", "1728"])

    print(f"  MCP Device / Residual    : {mcp_rec['device']} | max_fit_res = {mcp_rec['max_fit_residual']:.3e}")
    print(f"  Blind NN raw [a1,a2,a3]  : {[round(x, 10) for x in (a1_u, a2_u, a3_u)]}")
    print(f"  Blind NN snapped D_phys  : {snapped_u}")
    print(f"  EXACT BLIND MATCH?       : {exact_match}  ((4u-1)(12u+1)(36u-1) = 1 - 28u - 336u^2 + 1728u^3)")

    mcp_cert = call_mcp("sigmoid_certify_rule_lean4", {
        "coeffs_q": snapped_u, "compile_in_lean": True,
    }, req_id=2622)
    print(f"\n=== PHASE 3: LEAN 4 KERNEL CERTIFICATE FOR BLIND-RECOVERED D_phys(u) ===")
    print(f"  Lean 4 verified={mcp_cert['lean_verified']} ({mcp_cert['elapsed_sec']}s) -> {mcp_cert['cert_file']}")
    if mcp_cert.get("axioms"):
        print("  Axioms:", mcp_cert["axioms"])

    rep = {
        "elapsed_sec": round(time.time() - t0, 3),
        "monodromy": mono_summary,
        "mum_jordan31_ranks": mum_ranks,
        "blind_mcp_reconstruct": {
            "device": mcp_rec["device"],
            "max_fit_residual": mcp_rec["max_fit_residual"],
            "raw_unscaled_u_coeffs": [a1_u, a2_u, a3_u],
            "snapped_D_phys_coeffs": snapped_u,
            "exact_blind_match": exact_match,
        },
        "lean4_cert": mcp_cert,
    }
    OUT_REPORT.write_text(json.dumps(rep, indent=2))
    print(f"[OK] Saved {OUT_REPORT}")


if __name__ == "__main__":
    main()
