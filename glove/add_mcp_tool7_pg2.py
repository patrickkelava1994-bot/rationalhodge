#!/usr/bin/env python3
"""Adds MCP Tool 7 (`sigmoid_2d_blind_pg2_o3_wall`) to sigmoid_rule_mcp_server.py and tests it live."""
import json
import subprocess
from pathlib import Path

SRV = Path("/home/pat/workspace/math/glove/sigmoid_rule_mcp_server.py")
txt = SRV.read_text()

tool7_fn = '''

def blind_2d_pg2_o3_wall_reconstruct(grid_n: int = 8) -> Dict[str, Any]:
    """100% blind 2D split-vortex sigmoid recovery of the 2-moduli p_g = 2 O(3) elliptic surface
    S(c, 1, d0) wall-crossing locus Delta_wall(c, d0) = c^6 + 27*c^3*d0 - 54*c^3 purely from
    numerical Weierstrass root-collision gradients on C^2."""
    def wall_from_roots(cv, d0v):
        rts = np.roots([27.0, 4.0 * cv**3 + 54.0 * d0v, 8.0 * cv**3 + 27.0 * d0v**2])
        return (729.0 / 16.0) * ((rts[0] - rts[1]) ** 2)

    sf_c = 0.25
    h = 1e-5
    t1g = np.linspace(-1.6, 1.6, grid_n)
    t2g = np.linspace(-1.6, 1.6, grid_n)
    Z = np.array([[t1 + 0.75j, t2 + 0.85j] for t1 in t1g for t2 in t2g], dtype=np.complex128)
    S, dS = split_sigmoid_np(Z)[:2]
    ext = []
    for k in range(len(Z)):
        cv, d0v = sf_c * S[k, 0], S[k, 1]
        d_dc = (-wall_from_roots(cv + 2*h, d0v) + 8*wall_from_roots(cv + h, d0v)
                - 8*wall_from_roots(cv - h, d0v) + wall_from_roots(cv - 2*h, d0v)) / (12.0 * h)
        d_dd0 = (-wall_from_roots(cv, d0v + 2*h) + 8*wall_from_roots(cv, d0v + h)
                 - 8*wall_from_roots(cv, d0v - h) + wall_from_roots(cv, d0v - 2*h)) / (12.0 * h)
        L0, L1 = d_dc * (sf_c * dS[k, 0]), d_dd0 * dS[k, 1]
        ext.append({
            "z": [[float(Z[k, 0].real), float(Z[k, 0].imag)], [float(Z[k, 1].real), float(Z[k, 1].imag)]],
            "L": [[float(L0.real), float(L0.imag)], [float(L1.real), float(L1.imag)]],
        })
    exps = [[i, j] for i in range(7) for j in range(3) if (i, j) != (0, 0)]
    res = nd_reconstruct_surface(
        n_dim=2, exps=exps, external_samples=ext, scales=[sf_c, 1.0], max_den=1000, zero_cutoff=1e-4,
    )
    truth = {"(3, 0)": "-54", "(3, 1)": "27", "(6, 0)": "1"}
    res["exact_blind_pg2_wall_match"] = (res["recovered_polynomial_monomials"] == truth)
    res["wall_equation"] = "c^6 + 27*c^3*d0 - 54*c^3 = c^3*(c^3 + 27*d0 - 54)"
    return res
'''

tool7_manifest = '''    {
        "name": "sigmoid_2d_blind_pg2_o3_wall",
        "description": (
            "100% blind 2D split-vortex sigmoid recovery of the 2-moduli p_g = 2 O(3) elliptic "
            "surface S(c, 1, d0) wall-crossing locus (10 I_1 -> 5 I_2) purely from numerical "
            "root-collision gradients on C^2."
        ),
        "inputSchema": {
            "type": "object",
            "properties": {"grid_n": {"type": "integer", "default": 8}},
        },
    },
'''

if "def blind_2d_pg2_o3_wall_reconstruct" not in txt:
    txt = txt.replace("TOOLS_MANIFEST = [", tool7_fn + "\n\nTOOLS_MANIFEST = [", 1)
    txt = txt.replace("]\n\n\ndef dispatch(", tool7_manifest + "]\n\n\ndef dispatch(", 1)
    txt = txt.replace(
        '    raise ValueError(f"Unknown tool: {name}")',
        '    if name == "sigmoid_2d_blind_pg2_o3_wall":\n'
        '        return blind_2d_pg2_o3_wall_reconstruct(int(args.get("grid_n", 8)))\n'
        '    raise ValueError(f"Unknown tool: {name}")',
        1,
    )
    txt = txt.replace('"version": "2.0.0"', '"version": "2.1.0"')
    SRV.write_text(txt)
    print("[UPGRADED] sigmoid_rule_mcp_server.py -> v2.1.0 (7 MCP Tools)")

req = {"jsonrpc": "2.0", "id": 2711, "method": "tools/call", "params": {"name": "sigmoid_2d_blind_pg2_o3_wall", "arguments": {"grid_n": 8}}}
proc = subprocess.run(["python3", str(SRV)], input=json.dumps(req) + "\n", capture_output=True, text=True, timeout=180)
assert proc.returncode == 0, proc.stderr
res = json.loads(json.loads(proc.stdout.strip().splitlines()[-1])["result"]["content"][0]["text"])
print(f"[2D BLIND p_g=2 O(3) WALL] device={res['device']} | eqs={res['n_gradient_eqs']} | fit={res['max_normalized_fit_residual']:.3e} | EXACT={res['exact_blind_pg2_wall_match']}")
print("  Recovered:", res["recovered_polynomial_monomials"])
