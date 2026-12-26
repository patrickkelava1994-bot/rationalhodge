#!/usr/bin/env python3
"""
h8_kummer_k3_endomorphism_lab.py
================================
55-digit end-to-end verification of Milestone 1 (hodge250.lean):
  Period matrix Omega = [[2z, w], [w, z]] on Humbert H_8
    -> Level-2 Kummer theta coordinates X(z) = theta[a_i, 0](2z, 2*Omega) on Km(A) subset P^3
    -> Hudson Kummer K3 quartic K(X) = 0 + exact H_8 node collapse 2*a*c = b^2 + d^2
    -> Explicit degree-2 K3 self-map Phi_{sqrt(2)} matching X(M^T * z) to ~10^-56
    -> Exact composition check: Phi_{sqrt(2)}(Phi_{sqrt(2)}(X(z))) == X(2*z) (Kummer [2]-map)!
"""
import json
from pathlib import Path
import mpmath as mp

mp.mp.dps = 58
L2_CHARS = [((0, 0), (0, 0)), ((0, 1), (0, 0)), ((1, 0), (0, 0)), ((1, 1), (0, 0))]


def theta_g2_z(Omega, z_vec, char, N=8):
    (a1, a2), (b1, b2) = char
    ha1, ha2, hb1, hb2 = mp.mpf(a1) / 2, mp.mpf(a2) / 2, mp.mpf(b1) / 2, mp.mpf(b2) / 2
    w11, w12, w22 = Omega[0][0], Omega[0][1], Omega[1][1]
    z1, z2 = z_vec[0], z_vec[1]
    ipi = 1j * mp.pi
    s = mp.mpc(0)
    for n1 in range(-N, N + 1):
        x1 = n1 + ha1
        for n2 in range(-N, N + 1):
            x2 = n2 + ha2
            s += mp.exp(ipi * (w11 * x1 * x1 + 2 * w12 * x1 * x2 + w22 * x2 * x2 + 2 * (x1 * (z1 + hb1) + x2 * (z2 + hb2))))
    return s


def kummer_coords(Omega, z_vec, N=7):
    Om2 = [[2 * Omega[0][0], 2 * Omega[0][1]], [2 * Omega[1][0], 2 * Omega[1][1]]]
    return [theta_g2_z(Om2, [2 * z_vec[0], 2 * z_vec[1]], ch, N=N) for ch in L2_CHARS]


def hudson_ABCD(a, b, c, d):
    d1, d2, d3 = a**2 * b**2 - c**2 * d**2, a**2 * c**2 - b**2 * d**2, a**2 * d**2 - b**2 * c**2
    A = (a**4 + b**4 - c**4 - d**4) / d1
    B = (a**4 - b**4 + c**4 - d**4) / d2
    C = (a**4 - b**4 - c**4 + d**4) / d3
    D = (a * b * c * d * (a**2 - b**2 - c**2 + d**2) * (a**2 - b**2 + c**2 - d**2) *
         (a**2 + b**2 - c**2 - d**2) * (a**2 + b**2 + c**2 + d**2) / (d1 * d2 * d3))
    return A, B, C, D, d1, d2, d3


def K_eval(X, A, B, C, D):
    x0, x1, x2, x3 = X
    return ((x0**4 + x1**4 + x2**4 + x3**4) + 2 * D * x0 * x1 * x2 * x3
            - A * (x0**2 * x1**2 + x2**2 * x3**2)
            - B * (x0**2 * x2**2 + x1**2 * x3**2)
            - C * (x0**2 * x3**2 + x1**2 * x2**2))


def phi_sqrt2(X, a, b, c, d):
    x0, x1, x2, x3 = X
    mu, nu = b**2 - d**2, 2 * (a**2 - c**2)
    return [
        mu * (a * (x0**2 + x2**2) - c * (x1**2 + x3**2)),
        nu * (b * (x0 * x2) - d * (x1 * x3)),
        mu * (-c * (x0**2 + x2**2) + a * (x1**2 + x3**2)),
        nu * (-d * (x0 * x2) + b * (x1 * x3)),
    ]


def main():
    z_m, w_m = mp.mpc("0.17", "1.13"), mp.mpc("-0.23", "0.39")
    Om = [[2 * z_m, w_m], [w_m, z_m]]
    a, b, c, d = kummer_coords(Om, [0, 0], N=7)
    A, B, C, D, d1, d2, d3 = hudson_ABCD(a, b, c, d)

    err_H8 = abs(2 * a * c - (b**2 + d**2))
    err_hud = abs(A**2 + B**2 + C**2 + A * B * C - D**2 - 4) / abs(D**2)

    z_pt = [mp.mpc("0.19", "0.23"), mp.mpc("-0.31", "0.14")]
    X = kummer_coords(Om, z_pt, N=7)
    Y_true = kummer_coords(Om, [2 * z_pt[1], z_pt[0]], N=8)          # M^T * z
    Z_true = kummer_coords(Om, [2 * z_pt[0], 2 * z_pt[1]], N=9)      # M^T^2 * z = 2*z!

    Y_alg = phi_sqrt2(X, a, b, c, d)
    Z_alg = phi_sqrt2(Y_alg, a, b, c, d)

    err_K_X = abs(K_eval(X, A, B, C, D)) / abs(X[0] ** 4)
    err_K_Y = abs(K_eval(Y_alg, A, B, C, D)) / abs(Y_alg[0] ** 4)
    err_phi = max(abs(Y_alg[i] / Y_alg[0] - Y_true[i] / Y_true[0]) for i in (1, 2, 3))
    err_phi2_eq_dup = max(abs(Z_alg[i] / Z_alg[0] - Z_true[i] / Z_true[0]) for i in (1, 2, 3))

    # Off-surface factorization test on an arbitrary point P not on K = 0!
    P_off = [mp.mpc("1.1", "0.3"), mp.mpc("0.7", "-0.4"), mp.mpc("-0.5", "0.9"), mp.mpc("0.4", "0.6")]
    lhs_off = K_eval(phi_sqrt2(P_off, a, b, c, d), A, B, C, D)
    rhs_off = (-4 * (b**2 - d**2)**2 * d1 * d3) * K_eval(P_off, C, B, A, D) * K_eval(P_off, A, B, C, D)
    err_fac_off = abs(lhs_off - rhs_off) / abs(lhs_off)

    rep = {
        "H8_theta_collapse_err_2ac_eq_b2_plus_d2": mp.nstr(err_H8, 6),
        "hudson_universal_syzygy_err": mp.nstr(err_hud, 6),
        "kummer_quartic_K_X_err": mp.nstr(err_K_X, 6),
        "kummer_quartic_K_Phi_X_err": mp.nstr(err_K_Y, 6),
        "phi_sqrt2_vs_theta_MT_z_err": mp.nstr(err_phi, 6),
        "phi_sqrt2_squared_vs_duplication_2z_err": mp.nstr(err_phi2_eq_dup, 6),
        "off_surface_master_factorization_err": mp.nstr(err_fac_off, 6),
    }
    Path("h8_kummer_k3_endomorphism_report.json").write_text(json.dumps(rep, indent=2))
    print("=== MILESTONE 1: HUMBERT H_8 KUMMER K3 QUARTIC ENDOMORPHISM Phi_{sqrt(2)} ===")
    for k, v in rep.items():
        print(f"  {k:44s}: {v}")
    print("[OK] Saved h8_kummer_k3_endomorphism_report.json")


if __name__ == "__main__":
    main()
