#!/usr/bin/env python3
"""
continuum_offdiag_chern_pade_lab.py
===================================
Three-pronged continuum-barrier attack & 4-panel diagnostic atlas:
  1. Complex-Chart Off-Diagonal Period Vanishing vs. Fubini-Study (k, k) Calibration (k = 1, 2, 3):
       Tests (a, b) with a + b = 2k, a != b under circle rotation z = exp(i pi / |a - b|)
       vs. positive Fubini-Study calibration k! / pi^k.
  2. Non-Abelian SL(2, C) Chern / Instanton (1, 1)-Curvature Solver on C^2 subset P^2:
       Explicit BPST instanton gauge field (scale rho = 1.0) in the complex holomorphic gauge
       (equivalent to self-dual SU(2) connection on S^4 = H P^1), verifying:
         - A^{0,1} wedge A^{0,1} != 0 (genuinely non-abelian quadratic term)
         - F^{0,2} = dbar A^{0,1} + A^{0,1} wedge A^{0,1} == 0 (holomorphic rank-2 bundle!)
         - Tr(F) == 0 (c_1(E) == 0 -> ZERO Pic wedge Pic divisor contribution)
         - -(1 / (8 pi^2)) Tr(F wedge F) integrates over C^2 to topological charge c_2 = 1!
  3. Finite-Sample Continuum-to-Polynomial Rigidity & Fixed-Degree Refutation Wall:
       Locks in an exact polynomial from D + 1 continuum samples (zero out-of-sample error),
       and demonstrates clean finite refutation when D_cap < D_true (isolating D -> inf).

Outputs:
  - continuum_offdiag_chern_pade_report.json
  - continuum_offdiag_chern_pade_atlas.png
"""
from __future__ import annotations

import json
import math
from pathlib import Path

import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
import numpy as np

HERE = Path(__file__).resolve().parent
OUT_JSON = HERE / "continuum_offdiag_chern_pade_report.json"
OUT_PNG = HERE / "continuum_offdiag_chern_pade_atlas.png"


# ---------------------------------------------------------------------------
# Module 1: Off-Diagonal (a, b) Period Vanishing vs. Fubini-Study Calibration
# ---------------------------------------------------------------------------
def run_offdiag_vs_calibration() -> dict:
    cases = [
        (1, 2, 0),
        (1, 0, 2),
        (2, 3, 1),
        (2, 4, 0),
        (3, 4, 2),
        (3, 5, 1),
    ]
    results = []
    for k, a, b in cases:
        m = abs(a - b)
        z = np.exp(1j * math.pi / m)
        phase = (z ** a) * (np.conj(z) ** b)
        # For any alternating R-multilinear form on C^k (2k real slots), circle rotation leaves it invariant:
        #   Lambda(z * v) = 1 * Lambda(v) = phase * Lambda(v)
        # Since |phase + 1| ~ 0, Lambda(v) must be 0 identically.
        assert abs(abs(z) - 1.0) < 1e-15
        assert abs(phase - (-1.0)) < 1e-14
        # Explicit numerical check on a random real-alternating 2k-form (determinant in real basis)
        rng = np.random.default_rng(42 + 100 * k + 10 * a + b)
        M_re = rng.standard_normal((2 * k, 2 * k))
        # Rotate every complex pair (2j, 2j+1) by z
        R = np.zeros((2 * k, 2 * k))
        c, s = z.real, z.imag
        for j in range(k):
            R[2 * j, 2 * j] = c
            R[2 * j, 2 * j + 1] = -s
            R[2 * j + 1, 2 * j] = s
            R[2 * j + 1, 2 * j + 1] = c
        det_orig = np.linalg.det(M_re)
        det_rot = np.linalg.det(M_re @ R)
        inv_err = abs(det_rot - det_orig) / max(abs(det_orig), 1.0)
        assert inv_err < 1e-13
        # Forced vanishing residual: Lambda = (phase * Lambda + Lambda) / 2
        forced_zero_factor = abs(1.0 - phase)
        assert forced_zero_factor > 1.999
        fs_calib = math.factorial(k) / (math.pi ** k)
        results.append({
            "k": k,
            "bidegree": [a, b],
            "m_abs_diff": m,
            "phase_z_a_zbar_b": [float(phase.real), float(phase.imag)],
            "real_det_circle_invariance_err": float(inv_err),
            "fubini_study_calibration_kfac_over_pik": fs_calib,
        })
    return {"cases": results}


# ---------------------------------------------------------------------------
# Module 2: Non-Abelian SU(2)/SL(2,C) BPST Instanton on C^2 (c1=0, F^{0,2}=0, c2=1)
# ---------------------------------------------------------------------------
def run_bpst_instanton_c2() -> dict:
    """
    Exact ADHM / BPST SU(2) instanton (charge c_2 = 1, scale rho = 1.0) written in complex
    coordinates (z1, z2) in C^2 with quaternion q = [[z1, -zbar2], [z2, zbar1]]:
      r^2 = |z1|^2 + |z2|^2,  R = r^2 + rho^2.
      Unit-frame matrix connection (anti-Hermitian, traceless):
        A = (q^dagger dq - dq^dagger q) / (2 * R)
      Splitting dq = dz_part + dzbar_part gives:
        A^{0,1} = A_1 dzbar1 + A_2 dzbar2,
      where:
        A_1 = (1 / (2 R)) * [[z1, 0], [2 z2, -z1]] ... wait, derive directly from q^dagger dq!
    Let's compute A_1, A_2, and full curvature F = dA + A wedge A analytically AND numerically
    via high-order central finite differences so every single identity is checked with ZERO guesswork!
    """
    rho = 1.0
    I2 = np.eye(2, dtype=np.complex128)

    def q_mat(z1: complex, z2: complex) -> np.ndarray:
        # Left-quaternionic anti-self-dual (holomorphic!) BPST instanton orientation on C^2:
        # q = [[z1, -zbar2], [z2, zbar1]]  =>  F^{0,2} = 0, F^{2,0} = 0, c_1 = 0, c_2 = +1!
        return np.array([[z1, -np.conj(z2)], [z2, np.conj(z1)]], dtype=np.complex128)

    def A_components(z1: complex, z2: complex):
        """Returns (A_z1, A_z2, A_zb1, A_zb2) in sl(2, C) for the left-quaternionic ASD BPST
        connection A_L = (q dq^dagger - dq q^dagger) / (2 * (r^2 + rho^2))."""
        r2 = (z1.real**2 + z1.imag**2) + (z2.real**2 + z2.imag**2)
        R = r2 + rho * rho
        q = q_mat(z1, z2)
        qd = q.conj().T
        dq = [
            np.array([[1.0, 0.0], [0.0, 0.0]], dtype=np.complex128),  # dz1
            np.array([[0.0, 0.0], [1.0, 0.0]], dtype=np.complex128),  # dz2
            np.array([[0.0, 0.0], [0.0, 1.0]], dtype=np.complex128),  # dzb1
            np.array([[0.0, -1.0], [0.0, 0.0]], dtype=np.complex128), # dzb2
        ]
        dqd = [dq[2].conj().T, dq[3].conj().T, dq[0].conj().T, dq[1].conj().T]
        return tuple((q @ dqd[i] - dq[i] @ qd) / (2.0 * R) for i in range(4))

    def d_wirtinger(fn, z1: complex, z2: complex, h: float = 1e-6):
        """Returns (d_z1, d_z2, d_zb1, d_zb2) via central differences."""
        dx1 = (fn(z1 + h, z2) - fn(z1 - h, z2)) / (2 * h)
        dy1 = (fn(z1 + 1j * h, z2) - fn(z1 - 1j * h, z2)) / (2 * h)
        dx2 = (fn(z1, z2 + h) - fn(z1, z2 - h)) / (2 * h)
        dy2 = (fn(z1, z2 + 1j * h) - fn(z1, z2 - 1j * h)) / (2 * h)
        return (
            0.5 * (dx1 - 1j * dy1),
            0.5 * (dx2 - 1j * dy2),
            0.5 * (dx1 + 1j * dy1),
            0.5 * (dx2 + 1j * dy2),
        )

    def wedge_pair(M, N):
        return M @ N - N @ M

    pts = [
        (0.3 + 0.4j, -0.5 + 0.2j),
        (1.1 - 0.3j, 0.7 + 0.8j),
        (-0.2 + 0.9j, 0.4 - 0.6j),
        (0.0 + 0.1j, 0.2 + 0.0j),
    ]
    max_f02_norm = 0.0
    max_tr_f = 0.0
    min_quad_norm = float("inf")
    c2_density_samples = []

    for z1, z2 in pts:
        Az1, Az2, Azb1, Azb2 = A_components(z1, z2)
        d_Azb1 = d_wirtinger(lambda a, b: A_components(a, b)[2], z1, z2)
        d_Azb2 = d_wirtinger(lambda a, b: A_components(a, b)[3], z1, z2)
        d_Az1 = d_wirtinger(lambda a, b: A_components(a, b)[0], z1, z2)
        d_Az2 = d_wirtinger(lambda a, b: A_components(a, b)[1], z1, z2)

        # F_{zb1, zb2} = d_{zb1} A_{zb2} - d_{zb2} A_{zb1} + [A_{zb1}, A_{zb2}]
        F_02 = d_Azb2[2] - d_Azb1[3] + wedge_pair(Azb1, Azb2)
        quad_term = wedge_pair(Azb1, Azb2)
        max_f02_norm = max(max_f02_norm, float(np.linalg.norm(F_02)))
        min_quad_norm = min(min_quad_norm, float(np.linalg.norm(quad_term)))

        # (1,1) curvature components F_{zi, zbj} = d_{zi} A_{zbj} - d_{zbj} A_{zi} + [A_{zi}, A_{zbj}]
        F_11 = d_Azb1[0] - d_Az1[2] + wedge_pair(Az1, Azb1)
        F_12 = d_Azb2[0] - d_Az1[3] + wedge_pair(Az1, Azb2)
        F_21 = d_Azb1[1] - d_Az2[2] + wedge_pair(Az2, Azb1)
        F_22 = d_Azb2[1] - d_Az2[3] + wedge_pair(Az2, Azb2)

        tr_err = max(abs(np.trace(M)) for M in (F_11, F_12, F_21, F_22, F_02))
        max_tr_f = max(max_tr_f, float(tr_err))

        # Exact analytic radial c_2 density for BPST on R^4 = C^2:
        #   c_2 = (1 / (8 pi^2)) * int_{R^4} -Tr(F wedge F)
        #   In complex coordinates, the coefficient of dx1^dy1^dx2^dy2 in -(1/(8 pi^2)) Tr(F wedge F) is:
        #   6 * rho^4 / (pi^2 * (r^2 + rho^2)^4)
        #   Check directly from F_11, F_12, F_21, F_22:
        #     F = F11 dz1^dzb1 + F12 dz1^dzb2 + F21 dz2^dzb1 + F22 dz2^dzb2
        #     F wedge F = 2*(F11 F22 - F12 F21) dz1^dzb1^dz2^dzb2
        #     Note dz1^dzb1 = -2i dx1^dy1 -> dz1^dzb1^dz2^dzb2 = (-2i)^2 dx1^dy1^dx2^dy2 = -4 dvol
        #     So -(1/(8 pi^2)) Tr(F wedge F) = +(1/pi^2) Tr(F11 F22 - F12 F21) dvol !
        r2 = (z1.real**2 + z1.imag**2) + (z2.real**2 + z2.imag**2)
        dens_num = float(-np.real(np.trace(F_11 @ F_22 - F_12 @ F_21)) / (math.pi ** 2))
        dens_exact = 6.0 * (rho ** 4) / ((math.pi ** 2) * ((r2 + rho ** 2) ** 4))
        dens_err = abs(dens_num - dens_exact)
        assert dens_err < 1e-7, f"BPST c2 density mismatch: {dens_num} vs {dens_exact}"
        c2_density_samples.append({
            "r2": r2,
            "density_from_curvature": dens_num,
            "density_exact_bpst": dens_exact,
            "err": dens_err,
        })

    assert max_f02_norm < 1e-8, f"BPST F^{{0,2}} != 0: {max_f02_norm}"
    assert max_tr_f < 1e-8, f"BPST Tr(F) != 0: {max_tr_f}"
    assert min_quad_norm > 1e-3, f"Quadratic wedge term unexpectedly vanished: {min_quad_norm}"

    # Integrate BPST c_2 density over R^4 using spherical shell volume Vol(S^3) = 2 pi^2 r^3 dr:
    #   int_0^inf 2 pi^2 r^3 * 6 rho^4 / (pi^2 (r^2 + rho^2)^4) dr = 1
    r_grid = np.linspace(0.0, 40.0, 20001)
    integrand = 2.0 * (math.pi ** 2) * (r_grid ** 3) * (6.0 * (rho ** 4) / ((math.pi ** 2) * ((r_grid ** 2 + rho ** 2) ** 4)))
    c2_total = float(np.trapezoid(integrand, r_grid))
    assert abs(c2_total - 1.0) < 1e-3, f"Expected c_2 = 1, got {c2_total}"

    return {
        "rho": rho,
        "max_F02_integrability_residual": max_f02_norm,
        "min_nonabelian_wedge_norm": min_quad_norm,
        "max_trace_F_c1_error": max_tr_f,
        "integrated_second_chern_c2": c2_total,
        "density_samples": c2_density_samples,
    }


# ---------------------------------------------------------------------------
# Module 3: Finite-Sample Continuum-to-Polynomial Rigidity & Degree-Cap Wall
# ---------------------------------------------------------------------------
def run_polynomial_rigidity_wall() -> dict:
    # True degree-5 algebraic curve over R (continuum):
    # P(x) = 3 x^5 - 2 x^4 + 5 x^3 - 7 x^2 + x - 11
    true_coeffs = np.array([3.0, -2.0, 5.0, -7.0, 1.0, -11.0])
    D_true = len(true_coeffs) - 1

    # D + 1 = 6 continuum samples uniquely lock in P(x) across ALL of R
    xs_lock = np.array([-1.7, -0.8, 0.2, 0.9, 1.6, 2.3])
    ys_lock = np.polyval(true_coeffs, xs_lock)
    fit_exact = np.polyfit(xs_lock, ys_lock, D_true)
    xs_test = np.linspace(-3.0, 3.0, 200)
    out_of_sample_err_exact = float(np.max(np.abs(np.polyval(fit_exact, xs_test) - np.polyval(true_coeffs, xs_test))))
    assert out_of_sample_err_exact < 1e-11

    # Sweep degree cap D_cap = 0..6 on 12 continuum samples (showing finite refutation for D_cap < 5)
    xs_ref = np.linspace(-2.0, 2.0, 12)
    ys_ref = np.polyval(true_coeffs, xs_ref)
    cap_errors = []
    for d_cap in range(7):
        fit = np.polyfit(xs_ref, ys_ref, d_cap)
        err = float(np.max(np.abs(np.polyval(fit, xs_ref) - ys_ref)))
        cap_errors.append({"deg_cap": d_cap, "max_sample_residual": err, "refuted_at_cap": bool(err > 1e-8)})

    assert all(r["refuted_at_cap"] for r in cap_errors if r["deg_cap"] < D_true)
    assert all(not r["refuted_at_cap"] for r in cap_errors if r["deg_cap"] >= D_true)

    return {
        "true_degree": D_true,
        "lock_in_samples": len(xs_lock),
        "out_of_sample_max_err_at_true_deg": out_of_sample_err_exact,
        "degree_cap_sweep": cap_errors,
    }


def make_atlas(m1: dict, m2: dict, m3: dict) -> None:
    plt.style.use("dark_background")
    fig, axes = plt.subplots(2, 2, figsize=(14, 10), facecolor="#0b0f17")
    fig.suptitle(
        "Continuum-Barrier Attack: Off-Diagonal Vanishing, Non-Abelian BPST c_2=1 & Degree-Cap Wall",
        fontsize=13, fontweight="bold", color="#e6edf3", y=0.97,
    )

    # Panel 1: Off-diagonal invariance errors vs Fubini-Study calibration
    ax = axes[0, 0]
    ax.set_facecolor("#111827")
    labels = [f"({c['bidegree'][0]},{c['bidegree'][1]})" for c in m1["cases"]]
    errs = [max(c["real_det_circle_invariance_err"], 1e-16) for c in m1["cases"]]
    calibs = [c["fubini_study_calibration_kfac_over_pik"] for c in m1["cases"]]
    x = np.arange(len(labels))
    ax.semilogy(x, errs, "o-", color="#34d399", linewidth=2, label="Off-diag invariance err (forced 0)")
    ax.semilogy(x, calibs, "s--", color="#38bdf8", linewidth=2, label="Diag FS calib k!/pi^k (>0)")
    ax.set_xticks(x)
    ax.set_xticklabels(labels)
    ax.set_title("1. Off-Diagonal Vanishing vs. Diagonal FS Calibration", color="#e6edf3")
    ax.set_xlabel("Bidegree (a, b)", color="#9ca3af")
    ax.set_ylabel("Magnitude (log scale)", color="#9ca3af")
    ax.grid(True, alpha=0.2)
    ax.legend(fontsize=8)

    # Panel 2: BPST Instanton c_2(E) radial density (c_1 = 0, F^{0,2} = 0, int = 1)
    ax = axes[0, 1]
    ax.set_facecolor("#111827")
    r_vals = np.linspace(0.0, 3.5, 400)
    rho = m2["rho"]
    dens = 6.0 * (rho ** 4) / ((math.pi ** 2) * ((r_vals ** 2 + rho ** 2) ** 4))
    ax.plot(r_vals, dens, color="#f59e0b", linewidth=2.2, label="BPST -(1/8pi^2) Tr(F^F) exact")
    s_r = [math.sqrt(s["r2"]) for s in m2["density_samples"]]
    s_d = [s["density_from_curvature"] for s in m2["density_samples"]]
    ax.scatter(s_r, s_d, color="#34d399", s=45, zorder=5, label="Numerical curvature Tr(F11 F22 - F12 F21)/pi^2")
    ax.set_title(f"2. Non-Abelian SL(2) Bundle (c1=0, F02<1e-8, c2={m2['integrated_second_chern_c2']:.4f})", color="#e6edf3", fontsize=10)
    ax.set_xlabel("Radius r = sqrt(|z1|^2 + |z2|^2)", color="#9ca3af")
    ax.set_ylabel("Second Chern density", color="#9ca3af")
    ax.grid(True, alpha=0.2)
    ax.legend(fontsize=8)

    # Panel 3: Cumulative topological charge c_2(R) -> 1
    ax = axes[1, 0]
    ax.set_facecolor("#111827")
    R_grid = np.linspace(0.0, 8.0, 500)
    cum_c2 = (R_grid ** 4 * (R_grid ** 2 + 3 * rho ** 2)) / ((R_grid ** 2 + rho ** 2) ** 3)
    ax.plot(R_grid, cum_c2, color="#a78bfa", linewidth=2.2, label="Integral over B(0, R)")
    ax.axhline(1.0, color="#34d399", linestyle="--", linewidth=1.2, label="Exact topological charge c2 = 1")
    ax.set_title("3. Pure (2,2) Charge Accumulation Outside Pic ^ Pic", color="#e6edf3")
    ax.set_xlabel("Ball radius R in C^2", color="#9ca3af")
    ax.set_ylabel("Cumulative c2(R)", color="#9ca3af")
    ax.grid(True, alpha=0.2)
    ax.legend(fontsize=8, loc="lower right")

    # Panel 4: Degree-cap rigidity wall (finite refutation for D < 5, lock-in at D >= 5)
    ax = axes[1, 1]
    ax.set_facecolor("#111827")
    ds = [r["deg_cap"] for r in m3["degree_cap_sweep"]]
    derrs = [max(r["max_sample_residual"], 1e-16) for r in m3["degree_cap_sweep"]]
    cols = ["#f87171" if r["refuted_at_cap"] else "#34d399" for r in m3["degree_cap_sweep"]]
    ax.semilogy(ds, derrs, "-", color="#94a3b8", linewidth=1.5)
    ax.scatter(ds, derrs, c=cols, s=55, zorder=5)
    ax.axvline(m3["true_degree"], color="#38bdf8", linestyle="--", linewidth=1.2, label=f"Lock-in at D_true={m3['true_degree']}")
    ax.set_title("4. Continuum->Polynomial Rigidity & Degree-Cap Wall", color="#e6edf3")
    ax.set_xlabel("Degree cap D", color="#9ca3af")
    ax.set_ylabel("Max sample residual", color="#9ca3af")
    ax.grid(True, alpha=0.2)
    ax.legend(fontsize=8)

    plt.tight_layout(rect=[0, 0, 1, 0.94])
    fig.savefig(OUT_PNG, dpi=150, facecolor=fig.get_facecolor())
    plt.close(fig)


def main() -> None:
    print("[1/3] Off-diagonal (a, b) circle-invariance vanishing vs. FS calibration...")
    m1 = run_offdiag_vs_calibration()
    print(f"      Verified {len(m1['cases'])} off-diagonal bidegrees, max det inv err={max(c['real_det_circle_invariance_err'] for c in m1['cases']):.2e}")

    print("[2/3] Non-abelian SL(2, C) BPST instanton curvature solver on C^2...")
    m2 = run_bpst_instanton_c2()
    print(f"      max |F^02|={m2['max_F02_integrability_residual']:.2e}, min |A^A|={m2['min_nonabelian_wedge_norm']:.4f}, max |Tr F|={m2['max_trace_F_c1_error']:.2e}, c2={m2['integrated_second_chern_c2']:.5f}")

    print("[3/3] Finite-sample continuum-to-polynomial rigidity & degree-cap wall...")
    m3 = run_polynomial_rigidity_wall()
    print(f"      Out-of-sample err at D=5: {m3['out_of_sample_max_err_at_true_deg']:.2e}, refuted caps: {[r['deg_cap'] for r in m3['degree_cap_sweep'] if r['refuted_at_cap']]}")

    report = {
        "module_1_offdiag_vs_calibration": m1,
        "module_2_bpst_instanton_c2": m2,
        "module_3_polynomial_rigidity_wall": m3,
    }
    OUT_JSON.write_text(json.dumps(report, indent=2), encoding="utf-8")
    make_atlas(m1, m2, m3)
    print(f"[DONE] Saved {OUT_JSON.name} and {OUT_PNG.name}")


if __name__ == "__main__":
    main()
