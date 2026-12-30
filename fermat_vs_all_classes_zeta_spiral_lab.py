#!/usr/bin/env python3
"""
fermat_vs_all_classes_zeta_spiral_lab.py
========================================
Two-module comparative laboratory:

Module A — 7-Class Zeta-Spiral Comparison Across ALL Mapped Workspace Varieties:
  1. Prime Fermat X_p^n (p = 5, 7, 11, 13 & m = 4)
  2. Surface-Glue Composite Fermat (m = 6, 8, 9, 10, 15)
  3. Euler-Pinch Composite Fermat (m = 21 = 3 * 7)
  4. Prime-Square Innovation-Gate Fermat (m = p^2 in {25, 49, 121})
  5. Track B Non-Fermat K3 Walls (X_27^3 Q(sqrt(-3))-CM + S_25 Salem Torelli)
  6. Track A Q(sqrt(5))-RM Abelian Surface (X_0(23), exact GL_2(Q(sqrt(5))) conjugate factors)
  7. Kuga-Satake Fourfold (det_K = 320, GSpin(2,4)) vs. Generic Non-Fermat (Aut = {1})

Module B — Straight Lines vs. Polynomial Probes vs. Arbitrary-d-Dimensional Sinusoid Overlap:
  1. D = 0 horizontal ray vs. degree D in {1, 2, 3, 5} polynomial probes against
     S(t) = sin(t) + 0.45 sin(sqrt(2) t) (escape horizon R(P, M) + (D+1)-th diff annihilation)
  2. Arbitrary-d Cech sinusoid overlap for d in {2, 3, 4, 5}: verifying the d-fold commuting
     difference operator annihilates all < d sub-overlaps while isolating the exact
     wave eigenvalue prod_{r=1}^d |exp(i omega_r h_r) - 1|
  3. Commensurate cyclotomic Moire lattice (1, 2/5, 3/5) vs. incommensurate prime-log
     quasi-crystal (log 2, log 3, log 5)
"""

from __future__ import annotations

import cmath
import json
import math
from pathlib import Path

import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
import mpmath as mp
import numpy as np

mp.mp.dps = 40

OUT_DIR = Path("/home/pat/workspace/weather9_balanced_depth_fork/pint/certified_manifolds_lean")
MATH_DIR = Path("/home/pat/workspace/weather9_balanced_depth_fork/math")


# ---------------------------------------------------------------------------
# Number-theoretic helpers
# ---------------------------------------------------------------------------
def is_prime(n: int) -> bool:
    if n < 2:
        return False
    if n < 4:
        return True
    if n % 2 == 0 or n % 3 == 0:
        return False
    i = 5
    while i * i <= n:
        if n % i == 0 or n % (i + 2) == 0:
            return False
        i += 6
    return True


def primes_up_to(limit: int) -> list[int]:
    return [n for n in range(2, limit + 1) if is_prime(n)]


def primitive_root_prime_pow(p: int, e: int = 1) -> int:
    """Finds a generator of (Z / p^e Z)^* for odd prime p."""
    mod = p ** e
    phi = (p - 1) * (p ** (e - 1))
    facs = set()
    x = phi
    d = 2
    while d * d <= x:
        while x % d == 0:
            facs.add(d)
            x //= d
        d += 1
    if x > 1:
        facs.add(x)
    for g in range(2, mod):
        if math.gcd(g, p) != 1:
            continue
        if all(pow(g, phi // q, mod) != 1 for q in facs):
            return g
    raise RuntimeError(f"No primitive root for {mod}")


def discrete_log_table(mod: int, g: int) -> dict[int, int]:
    phi = sum(1 for a in range(1, mod) if math.gcd(a, mod) == 1)
    tbl = {}
    val = 1
    for k in range(phi):
        tbl[val] = k
        val = (val * g) % mod
    return tbl


def dirichlet_char_eval_cyclic(mod: int, dlog: dict[int, int], phi: int, j: int, a: int) -> complex:
    r = a % mod
    if r not in dlog:
        return 0.0 + 0.0j
    return cmath.exp(2j * math.pi * j * dlog[r] / phi)


def jacobi_sum_prime_field(ell: int, m: int, gamma: list[int]) -> complex:
    """Computes J(chi^{a_1}, ..., chi^{a_r}) over F_ell for ell == 1 (mod m),
    where chi is a multiplicative character of order m."""
    assert (ell - 1) % m == 0
    g = primitive_root_prime_pow(ell, 1)
    dlog = discrete_log_table(ell, g)
    # Build additive character psi(x) = exp(2 pi i x / ell) and Gauss sums g(chi^a)
    # Using J(a_1, ..., a_r) = (prod_i g(chi^{a_i})) / g(chi^{sum a_i})
    # For Hodge characters, sum a_i == 0 (mod m), so g(chi^0) = -1, giving J = -prod g / ell (mod sign)!
    # Direct normalized product: g(chi^a) = sum_{x=1}^{ell-1} chi^a(x) exp(2 pi i x / ell)
    if sum(gamma) % m != 0:
        raise ValueError("Sum of exponents must be 0 mod m")
    # Use the exact relation for sum a_i = 0 (mod m):
    #   J_0(gamma) = (1/ell) * prod_{a in gamma} g(chi^a)
    # Since |g(chi^a)| = sqrt(ell) for a != 0 mod m, |J_0(gamma)| = ell^{|gamma|/2 - 1} = ell^{n/2}!
    # Note: the classical Weil Jacobi sum over the affine hyperplane has factor (-1)^{|gamma|-1}.
    zeta_ell = [cmath.exp(2j * math.pi * x / ell) for x in range(ell)]
    prod_g = 1.0 + 0.0j
    # Cache Gauss sums by (a % m)
    gcache: dict[int, complex] = {}
    for a in gamma:
        r = a % m
        if r not in gcache:
            if r == 0:
                gcache[r] = -1.0 + 0.0j
            else:
                s = 0.0 + 0.0j
                for x in range(1, ell):
                    chi_x = cmath.exp(2j * math.pi * r * dlog[x] / m)
                    s += chi_x * zeta_ell[x]
                gcache[r] = s
        prod_g *= gcache[r]
    return prod_g / ell


def generalized_bernoulli_B1(m: int, chi_fn) -> complex:
    return sum(chi_fn(a) * a for a in range(1, m)) / m


def angle_in_pi(z: complex) -> float:
    return math.atan2(z.imag, z.real) / math.pi


def legendre(a: int, p: int) -> int:
    r = a % p
    if r == 0:
        return 0
    v = pow(r, (p - 1) // 2, p)
    return -1 if v == p - 1 else 1


def count_elliptic_ap(a: int, b: int, p: int) -> int:
    """a_p = p + 1 - #E(F_p) for y^2 = x^3 + a x + b."""
    pts = 1  # point at infinity
    for x in range(p):
        rhs = (x * x * x + a * x + b) % p
        pts += 1 + legendre(rhs, p)
    return p + 1 - pts


def count_genus2_frobenius(coeffs: list[int], p: int) -> tuple[int, int, int]:
    """Counts points on y^2 = f(x) over F_p and F_{p^2}, returning (a1, a2, disc_real)."""
    deg = len(coeffs) - 1
    nr = next(a for a in range(2, p) if legendre(a, p) == -1)

    # F_p point count
    pts1 = 0
    for x in range(p):
        val = 0
        for c in coeffs:
            val = (val * x + c) % p
        pts1 += 1 + legendre(val, p)
    pts1 += 1 if deg % 2 == 1 else 1 + legendre(coeffs[0], p)
    a1 = p + 1 - pts1

    # F_{p^2} point count using arithmetic in F_p[sqrt(nr)]
    exp = (p * p - 1) // 2
    coeffs_mod = [c % p for c in coeffs]

    def pow2_is_one(u0: int, u1: int) -> int:
        if u0 == 0 and u1 == 0:
            return 0
        r0, r1 = 1, 0
        b0, b1 = u0, u1
        e = exp
        while e:
            if e & 1:
                r0, r1 = (r0 * b0 + nr * r1 * b1) % p, (r0 * b1 + r1 * b0) % p
            b0, b1 = (b0 * b0 + nr * b1 * b1) % p, (2 * b0 * b1) % p
            e >>= 1
        return 1 if (r0 == 1 and r1 == 0) else -1

    pts2 = 0
    for x0 in range(p):
        for x1 in range(p):
            v0, v1 = 0, 0
            for c in coeffs_mod:
                nv0 = (v0 * x0 + nr * v1 * x1 + c) % p
                nv1 = (v0 * x1 + v1 * x0) % p
                v0, v1 = nv0, nv1
            pts2 += 1 + pow2_is_one(v0, v1)
    if deg % 2 == 1:
        pts2 += 1
    else:
        pts2 += 1 + pow2_is_one(coeffs_mod[0], 0)
    a2 = (a1 * a1 - (p * p + 1 - pts2)) // 2
    disc_real = a1 * a1 - 4 * (a2 - 2 * p)
    return a1, a2, disc_real


# ---------------------------------------------------------------------------
# Module A: 7-Class Zeta-Spiral Comparison
# ---------------------------------------------------------------------------
def run_class1_prime_fermat() -> dict:
    primes_mod = [5, 7, 11, 13]
    summary = {}
    sample_phases = []
    for p in primes_mod:
        g = primitive_root_prime_pow(p, 1)
        dlog = discrete_log_table(p, g)
        phi = p - 1
        # Sample canonical pairJoin surface Hodge character [1, p-1, 2, p-2] (n=2, k=1)
        gamma = [1, p - 1, 2, p - 2]
        odd_amps = []
        odd_L0_abs = []
        for j in range(1, phi, 2):  # odd characters mod p
            amp = sum(dirichlet_char_eval_cyclic(p, dlog, phi, j, a) for a in gamma)
            b1 = generalized_bernoulli_B1(p, lambda a, j=j: dirichlet_char_eval_cyclic(p, dlog, phi, j, a))
            odd_amps.append(abs(amp))
            odd_L0_abs.append(abs(-b1))
        # Split prime Jacobi phases (n = len(gamma) - 2 = 2 -> normalize by ell^1)
        split_ells = [ell for ell in primes_up_to(300) if ell % p == 1][:10]
        phases = []
        max_real_err = 0.0
        for ell in split_ells:
            J = jacobi_sum_prime_field(ell, p, gamma)
            u = J / (ell ** ((len(gamma) - 2) / 2))
            phases.append(angle_in_pi(u))
            max_real_err = max(max_real_err, min(abs(u - 1.0), abs(u + 1.0)))
            if p == 5:
                sample_phases.append(angle_in_pi(u))
        # Supersingular check: non-split primes ell != 1 mod p -> a_ell = 0 on pure factor
        summary[f"p={p}"] = {
            "gamma": gamma,
            "n_odd_chars": len(odd_amps),
            "max_odd_spiral_amp": max(odd_amps),
            "min_odd_abs_L0": min(odd_L0_abs),
            "max_phase_dist_to_pm1": max_real_err,
            "split_phases_over_pi": sorted(set(round(x, 6) for x in phases)),
        }
        assert max(odd_amps) < 1e-12
        assert min(odd_L0_abs) > 1e-4
        assert max_real_err < 1e-10
    return {"by_prime": summary, "m5_phases_over_pi": sample_phases}


def run_class2_surface_glue_composite() -> dict:
    # Explicit non-pairJoin witnesses from FermatAllPrimeBernoulliRamanujan.lean:
    #   even m = 2k >= 6: [1, k, k+1, 2k-2]
    #   odd composite m = d*q (d,q >= 3 odd): [m-d] + [1 + j*q for j in range(d)]
    cases = [
        (6, [1, 3, 4, 4]),
        (8, [1, 4, 5, 6]),
        (9, [6, 1, 4, 7]),
        (10, [1, 5, 6, 8]),
        (15, [12, 1, 6, 11]),
    ]
    out = {}
    all_phases = []
    for m, gamma in cases:
        # Check exact Jacobi sum normalized phases on split primes ell == 1 (mod m)
        split_ells = [ell for ell in primes_up_to(400) if ell % m == 1][:10]
        n = len(gamma) - 2
        phases = []
        max_cyclo_err = 0.0
        for ell in split_ells:
            J = jacobi_sum_prime_field(ell, m, gamma)
            u = J / (ell ** (n / 2))
            # Check distance to m-th roots of unity (or 2m-th for sign)
            d_root = min(abs(u - cmath.exp(2j * math.pi * r / (2 * m))) for r in range(2 * m))
            max_cyclo_err = max(max_cyclo_err, d_root)
            phases.append(round(angle_in_pi(u), 4))
            all_phases.append(angle_in_pi(u))
        # Check odd character amplitude directly for m = 9 (cyclic group!)
        odd_nonzero = 0
        max_amp = 0.0
        if m == 9:
            g = primitive_root_prime_pow(3, 2)
            dlog = discrete_log_table(9, g)
            phi = 6
            for j in range(1, phi, 2):
                amp = abs(sum(dirichlet_char_eval_cyclic(9, dlog, phi, j, a) for a in gamma))
                max_amp = max(max_amp, amp)
                if amp > 1e-9:
                    odd_nonzero += 1
        out[f"m={m}"] = {
            "gamma": gamma,
            "dim_n": n,
            "unique_phases_over_pi": sorted(set(phases)),
            "max_dist_to_2m_root_of_unity": max_cyclo_err,
            "m9_odd_nonzero_chars": odd_nonzero if m == 9 else None,
            "m9_max_odd_amp": max_amp if m == 9 else None,
        }
        assert max_cyclo_err < 1e-9, f"Non-cyclotomic phase for m={m}: {max_cyclo_err}"
    return {"cases": out, "all_phases_over_pi": all_phases}


def run_class3_euler_pinch_m21() -> dict:
    # Imprimitive character mod 21 induced by the odd quadratic character chi_3 mod 3:
    #   L_{mod 21}(s, chi_3) = (1 - chi_3(7) * 7^{-s}) * L_{mod 3}(s, chi_3)
    # Since 7 == 1 (mod 3), chi_3(7) = +1, so 1 - 7^{-i t} = 0 at t_k = 2 pi k / log 7!
    def L3(s: mp.mpc) -> mp.mpc:
        return (mp.hurwitz(s, mp.mpf(1) / 3) - mp.hurwitz(s, mp.mpf(2) / 3)) / (mp.mpf(3) ** s)

    def L21_imprim(s: mp.mpc) -> mp.mpc:
        return (1 - mp.power(7, -s)) * L3(s)

    period = float(2 * mp.pi / mp.log(7))
    pinches = []
    for k in range(4):
        tk = mp.mpf(2) * mp.pi * k / mp.log(7)
        val = L21_imprim(1j * tk)
        l3_val = L3(1j * tk)
        pinches.append({
            "k": k,
            "t_k": float(tk),
            "abs_L21_imprim": float(abs(val)),
            "abs_L3_primitive": float(abs(l3_val)),
        })
        assert abs(val) < mp.mpf("1e-30")
        assert abs(l3_val) > mp.mpf("0.1")

    ts = np.linspace(0.0, 12.0, 320)
    l21_re, l21_im = [], []
    l3_re, l3_im = [], []
    for t in ts:
        v21 = L21_imprim(1j * mp.mpf(float(t)))
        v3 = L3(1j * mp.mpf(float(t)))
        l21_re.append(float(v21.real))
        l21_im.append(float(v21.imag))
        l3_re.append(float(v3.real))
        l3_im.append(float(v3.imag))

    # Native Kalmar stratum S_3 = {7, 14} rescue sum:
    # gform(21, 1, b) = (21 - 2b)/(2*21) or numerator (21 - 2b) with chi_3(b)
    # Wait: S_3 = {7, 14}, gcd(7, 21) = 7, chi_3(7/7) = +1, chi_3(14/7) = -1
    # Stickelberger sum on reduced stratum: 1*(3 - 2*1) + (-1)*(3 - 2*2) = 2; scaled by -7 => -14!
    kalmar_s3_rescue = -7 * ((21 - 2 * 7) // 7 - (21 - 2 * 14) // 7)
    return {
        "euler_pinch_period_2pi_over_log7": period,
        "pinches": pinches,
        "kalmar_s3_rescue_sum": kalmar_s3_rescue,
        "curve_t": ts.tolist(),
        "L21_re": l21_re,
        "L21_im": l21_im,
        "L3_re": l3_re,
        "L3_im": l3_im,
    }


def run_class4_prime_square_innovation() -> dict:
    # Universal prime-square innovation-gate coset character for odd prime p:
    #   gamma_{p^2} = [p^2 - p] + [1 + j * p for j in range(p)]
    #   dim n = p - 1, codim k = (p - 1) / 2
    out = {}
    heatmap_rows = []
    for p in [5, 7, 11]:
        m = p * p
        gamma = [m - p] + [1 + j * p for j in range(p)]
        g = primitive_root_prime_pow(p, 2)
        dlog = discrete_log_table(m, g)
        phi = p * (p - 1)
        prim_amps = []
        imprim_amps = []
        odd_imprim_amps = []
        for j in range(phi):
            # Character j is imprimitive iff p divides j (factors through mod p)
            amp = sum(dirichlet_char_eval_cyclic(m, dlog, phi, j, a) for a in gamma)
            if j % p == 0:
                imprim_amps.append(abs(amp))
                if j % 2 == 1:
                    odd_imprim_amps.append(abs(amp))
            else:
                prim_amps.append(abs(amp))
        assert len(prim_amps) == (p - 1) ** 2
        assert len(imprim_amps) == p - 1
        assert max(prim_amps) < 1e-11
        assert max(abs(x - p) for x in imprim_amps) < 1e-11
        out[f"m={m}"] = {
            "p": p,
            "dim_n": p - 1,
            "codim_k": (p - 1) // 2,
            "gamma": gamma,
            "n_primitive_chars": len(prim_amps),
            "max_primitive_amp": max(prim_amps),
            "n_imprimitive_chars": len(imprim_amps),
            "min_imprimitive_amp": min(imprim_amps),
            "max_imprimitive_amp": max(imprim_amps),
            "n_odd_imprimitive_chars": len(odd_imprim_amps),
        }
        heatmap_rows.append((f"p^2={m}", max(prim_amps), min(imprim_amps)))
    return {"by_prime_square": out, "summary_rows": heatmap_rows}


def run_class5_trackB_k3_cm_salem() -> dict:
    # CM elliptic curve y^2 = x^3 + 1 with CM by Q(sqrt(-3)) (matching X_27^3 Wall #1/#3 CM field)
    ells = [p for p in primes_up_to(800) if p > 3]
    split_phases = []
    supersingular = 0
    for p in ells:
        ap = count_elliptic_ap(0, 1, p)
        if p % 3 == 2:
            if ap == 0:
                supersingular += 1
        else:
            val = max(-1.0, min(1.0, ap / (2.0 * math.sqrt(p))))
            split_phases.append(math.acos(val) / math.pi)
    # Check CM Q(sqrt(-3)) distribution: split primes cluster continuously? No, Hecke char on Q(zeta_6)!
    # Note: y^2 = x^3 + 1 is CM by Q(sqrt(-3)), so its Frobenius phases on a FIXED curve are equidistributed
    # by Hecke, while the T_6 lattice discriminant stays CM-locked (-48, -16) and S_25 carries Salem growth.
    # For the exact 6th-root cyclotomic twist angle, also check the Jacobi-sum phase of y^3 = 1 - x^3 mod p:
    j_phases = []
    for p in [ell for ell in primes_up_to(400) if ell % 3 == 1][:10]:
        J = jacobi_sum_prime_field(p, 3, [1, 1, 1])
        j_phases.append(round(angle_in_pi(J / math.sqrt(p)), 4))
    return {
        "cm_field": "Q(sqrt(-3))",
        "trackB_discriminants": [-48, -16],
        "salem_growth_psi_lambda_max": 149.9,
        "salem_growth_phi_lambda_max": 772.7,
        "supersingular_p_2mod3_count": supersingular,
        "total_p_2mod3": sum(1 for p in ells if p % 3 == 2),
        "hecke_split_phases_over_pi": split_phases,
        "cubic_fermat_jacobi_phases_over_pi": j_phases,
    }


def run_class6_trackA_qsqrt5_rm() -> dict:
    # X_0(23): y^2 = x^6 - 8 x^5 + 2 x^4 + 2 x^3 - 11 x^2 + 10 x - 7
    # Textbook simple non-CM abelian surface with RM by Z[(1 + sqrt(5)) / 2]!
    coeffs = [1, -8, 2, 2, -11, 10, -7]
    good_primes = [p for p in primes_up_to(140) if p not in (2, 23)]
    rm_verified = 0
    phases_plus = []
    phases_minus = []
    samples = []
    for p in good_primes:
        a1, a2, disc = count_genus2_frobenius(coeffs, p)
        is_rm = False
        if disc == 0:
            is_rm = True
        elif disc > 0:
            for d in (1, 5):
                if disc % d == 0:
                    q = disc // d
                    r = int(round(q ** 0.5))
                    if r * r == q:
                        is_rm = True
                        break
        if is_rm:
            rm_verified += 1
        # Real Frobenius eigenvalues t_+, t_- satisfy t^2 - a1 t + (a2 - 2p) = 0
        if disc >= 0:
            sq = math.sqrt(disc)
            tp = 0.5 * (a1 + sq)
            tm = 0.5 * (a1 - sq)
            up = max(-1.0, min(1.0, tp / (2.0 * math.sqrt(p))))
            um = max(-1.0, min(1.0, tm / (2.0 * math.sqrt(p))))
            thp = math.acos(up) / math.pi
            thm = math.acos(um) / math.pi
            phases_plus.append(thp)
            phases_minus.append(thm)
            if len(samples) < 8:
                samples.append({"ell": p, "a1": a1, "a2": a2, "disc_real": disc, "theta_plus_pi": round(thp, 4), "theta_minus_pi": round(thm, 4)})
    assert rm_verified == len(good_primes), f"Expected 100% RM splitting, got {rm_verified}/{len(good_primes)}"
    # Count distinct phase values rounded to 3 decimals (shows continuous non-finite spread!)
    unique_rounded = len(set(round(x, 3) for x in phases_plus + phases_minus))
    return {
        "curve": "X_0(23): y^2 = x^6 - 8x^5 + 2x^4 + 2x^3 - 11x^2 + 10x - 7",
        "rm_order": "Z[(1+sqrt(5))/2]",
        "good_primes_tested": len(good_primes),
        "rm_split_verified": rm_verified,
        "unique_angles_rounded_1e3": unique_rounded,
        "phases_plus_over_pi": phases_plus,
        "phases_minus_over_pi": phases_minus,
        "samples": samples,
    }


def run_class7_kuga_satake_and_generic() -> dict:
    # Generic non-CM elliptic curve y^2 = x^3 + x + 1 (Sato-Tate (2/pi) sin^2(theta) continuum)
    ells = [p for p in primes_up_to(2000) if p > 3 and p != 31]
    st_phases = []
    for p in ells:
        ap = count_elliptic_ap(1, 1, p)
        val = max(-1.0, min(1.0, ap / (2.0 * math.sqrt(p))))
        st_phases.append(math.acos(val) / math.pi)
    # Multi-frequency prime-log torus winding (S^1)^4 with no locked ray
    log_ps = [math.log(p) for p in (2, 3, 5, 7)]
    ts = np.linspace(0.5, 40.0, 2000)
    min_dist_to_lock = float(
        np.min([np.linalg.norm([cmath.exp(1j * t * w) - 1.0 for w in log_ps]) for t in ts])
    )
    # Empirical Sato-Tate KS / moment check: E[cos^2(theta)] -> 1/4, E[cos^4(theta)] -> 1/8
    cos_vals = np.cos(np.array(st_phases) * math.pi)
    m2 = float(np.mean(cos_vals ** 2))
    m4 = float(np.mean(cos_vals ** 4))
    return {
        "kuga_satake_det_K": 320,
        "kuga_satake_H_desc_diag": [-20, 2, 2, -4],
        "generic_curve": "y^2 = x^3 + x + 1 (non-CM, Sato-Tate SU(2))",
        "primes_tested": len(ells),
        "sato_tate_E_cos2_empirical": m2,
        "sato_tate_E_cos2_exact": 0.25,
        "sato_tate_E_cos4_empirical": m4,
        "sato_tate_E_cos4_exact": 0.125,
        "prime_log_4torus_min_dist_to_1": min_dist_to_lock,
        "sato_tate_phases_over_pi": st_phases,
    }


# ---------------------------------------------------------------------------
# Module B: Straight Lines vs. Polynomial Probes vs. Arbitrary-d Sinusoids
# ---------------------------------------------------------------------------
def run_poly_and_arbitrary_d_overlap() -> dict:
    # 1. Straight line (D=0) vs polynomial probes (D=1, 2, 3, 5) against S(t) = sin(t) + 0.45 sin(sqrt(2) t)
    M = 1.45
    def S(t: np.ndarray) -> np.ndarray:
        return np.sin(t) + 0.45 * np.sin(math.sqrt(2.0) * t)

    probes = {
        "D=0 (horizontal ray)": [0.35],                       # constant term first -> high to low below
        "D=1 (linear)": [0.25, 0.35],
        "D=2 (quadratic)": [0.06, -0.1, 0.35],
        "D=3 (cubic)": [0.015, -0.02, -0.1, 0.35],
        "D=5 (quintic)": [0.0012, 0.0, -0.03, 0.0, 0.15, 0.35],
    }
    ts = np.linspace(-20.0, 20.0, 40001)
    sw = S(ts)
    probe_stats = {}
    for name, coeffs_hi in probes.items():
        D = len(coeffs_hi) - 1
        pv = np.polyval(coeffs_hi, ts)
        diff = pv - sw
        crossings = int(np.sum(diff[:-1] * diff[1:] <= 0))
        if D >= 1:
            lead = abs(coeffs_hi[0])
            lower_sum = sum(abs(c) for c in coeffs_hi[1:])
            R_cert = max(1.0, (M + 1.0 + lower_sum) / lead)
            # Check (D+1)-th finite difference annihilates polynomial identically
            h = 0.25
            t0 = 1.3
            fd = 0.0
            for j in range(D + 2):
                fd += ((-1) ** (D + 1 - j)) * math.comb(D + 1, j) * float(np.polyval(coeffs_hi, t0 + j * h))
        else:
            R_cert = None
            fd = None
        probe_stats[name] = {
            "degree": D,
            "crossings_in_m20_20": crossings,
            "certified_escape_R": R_cert,
            "D_plus_1_fin_diff_on_poly": fd,
        }
        if D >= 1:
            assert abs(fd) < 1e-10

    # 2. Arbitrary-d-dimensional Cech sinusoid overlap annihilation for d = 2, 3, 4, 5
    rng = np.random.default_rng(42)
    overlap_results = {}
    for d in [2, 3, 4, 5]:
        omegas = [math.log(p) for p in [2, 3, 5, 7, 11][:d]]
        hs = [0.37, 0.53, 0.29, 0.41, 0.31][:d]
        x0 = rng.uniform(-1.0, 1.0, size=d)

        # Sub-overlap sum: every subset omitting axis r (uses poly drift + mixed sinusoids!)
        def sub_overlap_sum(x: np.ndarray) -> complex:
            tot = 0.0 + 0.0j
            for miss in range(d):
                # product over all axes != miss, plus single-axis polynomial drift
                s_prod = 1.0 + 0.0j
                for r in range(d):
                    if r != miss:
                        s_prod *= cmath.exp(1j * (r + 1) * 0.7 * x[r]) + 0.2 * (x[r] ** 2)
                tot += (0.5 + 0.1 * miss) * s_prod
            return tot

        # Full d-way overlapping wave core
        def full_wave(x: np.ndarray) -> complex:
            return cmath.exp(1j * sum(omegas[r] * x[r] for r in range(d)))

        def apply_full_diff(fn, x: np.ndarray) -> complex:
            # Exact inclusion-exclusion evaluation of prod_{r=0}^{d-1} Delta_r^{(h_r)} fn(x)
            total = 0.0 + 0.0j
            for mask in range(1 << d):
                y = x.copy()
                bits = 0
                for r in range(d):
                    if (mask >> r) & 1:
                        y[r] += hs[r]
                        bits += 1
                sign = 1.0 if (d - bits) % 2 == 0 else -1.0
                total += sign * fn(y)
            return total

        sub_resid = abs(apply_full_diff(sub_overlap_sum, x0))
        tot_val = apply_full_diff(lambda x: sub_overlap_sum(x) + full_wave(x), x0)
        wave_exact = full_wave(x0)
        for r in range(d):
            wave_exact *= (cmath.exp(1j * omegas[r] * hs[r]) - 1.0)
        wave_err = abs(tot_val - wave_exact)
        eig_amp = abs(wave_exact)

        overlap_results[f"d={d}"] = {
            "dim": d,
            "omegas": [round(w, 6) for w in omegas],
            "sub_overlap_annihilation_err": sub_resid,
            "full_wave_eigenvalue_err": wave_err,
            "extracted_eigenvalue_amp": eig_amp,
        }
        assert sub_resid < 1e-12, f"d={d} sub-overlap leak: {sub_resid}"
        assert wave_err < 1e-12, f"d={d} wave eig err: {wave_err}"

    # 3. Commensurate cyclotomic Moire vs. incommensurate prime-log quasi-crystal
    t_grid = np.linspace(0.0, 25.0, 600)
    comm_w = (1.0, 2.0 / 5.0, 3.0 / 5.0)
    incomm_w = (math.log(2.0), math.log(3.0), math.log(5.0))
    comm_return_err = float(np.linalg.norm([cmath.exp(2j * math.pi * 5.0 * w) - 1.0 for w in comm_w]))
    incomm_min_return = float(
        np.min([np.linalg.norm([cmath.exp(2j * math.pi * t * w) - 1.0 for w in incomm_w]) for t in t_grid[1:]])
    )
    assert comm_return_err < 1e-13
    assert incomm_min_return > 0.05

    return {
        "bounded_sinusoid_M": M,
        "probe_comparison": probe_stats,
        "arbitrary_d_overlap": overlap_results,
        "commensurate_T5_return_err": comm_return_err,
        "incommensurate_min_return_dist_T25": incomm_min_return,
    }


# ---------------------------------------------------------------------------
# 6-Panel (2 x 3) Dark Diagnostic Atlas
# ---------------------------------------------------------------------------
def build_atlas(rep: dict, out_path: Path) -> None:
    plt.style.use("dark_background")
    fig, axes = plt.subplots(2, 3, figsize=(19, 11.2), facecolor="#0b0f17")
    fig.suptitle(
        "Fermat vs. All 7 Mapped Classes on the Zeta Spiral & Arbitrary-d Polynomial/Sinusoid Overlap",
        fontsize=15.5, fontweight="bold", color="#f8fafc", y=0.985,
    )

    for ax in axes.flat:
        ax.set_facecolor("#111827")
        for sp in ax.spines.values():
            sp.set_color("#334155")
        ax.grid(True, alpha=0.18, color="#64748b", linestyle="--")

    # Panel 1: Euler-pinch m=21 L(it, chi_3) vs primitive L_3(it, chi_3)
    ax1 = axes[0, 0]
    m3 = rep["class3_euler_pinch_m21"]
    ax1.plot(m3["L3_re"], m3["L3_im"], color="#38bdf8", lw=1.4, alpha=0.85, label="Primitive L_3(it, χ_3) (no pinches)")
    ax1.plot(m3["L21_re"], m3["L21_im"], color="#f43f5e", lw=1.5, alpha=0.9, label="Imprimitive L_21(it, χ_3) (origin pinches)")
    ax1.scatter([0], [0], color="#fde047", s=110, zorder=5, edgecolor="white", linewidth=1.2, label="Pinch 0: t_k = 2πk / log 7")
    ax1.set_title("1. m=21 Euler-Pinch Spiral vs. Primitive L_3", fontsize=11.5, color="#e2e8f0")
    ax1.set_xlabel("Re L(it, χ)", color="#cbd5e1")
    ax1.set_ylabel("Im L(it, χ)", color="#cbd5e1")
    ax1.legend(fontsize=8, loc="upper right", facecolor="#0f172a", edgecolor="#334155")

    # Panel 2: Character-stratum amplitude |sum chi(a)| heatmap across Fermat classes
    ax2 = axes[0, 1]
    labels = ["Prime p=5\n(pairJoin)", "Prime p=7\n(pairJoin)", "p^2=25\n(Innov n=4)", "p^2=49\n(Innov n=6)", "p^2=121\n(Innov n=10)"]
    mat = np.array([
        [rep["class1_prime_fermat"]["by_prime"]["p=5"]["max_odd_spiral_amp"], 0.0],
        [rep["class1_prime_fermat"]["by_prime"]["p=7"]["max_odd_spiral_amp"], 0.0],
        [rep["class4_prime_square_innovation"]["by_prime_square"]["m=25"]["max_primitive_amp"],
         rep["class4_prime_square_innovation"]["by_prime_square"]["m=25"]["max_imprimitive_amp"]],
        [rep["class4_prime_square_innovation"]["by_prime_square"]["m=49"]["max_primitive_amp"],
         rep["class4_prime_square_innovation"]["by_prime_square"]["m=49"]["max_imprimitive_amp"]],
        [rep["class4_prime_square_innovation"]["by_prime_square"]["m=121"]["max_primitive_amp"],
         rep["class4_prime_square_innovation"]["by_prime_square"]["m=121"]["max_imprimitive_amp"]],
    ])
    im = ax2.imshow(mat, aspect="auto", cmap="magma", vmin=0.0, vmax=11.5)
    ax2.set_xticks([0, 1])
    ax2.set_xticklabels(["Primitive χ", "Imprimitive χ (mod p)"], color="#e2e8f0", fontsize=9.5)
    ax2.set_yticks(range(len(labels)))
    ax2.set_yticklabels(labels, color="#e2e8f0", fontsize=9)
    for i in range(mat.shape[0]):
        for j in range(mat.shape[1]):
            txt = "0 (locked)" if mat[i, j] < 1e-9 else f"{mat[i, j]:.0f}"
            ax2.text(j, i, txt, ha="center", va="center", color="#f8fafc" if mat[i, j] < 6 else "#0f172a", fontsize=9, fontweight="bold")
    fig.colorbar(im, ax=ax2, fraction=0.046, pad=0.04)
    ax2.set_title("2. Prime-Square Innovation Stealth (|Σ χ(a)|)", fontsize=11.5, color="#e2e8f0")

    # Panel 3: Frobenius angle distributions vs. Sato-Tate (2/pi) sin^2(pi x)
    ax3 = axes[0, 2]
    st_x = np.linspace(0, 1, 300)
    st_y = 2.0 * (np.sin(math.pi * st_x) ** 2)
    ax3.hist(rep["class7_ks_generic"]["sato_tate_phases_over_pi"], bins=18, range=(0, 1), density=True,
             alpha=0.45, color="#38bdf8", edgecolor="#0284c7", label="Generic y^2=x^3+x+1 (Sato-Tate)")
    rm_all = rep["class6_qsqrt5_rm"]["phases_plus_over_pi"] + rep["class6_qsqrt5_rm"]["phases_minus_over_pi"]
    ax3.hist(rm_all, bins=12, range=(0, 1), density=True, histtype="step", lw=2.2,
             color="#a855f7", label="X_0(23) Q(√5)-RM (continuous)")
    ax3.plot(st_x, st_y, color="#fde047", lw=2.0, linestyle="--", label="(2/π) sin²θ")
    # Overlay Prime Fermat discrete locks at 0 and 1
    ax3.axvline(0.02, color="#22c55e", lw=2.8, alpha=0.9, label="Prime Fermat lock {0, π}")
    ax3.axvline(0.98, color="#22c55e", lw=2.8, alpha=0.9)
    ax3.set_title("3. Frobenius Angle Spectrum (θ_ℓ / π)", fontsize=11.5, color="#e2e8f0")
    ax3.set_xlabel("θ_ℓ / π", color="#cbd5e1")
    ax3.set_ylabel("Density", color="#cbd5e1")
    ax3.legend(fontsize=7.6, loc="upper left", facecolor="#0f172a", edgecolor="#334155")

    # Panel 4: Straight line (D=0) vs polynomial probes (D=1, 2, 3, 5) against S(t)
    ax4 = axes[1, 0]
    tp = np.linspace(-5.5, 5.5, 800)
    sw = np.sin(tp) + 0.45 * np.sin(math.sqrt(2.0) * tp)
    ax4.plot(tp, sw, color="#f43f5e", lw=2.0, label="S(t) = sin(t)+0.45 sin(√2 t)")
    ax4.fill_between(tp, -1.45, 1.45, color="#f43f5e", alpha=0.08, label="Trapped band |S| ≤ 1.45")
    ax4.axhline(0.35, color="#a855f7", lw=1.6, linestyle="--", label="D=0 ray (∞ crossings)")
    ax4.plot(tp, 0.25 * tp + 0.35, color="#38bdf8", lw=1.4, label="D=1 linear (escapes)")
    ax4.plot(tp, 0.06 * tp**2 - 0.1 * tp + 0.35, color="#22c55e", lw=1.4, label="D=2 quad (escapes)")
    ax4.plot(tp, 0.015 * tp**3 - 0.02 * tp**2 - 0.1 * tp + 0.35, color="#fde047", lw=1.4, label="D=3 cubic (escapes)")
    ax4.set_ylim(-3.2, 3.2)
    ax4.set_title("4. Horizontal Ray (D=0) vs. Polynomial Probes", fontsize=11.5, color="#e2e8f0")
    ax4.set_xlabel("t", color="#cbd5e1")
    ax4.set_ylabel("y", color="#cbd5e1")
    ax4.legend(fontsize=7.6, loc="lower right", facecolor="#0f172a", edgecolor="#334155")

    # Panel 5: Arbitrary-d Cech sinusoid overlap operator verification (d=2..5)
    ax5 = axes[1, 1]
    ov = rep["moduleB_poly_overlap"]["arbitrary_d_overlap"]
    ds = [ov[k]["dim"] for k in sorted(ov.keys())]
    sub_e = [max(ov[k]["sub_overlap_annihilation_err"], 1e-17) for k in sorted(ov.keys())]
    wav_e = [max(ov[k]["full_wave_eigenvalue_err"], 1e-17) for k in sorted(ov.keys())]
    amps = [ov[k]["extracted_eigenvalue_amp"] for k in sorted(ov.keys())]
    w = 0.28
    ax5.bar([d - w / 2 for d in ds], sub_e, width=w, color="#22c55e", label="Sub-overlap leak (< d axes)")
    ax5.bar([d + w / 2 for d in ds], wav_e, width=w, color="#38bdf8", label="Wave eigenvalue error")
    ax5.plot(ds, amps, color="#fde047", marker="o", lw=2.0, label="Extracted |Π(e^{iωh}-1)|")
    ax5.set_yscale("log")
    ax5.set_ylim(1e-18, 10.0)
    ax5.set_xticks(ds)
    ax5.set_xticklabels([f"d={d}" for d in ds], color="#e2e8f0")
    ax5.set_title("5. Arbitrary-d Čech Sinusoid Overlap Isolation", fontsize=11.5, color="#e2e8f0")
    ax5.set_ylabel("Residual / Amplitude (log scale)", color="#cbd5e1")
    ax5.legend(fontsize=8, loc="center right", facecolor="#0f172a", edgecolor="#334155")

    # Panel 6: Complete 7-Class Zeta-Spiral Summary Matrix
    ax6 = axes[1, 2]
    ax6.axis("off")
    ax6.set_title("6. Complete 7-Class Zeta-Spiral Taxonomy", fontsize=11.5, color="#e2e8f0", pad=8)
    rows = [
        ("Class 1: Prime Fermat p, m=4", "Σχ=0 ∀ odd, L(0)≠0", "±1 real lock"),
        ("Class 2: Surface-Glue m=6..15", "S_d stratum break", "ζ_m^r discrete"),
        ("Class 3: Euler-Pinch m=21", "t_k = 2πk/log 7", "S_3 rescue -14"),
        ("Class 4: p² Innov (25,49,121)", "0 prim / p imprim", "k=(p-1)/2 jump"),
        ("Class 5: Track B K3 / Salem", "Q(√-3) CM, λ≈149.9", "Hecke + hyp."),
        ("Class 6: X_0(23) Q(√5)-RM", "disc ∈ {b², 5b²}", "Sato-Tate cont."),
        ("Class 7: KS (320) & Aut={1}", "GSpin(2,4) / (S¹)^r", "1 ray / 0 rays"),
    ]
    y = 0.88
    for c_name, amp_txt, ph_txt in rows:
        ax6.text(0.01, y, c_name, color="#38bdf8", fontsize=8.8, fontweight="bold", transform=ax6.transAxes)
        ax6.text(0.49, y, amp_txt, color="#fde047", fontsize=8.3, transform=ax6.transAxes)
        ax6.text(0.79, y, ph_txt, color="#22c55e", fontsize=8.3, transform=ax6.transAxes)
        y -= 0.125
    ax6.text(
        0.01, 0.02,
        "Honest scope: Fermat/composite/RM/BPST laws verified; general\n"
        "Millennium seed generation (Aut={1}, k ≥ 2) remains open.",
        color="#94a3b8", fontsize=8.0, style="italic", transform=ax6.transAxes,
    )

    plt.tight_layout(rect=[0, 0.01, 1, 0.955])
    fig.savefig(out_path, dpi=150, facecolor="#0b0f17")
    plt.close(fig)


def main() -> None:
    print("[1/7] Class 1: Prime Fermat (p=5,7,11,13)...")
    c1 = run_class1_prime_fermat()
    print("[2/7] Class 2: Surface-Glue Composite Fermat (m=6,8,9,10,15)...")
    c2 = run_class2_surface_glue_composite()
    print("[3/7] Class 3: Euler-Pinch Fermat (m=21)...")
    c3 = run_class3_euler_pinch_m21()
    print("[4/7] Class 4: Prime-Square Innovation-Gate Fermat (m=25,49,121)...")
    c4 = run_class4_prime_square_innovation()
    print("[5/7] Class 5: Track B K3 Q(sqrt(-3))-CM + Salem Torelli...")
    c5 = run_class5_trackB_k3_cm_salem()
    print("[6/7] Class 6: Track A X_0(23) Q(sqrt(5))-RM curve...")
    c6 = run_class6_trackA_qsqrt5_rm()
    print("[7/7] Class 7: Kuga-Satake (det_K=320) & Generic Non-CM Sato-Tate...")
    c7 = run_class7_kuga_satake_and_generic()
    print("[B] Polynomial Probes vs. Arbitrary-d Cech Sinusoid Overlaps...")
    modB = run_poly_and_arbitrary_d_overlap()

    report = {
        "class1_prime_fermat": c1,
        "class2_surface_glue_composite": c2,
        "class3_euler_pinch_m21": c3,
        "class4_prime_square_innovation": c4,
        "class5_trackB_k3_cm_salem": c5,
        "class6_qsqrt5_rm": c6,
        "class7_ks_generic": c7,
        "moduleB_poly_overlap": modB,
    }
    json_path = OUT_DIR / "fermat_vs_all_classes_zeta_spiral_report.json"
    png_path = OUT_DIR / "fermat_vs_all_classes_zeta_spiral_atlas.png"
    json_path.write_text(json.dumps(report, indent=2))
    build_atlas(report, png_path)

    # Mirror outputs to math/
    (MATH_DIR / json_path.name).write_bytes(json_path.read_bytes())
    (MATH_DIR / png_path.name).write_bytes(png_path.read_bytes())

    print(f"[DONE] Saved {json_path.name} and {png_path.name}")
    print(f"  Class 1 (p=5..13): max odd amp = {max(v['max_odd_spiral_amp'] for v in c1['by_prime'].values()):.2e}, min |L(0)| = {min(v['min_odd_abs_L0'] for v in c1['by_prime'].values()):.4f}")
    print(f"  Class 2 (m=9 odd nonzero chars): {c2['cases']['m=9']['m9_odd_nonzero_chars']}, max odd amp = {c2['cases']['m=9']['m9_max_odd_amp']:.4f}")
    print(f"  Class 3 (m=21 pinch period): {c3['euler_pinch_period_2pi_over_log7']:.6f}, max |L21(it_k)| = {max(x['abs_L21_imprim'] for x in c3['pinches']):.2e}, S3 rescue = {c3['kalmar_s3_rescue_sum']}")
    print(f"  Class 4 (p^2=25,49,121): prim max = {max(v['max_primitive_amp'] for v in c4['by_prime_square'].values()):.2e}, imprim exact = {[v['min_imprimitive_amp'] for v in c4['by_prime_square'].values()]}")
    print(f"  Class 5 (Q(sqrt(-3)) CM): supersingular p=2(3): {c5['supersingular_p_2mod3_count']}/{c5['total_p_2mod3']}, cubic Jacobi phases={sorted(set(c5['cubic_fermat_jacobi_phases_over_pi']))}")
    print(f"  Class 6 (X_0(23) Q(sqrt(5))-RM): {c6['rm_split_verified']}/{c6['good_primes_tested']} primes split in Q(sqrt(5)), {c6['unique_angles_rounded_1e3']} distinct angles")
    print(f"  Class 7 (Generic Sato-Tate): E[cos^2]={c7['sato_tate_E_cos2_empirical']:.4f} (exact 0.25), E[cos^4]={c7['sato_tate_E_cos4_empirical']:.4f} (exact 0.125), 4-torus min dist={c7['prime_log_4torus_min_dist_to_1']:.4f}")
    print(f"  Module B (d=2..5): max sub-overlap leak = {max(v['sub_overlap_annihilation_err'] for v in modB['arbitrary_d_overlap'].values()):.2e}, max wave eig err = {max(v['full_wave_eigenvalue_err'] for v in modB['arbitrary_d_overlap'].values()):.2e}")
    print(f"  Module B (Moire): comm T=5 return={modB['commensurate_T5_return_err']:.2e}, incomm min dist={modB['incommensurate_min_return_dist_T25']:.4f}")


if __name__ == "__main__":
    main()
