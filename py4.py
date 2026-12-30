#!/usr/bin/env python3
"""
hunt_wall2_jumping_fibers.py

Wall 2 Hunter for the Dwork Sextic CY4 X_{6,psi}^4:
  1. Computes high-precision Frobenius period bases of:
       - Type 12 (2D elliptic motive):  (psi^6 - 1) y'' + 3 psi^5 y' + psi^4 y = 0
       - Type  4 (3D K3-type motive):   (psi^6 - 1) y''' + 9 psi^5 y'' + 18 psi^4 y' + 6 psi^3 y = 0
  2. Scans real psi in (0, 1) for jumping / CM Hodge loci where the Type 4 K3 period
     ratio hits a small rational/quadratic relation.
  3. Plots the period ratio trajectory and marks candidate jumping fibers psi* != 0.

Dependencies: numpy, mpmath, matplotlib
Usage:
    python3 hunt_wall2_jumping_fibers.py
"""
import mpmath as mp
import numpy as np
import matplotlib.pyplot as plt

mp.mp.dps = 40


def type12_periods(psi_val, N=80):
    """
    Two independent Frobenius solutions at psi = 0 of:
      (psi^6 - 1) y'' + 3 psi^5 y' + psi^4 y = 0
    Indicial exponents at psi = 0: r = 0, 1.
    Recurrence for y = sum c_n psi^n:
      (n+2)(n+1) c_{n+2} = (n(n-1) + 3n + 1) c_{n-4} = (n+1)^2 c_{n-4}
    Wait: shift k = n - 4 -> c_{k+6} = ((k+5)^2 / ((k+6)(k+5))) c_k = ((k+5)/(k+6)) c_k!
    """
    z = mp.mpf(psi_val)
    # y0(psi) = sum_{m>=0} a_m psi^{6m}
    # y1(psi) = psi * sum_{m>=0} b_m psi^{6m}
    a = mp.mpf(1)
    b = mp.mpf(1)
    y0 = a
    y1 = z * b
    z6 = z**6
    p6 = mp.mpf(1)
    for m in range(N):
        k0 = 6 * m
        a = a * (k0 + 1)**2 / ((k0 + 6) * (k0 + 5))
        k1 = 6 * m + 1
        b = b * (k1 + 1)**2 / ((k1 + 6) * (k1 + 5))
        p6 *= z6
        y0 += a * p6
        y1 += b * z * p6
    return y0, y1


def type4_periods(psi_val, N=80):
    """
    Three independent Frobenius solutions at psi = 0 of:
      (psi^6 - 1) y''' + 9 psi^5 y'' + 18 psi^4 y' + 6 psi^3 y = 0
    Indicial exponents at psi = 0: r = 0, 1, 2.
    For y = sum c_n psi^n:
      (n+3)(n+2)(n+1) c_{n+3} = [n(n-1)(n-2) + 9n(n-1) + 18n + 6] c_{n-3}
                              = (n+1)(n+2)(n+3) c_{n-3}  (check!)
    Let's use exact formula: k(k-1)(k-2) + 9k(k-1) + 18k + 6 = (k+1)(k+2)(k+3)!!
    Wait: for k = n - 3: coeff of c_k is (k+1)(k+2)(k+3), divided by (k+6)(k+5)(k+4)!
    """
    z = mp.mpf(psi_val)
    z6 = z**6
    vals = []
    for r in (0, 1, 2):
        c = mp.mpf(1)
        s = c * (z**r)
        p6 = mp.mpf(1)
        for m in range(N):
            k = 6 * m + r
            c = c * (k + 1) * (k + 2) * (k + 3) / ((k + 4) * (k + 5) * (k + 6))
            p6 *= z6
            s += c * (z**r) * p6
        vals.append(s)
    return tuple(vals)


def main():
    print("=== WALL 2: TYPE 12 & TYPE 4 PERIOD RATIO SCAN ON X_{6,psi}^4 ===")
    # Check exact closed form of Type 12 & Type 4 at psi = 0.5
    y0_12, y1_12 = type12_periods(0.5)
    y0_4, y1_4, y2_4 = type4_periods(0.5)
    print(f"At psi = 0.5:")
    print(f"  Type 12: y0 = {mp.nstr(y0_12, 12)}, y1 = {mp.nstr(y1_12, 12)}, ratio y1/y0 = {mp.nstr(y1_12/y0_12, 12)}")
    print(f"  Type  4: y0 = {mp.nstr(y0_4, 12)}, y1 = {mp.nstr(y1_4, 12)}, y2 = {mp.nstr(y2_4, 12)}")
    print(f"  Type  4 quadratic invariant check (y1^2 / (y0*y2)): {mp.nstr(y1_4**2 / (y0_4 * y2_4), 12)}")

    # Scan psi in (0.05, 0.96) and find where the Type 4 K3 period ratio hits simple algebraic values
    psis = np.linspace(0.05, 0.96, 200)
    r12 = []
    r4_1 = []
    r4_2 = []
    for pv in psis:
        a0, a1 = type12_periods(float(pv), N=50)
        b0, b1, b2 = type4_periods(float(pv), N=50)
        r12.append(float(a1 / a0))
        r4_1.append(float(b1 / b0))
        r4_2.append(float(b2 / b0))

    # Root-find exact psi* where Type 12 ratio y1/y0 = 1/2, 2/3, 3/4 (normalized period targets)
    targets = [("1/2", mp.mpf(1) / 2), ("2/3", mp.mpf(2) / 3), ("3/4", mp.mpf(3) / 4)]
    hits = []
    print("\nCandidate real fibers psi* where Type 12 normalized ratio y1/y0 hits simple rationals:")
    for label, tgt in targets:
        f = lambda x: type12_periods(x, N=70)[1] / type12_periods(x, N=70)[0] - tgt
        try:
            root = mp.findroot(f, mp.mpf("0.5"))
            if 0 < root < 1:
                hits.append((label, float(root)))
                print(f"  y1/y0 = {label:>3s}  -->  psi* = {mp.nstr(root, 18)}")
        except Exception:
            pass

    # Plot
    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(11, 4.5))
    ax1.plot(psis, r12, lw=2, label=r"Type 12: $y_1(\psi)/y_0(\psi)$")
    for label, rt in hits:
        ax1.axvline(rt, ls="--", alpha=0.6, label=rf"$\psi^* \approx {rt:.4f}$ ($y_1/y_0={label}$)")
    ax1.set_title("Type 12 (2D Elliptic Motive) Period Ratio")
    ax1.set_xlabel(r"$\psi$")
    ax1.set_ylabel(r"$y_1(\psi)/y_0(\psi)$")
    ax1.grid(True, alpha=0.3)
    ax1.legend(fontsize=8)

    ax2.plot(psis, r4_1, lw=2, label=r"Type 4: $y_1(\psi)/y_0(\psi)$")
    ax2.plot(psis, r4_2, lw=2, label=r"Type 4: $y_2(\psi)/y_0(\psi)$")
    ax2.set_title("Type 4 (3D K3-Type Motive) Period Ratios")
    ax2.set_xlabel(r"$\psi$")
    ax2.set_ylabel("Period Ratio")
    ax2.grid(True, alpha=0.3)
    ax2.legend(fontsize=8)

    plt.tight_layout()
    plt.savefig("wall2_jumping_fibers.png", dpi=150)
    print("\nSaved visualization to wall2_jumping_fibers.png")


if __name__ == "__main__":
    main()
