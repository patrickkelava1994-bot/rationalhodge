#!/usr/bin/env python3
"""hodge_atlas.py — Live computation & 4-panel visualization across Walls 1, 2 & 3."""
import time
import numpy as np
import matplotlib.pyplot as plt

t0 = time.time()

# ==============================================================================
# 1. LIVE WALL-1 (GHC) 2100-CHARACTER SCAN ON P^5_{[1,1,2,2,2,2]}[10]
# ==============================================================================
degs = [0, 10, 20, 30, 40]
cats = {'hor': [0]*5, 'rat': [0]*5, 'fano': [0]*5, 'red': [0]*5}
for e0 in range(9):
    for e1 in range(9):
        for e2 in range(4):
            for e3 in range(4):
                for e4 in range(4):
                    for e5 in range(4):
                        dw = e0 + e1 + 2 * (e2 + e3 + e4 + e5)
                        if dw not in degs:
                            continue
                        di = degs.index(dw)
                        lst = (e2, e3, e4, e5)
                        mC = max(lst.count(v) for v in range(4))
                        is_hor = (mC == 4 and e0 == e1 and (e0 - e2) % 5 == 0)
                        if is_hor:
                            cats['hor'][di] += 1
                        elif mC <= 2:
                            cats['rat'][di] += 1
                        elif e0 != e1:
                            cats['fano'][di] += 1
                        else:
                            cats['red'][di] += 1

assert [cats['hor'][i] + cats['rat'][i] + cats['fano'][i] + cats['red'][i] for i in range(5)] == [1, 346, 1406, 346, 1]
assert (sum(cats['hor']), sum(cats['rat']), sum(cats['fano']), sum(cats['red'])) == (8, 1668, 344, 80)

# ==============================================================================
# 2. LIVE VECTORIZED GF(p^r) FROBENIUS POLYNOMIAL FOR NON-SPLIT TYPE (1,2,2,2) PRYM
# ==============================================================================
def compute_prym_weil_poly(p, a1, a2, a3, a4, b1, x0):
    g = 2
    while pow(g, (p - 1) // 3, p) == 1:
        g += 1
    w_p = pow(g, (p - 1) // 3, p)
    om = np.exp(2j * np.pi / 3)

    irred = {
        (7, 2):  [1, 0, 1],          # x^2 + 1
        (7, 3):  [2, 0, 0, 1],       # x^3 + 2
        (7, 4):  [1, 1, 0, 0, 1],    # x^4 + x + 1
        (13, 2): [2, 0, 1],          # x^2 + 2
        (13, 3): [2, 0, 0, 1],       # x^3 + 2
        (13, 4): [2, 0, 0, 0, 1],    # x^4 + 2
    }

    def gf_mul(u, v, mod_p):
        d = len(mod_p) - 1
        res = [0] * (2 * d - 1)
        for i, ui in enumerate(u):
            if ui:
                for j, vj in enumerate(v):
                    res[i + j] = (res[i + j] + ui * vj) % p
        for k in range(2 * d - 2, d - 1, -1):
            c = res[k]
            if c:
                for j in range(d):
                    res[k - d + j] = (res[k - d + j] - c * mod_p[j]) % p
        return tuple(res[:d])

    def gf_pow(u, e, mod_p):
        d = len(mod_p) - 1
        res = tuple([1] + [0] * (d - 1))
        base = u
        while e > 0:
            if e & 1:
                res = gf_mul(res, base, mod_p)
            base = gf_mul(base, base, mod_p)
            e >>= 1
        return res

    def trace_r(r):
        if r == 1:
            S_sum = 1.0 + 0j
            for x in range(p):
                q2 = ((x - a1) * (x - x0)) % p
                if q2 == 0:
                    continue
                leg = 1.0 if pow(q2, (p - 1) // 2, p) == 1 else -1.0
                fC = ((x - a1) * (x - a2) * (x - a3) * (x - a4) * (x - b1) ** 2) % p
                if fC == 0:
                    continue
                c3 = pow(fC, (p - 1) // 3, p)
                chi = 1.0 if c3 == 1 else (om if c3 == w_p else om ** 2)
                S_sum += leg * chi
            return -S_sum

        q = p ** r
        mp = irred[(p, r)]
        tmp, pf, d_f = q - 1, [], 2
        while d_f * d_f <= tmp:
            if tmp % d_f == 0:
                pf.append(d_f)
                while tmp % d_f == 0:
                    tmp //= d_f
            d_f += 1
        if tmp > 1:
            pf.append(tmp)

        one = tuple([1] + [0] * (r - 1))
        gen = None
        for c0 in range(p):
            for c1 in range(1, p):
                cand = tuple([c0, c1] + [0] * (r - 2))
                if all(gf_pow(cand, (q - 1) // pr, mp) != one for pr in pf):
                    gen = cand
                    break
            if gen is not None:
                break

        pows_p = [p ** k for k in range(r)]
        log_tbl = np.full(q, -1, dtype=np.int32)
        cur = one
        for k in range(q - 1):
            log_tbl[sum(cur[j] * pows_p[j] for j in range(r))] = k
            cur = gf_mul(cur, gen, mp)

        w_log = log_tbl[w_p]
        xs = np.arange(q, dtype=np.int32)
        x0_c = xs % p
        x_hi = xs - x0_c
        shift = lambda c: log_tbl[x_hi + ((x0_c - c) % p)]

        la1, la2, la3, la4, lb1, lx0 = map(shift, (a1, a2, a3, a4, b1, x0))
        valid = (la1 >= 0) & (la2 >= 0) & (la3 >= 0) & (la4 >= 0) & (lb1 >= 0) & (lx0 >= 0)
        q2_log = (la1[valid] + lx0[valid]) % (q - 1)
        fC_log = (la1[valid] + la2[valid] + la3[valid] + la4[valid] + 2 * lb1[valid]) % (q - 1)
        leg = np.where((q2_log & 1) == 0, 1.0, -1.0)
        c3_exp = fC_log % 3
        if w_log == (q - 1) // 3:
            chi = np.where(c3_exp == 0, 1.0 + 0j, np.where(c3_exp == 1, om, om ** 2))
        else:
            chi = np.where(c3_exp == 0, 1.0 + 0j, np.where(c3_exp == 1, om ** 2, om))
        return -(1.0 + np.sum(leg * chi))

    s1, s2, s3, s4 = [trace_r(r) for r in (1, 2, 3, 4)]
    e1 = s1
    e2 = (e1 * s1 - s2) / 2
    e3 = (e2 * s1 - e1 * s2 + s3) / 3
    e4 = (e3 * s1 - e2 * s2 + e1 * s3 - s4) / 4
    c_plus = [1, -e1, e2, -e3, e4]
    P8 = [int(round(v)) for v in np.polymul(c_plus, np.conj(c_plus)).real]
    return P8, e4 / (p ** 2)

P7, w7 = compute_prym_weil_poly(7, 0, 1, 2, 4, 5, 6)
P13, w13 = compute_prym_weil_poly(13, 0, 1, 2, 3, 4, 5)
print(f"Live computation finished in {time.time() - t0:.2f}s:")
print("  Wall-1 untwisted diamond: (1, 346, 1406, 346, 1) | 1668/2092 rational + 344 Fano + 80 red core")
print("  Wall-3 Prym P7(T) :", P7, "| Weil eig e4/7^2  =", np.round(w7, 4))
print("  Wall-3 Prym P13(T):", P13, "| Weil eig e4/13^2 =", np.round(w13, 4))

# ==============================================================================
# 3. RENDER 4-PANEL RESEARCH ATLAS -> hodge_frontier_atlas.png
# ==============================================================================
plt.rcParams.update({
    'font.family': 'DejaVu Sans',
    'axes.edgecolor': '#334155',
    'axes.linewidth': 0.9,
    'figure.facecolor': '#0b1120',
    'axes.facecolor': '#111827',
    'text.color': '#e2e8f0',
    'axes.labelcolor': '#cbd5e1',
    'xtick.color': '#94a3b8',
    'ytick.color': '#94a3b8',
})

fig, axes = plt.subplots(2, 2, figsize=(16, 11.8), dpi=160)
fig.subplots_adjust(left=0.11, right=0.97, top=0.90, bottom=0.07, wspace=0.25, hspace=0.32)
fig.suptitle(
    "Hodge Conjecture & GHC Research Atlas — Walls 1, 2 & 3 (Formalized in hodge1–hodge18.lean)",
    fontsize=15.5, fontweight='bold', color='#f8fafc', y=0.96
)

# Panel A: Wall-1 GHC 2100 characters
ax = axes[0, 0]
x_pos = np.arange(5)
b_rat, b_fano, b_red, b_hor = map(np.array, (cats['rat'], cats['fano'], cats['red'], cats['hor']))
ax.bar(x_pos, b_rat, 0.56, color='#10b981', label=f'Strictly Rational $Y_{{S_3}} \\cup Y_{{S_2\\times S_2}}$ ({sum(b_rat)} / 2092 = 79.7%)')
ax.bar(x_pos, b_fano, 0.56, bottom=b_rat, color='#f59e0b', label=f'Fano Quintic $Y_{{S_2^{{(01)}}}} \\subset \\mathbb{{P}}^5$ ({sum(b_fano)} = 320 + 24)')
ax.bar(x_pos, b_red, 0.56, bottom=b_rat + b_fano, color='#ef4444', label=f'Remaining Core: $(e_0,e_0,a,a,a,b)$ ({sum(b_red)} chars; $e_0,a,b$ distinct mod 5)')
ax.bar(x_pos, b_hor, 0.56, bottom=b_rat + b_fano + b_red, color='#a855f7', label=f'Horizontal CY4 Periods (1,2,2,2,1) ({sum(b_hor)} chars)')
for i in range(5):
    tot = b_rat[i] + b_fano[i] + b_red[i] + b_hor[i]
    ax.text(i, tot + 32, f"{tot}", ha='center', va='bottom', fontsize=10, fontweight='bold', color='#f8fafc')
    if b_red[i] > 0:
        ax.text(i, b_rat[i] + b_fano[i] + b_red[i] / 2, f"{b_red[i]}", ha='center', va='center', fontsize=8, color='#ffffff', fontweight='bold')
ax.set_xticks(x_pos)
ax.set_xticklabels(['$H^{4,0}$', '$H^{3,1}$', '$H^{2,2}$', '$H^{1,3}$', '$H^{0,4}$'], fontsize=11)
ax.set_ylabel("Untwisted Griffiths Dimension", fontsize=10)
ax.set_ylim(0, 2050)
ax.set_title("WALL 1 (GHC): $\\mathbb{P}^5_{[1,1,2,2,2,2]}[10]$ — 2100 Characters Breakdown", fontsize=11.5, fontweight='bold', color='#38bdf8', pad=10)
ax.legend(loc='upper left', fontsize=8.0, facecolor='#1e293b', edgecolor='#475569')
ax.grid(axis='y', linestyle='--', alpha=0.25, color='#64748b')

# Panel B: Wall-1 Moduli Plane
ax = axes[0, 1]
psi_v = np.linspace(-0.85, 0.85, 600)
phi_con_p, phi_con_m, phi_jump = 1.0 - 16.0 * psi_v**5, -1.0 - 16.0 * psi_v**5, 1.0 - (3.0 / 8.0) * psi_v**5
ax.fill_between(psi_v, phi_con_m, phi_con_p, color='#0ea5e9', alpha=0.11, label='Smooth CY4 Chamber ($|\\phi + 16\\psi^5| < 1$)')
ax.plot(psi_v, phi_con_p, color='#f43f5e', lw=2.2, label='Conifold $\\Delta_1^+: \\phi + 16\\psi^5 = +1$')
ax.plot(psi_v, phi_con_m, color='#fb7185', lw=2.2, ls='--', label='Conifold $\\Delta_1^-: \\phi + 16\\psi^5 = -1$')
ax.plot(psi_v, phi_jump, color='#22d3ee', lw=2.8, label='Smooth Jumping Curve $8\\phi + 3\\psi^5 = 8$ (rank-2 split)')
psi_int = (16.0 / 125.0) ** 0.2
phi_int = 1.0 - (3.0 / 8.0) * (16.0 / 125.0)
ax.scatter([0, 0, psi_int], [0, 1, phi_int], s=[75, 65, 65], c=['#facc15', '#f43f5e', '#fb7185'], zorder=6, edgecolors='#0f172a', lw=1.2)
ax.annotate("Fermat $(0,0)$", (0, 0), xytext=(0.14, -0.60), fontsize=9, color='#facc15', arrowprops=dict(arrowstyle='->', color='#facc15', lw=1.1))
ax.annotate("Transverse Crossing\n$\\psi^5 = 16/125$", (psi_int, phi_int), xytext=(0.24, 1.95), fontsize=8.8, color='#22d3ee', arrowprops=dict(arrowstyle='->', color='#22d3ee', lw=1.1))
ax.set_xlim(-0.82, 0.82); ax.set_ylim(-3.5, 3.5)
ax.set_xlabel("$\\psi$", fontsize=11); ax.set_ylabel("$\\phi$", fontsize=11)
ax.set_title("WALL 1 MODULI PLANE: Conifold $\\Delta_1(\\psi,\\phi)=0$ vs. Jumping Curve", fontsize=11.5, fontweight='bold', color='#38bdf8', pad=10)
ax.legend(loc='lower left', fontsize=8.2, facecolor='#1e293b', edgecolor='#475569')
ax.grid(True, linestyle='--', alpha=0.25, color='#64748b')

# Panel C: Wall-3 Split vs Non-Split Discriminant Wall
ax = axes[1, 0]
deltas = np.arange(1, 22)
def is_norm_Q_sqrt_m3(n):
    tmp, p = int(n), 2
    while p * p <= tmp:
        e = 0
        while tmp % p == 0:
            tmp //= p; e += 1
        if p % 3 == 2 and e % 2 == 1:
            return False
        p += 1
    return not (tmp > 1 and tmp % 3 == 2)

is_split = [is_norm_Q_sqrt_m3(d) for d in deltas]
y_vals = [1.0 if s else 0.0 for s in is_split]
ax.axhline(1.0, color='#10b981', alpha=0.25, lw=1.5, ls=':')
ax.axhline(0.0, color='#ef4444', alpha=0.25, lw=1.5, ls=':')
ax.scatter(deltas, y_vals, c=['#10b981' if s else '#ef4444' for s in is_split],
           s=[220 if d in (1, 2, 7, 8) else 110 for d in deltas], zorder=5, edgecolors='#f8fafc', lw=0.9)
for d, yv in zip(deltas, y_vals):
    ax.text(d, yv + (0.14 if yv > 0.5 else -0.18), str(d), ha='center', va='center', fontsize=8.5,
            fontweight='bold' if d in (1, 2, 7, 8) else 'normal',
            color='#f8fafc' if d in (1, 2, 7, 8) else '#94a3b8')
ax.annotate("Jac(C) / Principal\n$\\delta=1$ (Split)", (1, 1), xytext=(1.6, 1.48), fontsize=8.3, color='#34d399', arrowprops=dict(arrowstyle='->', color='#34d399', lw=1.0))
ax.annotate("Split Witness\n$7=2^2+3\\cdot 1^2$\n(hodge14)", (7, 1), xytext=(9.0, 1.40), fontsize=8.3, color='#34d399', arrowprops=dict(arrowstyle='->', color='#34d399', lw=1.0))
ax.annotate("Mod-3 Barrier\n$\\delta=2 \\notin N(K^\\times)$\n(hodge14)", (2, 0), xytext=(2.4, -0.68), fontsize=8.3, color='#f87171', arrowprops=dict(arrowstyle='->', color='#f87171', lw=1.0))
ax.annotate("OUR 3D PRYM FAMILY\nType $(1,2,2,2)$: $\\det H = 8 \\equiv 2$\n(hodge18, irred. Frob!)", (8, 0), xytext=(10.5, -0.72), fontsize=8.4, fontweight='bold', color='#fbbf24', arrowprops=dict(arrowstyle='->', color='#fbbf24', lw=1.5))
ax.set_xlim(0, 22); ax.set_ylim(-0.98, 1.88)
ax.set_yticks([0, 1])
ax.set_yticklabels(["NON-SPLIT\n($\\mathbb{Q}$-rank 1\nOpen HC)", "SPLIT\n($\\mathbb{Q}$-rank 2\nSO(2,4)/HK)"], fontsize=8.8)
ax.set_xlabel("Hermitian Discriminant $\\delta = \\det_K(H) \\in \\mathbb{Z}_{>0}$ for $K = \\mathbb{Q}(\\sqrt{-3})$", fontsize=10)
ax.set_title("WALL 3 (MILLENNIUM HC): Split vs. Non-Split Discriminant Wall", fontsize=11.5, fontweight='bold', color='#38bdf8', pad=10)

# Panel D: Wall-3 Frobenius Roots on the Weil Circle
ax = axes[1, 1]
theta_c = np.linspace(0, 2 * np.pi, 400)
ax.plot(np.cos(theta_c), np.sin(theta_c), color='#475569', lw=1.4, ls='--')
ax.axhline(0, color='#334155', lw=0.8); ax.axvline(0, color='#334155', lw=0.8)
r7 = np.roots(P7) / np.sqrt(7.0)
r13 = np.roots(P13) / np.sqrt(13.0)
ax.scatter(r7.real, r7.imag, s=95, color='#38bdf8', marker='o', edgecolors='#f8fafc', lw=0.8, zorder=5,
           label='$p=7$ Irred. Prym Roots $\\alpha_i / \\sqrt{7}$ (all $|z|=1$)')
ax.scatter(r13.real, r13.imag, s=95, color='#f59e0b', marker='D', edgecolors='#0f172a', lw=0.8, zorder=5,
           label='$p=13$ Irred. Prym Roots $\\alpha_i / \\sqrt{13}$ (all $|z|=1$)')
ax.scatter([w7.real, w7.real], [w7.imag, -w7.imag], s=210, color='#ef4444', marker='*', zorder=6,
           label='Weil Class $W_{\\mathbb{Q}}(P)$ Frob Eigenvalues $e_4/p^2 = \\omega, \\omega^2$')
ax.set_aspect('equal')
ax.set_xlim(-1.45, 1.45); ax.set_ylim(-1.72, 1.25)
ax.set_xlabel("Re($\\alpha / \\sqrt{p}$)", fontsize=10); ax.set_ylabel("Im($\\alpha / \\sqrt{p}$)", fontsize=10)
ax.set_title("WALL 3 NON-SPLIT PRYM: Irreducible Frobenius Roots on Weil Circle", fontsize=11.5, fontweight='bold', color='#38bdf8', pad=10)
ax.legend(loc='lower center', fontsize=8.0, facecolor='#1e293b', edgecolor='#475569')
ax.grid(True, linestyle='--', alpha=0.20, color='#64748b')

plt.savefig("hodge_frontier_atlas.png", dpi=160)
print("Saved hodge_frontier_atlas.png")
