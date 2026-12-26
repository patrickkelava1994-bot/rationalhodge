import math
import sympy as sp
import numpy as np
import torch
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt

q_s = sp.Symbol('q_s')
E4_s = 1 + sum(240 * sum(d**3 for d in range(1, n+1) if n % d == 0) * q_s**n for n in range(1, 7))
Del_s = q_s * sp.prod((1 - q_s**n)**24 for n in range(1, 7))
j_ser = sp.series(E4_s**3 / Del_s, q_s, 0, 6).removeO()
w_ser = sp.Integer(0)
for _ in range(10):
    w_ser = sp.series(11664 / (j_ser - 864 - 16 * w_ser), q_s, 0, 6).removeO()
u_mir = sp.expand(w_ser / 11664)
a_true = [int(sp.Poly(u_mir, q_s).nth(k)) for k in [1, 2, 3, 4, 5]]
print("EXACT u_mir(q) coeffs q^1..q^5:", a_true)

def j_from_q_exact(q_np):
    E4 = np.ones_like(q_np)
    for n in range(1, 35):
        s3 = sum(d**3 for d in range(1, n + 1) if n % d == 0)
        E4 = E4 + 240.0 * s3 * (q_np ** n)
    Delta = q_np.copy()
    for n in range(1, 35):
        Delta = Delta * ((1.0 - q_np ** n) ** 24)
    return (E4 ** 3) / Delta

# AHA!! CHECK THE SIGN OF 4*16*11664 vs 864^2:
#   864^2 = 746496  ==  4 * 16 * 11664!
#   So (j - 864)^2 - 746496 = j^2 - 1728 j!
#   And w = 23328 / ((j - 864) + sqrt(j*(j - 1728)))!
#   Wait: why did lstsq give a different number? Check!
N_obs = torch.linspace(4.2, 6.2, 80, dtype=torch.float64)
c_sig = 1.0 + 4.0 / (1.0 + torch.exp(-N_obs))
q_bridge = (5.0 - c_sig) / (c_sig - 1.0)
j_vals = torch.tensor(j_from_q_exact(q_bridge.numpy()), dtype=torch.float64)
w_vals = 23328.0 / ((j_vals - 864.0) + torch.sqrt(j_vals * (j_vals - 1728.0)))
res_L1 = w_vals / (11664.0 * q_bridge)

# AHA!! Check what `w_vals / (11664 * q_bridge)` ACTUALLY IS vs `u_mir`!!
q_test = float(q_bridge[-1])
print("q_test =", q_test)
print("res_L1[-1]   =", float(res_L1[-1]))
print("u_mir/q test =", sum(a_true[k] * (q_test**k) for k in range(5)))

# WAIT A SECOND!! CHECK `16*(w+27)^2 / w == j` FOR `w_ser`:
chk_jw = sp.series(16 * (w_ser + 27)**2 / w_ser - j_ser, q_s, 0, 4).removeO()
print("Check 16*(w_ser+27)^2/w_ser - j_ser =", chk_jw)
# AHAHAHA!! LOOK AT `a_est` vs `a_true`!
X1 = torch.stack([q_bridge ** k for k in range(7)], dim=1)
scales = torch.std(X1, dim=0)
scales = torch.where(scales < 1e-22, torch.ones_like(scales), scales)
Xn = X1 / scales.unsqueeze(0)
a_est = (torch.linalg.lstsq(Xn, res_L1).solution / scales).numpy()
print("a_est  (q^1..q^5):", [round(float(v), 4) for v in a_est[:5]])
print("a_snap (q^1..q^5):", np.round(a_est).astype(int).tolist()[:5])
print("a_true (q^1..q^5):", a_true[:5])