/-
  hodge13.lean (Wall1TwoParamMirrorCY4)

  Self-contained Lean 4 + Mathlib4 formalization of 2-parameter Mirror Symmetry,
  Picard–Fuchs Recurrences, Bivariate Mirror-Map Inversion, and Klemm–Pandharipande
  Genus-0 Gromov–Witten Instantons on the Weighted Calabi–Yau Fourfold
    X_{10; ψ, φ}^4 ⊂ ℙ⁵_{[1,1,2,2,2,2]}[10]:

    1. Unconditional integrality `(n₁!)⁴ (n₂!)² (n₁ - 2n₂)! ∣ (5n₁)!` for ALL
       `n₁, n₂ : ℕ` with `2 * n₂ ≤ n₁`.
    2. Both exact 2-parameter Picard–Fuchs recurrences `R₁` and `R₂` over `ℝ`
       for ALL `n₁, n₂ : ℕ`.
    3. Cleared-denominator pure-`Int` bivariate series algebra (`total deg ≤ 3`,
       10 monomials) with kernel-verified (`by decide`) 2-parameter mirror map
       `(q₁, q₂) ↦ (z₁, z₂)`, Catalan pure-`z₂` specialization, double-log
       normalization, and exact Klemm–Pandharipande genus-0 instanton counts
       `n_{d₁,d₂}(J₁·J₂)` (reproducing `d · n_d^{quintic}` at `d₂ = 0`) and
       `n_{d₁,d₂}(J₁²)` (with exact Weyl flop symmetry `n_{1,0} = n_{1,1} = 12250`).

  Axiom discipline: standard `[propext, Classical.choice, Quot.sound]` only —
  zero `sorry`, zero `native_decide`, zero warnings.
-/
import Mathlib

namespace Wall1TwoParamMirrorCY4

/-! ============================================================================
    SECTION 1 — UNCONDITIONAL INTEGRALITY & 2-PARAMETER PICARD–FUCHS RECURRENCES
    ============================================================================ -/

section ExactPeriodRecurrences

/-- Exact integer 2-parameter fundamental-period coefficient
    `c(n₁, n₂) = (5n₁)! / ((n₁!)⁴ (n₂!)² (n₁ - 2n₂)!)` (and `0` when `2n₂ > n₁`). -/
def w1Coeff (n1 n2 : ℕ) : ℕ :=
  if 2 * n2 ≤ n1 then
    (5 * n1).factorial / (n1.factorial ^ 4 * n2.factorial ^ 2 * (n1 - 2 * n2).factorial)
  else 0

private lemma fac_mul_fac_dvd (a b : ℕ) :
    a.factorial * b.factorial ∣ (a + b).factorial := by
  refine ⟨(a + b).choose a, ?_⟩
  have h := Nat.choose_mul_factorial_mul_factorial (Nat.le_add_right a b)
  rw [Nat.add_sub_cancel_left] at h
  linarith

private lemma fac_pow4_dvd_4n (n : ℕ) : n.factorial ^ 4 ∣ (4 * n).factorial := by
  have h2 : n.factorial * n.factorial ∣ (2 * n).factorial := by
    simpa [two_mul] using fac_mul_fac_dvd n n
  have h3 : (2 * n).factorial * n.factorial ∣ (3 * n).factorial := by
    simpa [show 2 * n + n = 3 * n by omega] using fac_mul_fac_dvd (2 * n) n
  have h4 : (3 * n).factorial * n.factorial ∣ (4 * n).factorial := by
    simpa [show 3 * n + n = 4 * n by omega] using fac_mul_fac_dvd (3 * n) n
  have d3 : n.factorial ^ 3 ∣ (3 * n).factorial := by
    rw [show n.factorial ^ 3 = (n.factorial * n.factorial) * n.factorial by ring]
    exact dvd_trans (Nat.mul_dvd_mul_right h2 n.factorial) h3
  rw [show n.factorial ^ 4 = n.factorial ^ 3 * n.factorial by ring]
  exact dvd_trans (Nat.mul_dvd_mul_right d3 n.factorial) h4

private lemma fac_n2_sq_rem_dvd (n1 n2 : ℕ) (h : 2 * n2 ≤ n1) :
    n2.factorial ^ 2 * (n1 - 2 * n2).factorial ∣ n1.factorial := by
  have h2 : n2.factorial ^ 2 ∣ (2 * n2).factorial := by
    rw [sq]
    simpa [two_mul] using fac_mul_fac_dvd n2 n2
  have hsum : 2 * n2 + (n1 - 2 * n2) = n1 := by omega
  have hcomb : (2 * n2).factorial * (n1 - 2 * n2).factorial ∣ n1.factorial := by
    simpa [hsum] using fac_mul_fac_dvd (2 * n2) (n1 - 2 * n2)
  exact dvd_trans (Nat.mul_dvd_mul_right h2 (n1 - 2 * n2).factorial) hcomb

/-- **Unconditional 2-Parameter Period Integrality (`∀ n₁ n₂, 2n₂ ≤ n₁`):**
    `(n₁!)⁴ · (n₂!)² · (n₁ - 2n₂)! ∣ (5n₁)!`. -/
theorem fac_w1_dvd (n1 n2 : ℕ) (h : 2 * n2 ≤ n1) :
    n1.factorial ^ 4 * n2.factorial ^ 2 * (n1 - 2 * n2).factorial ∣ (5 * n1).factorial := by
  have h5 : (4 * n1).factorial * n1.factorial ∣ (5 * n1).factorial := by
    simpa [show 4 * n1 + n1 = 5 * n1 by omega] using fac_mul_fac_dvd (4 * n1) n1
  rw [mul_assoc]
  exact dvd_trans (Nat.mul_dvd_mul (fac_pow4_dvd_4n n1) (fac_n2_sq_rem_dvd n1 n2 h)) h5

/-- Real-valued 2-parameter fundamental-period coefficient `c(n₁, n₂) ∈ ℝ`. -/
noncomputable def w1CoeffR (n1 n2 : ℕ) : ℝ :=
  if 2 * n2 ≤ n1 then
    ((5 * n1).factorial : ℝ) /
      (((n1.factorial : ℝ) ^ 4) * ((n2.factorial : ℝ) ^ 2) * (((n1 - 2 * n2).factorial : ℝ)))
  else 0

theorem w1Coeff_cast (n1 n2 : ℕ) : ((w1Coeff n1 n2 : ℕ) : ℝ) = w1CoeffR n1 n2 := by
  unfold w1Coeff w1CoeffR
  split_ifs with h
  · have hne : ((n1.factorial ^ 4 * n2.factorial ^ 2 * (n1 - 2 * n2).factorial : ℕ) : ℝ) ≠ 0 := by
      exact_mod_cast Nat.ne_of_gt
        (Nat.mul_pos (Nat.mul_pos (pow_pos (Nat.factorial_pos n1) 4)
          (pow_pos (Nat.factorial_pos n2) 2)) (Nat.factorial_pos (n1 - 2 * n2)))
    rw [Nat.cast_div (fac_w1_dvd n1 n2 h) hne]
    push_cast
    rfl
  · simp

/-- **2-Parameter Picard–Fuchs Recurrence `R₁` (`L₁ = θ₁³(θ₁ - 2θ₂) - 5z₁∏_{k=1}^4(5θ₁ + k)`):**
    Exact for ALL `n₁, n₂ : ℕ` with `2 * n₂ ≤ n₁`. -/
theorem w1_pf_recurrence_1 (n1 n2 : ℕ) (h : 2 * n2 ≤ n1) :
    ((n1 : ℝ) + 1) ^ 3 * (((n1 - 2 * n2 : ℕ) : ℝ) + 1) * w1CoeffR (n1 + 1) n2 =
      5 * (5 * (n1 : ℝ) + 1) * (5 * (n1 : ℝ) + 2) * (5 * (n1 : ℝ) + 3) * (5 * (n1 : ℝ) + 4) *
        w1CoeffR n1 n2 := by
  have h' : 2 * n2 ≤ n1 + 1 := by omega
  have hsub : n1 + 1 - 2 * n2 = (n1 - 2 * n2) + 1 := by omega
  unfold w1CoeffR
  simp only [h', h, ↓reduceIte, hsub]
  have h5 : (5 * (n1 + 1)).factorial =
      (5 * n1 + 5) * (5 * n1 + 4) * (5 * n1 + 3) * (5 * n1 + 2) * (5 * n1 + 1) *
        (5 * n1).factorial := by
    rw [show 5 * (n1 + 1) = ((((5 * n1 + 1) + 1) + 1) + 1) + 1 by omega]
    simp only [Nat.factorial_succ]
    ring
  have hf1 : (n1 + 1).factorial = (n1 + 1) * n1.factorial := Nat.factorial_succ n1
  have hfr : ((n1 - 2 * n2) + 1).factorial = ((n1 - 2 * n2) + 1) * (n1 - 2 * n2).factorial :=
    Nat.factorial_succ (n1 - 2 * n2)
  rw [h5, hf1, hfr]
  have hn1 : ((n1.factorial : ℕ) : ℝ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt (Nat.factorial_pos n1)
  have hn2 : ((n2.factorial : ℕ) : ℝ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt (Nat.factorial_pos n2)
  have hnr : (((n1 - 2 * n2).factorial : ℕ) : ℝ) ≠ 0 := by
    exact_mod_cast Nat.ne_of_gt (Nat.factorial_pos (n1 - 2 * n2))
  have ha1 : ((n1 : ℝ) + 1) ≠ 0 := by positivity
  have har : (((n1 - 2 * n2 : ℕ) : ℝ) + 1) ≠ 0 := by positivity
  push_cast
  field_simp [hn1, hn2, hnr, ha1, har]
  ring

/-- **2-Parameter Picard–Fuchs Recurrence `R₂` (`L₂ = θ₂² - z₂(θ₁ - 2θ₂)(θ₁ - 2θ₂ - 1)`):**
    Exact for ALL `n₁, n₂ : ℕ` with `2 * (n₂ + 1) ≤ n₁`. -/
theorem w1_pf_recurrence_2 (n1 n2 : ℕ) (h : 2 * (n2 + 1) ≤ n1) :
    ((n2 : ℝ) + 1) ^ 2 * w1CoeffR n1 (n2 + 1) =
      ((n1 - 2 * n2 : ℕ) : ℝ) * ((n1 - 2 * n2 - 1 : ℕ) : ℝ) * w1CoeffR n1 n2 := by
  have h' : 2 * n2 ≤ n1 := by omega
  unfold w1CoeffR
  simp only [h, h', ↓reduceIte]
  set k : ℕ := n1 - 2 * (n2 + 1)
  have hk1 : n1 - 2 * n2 - 1 = k + 1 := by omega
  have hk2 : n1 - 2 * n2 = k + 2 := by omega
  rw [hk1, hk2]
  have hfk : (k + 2).factorial = (k + 2) * (k + 1) * k.factorial := by
    rw [show k + 2 = (k + 1) + 1 by omega]
    simp only [Nat.factorial_succ]
    ring
  have hf2 : (n2 + 1).factorial = (n2 + 1) * n2.factorial := Nat.factorial_succ n2
  rw [hfk, hf2]
  have hn1 : ((n1.factorial : ℕ) : ℝ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt (Nat.factorial_pos n1)
  have hn2 : ((n2.factorial : ℕ) : ℝ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt (Nat.factorial_pos n2)
  have hfk0 : ((k.factorial : ℕ) : ℝ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt (Nat.factorial_pos k)
  have ha2 : ((n2 : ℝ) + 1) ≠ 0 := by positivity
  have hak1 : ((k : ℝ) + 1) ≠ 0 := by positivity
  have hak2 : ((k : ℝ) + 2) ≠ 0 := by positivity
  push_cast
  field_simp [hn1, hn2, hfk0, ha2, hak1, hak2]
  ring

end ExactPeriodRecurrences

/-! ============================================================================
    SECTION 2 — KERNEL-VERIFIED 2-PARAMETER MIRROR MAP & GENUS-0 GW INSTANTONS
    ============================================================================ -/

section BivariateMirrorKernel

/-- Monomial ordering for total degree `≤ 3` (`10` terms):
    `[(0,0), (0,1), (1,0), (0,2), (1,1), (2,0), (0,3), (1,2), (2,1), (3,0)]`. -/
def monoms3 : List (ℕ × ℕ) :=
  [(0, 0), (0, 1), (1, 0), (0, 2), (1, 1), (2, 0), (0, 3), (1, 2), (2, 1), (3, 0)]

def idx3 (i j : ℕ) : ℕ :=
  let d := i + j
  d * (d + 1) / 2 + i

def getZ : List Int → ℕ → Int
  | [], _ => 0
  | a :: _, 0 => a
  | _ :: as, n + 1 => getZ as n

def bGet (a : List Int) (i j : ℕ) : Int :=
  if i + j ≤ 3 then getZ a (idx3 i j) else 0

def bAdd (a b : List Int) : List Int :=
  (List.range 10).map fun k => getZ a k + getZ b k

def bScale (c : Int) (a : List Int) : List Int :=
  a.map (c * ·)

def bMul (a b : List Int) : List Int :=
  monoms3.map fun p =>
    let i := p.1
    let j := p.2
    (List.range (i + 1)).foldl
      (fun acc i1 =>
        (List.range (j + 1)).foldl
          (fun acc2 j1 => acc2 + bGet a i1 j1 * bGet b (i - i1) (j - j1)) acc) 0

def bOne : List Int := [1, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def bZero : List Int := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0]

def bPow (a : List Int) : ℕ → List Int
  | 0 => bOne
  | 1 => a
  | 2 => bMul a a
  | _ => bMul (bMul a a) a

/-- Bivariate truncated polynomial composition `f(Z₁(q₁, q₂), Z₂(q₁, q₂)) mod deg 4`. -/
def bComp (f z1 z2 : List Int) : List Int :=
  let p1 := [bOne, z1, bPow z1 2, bPow z1 3]
  let p2 := [bOne, z2, bPow z2 2, bPow z2 3]
  monoms3.foldl
    (fun acc m =>
      let c := bGet f m.1 m.2
      if c = 0 then acc
      else
        let t1 := p1.getD m.1 bZero
        let t2 := p2.getD m.2 bZero
        bAdd acc (bScale c (bMul t1 t2))) bZero

/-- Cleared-denominator (`× 72`) Klemm–Pandharipande CY4 multi-cover transform
    `72 · ∑_{k ∣ gcd(d₁, d₂)} n_{d₁/k, d₂/k} / k²` through total degree 3. -/
def kpLambert72 (ns : List Int) : List Int :=
  monoms3.map fun p =>
    let d1 := p.1
    let d2 := p.2
    if d1 = 0 && d2 = 0 then 0
    else
      ([1, 2, 3] : List ℕ).foldl
        (fun acc k =>
          if d1 % k = 0 && d2 % k = 0 then
            acc + bGet ns (d1 / k) (d2 / k) * (72 / ((k * k : ℕ) : Int))
          else acc) 0

/-- Exact integer series for `ϖ₀`, `6·u₁`, `6·u₂`, `6·r₁`, `6·r₂`, `e₁`, `e₂`,
    `q₁`, `q₂`, `Z₁`, `Z₂`, `72·u₁₁`, `72·u₁₂`, `72·B₁(z)`, `72·B₂(z)`, `72·B₁(q)`, `72·B₂(q)`. -/
def w0_arr : List Int := [1, 0, 120, 0, 0, 113400, 0, 0, 226800, 168168000]
def u1_6   : List Int := [0, -6, 4620, -9, 720, 4861350, -20, 360, 11763900, 7491358000]
def u2_6   : List Int := [0, 12, 1440, 18, -1440, 2041200, 40, -720, -2721600, 3699696000]
def r1_6   : List Int := [0, -6, 4620, -9, 1440, 4306950, -20, 1440, 12271500, 6450616000]
def r2_6   : List Int := [0, 12, 1440, 18, -2880, 1868400, 40, -2880, -3736800, 3312192000]
def e1_arr : List Int := [1, -1, 770, -1, -530, 1014275, -2, -770, 1215775, 1703916750]
def e2_arr : List Int := [1, 2, 240, 5, 0, 340200, 14, -240, -57600, 629072000]
def q1_arr : List Int := [0, 0, 1, 0, -1, 770, 0, -1, -530, 1014275]
def q2_arr : List Int := [0, 1, 0, 2, 240, 0, 5, 0, 340200, 0]
def Z1_arr : List Int := [0, 0, 1, 0, 1, -770, 0, 0, -2020, 171525]
def Z2_arr : List Int := [0, 1, 0, -2, -240, 0, 3, 1200, -97800, 0]
def u11_72 : List Int := [0, 72, 41400, 198, 64080, 75747150, 548, 25560, 334667700, 135716176000]
def u12_72 : List Int := [0, -144, 93600, -468, -145440, 154596600, -1312, -51120, -282333600, 296658824000]
def B1z_72 : List Int := [0, 72, 41400, 162, 110880, 49434750, 440, 102240, 358227900, 82731700000]
def B2z_72 : List Int := [0, -144, 93600, -324, -221760, 130059000, -880, -204480, -309106800, 239172800000]
def B1q_72 : List Int := [0, 72, 41400, 18, 135000, 17556750, 8, 0, 254439000, 13703320000]
def B2q_72 : List Int := [0, -144, 93600, -36, -93600, 57987000, -16, 0, 0, 54936680000]

/-- Exact genus-0 CY4 instanton tables `n_{d₁,d₂}(J₁·J₂)` and `n_{d₁,d₂}(J₁²)` (total deg ≤ 3). -/
def gw_J1J2 : List Int := [0, 5, 2875, 0, 9375, 1218500, 0, 0, 17669375, 951619125]
def gw_J1sq : List Int := [0, 0, 12250, 0, 12250, 6462250, 0, 0, 35338750, 5718284750]

/-- **2-Parameter Fundamental Period & Exact Mirror-Map Inversion (total deg ≤ 3):**
    Verifies `w0_arr` from `w1Coeff`, exact ratios `ϖ₀·rᵢ = uᵢ`, exact exponentials
    `1296·eᵢ = 1296 + 216 Rᵢ + 18 Rᵢ² + Rᵢ³`, and exact bivariate inversion
    `q₁(Z₁, Z₂) = q₁`, `q₂(Z₁, Z₂) = q₂`. -/
theorem wall1_2param_mirror_map_exact_deg3 :
    monoms3.map (fun p => (w1Coeff p.1 p.2 : Int)) = w0_arr ∧
    bMul w0_arr r1_6 = u1_6 ∧
    bMul w0_arr r2_6 = u2_6 ∧
    bAdd (bScale 1296 bOne)
      (bAdd (bScale 216 r1_6) (bAdd (bScale 18 (bPow r1_6 2)) (bPow r1_6 3))) =
      bScale 1296 e1_arr ∧
    bAdd (bScale 1296 bOne)
      (bAdd (bScale 216 r2_6) (bAdd (bScale 18 (bPow r2_6 2)) (bPow r2_6 3))) =
      bScale 1296 e2_arr ∧
    bMul [0, 0, 1, 0, 0, 0, 0, 0, 0, 0] e1_arr = q1_arr ∧
    bMul [0, 1, 0, 0, 0, 0, 0, 0, 0, 0] e2_arr = q2_arr ∧
    bComp q1_arr Z1_arr Z2_arr = [0, 0, 1, 0, 0, 0, 0, 0, 0, 0] ∧
    bComp q2_arr Z1_arr Z2_arr = [0, 1, 0, 0, 0, 0, 0, 0, 0, 0] := by
  decide

/-- **Wall-1 Exact CY4 Genus-0 Gromov–Witten Instantons, Quintic Embedding & Weyl Symmetry:**
    1. Exact double-log normalization `72·u₁₁ = ϖ₀·(72·B₁(z) + (6r₁)²)` and
       `72·u₁₂ = ϖ₀·(72·B₂(z) + 2(6r₁)(6r₂))`, plus composition into `(q₁, q₂)`.
    2. Exact Klemm–Pandharipande multi-cover extraction of `n_{d₁,d₂}(J₁·J₂)` and `n_{d₁,d₂}(J₁²)`.
    3. Exact quintic-threefold embedding law `n_{d,0}(J₁·J₂) = d · n_d^{quintic}` for `d = 1, 2, 3`
       (`2875`, `2·609250`, `3·317206375`) and exact Weyl flop symmetry
       `n_{1,0}(J₁²) = n_{1,1}(J₁²) = 12250`. -/
theorem wall1_2param_gw_instantons_deg3 :
    bMul w0_arr (bAdd B1z_72 (bPow r1_6 2)) = u11_72 ∧
    bMul w0_arr (bAdd B2z_72 (bScale 2 (bMul r1_6 r2_6))) = u12_72 ∧
    bComp B1z_72 Z1_arr Z2_arr = B1q_72 ∧
    bComp B2z_72 Z1_arr Z2_arr = B2q_72 ∧
    bScale 5 B1q_72 = kpLambert72 gw_J1J2 ∧
    bScale 5 (bAdd (bScale 2 B1q_72) B2q_72) = kpLambert72 gw_J1sq ∧
    bGet gw_J1J2 1 0 = 1 * 2875 ∧
    bGet gw_J1J2 2 0 = 2 * 609250 ∧
    bGet gw_J1J2 3 0 = 3 * 317206375 ∧
    bGet gw_J1sq 1 0 = bGet gw_J1sq 1 1 := by
  decide

end BivariateMirrorKernel

end Wall1TwoParamMirrorCY4

#print axioms Wall1TwoParamMirrorCY4.fac_w1_dvd
#print axioms Wall1TwoParamMirrorCY4.w1Coeff_cast
#print axioms Wall1TwoParamMirrorCY4.w1_pf_recurrence_1
#print axioms Wall1TwoParamMirrorCY4.w1_pf_recurrence_2
#print axioms Wall1TwoParamMirrorCY4.wall1_2param_mirror_map_exact_deg3
#print axioms Wall1TwoParamMirrorCY4.wall1_2param_gw_instantons_deg3
