/-
  hodge45.lean (ConcentricScaleResolventBridge)

  Self-contained Lean 4 + Mathlib4 formalization of the deterministic mathematical
  backbone of the Concentric Zoom Bridge & Rota Scale-Resolvent Architecture
  (`download-8.pdf`, `lol-10-5.pdf`), bridging it directly to the complex Banach
  contraction interval engine of `hodge43.lean` and `hodge44.lean`:

    1. Section 1 — Concentric Log-Polar Zoom & Mellin Scale Invariance:
       - Exact radial dilation-to-shift equivariance `r(s) = r₀ e^(-s)`
         (`shellRadius_dilation_equivariance`, `shellRadius_add_shift`).
       - Exact Euler dilation operator identity (`concentric_euler_operator_eq_neg_deriv`):
           `r ∂_r f(r) = -∂_s (f(r₀ e^(-s)))`.
       - Exact log-periodic singularity straightening (`concentric_power_log_osc_to_harmonic`):
           `r^α cos(ω ln(r/r₀)) = r₀^α e^(-α s) cos(ω s)`.
       - Exact discrete Mellin phase-shift covariance and power-spectrum invariance
         (`discreteMellin_dilation_invariance`, `mellinPower_dilation_invariance`).

    2. Section 2 — Uniform All-Size Nilpotent Rota Incidence Algebra &
       Fubini/Möbius Scale Resolvent (`∀ K : ℕ`, any commutative ring `R`):
       - Exact nilpotency `H ^ K = 0` for every strictly upper-triangular matrix
         (`strictUpper_nilpotent`).
       - Exact two-sided finite Neumann inverse for EVERY `z : R`
         (`incResolvent_left_inv`, `incResolvent_right_inv`):
           `(1 - z • H) * (∑ k < K, z^k • H^k) = 1`.
       - Exact all-`K` closed-form duality on the ordered concentric scale chain `chainH K`:
           * `z = -1` (Möbius mode): `incResolvent (chainH K) (-1) = chainMobius K`
             (exact bidiagonal first-difference telescoping stripping outer-shell echoes);
           * `z = +1` (Fubini mode): `incResolvent (chainH K) 1 = chainFubini K`
             (exact `2^(j - i - 1)` multi-scale cascade accretion count).
       - Zero-axiom (`by decide`) divisibility-poset certificate on `P₁₂ = ({1..12}, |)`:
           `divH 12 ^ 4 = 0`, `incResolvent (divH 12) (-1) = mobiusMat12` (Hall's theorem),
           and `incResolvent (divH 12) 1 = fubiniMat12` (ordered factorization counts).

    3. Section 3 — Concentric Zoom Contraction Bridge (Finite Shell ⇒ All Depths):
       - Self-contained complex MVT (`concentric_mvt_closedBall`) and all-depth concentric
         Banach contraction bridge (`concentric_zoom_contraction_bridge`): a single finite
         contraction certificate on `closedBall z0 r0` locks in a unique focal limit `z*`,
         exponentially shrinking concentric shells `T^[n] z0 ∈ closedBall z* (K^n * r0)`
         at ALL zoom depths `n : ℕ`, and exact Möbius-telescoping shell increments
         `∑ k < n, (T^[k+1] z0 - T^[k] z0) = T^[n] z0 - z0`.
       - Dyadic shell nesting (`concentric_dyadic_shell_bridge` for `K ≤ 1/2`, subsuming
         `hodge43` with `K = 1/3` and `hodge44` with `K = 1/4`) and differentiable Newton
         wrapper (`concentric_newton_zoom_bridge`) with uniform residual decay `O(K^n)`.

    4. Section 4 — Multi-Period Poset Cascade Tree Audit & Fine–Wilf Window-3 Repair
       (`lol-10-5.pdf` Section 7, Proposition 7.1):
       - Exact counterexamples (`naive_window1_counterexample`, `window2_counterexample`)
         proving that 1-step and 2-step lag detectors trigger false meta-deltas on unbroken
         period-4 oscillations `[1, 1, 0, 0]` and `[1, 1, 1, 0]`.
       - Unconditional Fine–Wilf Window-3 Theorem (`poset_cascade_window3_zero_meta_delta`):
         over ANY type `α` with `[DecidableEq α]`, window length `W = 3` guarantees exact
         zero meta-innovation (`treeExpect3 B (t - 1) = B t`) for ALL `t ≥ 7` on EVERY
         unbroken periodic stream of period `τ ∈ {1, 2, 3, 4}`.

  Axiom discipline: standard `[propext, Classical.choice, Quot.sound]` only —
  zero `sorry`, zero `native_decide`, zero warnings.
-/
import Mathlib

open scoped BigOperators
open Filter Topology

namespace ConcentricScaleResolventBridge

/-! ============================================================================
    SECTION 1 — CONCENTRIC LOG-POLAR ZOOM & MELLIN SCALE INVARIANCE
    ============================================================================ -/

section ConcentricZoomAndMellin

/-- Exponentially shrinking concentric shell radius `r(s) = r₀ e^(-s)`. -/
noncomputable def shellRadius (r0 s : ℝ) : ℝ := r0 * Real.exp (-s)

/-- Discrete Mellin transform on concentric log-shells `s : Fin K → ℝ`. -/
noncomputable def discreteMellin {K : ℕ} (s f : Fin K → ℝ) (ω : ℝ) : ℂ :=
  ∑ k : Fin K, Complex.exp (-((ω * s k : ℝ) : ℂ) * Complex.I) * (f k : ℂ)

/-- Logarithmic discrete Mellin power spectrum `P_Mellin(ω) = log(1 + ‖M(ω)‖²)`. -/
noncomputable def mellinPower {K : ℕ} (s f : Fin K → ℝ) (ω : ℝ) : ℝ :=
  Real.log (1 + ‖discreteMellin s f ω‖ ^ 2)

/-- Additive translation along the log-scale axis equals multiplicative radial contraction. -/
theorem shellRadius_add_shift (r0 s t : ℝ) :
    shellRadius r0 (s + t) = Real.exp (-t) * shellRadius r0 s := by
  unfold shellRadius
  rw [neg_add, Real.exp_add]
  ring

/-- Multiplicative outer-radius dilation `r₀ ↦ a · r₀` (`a > 0`) equals exact log-scale
    translation `s ↦ s - ln a`. -/
theorem shellRadius_dilation_equivariance {a : ℝ} (ha : 0 < a) (r0 s : ℝ) :
    shellRadius (a * r0) s = shellRadius r0 (s - Real.log a) := by
  unfold shellRadius
  rw [show -(s - Real.log a) = -s + Real.log a by ring, Real.exp_add, Real.exp_log ha]
  ring

/-- **Theorem 1A (Exact Euler Dilation Operator `r ∂_r = -∂_s`):**
    Under the concentric log-polar map `r(s) = r₀ e^(-s)`, differentiating `f(r(s))` with
    respect to the scale depth `s` equals `-r · f'(r)`. -/
theorem concentric_euler_operator_eq_neg_deriv {f f' : ℝ → ℝ} {r0 s : ℝ}
    (hf : HasDerivAt f (f' (shellRadius r0 s)) (shellRadius r0 s)) :
    HasDerivAt (fun t : ℝ => f (shellRadius r0 t)) (-(shellRadius r0 s * f' (shellRadius r0 s))) s := by
  have hneg : HasDerivAt (fun t : ℝ => -t) (-1) s := (hasDerivAt_id' s).neg
  have hexp : HasDerivAt (fun t : ℝ => Real.exp (-t)) (Real.exp (-s) * -1) s :=
    (Real.hasDerivAt_exp (-s)).comp s hneg
  have hrad : HasDerivAt (shellRadius r0) (-(shellRadius r0 s)) s := by
    refine (hexp.const_mul r0).congr_deriv ?_
    unfold shellRadius; ring
  refine (hf.comp s hrad).congr_deriv ?_
  ring

/-- **Theorem 1B (Log-Periodic Power Singularity Straightening):**
    For `r₀ > 0`, a self-similar power-law log-periodic singularity `r^α cos(ω ln(r / r₀))`
    becomes an exponentially damped harmonic wave `r₀^α e^(-α s) cos(ω s)` along `s`. -/
theorem concentric_power_log_osc_to_harmonic {r0 : ℝ} (hr0 : 0 < r0) (α ω s : ℝ) :
    Real.exp (α * Real.log (shellRadius r0 s)) * Real.cos (ω * Real.log (shellRadius r0 s / r0)) =
      Real.exp (α * Real.log r0) * Real.exp (-α * s) * Real.cos (ω * s) := by
  have hlog : Real.log (shellRadius r0 s) = Real.log r0 - s := by
    unfold shellRadius
    rw [Real.log_mul (ne_of_gt hr0) (ne_of_gt (Real.exp_pos (-s))), Real.log_exp]
    ring
  have hratio : Real.log (shellRadius r0 s / r0) = -s := by
    unfold shellRadius
    rw [mul_div_cancel_left₀ _ (ne_of_gt hr0), Real.log_exp]
  rw [hlog, hratio, mul_neg, Real.cos_neg, ← Real.exp_add]
  congr 1
  congr 1
  ring

/-- **Theorem 1C (Discrete Mellin Phase-Shift Covariance & Exact Power-Spectrum Invariance):**
    Shifting all concentric shell depths by `Δ` (i.e., multiplicative radial dilation by
    `e^(-Δ)`) multiplies `discreteMellin` by the unit-modulus phase `e^(-i ω Δ)` and leaves
    both `‖discreteMellin‖` and `mellinPower` strictly invariant. -/
theorem discreteMellin_dilation_invariance {K : ℕ} (s f : Fin K → ℝ) (ω Δ : ℝ) :
    discreteMellin (fun k => s k + Δ) f ω =
      Complex.exp (-((ω * Δ : ℝ) : ℂ) * Complex.I) * discreteMellin s f ω ∧
    ‖discreteMellin (fun k => s k + Δ) f ω‖ = ‖discreteMellin s f ω‖ ∧
    mellinPower (fun k => s k + Δ) f ω = mellinPower s f ω := by
  have hcov : discreteMellin (fun k => s k + Δ) f ω =
      Complex.exp (-((ω * Δ : ℝ) : ℂ) * Complex.I) * discreteMellin s f ω := by
    unfold discreteMellin
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    have hexp : Complex.exp (-((ω * (s k + Δ) : ℝ) : ℂ) * Complex.I) =
        Complex.exp (-((ω * Δ : ℝ) : ℂ) * Complex.I) *
          Complex.exp (-((ω * s k : ℝ) : ℂ) * Complex.I) := by
      rw [← Complex.exp_add]; congr 1; push_cast; ring
    rw [hexp, mul_assoc]
  have hunit : ‖Complex.exp (-((ω * Δ : ℝ) : ℂ) * Complex.I)‖ = 1 := by
    rw [Complex.norm_exp]
    simp [Complex.mul_re, Complex.ofReal_im]
  have hnorm : ‖discreteMellin (fun k => s k + Δ) f ω‖ = ‖discreteMellin s f ω‖ := by
    rw [hcov, norm_mul, hunit, one_mul]
  refine ⟨hcov, hnorm, ?_⟩
  unfold mellinPower
  rw [hnorm]

end ConcentricZoomAndMellin

/-! ============================================================================
    SECTION 2 — UNIFORM ALL-SIZE NILPOTENT ROTA INCIDENCE ALGEBRA &
                EXACT FUBINI / MÖBIUS SCALE RESOLVENT
    ============================================================================ -/

section RotaIncidenceResolvent

/-- Strictly upper-triangular predicate on `K × K` matrices over any commutative ring `R`. -/
def IsStrictUpper {K : ℕ} {R : Type*} [Zero R] (H : Matrix (Fin K) (Fin K) R) : Prop :=
  ∀ i j : Fin K, j.val ≤ i.val → H i j = 0

/-- Finite polynomial Rota incidence resolvent `R(z) = ∑_{k=0}^{K-1} z^k H^k`. -/
def incResolvent {K : ℕ} {R : Type*} [CommRing R]
    (H : Matrix (Fin K) (Fin K) R) (z : R) : Matrix (Fin K) (Fin K) R :=
  ∑ k ∈ Finset.range K, z ^ k • (H ^ k)

/-- Ordered concentric scale-chain strict incidence matrix `H_{ij} = 1_{i < j}`. -/
def chainH (K : ℕ) {R : Type*} [CommRing R] : Matrix (Fin K) (Fin K) R :=
  Matrix.of fun i j => if i.val < j.val then 1 else 0

/-- Exact bidiagonal Möbius inversion operator on the ordered chain (`z = -1`). -/
def chainMobius (K : ℕ) {R : Type*} [CommRing R] : Matrix (Fin K) (Fin K) R :=
  Matrix.of fun i j => if i = j then 1 else if i.val + 1 = j.val then -1 else 0

/-- Exact Fubini ordered-composition accretion matrix on the ordered chain (`z = +1`). -/
def chainFubini (K : ℕ) {R : Type*} [CommRing R] : Matrix (Fin K) (Fin K) R :=
  Matrix.of fun i j => if i = j then 1 else if i.val < j.val then (2 : R) ^ (j.val - i.val - 1) else 0

/-- Divisibility poset strict incidence matrix on `P_N = ({1, ..., N}, |)`. -/
def divH (N : ℕ) {R : Type*} [CommRing R] : Matrix (Fin N) (Fin N) R :=
  Matrix.of fun i j => if (i.val + 1) ∣ (j.val + 1) ∧ i.val < j.val then 1 else 0

private lemma sum_range_sub_succ {M : Type*} [AddCommGroup M] (f : ℕ → M) (n : ℕ) :
    (∑ k ∈ Finset.range n, f k) - (∑ k ∈ Finset.range n, f (k + 1)) = f 0 - f n := by
  induction n with
  | zero => simp
  | succ k ih =>
      rw [Finset.sum_range_succ, Finset.sum_range_succ]
      calc (∑ i ∈ Finset.range k, f i) + f k - ((∑ i ∈ Finset.range k, f (i + 1)) + f (k + 1))
          = ((∑ i ∈ Finset.range k, f i) - (∑ i ∈ Finset.range k, f (i + 1))) + (f k - f (k + 1)) := by abel
        _ = (f 0 - f k) + (f k - f (k + 1)) := by rw [ih]
        _ = f 0 - f (k + 1) := by abel

/-- Every `k`-th power of a strictly upper-triangular matrix vanishes below superdiagonal `k`. -/
lemma strictUpper_pow_entry_zero {K : ℕ} {R : Type*} [CommRing R]
    {H : Matrix (Fin K) (Fin K) R} (hH : IsStrictUpper H) :
    ∀ k : ℕ, ∀ i j : Fin K, j.val < i.val + k → (H ^ k) i j = 0 := by
  intro k
  induction k with
  | zero =>
      intro i j hij
      have hne : i ≠ j := by intro h; subst h; omega
      simp [Matrix.one_apply_ne hne]
  | succ k ih =>
      intro i j hij
      rw [pow_succ, Matrix.mul_apply]
      refine Finset.sum_eq_zero fun l _ => ?_
      by_cases hlj : j.val ≤ l.val
      · rw [hH l j hlj, mul_zero]
      · rw [ih i l (by omega), zero_mul]

/-- **Theorem 2A (Uniform All-Size Nilpotency `H ^ K = 0`):**
    For EVERY `K : ℕ` and EVERY commutative ring `R`, any strictly upper-triangular
    matrix `H : Matrix (Fin K) (Fin K) R` satisfies `H ^ K = 0`. -/
theorem strictUpper_nilpotent {K : ℕ} {R : Type*} [CommRing R]
    {H : Matrix (Fin K) (Fin K) R} (hH : IsStrictUpper H) :
    H ^ K = 0 := by
  ext i j
  exact strictUpper_pow_entry_zero hH K i j (by omega)

/-- **Theorem 2B (Exact All-Size Finite Neumann Inverse — Left & Right):**
    Over ANY commutative ring `R`, for EVERY `K : ℕ`, EVERY strictly upper-triangular `H`,
    and EVERY deformation parameter `z : R`, the finite polynomial `incResolvent H z` is
    the exact two-sided inverse of `1 - z • H`. -/
theorem incResolvent_left_and_right_inv {K : ℕ} {R : Type*} [CommRing R]
    {H : Matrix (Fin K) (Fin K) R} (hH : IsStrictUpper H) (z : R) :
    (1 - z • H) * incResolvent H z = 1 ∧ incResolvent H z * (1 - z • H) = 1 := by
  have hnil : H ^ K = 0 := strictUpper_nilpotent hH
  refine ⟨?_, ?_⟩
  · rw [sub_mul, one_mul]
    unfold incResolvent
    rw [Finset.mul_sum]
    have hstep : ∀ k : ℕ, (z • H) * (z ^ k • H ^ k) = z ^ (k + 1) • H ^ (k + 1) := fun k => by
      rw [smul_mul_assoc, mul_smul_comm, smul_smul, ← pow_succ', ← pow_succ']
    simp_rw [hstep]
    rw [sum_range_sub_succ (fun k => z ^ k • H ^ k) K]
    simp [hnil]
  · rw [mul_sub, mul_one]
    unfold incResolvent
    rw [Finset.sum_mul]
    have hstep : ∀ k : ℕ, (z ^ k • H ^ k) * (z • H) = z ^ (k + 1) • H ^ (k + 1) := fun k => by
      rw [smul_mul_assoc, mul_smul_comm, smul_smul, ← pow_succ, ← pow_succ]
    simp_rw [hstep]
    rw [sum_range_sub_succ (fun k => z ^ k • H ^ k) K]
    simp [hnil]

lemma chainH_strictUpper (K : ℕ) {R : Type*} [CommRing R] :
    IsStrictUpper (chainH K (R := R)) := by
  intro i j hij
  unfold chainH
  simp only [Matrix.of_apply, ite_eq_right_iff]
  intro hlt; omega

lemma divH_strictUpper (N : ℕ) {R : Type*} [CommRing R] :
    IsStrictUpper (divH N (R := R)) := by
  intro i j hij
  unfold divH
  simp only [Matrix.of_apply, ite_eq_right_iff]
  intro ⟨_, hlt⟩; omega

/-- **Theorem 2C (Exact All-`K` Möbius Telescoping Identity on the Concentric Scale Chain):**
    At `z = -1`, `incResolvent (chainH K) (-1)` equals the exact bidiagonal first-difference
    operator `chainMobius K` for EVERY `K : ℕ` and EVERY commutative ring `R`. -/
theorem chain_mobius_exact (K : ℕ) {R : Type*} [CommRing R] :
    incResolvent (chainH K (R := R)) (-1) = chainMobius K := by
  have hinv := incResolvent_left_and_right_inv (chainH_strictUpper K (R := R)) (-1)
  have hright : ((1 : Matrix (Fin K) (Fin K) R) - (-1 : R) • chainH K (R := R)) *
      chainMobius K (R := R) = 1 := by
    ext i j
    rw [Matrix.mul_apply, Matrix.one_apply]
    have hA : ∀ k : Fin K,
        ((1 : Matrix (Fin K) (Fin K) R) - (-1 : R) • chainH K (R := R)) i k =
          if i.val ≤ k.val then 1 else 0 := by
      intro k
      simp only [Matrix.sub_apply, Matrix.one_apply, Matrix.smul_apply, smul_eq_mul,
        chainH, Matrix.of_apply]
      by_cases hik : i = k
      · subst hik; simp only [↓reduceIte, lt_self_iff_false, le_refl]; ring
      · by_cases hlt : i.val < k.val
        · have hle : i.val ≤ k.val := Nat.le_of_lt hlt
          simp only [hik, hlt, hle, ↓reduceIte]; ring
        · have hnotle : ¬ i.val ≤ k.val := fun hle =>
            hik (Fin.ext (Nat.le_antisymm hle (Nat.le_of_not_lt hlt)))
          simp only [hik, hlt, hnotle, ↓reduceIte]; ring
    simp_rw [hA]
    by_cases hj0 : j.val = 0
    · have hM : ∀ k : Fin K, chainMobius K (R := R) k j = if k = j then 1 else 0 := fun k => by
        unfold chainMobius
        simp only [Matrix.of_apply]
        have hne : k.val + 1 ≠ j.val := by omega
        by_cases hkj : k = j <;> simp only [hkj, hne, ↓reduceIte]
      simp_rw [hM]
      rw [Finset.sum_eq_single j]
      · by_cases hij : i = j
        · subst hij; simp only [le_refl, ↓reduceIte, mul_one]
        · have hnotle : ¬ i.val ≤ j.val := by
            intro hle; exact hij (Fin.ext (by omega))
          simp only [hij, hnotle, ↓reduceIte, zero_mul]
      · intro k _ hkj; simp only [hkj, ↓reduceIte, mul_zero]
      · intro hj; exact absurd (Finset.mem_univ j) hj
    · let jm1 : Fin K := ⟨j.val - 1, by omega⟩
      have hjm1_ne : jm1 ≠ j := by
        intro h; have := congrArg Fin.val h; dsimp only [jm1] at this; omega
      have hM : ∀ k : Fin K,
          chainMobius K (R := R) k j =
            (if k = j then (1 : R) else 0) + (if k = jm1 then -1 else 0) := by
        intro k
        unfold chainMobius
        simp only [Matrix.of_apply]
        by_cases hkj : k = j
        · subst hkj; simp only [Ne.symm hjm1_ne, ↓reduceIte, add_zero]
        · by_cases hkm : k = jm1
          · subst hkm
            have heq : jm1.val + 1 = j.val := by dsimp only [jm1]; omega
            simp only [hkj, heq, ↓reduceIte, zero_add]
          · have hne : k.val + 1 ≠ j.val := by
              intro h; apply hkm; apply Fin.ext; dsimp only [jm1]; omega
            simp only [hkj, hkm, hne, ↓reduceIte, add_zero]
      simp_rw [hM, mul_add, Finset.sum_add_distrib]
      have hs1 : (∑ k : Fin K, (if i.val ≤ k.val then (1 : R) else 0) * (if k = j then 1 else 0)) =
          if i.val ≤ j.val then 1 else 0 := by
        rw [Finset.sum_eq_single j]
        · simp only [↓reduceIte, mul_one]
        · intro k _ hkj; simp only [hkj, ↓reduceIte, mul_zero]
        · intro hj; exact absurd (Finset.mem_univ j) hj
      have hs2 : (∑ k : Fin K, (if i.val ≤ k.val then (1 : R) else 0) * (if k = jm1 then -1 else 0)) =
          if i.val ≤ jm1.val then -1 else 0 := by
        rw [Finset.sum_eq_single jm1]
        · by_cases h : i.val ≤ jm1.val <;> simp only [h, ↓reduceIte, one_mul, zero_mul]
        · intro k _ hkm; simp only [hkm, ↓reduceIte, mul_zero]
        · intro hm; exact absurd (Finset.mem_univ jm1) hm
      rw [hs1, hs2]
      by_cases hij : i = j
      · subst hij
        have hnotle : ¬ i.val ≤ jm1.val := by dsimp only [jm1]; omega
        simp only [le_refl, hnotle, ↓reduceIte, add_zero]
      · by_cases hlt : i.val < j.val
        · have hle1 : i.val ≤ j.val := Nat.le_of_lt hlt
          have hle2 : i.val ≤ jm1.val := by dsimp only [jm1]; omega
          simp only [hij, hle1, hle2, ↓reduceIte]; ring
        · have hnot1 : ¬ i.val ≤ j.val := fun hle =>
            hij (Fin.ext (Nat.le_antisymm hle (Nat.le_of_not_lt hlt)))
          have hnot2 : ¬ i.val ≤ jm1.val := by dsimp only [jm1]; omega
          simp only [hij, hnot1, hnot2, ↓reduceIte, add_zero]
  have h1 : incResolvent (chainH K (R := R)) (-1) *
      (((1 : Matrix (Fin K) (Fin K) R) - (-1 : R) • chainH K (R := R)) * chainMobius K (R := R)) =
      chainMobius K (R := R) := by
    rw [← mul_assoc, hinv.2, one_mul]
  rwa [hright, mul_one] at h1

private lemma chainFubini_tail_sum {K : ℕ} {R : Type*} [CommRing R] :
    ∀ (m : ℕ) (i j : Fin K), j.val - i.val = m + 1 → i.val < j.val →
      (∑ k : Fin K, if i.val < k.val then chainFubini K (R := R) k j else 0) = (2 : R) ^ m := by
  intro m
  induction m with
  | zero =>
      intro i j hdiff hlt
      have hpt : ∀ k : Fin K,
          (if i.val < k.val then chainFubini K (R := R) k j else 0) = if k = j then 1 else 0 := by
        intro k
        by_cases hkj : k = j
        · subst hkj; unfold chainFubini; simp only [Matrix.of_apply, hlt, ↓reduceIte]
        · by_cases hik : i.val < k.val
          · have hnotlt : ¬ k.val < j.val := by
              have hne : k.val ≠ j.val := Fin.val_ne_of_ne hkj
              omega
            unfold chainFubini; simp only [Matrix.of_apply, hik, hkj, hnotlt, ↓reduceIte]
          · simp only [hik, hkj, ↓reduceIte]
      simp_rw [hpt]
      simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, pow_zero]
  | succ m ih =>
      intro i j hdiff hlt
      let ip1 : Fin K := ⟨i.val + 1, by omega⟩
      have hsplit : ∀ k : Fin K,
          (if i.val < k.val then chainFubini K (R := R) k j else 0) =
          (if k = ip1 then chainFubini K (R := R) ip1 j else 0) +
          (if ip1.val < k.val then chainFubini K (R := R) k j else 0) := by
        intro k
        by_cases h1 : k = ip1
        · subst h1
          have hi_lt : i.val < ip1.val := by dsimp only [ip1]; omega
          simp only [hi_lt, lt_self_iff_false, ↓reduceIte, add_zero]
        · by_cases h2 : ip1.val < k.val
          · have hi_lt : i.val < k.val := by dsimp only [ip1] at h2; omega
            simp only [h1, h2, hi_lt, ↓reduceIte, zero_add]
          · have hnotlt : ¬ i.val < k.val := by
              intro h
              apply h1
              apply Fin.ext
              dsimp only [ip1] at h2 ⊢
              omega
            simp only [h1, h2, hnotlt, ↓reduceIte, add_zero]
      simp_rw [hsplit, Finset.sum_add_distrib]
      have hfirst : (∑ k : Fin K, if k = ip1 then chainFubini K (R := R) ip1 j else 0) =
          (2 : R) ^ m := by
        simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
        unfold chainFubini
        have hne : ip1 ≠ j := by
          intro h; have := congrArg Fin.val h; dsimp only [ip1] at this; omega
        have hlt' : ip1.val < j.val := by dsimp only [ip1]; omega
        have hexp : j.val - ip1.val - 1 = m := by dsimp only [ip1]; omega
        simp only [Matrix.of_apply, hne, hlt', hexp, ↓reduceIte]
      have hsec : (∑ k : Fin K, if ip1.val < k.val then chainFubini K (R := R) k j else 0) =
          (2 : R) ^ m :=
        ih ip1 j (by dsimp only [ip1]; omega) (by dsimp only [ip1]; omega)
      rw [hfirst, hsec, pow_succ]
      ring

/-- **Theorem 2D (Exact All-`K` Fubini Cascade Accretion Identity on the Concentric Scale Chain):**
    At `z = +1`, `incResolvent (chainH K) 1` equals the exact Fubini ordered-composition matrix
    `chainFubini K` (`2^(j - i - 1)` for `i < j`) for EVERY `K : ℕ` and EVERY commutative ring `R`. -/
theorem chain_fubini_exact (K : ℕ) {R : Type*} [CommRing R] :
    incResolvent (chainH K (R := R)) 1 = chainFubini K := by
  have hinv := incResolvent_left_and_right_inv (chainH_strictUpper K (R := R)) 1
  have hright : ((1 : Matrix (Fin K) (Fin K) R) - (1 : R) • chainH K (R := R)) *
      chainFubini K (R := R) = 1 := by
    ext i j
    rw [Matrix.mul_apply, Matrix.one_apply]
    have hA : ∀ k : Fin K,
        ((1 : Matrix (Fin K) (Fin K) R) - (1 : R) • chainH K (R := R)) i k =
          (if i = k then (1 : R) else 0) - (if i.val < k.val then 1 else 0) := by
      intro k
      simp only [Matrix.sub_apply, Matrix.one_apply, Matrix.smul_apply, smul_eq_mul,
        chainH, Matrix.of_apply]
      ring
    simp_rw [hA, sub_mul, Finset.sum_sub_distrib]
    have hfirst : (∑ k : Fin K, (if i = k then (1 : R) else 0) * chainFubini K (R := R) k j) =
        chainFubini K (R := R) i j := by
      rw [Finset.sum_eq_single i]
      · simp only [↓reduceIte, one_mul]
      · intro k _ hki; simp only [Ne.symm hki, ↓reduceIte, zero_mul]
      · intro hi; exact absurd (Finset.mem_univ i) hi
    have hsec_eq : (∑ k : Fin K, (if i.val < k.val then (1 : R) else 0) * chainFubini K (R := R) k j) =
        ∑ k : Fin K, if i.val < k.val then chainFubini K (R := R) k j else 0 :=
      Finset.sum_congr rfl fun k _ => by by_cases h : i.val < k.val <;> simp only [h, ↓reduceIte, one_mul, zero_mul]
    rw [hfirst, hsec_eq]
    by_cases hij : i = j
    · subst hij
      have htail0 : (∑ k : Fin K, if i.val < k.val then chainFubini K (R := R) k i else 0) = 0 := by
        refine Finset.sum_eq_zero fun k _ => ?_
        by_cases h : i.val < k.val
        · have hne : k ≠ i := fun hk => by subst hk; omega
          have hnot : ¬ k.val < i.val := by omega
          unfold chainFubini; simp only [Matrix.of_apply, h, hne, hnot, ↓reduceIte]
        · simp only [h, ↓reduceIte]
      rw [htail0]
      unfold chainFubini
      simp only [Matrix.of_apply, ↓reduceIte, sub_zero]
    · by_cases hlt : i.val < j.val
      · have htail := chainFubini_tail_sum (R := R) (j.val - i.val - 1) i j (by omega) hlt
        have hFij : chainFubini K (R := R) i j = (2 : R) ^ (j.val - i.val - 1) := by
          unfold chainFubini; simp only [Matrix.of_apply, hij, hlt, ↓reduceIte]
        rw [hFij, htail, sub_self]
        simp only [hij, ↓reduceIte]
      · have hFij : chainFubini K (R := R) i j = 0 := by
          unfold chainFubini; simp only [Matrix.of_apply, hij, hlt, ↓reduceIte]
        have htail0 : (∑ k : Fin K, if i.val < k.val then chainFubini K (R := R) k j else 0) = 0 := by
          refine Finset.sum_eq_zero fun k _ => ?_
          by_cases h : i.val < k.val
          · have hne : k ≠ j := by intro hk; subst hk; omega
            have hnot : ¬ k.val < j.val := by omega
            unfold chainFubini; simp only [Matrix.of_apply, h, hne, hnot, ↓reduceIte]
          · simp only [h, ↓reduceIte]
        rw [hFij, htail0, sub_zero]
        simp only [hij, ↓reduceIte]
  have h1 : incResolvent (chainH K (R := R)) 1 *
      (((1 : Matrix (Fin K) (Fin K) R) - (1 : R) • chainH K (R := R)) * chainFubini K (R := R)) =
      chainFubini K (R := R) := by
    rw [← mul_assoc, hinv.2, one_mul]
  rwa [hright, mul_one] at h1

/-! ### Zero-Axiom Divisibility Poset `P₁₂` Hall–Möbius & Fubini Kernel Certificate -/

private lemma sum_fin_eq_list_sumZ : ∀ {n : ℕ} (f : Fin n → ℤ),
    (∑ k : Fin n, f k) = ((List.finRange n).map f).sum
  | 0, _ => by simp
  | _ + 1, f => by
      rw [Fin.sum_univ_succ, List.finRange_succ, List.map_cons, List.sum_cons, List.map_map]
      congr 1

private def matMul12 (A B : Fin 12 → Fin 12 → ℤ) (i j : Fin 12) : ℤ :=
  ((List.finRange 12).map fun k => A i k * B k j).sum

private lemma matMul12_eq_mul (A B : Fin 12 → Fin 12 → ℤ) :
    Matrix.of (matMul12 A B) = Matrix.of A * Matrix.of B := by
  ext i j
  rw [Matrix.mul_apply]
  simp only [Matrix.of_apply, matMul12, sum_fin_eq_list_sumZ]

/-- Classical arithmetic Möbius function `μ(n)` for `1 ≤ n ≤ 12`. -/
def mobius12 (n : ℕ) : ℤ :=
  match n with
  | 1 => 1 | 2 => -1 | 3 => -1 | 4 => 0 | 5 => -1 | 6 => 1
  | 7 => -1 | 8 => 0 | 9 => 0 | 10 => 1 | 11 => -1 | 12 => 0
  | _ => 0

/-- Exact ordered multiplicative factorization (Fubini) count `F(n)` for `1 ≤ n ≤ 12`. -/
def fubini12 (n : ℕ) : ℤ :=
  match n with
  | 1 => 1 | 2 => 1 | 3 => 1 | 4 => 2 | 5 => 1 | 6 => 3
  | 7 => 1 | 8 => 4 | 9 => 2 | 10 => 3 | 11 => 1 | 12 => 8
  | _ => 0

/-- Exact `12 × 12` Möbius matrix on `P₁₂ = ({1..12}, |)`. -/
def mobiusMat12 : Matrix (Fin 12) (Fin 12) ℤ :=
  Matrix.of fun i j => if (j.val + 1) % (i.val + 1) = 0 then mobius12 ((j.val + 1) / (i.val + 1)) else 0

/-- Exact `12 × 12` Fubini ordered-factorization matrix on `P₁₂ = ({1..12}, |)`. -/
def fubiniMat12 : Matrix (Fin 12) (Fin 12) ℤ :=
  Matrix.of fun i j => if (j.val + 1) % (i.val + 1) = 0 then fubini12 ((j.val + 1) / (i.val + 1)) else 0

private def divH12Fn (i j : Fin 12) : ℤ :=
  if (j.val + 1) % (i.val + 1) == 0 && i.val < j.val then 1 else 0

private def divH12P2 := matMul12 divH12Fn divH12Fn
private def divH12P3 := matMul12 divH12P2 divH12Fn
private def divH12P4 := matMul12 divH12P3 divH12Fn

private def checkDivH12Cert : Bool :=
  (List.finRange 12).all fun i => (List.finRange 12).all fun j =>
    let d1 : ℤ := if i == j then 1 else 0
    let mob : ℤ := d1 - divH12Fn i j + divH12P2 i j - divH12P3 i j
    let fub : ℤ := d1 + divH12Fn i j + divH12P2 i j + divH12P3 i j
    let expMob : ℤ := if (j.val + 1) % (i.val + 1) == 0 then mobius12 ((j.val + 1) / (i.val + 1)) else 0
    let expFub : ℤ := if (j.val + 1) % (i.val + 1) == 0 then fubini12 ((j.val + 1) / (i.val + 1)) else 0
    (divH12P4 i j == 0) && (mob == expMob) && (fub == expFub)

private theorem checkDivH12Cert_ok : checkDivH12Cert = true := by decide

/-- **Theorem 2E (Zero-Axiom Divisibility Poset `P₁₂` Hall–Möbius & Fubini Certificate):**
    On the divisibility poset `P₁₂ = ({1..12}, |)`, the strict incidence matrix `divH 12`
    satisfies sharp nilpotency `divH 12 ^ 4 = 0` (`⌊log₂ 12⌋ + 1 = 4`), and its Rota
    resolvent `incResolvent (divH 12) z` equals the classical Möbius matrix `mobiusMat12`
    at `z = -1` and the exact ordered-factorization Fubini matrix `fubiniMat12` at `z = +1`. -/
theorem divH12_hall_mobius_fubini_cert :
    (divH 12 (R := ℤ)) ^ 4 = 0 ∧
    incResolvent (divH 12 (R := ℤ)) (-1) = mobiusMat12 ∧
    incResolvent (divH 12 (R := ℤ)) 1 = fubiniMat12 := by
  have hfn : divH 12 (R := ℤ) = Matrix.of divH12Fn := by
    ext i j
    unfold divH divH12Fn
    simp [Nat.dvd_iff_mod_eq_zero]
  have hp2 : (divH 12 (R := ℤ)) ^ 2 = Matrix.of divH12P2 := by
    rw [pow_two, hfn, ← matMul12_eq_mul]; rfl
  have hp3 : (divH 12 (R := ℤ)) ^ 3 = Matrix.of divH12P3 := by
    rw [pow_succ, hp2, hfn, ← matMul12_eq_mul]; rfl
  have hp4_eq : (divH 12 (R := ℤ)) ^ 4 = Matrix.of divH12P4 := by
    rw [pow_succ, hp3, hfn, ← matMul12_eq_mul]; rfl
  have hall : ∀ i j : Fin 12,
      divH12P4 i j = 0 ∧
      ((if i = j then (1 : ℤ) else 0) - divH12Fn i j + divH12P2 i j - divH12P3 i j = mobiusMat12 i j) ∧
      ((if i = j then (1 : ℤ) else 0) + divH12Fn i j + divH12P2 i j + divH12P3 i j = fubiniMat12 i j) := by
    intro i j
    have h := List.all_eq_true.mp (List.all_eq_true.mp checkDivH12Cert_ok i (List.mem_finRange i)) j (List.mem_finRange j)
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    rcases h with ⟨⟨h4, hm⟩, hf⟩
    refine ⟨h4, ?_, ?_⟩
    · simpa [mobiusMat12] using hm
    · simpa [fubiniMat12] using hf
  have hnil4 : (divH 12 (R := ℤ)) ^ 4 = 0 := by
    rw [hp4_eq]; ext i j; exact (hall i j).1
  have hpow_ge4 : ∀ k : ℕ, 4 ≤ k → (divH 12 (R := ℤ)) ^ k = 0 := by
    intro k hk
    rw [show k = 4 + (k - 4) by omega, pow_add, hnil4, zero_mul]
  have hres4 : ∀ z : ℤ, incResolvent (divH 12 (R := ℤ)) z =
      1 + z • divH 12 + z ^ 2 • (divH 12) ^ 2 + z ^ 3 • (divH 12) ^ 3 := by
    intro z
    unfold incResolvent
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add, pow_zero, pow_one, one_smul]
    rw [hpow_ge4 4 (by omega), hpow_ge4 5 (by omega), hpow_ge4 6 (by omega),
        hpow_ge4 7 (by omega), hpow_ge4 8 (by omega), hpow_ge4 9 (by omega),
        hpow_ge4 10 (by omega), hpow_ge4 11 (by omega)]
    simp
  refine ⟨hnil4, ?_, ?_⟩
  · rw [hres4 (-1), hp2, hp3, hfn]
    ext i j
    simp only [Matrix.add_apply, Matrix.one_apply, Matrix.smul_apply, smul_eq_mul, Matrix.of_apply]
    linear_combination (hall i j).2.1
  · rw [hres4 1, hp2, hp3, hfn]
    ext i j
    simp only [Matrix.add_apply, Matrix.one_apply, Matrix.smul_apply, smul_eq_mul, Matrix.of_apply]
    linear_combination (hall i j).2.2

end RotaIncidenceResolvent

/-! ============================================================================
    SECTION 3 — CONCENTRIC ZOOM CONTRACTION BRIDGE (FINITE SHELL ⇒ ALL DEPTHS)
    ============================================================================ -/

section ConcentricZoomContractionBridge

/-- Complex Mean-Value Inequality on a closed concentric ball via the real segment `γ`. -/
theorem concentric_mvt_closedBall {f f' : ℂ → ℂ} {z0 x y : ℂ} {r C : ℝ}
    (hf : ∀ w : ℂ, HasDerivAt f (f' w) w)
    (hbound : ∀ w ∈ Metric.closedBall z0 r, ‖f' w‖ ≤ C)
    (hx : x ∈ Metric.closedBall z0 r) (hy : y ∈ Metric.closedBall z0 r) :
    ‖f y - f x‖ ≤ C * ‖y - x‖ := by
  let γ : ℝ → ℂ := fun t => x + t • (y - x)
  have hγ_mem : ∀ t ∈ Set.Icc (0 : ℝ) 1, γ t ∈ Metric.closedBall z0 r := by
    intro t ht
    rw [Metric.mem_closedBall, dist_eq_norm] at hx hy ⊢
    have hcomb : γ t - z0 = (1 - t) • (x - z0) + t • (y - z0) := by
      dsimp only [γ]; rw [Complex.real_smul, Complex.real_smul, Complex.real_smul]; push_cast; ring
    rw [hcomb]
    have ht0 : 0 ≤ t := ht.1
    have ht1 : 0 ≤ 1 - t := by linarith [ht.2]
    calc ‖(1 - t) • (x - z0) + t • (y - z0)‖
        ≤ ‖(1 - t) • (x - z0)‖ + ‖t • (y - z0)‖ := norm_add_le _ _
      _ = (1 - t) * ‖x - z0‖ + t * ‖y - z0‖ := by
          rw [norm_smul, norm_smul, Real.norm_of_nonneg ht1, Real.norm_of_nonneg ht0]
      _ ≤ (1 - t) * r + t * r := by nlinarith
      _ = r := by ring
  have hγ_deriv : ∀ t : ℝ, HasDerivAt γ (y - x) t := fun t => by
    have h1 : HasDerivAt (fun s : ℝ => x + s • (y - x)) ((1 : ℝ) • (y - x)) t :=
      ((hasDerivAt_id t).smul_const (y - x)).const_add x
    rwa [one_smul] at h1
  have hcomp : ∀ t : ℝ, HasDerivAt (f ∘ γ) ((y - x) * f' (γ t)) t := fun t => by
    simpa [smul_eq_mul] using (hf (γ t)).scomp t (hγ_deriv t)
  have hmv := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun t _ => (hcomp t).hasDerivWithinAt)
    (fun t ht => by
      rw [norm_mul, mul_comm]
      exact mul_le_mul_of_nonneg_right (hbound (γ t) (hγ_mem t ht)) (norm_nonneg _))
    (convex_Icc (0 : ℝ) 1)
    (by simp : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1)
    (by simp : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1)
  have h0 : (f ∘ γ) 0 = f x := by simp [γ]
  have h1 : (f ∘ γ) 1 = f y := by simp [γ]
  rw [h0, h1] at hmv
  simpa using hmv

private lemma sum_iterate_mobius_telescope (T : ℂ → ℂ) (z0 : ℂ) (n : ℕ) :
    (∑ k ∈ Finset.range n, (T^[k + 1] z0 - T^[k] z0)) = T^[n] z0 - z0 := by
  induction n with
  | zero => simp
  | succ k ih =>
      rw [Finset.sum_range_succ, ih]
      ring

/-- **Theorem 3A (Concentric Zoom Contraction Bridge — Finite Shell Certifies ALL Zoom Depths):**
    Given a single finite contraction certificate on the outer shell `closedBall z0 r0`
    (`0 ≤ K < 1`, `‖T z0 - z0‖ ≤ (1 - K) * r0`), there exists a unique focal fixed point
    `z* ∈ closedBall z0 r0` (`T z* = z*`), and at EVERY zoom depth `n : ℕ`:
      1. `T^[n] z0 ∈ Metric.closedBall z0 r0` (outer-shell confinement);
      2. `T^[n] z0 ∈ Metric.closedBall z* (K ^ n * r0)` (exponentially shrinking concentric shells);
      3. `‖T^[n + 1] z0 - T^[n] z0‖ ≤ K ^ n * ‖T z0 - z0‖` (geometric shell-increment decay);
      4. `∑ k ∈ Finset.range n, (T^[k + 1] z0 - T^[k] z0) = T^[n] z0 - z0` (exact Möbius telescoping). -/
theorem concentric_zoom_contraction_bridge {T : ℂ → ℂ} {z0 : ℂ} {r0 K : ℝ}
    (hr : 0 ≤ r0) (hK0 : 0 ≤ K) (hK1 : K < 1)
    (hLip : ∀ x ∈ Metric.closedBall z0 r0, ∀ y ∈ Metric.closedBall z0 r0, ‖T y - T x‖ ≤ K * ‖y - x‖)
    (h0 : ‖T z0 - z0‖ ≤ (1 - K) * r0) :
    ∃! z_star : ℂ, z_star ∈ Metric.closedBall z0 r0 ∧ T z_star = z_star ∧
      (∀ n : ℕ, T^[n] z0 ∈ Metric.closedBall z0 r0) ∧
      (∀ n : ℕ, T^[n] z0 ∈ Metric.closedBall z_star (K ^ n * r0)) ∧
      (∀ n : ℕ, ‖T^[n + 1] z0 - T^[n] z0‖ ≤ K ^ n * ‖T z0 - z0‖) ∧
      (∀ n : ℕ, (∑ k ∈ Finset.range n, (T^[k + 1] z0 - T^[k] z0)) = T^[n] z0 - z0) := by
  have hz0_mem : z0 ∈ Metric.closedBall z0 r0 := Metric.mem_closedBall_self hr
  have hmaps : ∀ z ∈ Metric.closedBall z0 r0, T z ∈ Metric.closedBall z0 r0 := by
    intro z hz
    rw [Metric.mem_closedBall, dist_eq_norm] at hz ⊢
    have h1 := hLip z0 hz0_mem z (by simpa [Metric.mem_closedBall, dist_eq_norm] using hz)
    have htri : ‖T z - z0‖ ≤ ‖T z - T z0‖ + ‖T z0 - z0‖ := by
      simpa [sub_add_sub_cancel] using norm_add_le (T z - T z0) (T z0 - z0)
    nlinarith
  let seq : ℕ → ℂ := fun n => T^[n] z0
  have hseq_mem : ∀ n : ℕ, seq n ∈ Metric.closedBall z0 r0 := by
    intro n
    induction n with
    | zero => exact hz0_mem
    | succ k ih => simpa [seq, Function.iterate_succ_apply'] using hmaps (seq k) ih
  have hinc : ∀ n : ℕ, ‖T^[n + 1] z0 - T^[n] z0‖ ≤ K ^ n * ‖T z0 - z0‖ := by
    intro n
    induction n with
    | zero => simp
    | succ k ih =>
        have heq1 : T^[k + 1] z0 = T (T^[k] z0) := Function.iterate_succ_apply' T k z0
        have heq2 : T^[k + 2] z0 = T (T^[k + 1] z0) := Function.iterate_succ_apply' T (k + 1) z0
        have hl := hLip (T^[k] z0) (hseq_mem k) (T^[k + 1] z0) (hseq_mem (k + 1))
        calc ‖T^[k + 2] z0 - T^[k + 1] z0‖
            = ‖T (T^[k + 1] z0) - T (T^[k] z0)‖ := by rw [heq2, heq1]
          _ ≤ K * ‖T^[k + 1] z0 - T^[k] z0‖ := hl
          _ ≤ K * (K ^ k * ‖T z0 - z0‖) := mul_le_mul_of_nonneg_left ih hK0
          _ = K ^ (k + 1) * ‖T z0 - z0‖ := by rw [pow_succ]; ring
  have hstep : ∀ n : ℕ, dist (seq n) (seq (n + 1)) ≤ ‖T z0 - z0‖ * K ^ n := fun n => by
    rw [dist_eq_norm, norm_sub_rev]
    simpa [seq, mul_comm] using hinc n
  have hcauchy : CauchySeq seq := cauchySeq_of_le_geometric K ‖T z0 - z0‖ hK1 hstep
  obtain ⟨z_star, hz_lim⟩ := cauchySeq_tendsto_of_complete hcauchy
  have hz_mem : z_star ∈ Metric.closedBall z0 r0 :=
    Metric.isClosed_closedBall.mem_of_tendsto hz_lim (Filter.Eventually.of_forall hseq_mem)
  have hT_lim : Tendsto (fun n => T (seq n)) atTop (nhds (T z_star)) := by
    rw [Metric.tendsto_nhds] at hz_lim ⊢
    intro ε hε
    by_cases hKz : K = 0
    · filter_upwards [hz_lim 1 zero_lt_one] with n _
      rw [dist_eq_norm]
      have hl := hLip z_star hz_mem (seq n) (hseq_mem n)
      rw [hKz, zero_mul] at hl
      linarith
    · have hKpos : 0 < K := lt_of_le_of_ne hK0 (Ne.symm hKz)
      filter_upwards [hz_lim (ε / K) (div_pos hε hKpos)] with n hn
      rw [dist_eq_norm] at hn ⊢
      have hl := hLip z_star hz_mem (seq n) (hseq_mem n)
      have hmul : K * ‖seq n - z_star‖ < K * (ε / K) := mul_lt_mul_of_pos_left hn hKpos
      rw [mul_div_cancel₀ ε hKz] at hmul
      linarith
  have hshift_lim : Tendsto (fun n => T (seq n)) atTop (nhds z_star) := by
    have h1 := (tendsto_add_atTop_iff_nat 1).mpr hz_lim
    refine h1.congr fun n => ?_
    exact Function.iterate_succ_apply' T n z0
  have hTz : T z_star = z_star := tendsto_nhds_unique hT_lim hshift_lim
  have hshells : ∀ n : ℕ, T^[n] z0 ∈ Metric.closedBall z_star (K ^ n * r0) := by
    intro n
    rw [Metric.mem_closedBall, dist_eq_norm]
    induction n with
    | zero =>
        simp only [Function.iterate_zero, id_eq, pow_zero, one_mul]
        rw [norm_sub_rev]
        simpa [Metric.mem_closedBall, dist_eq_norm] using hz_mem
    | succ k ih =>
        have heq : T^[k + 1] z0 = T (T^[k] z0) := Function.iterate_succ_apply' T k z0
        have hl := hLip z_star hz_mem (T^[k] z0) (hseq_mem k)
        calc ‖T^[k + 1] z0 - z_star‖
            = ‖T (T^[k] z0) - T z_star‖ := by rw [heq, hTz]
          _ ≤ K * ‖T^[k] z0 - z_star‖ := hl
          _ ≤ K * (K ^ k * r0) := mul_le_mul_of_nonneg_left ih hK0
          _ = K ^ (k + 1) * r0 := by rw [pow_succ]; ring
  refine ⟨z_star, ⟨hz_mem, hTz, hseq_mem, hshells, hinc, sum_iterate_mobius_telescope T z0⟩, ?_⟩
  rintro y ⟨hy_mem, hTy, -, -, -, -⟩
  have hle : ‖y - z_star‖ ≤ K * ‖y - z_star‖ := by
    have hl := hLip z_star hz_mem y hy_mem
    rwa [hTy, hTz] at hl
  have hzero : ‖y - z_star‖ = 0 := by nlinarith [norm_nonneg (y - z_star)]
  exact sub_eq_zero.mp (norm_eq_zero.mp hzero)

/-- **Theorem 3B (Dyadic Concentric Shell Bridge for `K ≤ 1/2` — Subsuming `hodge43` & `hodge44`):**
    Whenever the outer-shell contraction rate satisfies `K ≤ 1/2` (e.g., `K = 1/3` in `hodge43`
    and `K = 1/4` in `hodge44`), every zoom depth `n : ℕ` lies inside the nested dyadic
    concentric shell `Metric.closedBall z* (r0 * (1/2)^n)`. -/
theorem concentric_dyadic_shell_bridge {T : ℂ → ℂ} {z0 : ℂ} {r0 K : ℝ}
    (hr : 0 ≤ r0) (hK0 : 0 ≤ K) (hKhalf : K ≤ 1 / 2)
    (hLip : ∀ x ∈ Metric.closedBall z0 r0, ∀ y ∈ Metric.closedBall z0 r0, ‖T y - T x‖ ≤ K * ‖y - x‖)
    (h0 : ‖T z0 - z0‖ ≤ (1 - K) * r0) :
    ∃! z_star : ℂ, z_star ∈ Metric.closedBall z0 r0 ∧ T z_star = z_star ∧
      (∀ n : ℕ, T^[n] z0 ∈ Metric.closedBall z_star (r0 * (1 / 2 : ℝ) ^ n)) ∧
      (∀ n : ℕ, Metric.closedBall z_star (r0 * (1 / 2 : ℝ) ^ (n + 1)) ⊆
                Metric.closedBall z_star (r0 * (1 / 2 : ℝ) ^ n)) := by
  have hK1 : K < 1 := by linarith
  obtain ⟨z_star, ⟨hz_mem, hTz, -, hshells, -, -⟩, _⟩ :=
    concentric_zoom_contraction_bridge hr hK0 hK1 hLip h0
  have hdyad : ∀ n : ℕ, T^[n] z0 ∈ Metric.closedBall z_star (r0 * (1 / 2 : ℝ) ^ n) := fun n => by
    have hpow : K ^ n ≤ (1 / 2 : ℝ) ^ n := pow_le_pow_left₀ hK0 hKhalf n
    have hrad : K ^ n * r0 ≤ r0 * (1 / 2 : ℝ) ^ n := by nlinarith
    exact Metric.closedBall_subset_closedBall hrad (hshells n)
  have hnest : ∀ n : ℕ, Metric.closedBall z_star (r0 * (1 / 2 : ℝ) ^ (n + 1)) ⊆
      Metric.closedBall z_star (r0 * (1 / 2 : ℝ) ^ n) := fun n => by
    refine Metric.closedBall_subset_closedBall ?_
    have hpow_nn : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ n := by positivity
    rw [pow_succ]; nlinarith
  refine ⟨z_star, ⟨hz_mem, hTz, hdyad, hnest⟩, ?_⟩
  rintro y ⟨hy_mem, hTy, -, -⟩
  have hle : ‖y - z_star‖ ≤ K * ‖y - z_star‖ := by
    have hl := hLip z_star hz_mem y hy_mem
    rwa [hTy, hTz] at hl
  have hzero : ‖y - z_star‖ = 0 := by nlinarith [norm_nonneg (y - z_star)]
  exact sub_eq_zero.mp (norm_eq_zero.mp hzero)

/-- **Theorem 3C (Differentiable Concentric Newton Zoom Bridge):**
    For any complex differentiable residual `g` with derivative `g'`, invertible preconditioner
    `A ≠ 0`, uniform derivative ceiling `‖g'‖ ≤ L` on `closedBall z0 r0`, contraction bound
    `‖1 - A * g'‖ ≤ K < 1`, and center residual `‖A * g z0‖ ≤ (1 - K) * r0`, the simplified
    Newton zoom `T(z) = z - A * g(z)` locks onto the unique root `g z* = 0` inside `closedBall z0 r0`
    with certified residual decay `‖g (T^[n] z0)‖ ≤ L * (K ^ n * r0)` at ALL zoom depths `n : ℕ`. -/
theorem concentric_newton_zoom_bridge {g g' : ℂ → ℂ} {z0 A : ℂ} {r0 K L : ℝ}
    (hA : A ≠ 0) (hr : 0 ≤ r0) (hK0 : 0 ≤ K) (hK1 : K < 1) (hL0 : 0 ≤ L)
    (hg : ∀ w : ℂ, HasDerivAt g (g' w) w)
    (hg'_ub : ∀ w ∈ Metric.closedBall z0 r0, ‖g' w‖ ≤ L)
    (hT'_ub : ∀ w ∈ Metric.closedBall z0 r0, ‖1 - A * g' w‖ ≤ K)
    (hres0 : ‖A * g z0‖ ≤ (1 - K) * r0) :
    let T : ℂ → ℂ := fun z => z - A * g z
    ∃! z_star : ℂ, z_star ∈ Metric.closedBall z0 r0 ∧ g z_star = 0 ∧
      (∀ n : ℕ, T^[n] z0 ∈ Metric.closedBall z_star (K ^ n * r0)) ∧
      (∀ n : ℕ, ‖g (T^[n] z0)‖ ≤ L * (K ^ n * r0)) := by
  dsimp only
  let T : ℂ → ℂ := fun z => z - A * g z
  have hT_deriv : ∀ w : ℂ, HasDerivAt T (1 - A * g' w) w := fun w =>
    (hasDerivAt_id w).sub ((hg w).const_mul A)
  have hT_lip : ∀ x ∈ Metric.closedBall z0 r0, ∀ y ∈ Metric.closedBall z0 r0,
      ‖T y - T x‖ ≤ K * ‖y - x‖ := fun x hx y hy =>
    concentric_mvt_closedBall hT_deriv hT'_ub hx hy
  have hT0 : ‖T z0 - z0‖ ≤ (1 - K) * r0 := by
    have hsub : T z0 - z0 = -(A * g z0) := by dsimp only [T]; ring
    rw [hsub, norm_neg]; exact hres0
  obtain ⟨z_star, ⟨hz_mem, hTz, hseq_mem, hshells, -, -⟩, _⟩ :=
    concentric_zoom_contraction_bridge hr hK0 hK1 hT_lip hT0
  have hgz : g z_star = 0 := by
    have hAz : A * g z_star = 0 := by dsimp only [T] at hTz; linear_combination -hTz
    exact (mul_eq_zero.mp hAz).resolve_left hA
  have hres_decay : ∀ n : ℕ, ‖g (T^[n] z0)‖ ≤ L * (K ^ n * r0) := fun n => by
    have hmv := concentric_mvt_closedBall hg hg'_ub hz_mem (hseq_mem n)
    rw [hgz, sub_zero] at hmv
    have hdist : ‖T^[n] z0 - z_star‖ ≤ K ^ n * r0 := by
      simpa [Metric.mem_closedBall, dist_eq_norm] using hshells n
    exact hmv.trans (mul_le_mul_of_nonneg_left hdist hL0)
  refine ⟨z_star, ⟨hz_mem, hgz, hshells, hres_decay⟩, ?_⟩
  rintro y ⟨hy_mem, hgy, -, -⟩
  have hTy : T y = y := by dsimp only [T]; rw [hgy, mul_zero, sub_zero]
  have hle : ‖y - z_star‖ ≤ K * ‖y - z_star‖ := by
    have hl := hT_lip z_star hz_mem y hy_mem
    rwa [hTy, hTz] at hl
  have hzero : ‖y - z_star‖ = 0 := by nlinarith [norm_nonneg (y - z_star)]
  exact sub_eq_zero.mp (norm_eq_zero.mp hzero)

end ConcentricZoomContractionBridge

/-! ============================================================================
    SECTION 4 — MULTI-PERIOD POSET CASCADE TREE AUDIT & FINE–WILF WINDOW-3 REPAIR
                (`lol-10-5.pdf` Section 7, Proposition 7.1)
    ============================================================================ -/

section MultiPeriodPosetCascadeTree

/-- Naive 1-step lag detector (`lol-10-5.pdf` eq. 42) vs. Window-2 and Fine–Wilf Window-3. -/
def window1Match {α : Type*} [DecidableEq α] (B : ℕ → α) (t d : ℕ) : Bool :=
  decide (B t = B (t - d))

def window2Match {α : Type*} [DecidableEq α] (B : ℕ → α) (t d : ℕ) : Bool :=
  decide (B t = B (t - d) ∧ B (t - 1) = B (t - 1 - d))

def window3Match {α : Type*} [DecidableEq α] (B : ℕ → α) (t d : ℕ) : Bool :=
  decide (B t = B (t - d) ∧ B (t - 1) = B (t - 1 - d) ∧ B (t - 2) = B (t - 2 - d))

/-- Hierarchical Möbius divisor-excluded active period `τ(t) ∈ {1, 2, 3, 4}` with Window-3. -/
def activePeriod3 {α : Type*} [DecidableEq α] (B : ℕ → α) (t : ℕ) : ℕ :=
  if window3Match B t 1 then 1
  else if window3Match B t 2 then 2
  else if window3Match B t 3 then 3
  else if window3Match B t 4 then 4
  else 1

/-- Causal tree expectation `B_tree(t + 1 | t) = B(t + 1 - τ(t))` (zero lookahead). -/
def treeExpect3 {α : Type*} [DecidableEq α] (B : ℕ → α) (t : ℕ) : α :=
  B (t + 1 - activePeriod3 B t)

/-- Binary period-4 test stream `[1, 1, 0, 0, 1, 1, 0, 0, ...]` (`lol-10-5.pdf` eq. 46). -/
def stream1100 (t : ℕ) : Bool := (t % 4) < 2

/-- Binary period-4 test stream `[1, 1, 1, 0, 1, 1, 1, 0, ...]`. -/
def stream1110 (t : ℕ) : Bool := (t % 4) < 3

/-- **Theorem 4A (Sharp Counterexamples to Window-1 and Window-2 Lag Detectors):**
    1. On the unbroken period-4 oscillation `[1, 1, 0, 0]`, the 1-step detector `window1Match`
       falsely locks onto `τ = 1` at `t = 5`, causing prediction failure `B(5) ≠ B(6)`.
    2. On the unbroken period-4 oscillation `[1, 1, 1, 0]`, even a 2-step detector `window2Match`
       falsely locks onto `τ = 1` at `t = 6`, causing prediction failure `B(6) ≠ B(7)`. -/
theorem naive_window1_and_window2_counterexamples :
    (∀ n : ℕ, stream1100 (n + 4) = stream1100 n) ∧
    window1Match stream1100 5 1 = true ∧ stream1100 5 ≠ stream1100 6 ∧
    (∀ n : ℕ, stream1110 (n + 4) = stream1110 n) ∧
    window2Match stream1110 6 1 = true ∧ stream1110 6 ≠ stream1110 7 := by
  refine ⟨fun n => by unfold stream1100; rw [Nat.add_mod_right], by decide, by decide,
          fun n => by unfold stream1110; rw [Nat.add_mod_right], by decide, by decide⟩

/-- **Theorem 4B (Repaired Proposition 7.1 — Fine–Wilf Window-3 Zero Meta-Innovation Theorem):**
    Over ANY alphabet `α` with `[DecidableEq α]`, for EVERY unbroken periodic stream `B : ℕ → α`
    of period `τ ∈ {1, 2, 3, 4}` (`∀ n, B (n + τ) = B n`) and EVERY time step `t ≥ 7`, the
    Window-3 Möbius divisor-excluded causal tree expectation predicts `B t` identically:
      `treeExpect3 B (t - 1) = B t` (equivalently, Level-1 Meta-Delta `Δ^meta B(t) = 0`). -/
theorem poset_cascade_window3_zero_meta_delta {α : Type*} [DecidableEq α]
    (B : ℕ → α) {τ : ℕ} (hτ : τ = 1 ∨ τ = 2 ∨ τ = 3 ∨ τ = 4)
    (hper : ∀ n : ℕ, B (n + τ) = B n) {t : ℕ} (ht : 7 ≤ t) :
    treeExpect3 B (t - 1) = B t := by
  set m : ℕ := t - 7
  have ht_eq : t = m + 7 := (Nat.sub_add_cancel ht).symm
  have ht1 : t - 1 = m + 6 := by rw [ht_eq]; exact Nat.add_sub_assoc (by decide : 1 ≤ 7) m
  have ht1_add : t - 1 + 1 = m + 7 := by rw [ht1]
  have hs61 : m + 6 - 1 = m + 5 := Nat.add_sub_assoc (by decide : 1 ≤ 6) m
  have hs62 : m + 6 - 2 = m + 4 := Nat.add_sub_assoc (by decide : 2 ≤ 6) m
  have hs63 : m + 6 - 3 = m + 3 := Nat.add_sub_assoc (by decide : 3 ≤ 6) m
  have hs64 : m + 6 - 4 = m + 2 := Nat.add_sub_assoc (by decide : 4 ≤ 6) m
  have hs51 : m + 5 - 1 = m + 4 := Nat.add_sub_assoc (by decide : 1 ≤ 5) m
  have hs52 : m + 5 - 2 = m + 3 := Nat.add_sub_assoc (by decide : 2 ≤ 5) m
  have hs53 : m + 5 - 3 = m + 2 := Nat.add_sub_assoc (by decide : 3 ≤ 5) m
  have hs54 : m + 5 - 4 = m + 1 := Nat.add_sub_assoc (by decide : 4 ≤ 5) m
  have hs41 : m + 4 - 1 = m + 3 := Nat.add_sub_assoc (by decide : 1 ≤ 4) m
  have hs42 : m + 4 - 2 = m + 2 := Nat.add_sub_assoc (by decide : 2 ≤ 4) m
  have hs43 : m + 4 - 3 = m + 1 := Nat.add_sub_assoc (by decide : 3 ≤ 4) m
  have hs44 : m + 4 - 4 = m := Nat.add_sub_cancel m 4
  have hs71 : m + 7 - 1 = m + 6 := Nat.add_sub_assoc (by decide : 1 ≤ 7) m
  unfold treeExpect3
  rw [ht1_add, ht1, ht_eq]
  rcases hτ with rfl | rfl | rfl | rfl
  · -- τ = 1
    have h6 : B (m + 6) = B (m + 5) := hper (m + 5)
    have h5 : B (m + 5) = B (m + 4) := hper (m + 4)
    have h4 : B (m + 4) = B (m + 3) := hper (m + 3)
    have h7 : B (m + 7) = B (m + 6) := hper (m + 6)
    have hw1 : window3Match B (m + 6) 1 = true := by
      simp only [window3Match, hs61, hs62, hs51, hs41, decide_eq_true_eq]
      exact ⟨h6, h5, h4⟩
    simp only [activePeriod3, hw1, ↓reduceIte, hs71]
    exact h7.symm
  · -- τ = 2
    have h75 : B (m + 7) = B (m + 5) := hper (m + 5)
    have h64 : B (m + 6) = B (m + 4) := hper (m + 4)
    have h53 : B (m + 5) = B (m + 3) := hper (m + 3)
    have h42 : B (m + 4) = B (m + 2) := hper (m + 2)
    by_cases hw1 : window3Match B (m + 6) 1 = true
    · have h1 : B (m + 6) = B (m + 5) := by
        simp only [window3Match, hs61, hs62, hs51, hs41, decide_eq_true_eq] at hw1
        exact hw1.1
      simp only [activePeriod3, hw1, ↓reduceIte, hs71]
      exact h1.trans h75.symm
    · have hw2 : window3Match B (m + 6) 2 = true := by
        simp only [window3Match, hs61, hs62, hs52, hs42, decide_eq_true_eq]
        exact ⟨h64, h53, h42⟩
      simp only [activePeriod3, hw1, hw2, ↓reduceIte]
      exact h75.symm
  · -- τ = 3
    have h74 : B (m + 7) = B (m + 4) := hper (m + 4)
    have h63 : B (m + 6) = B (m + 3) := hper (m + 3)
    have h52 : B (m + 5) = B (m + 2) := hper (m + 2)
    have h41 : B (m + 4) = B (m + 1) := hper (m + 1)
    by_cases hw1 : window3Match B (m + 6) 1 = true
    · have h1 : B (m + 6) = B (m + 5) ∧ B (m + 5) = B (m + 4) := by
        simp only [window3Match, hs61, hs62, hs51, hs41, decide_eq_true_eq] at hw1
        exact ⟨hw1.1, hw1.2.1⟩
      simp only [activePeriod3, hw1, ↓reduceIte, hs71]
      exact (h1.1.trans h1.2).trans h74.symm
    · by_cases hw2 : window3Match B (m + 6) 2 = true
      · have h2 : B (m + 4) = B (m + 2) := by
          simp only [window3Match, hs61, hs62, hs52, hs42, decide_eq_true_eq] at hw2
          exact hw2.2.2
        simp only [activePeriod3, hw1, hw2, ↓reduceIte]
        exact (h52.trans h2.symm).trans h74.symm
      · have hw3 : window3Match B (m + 6) 3 = true := by
          simp only [window3Match, hs61, hs62, hs63, hs53, hs43, decide_eq_true_eq]
          exact ⟨h63, h52, h41⟩
        simp only [activePeriod3, hw1, hw2, hw3, ↓reduceIte]
        exact h74.symm
  · -- τ = 4
    have h73 : B (m + 7) = B (m + 3) := hper (m + 3)
    have h62 : B (m + 6) = B (m + 2) := hper (m + 2)
    have h51 : B (m + 5) = B (m + 1) := hper (m + 1)
    have h40 : B (m + 4) = B m := hper m
    by_cases hw1 : window3Match B (m + 6) 1 = true
    · have h1 : B (m + 6) = B (m + 5) ∧ B (m + 5) = B (m + 4) ∧ B (m + 4) = B (m + 3) := by
        simp only [window3Match, hs61, hs62, hs51, hs41, decide_eq_true_eq] at hw1
        exact hw1
      simp only [activePeriod3, hw1, ↓reduceIte, hs71]
      exact ((h1.1.trans h1.2.1).trans h1.2.2).trans h73.symm
    · by_cases hw2 : window3Match B (m + 6) 2 = true
      · have h2 : B (m + 5) = B (m + 3) := by
          simp only [window3Match, hs61, hs62, hs52, hs42, decide_eq_true_eq] at hw2
          exact hw2.2.1
        simp only [activePeriod3, hw1, hw2, ↓reduceIte]
        exact h2.trans h73.symm
      · by_cases hw3 : window3Match B (m + 6) 3 = true
        · have h3 : B (m + 6) = B (m + 3) ∧ B (m + 5) = B (m + 2) ∧ B (m + 4) = B (m + 1) := by
            simp only [window3Match, hs61, hs62, hs63, hs53, hs43, decide_eq_true_eq] at hw3
            exact hw3
          simp only [activePeriod3, hw1, hw2, hw3, ↓reduceIte]
          have hchain : B (m + 4) = B (m + 3) :=
            (((h3.2.2.trans h51.symm).trans h3.2.1).trans h62.symm).trans h3.1
          exact hchain.trans h73.symm
        · have hw4 : window3Match B (m + 6) 4 = true := by
            simp only [window3Match, hs61, hs62, hs64, hs54, hs44, decide_eq_true_eq]
            exact ⟨h62, h51, h40⟩
          simp only [activePeriod3, hw1, hw2, hw3, hw4, ↓reduceIte]
          exact h73.symm

end MultiPeriodPosetCascadeTree

end ConcentricScaleResolventBridge

#print axioms ConcentricScaleResolventBridge.concentric_euler_operator_eq_neg_deriv
#print axioms ConcentricScaleResolventBridge.concentric_power_log_osc_to_harmonic
#print axioms ConcentricScaleResolventBridge.discreteMellin_dilation_invariance
#print axioms ConcentricScaleResolventBridge.strictUpper_nilpotent
#print axioms ConcentricScaleResolventBridge.incResolvent_left_and_right_inv
#print axioms ConcentricScaleResolventBridge.chain_mobius_exact
#print axioms ConcentricScaleResolventBridge.chain_fubini_exact
#print axioms ConcentricScaleResolventBridge.divH12_hall_mobius_fubini_cert
#print axioms ConcentricScaleResolventBridge.concentric_zoom_contraction_bridge
#print axioms ConcentricScaleResolventBridge.concentric_dyadic_shell_bridge
#print axioms ConcentricScaleResolventBridge.concentric_newton_zoom_bridge
#print axioms ConcentricScaleResolventBridge.naive_window1_and_window2_counterexamples
#print axioms ConcentricScaleResolventBridge.poset_cascade_window3_zero_meta_delta

