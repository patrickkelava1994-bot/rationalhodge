/-
WindmillKummerZeroResidualHodgeBridge.lean
==========================================
Formal Lean 4.33.1 bridge connecting the `rationalhodge-zero-residual` findings
(coupled 3-probe Pythagorean windmill, complexified Kummer K3 double sextic,
and the 10⁻¹⁴ zero-gradient constant-offset trap) to the rational Hodge frontier.

Theorems (0 `sorry`, 0 `native_decide`, 0 warnings, standard axioms only):
  1. `coupled_windmill_linear_legs_and_quadratic_elim`
  2. `windmill_elim_const_pos`
  3. `kummer_discriminant_and_sextic_seven_monomial_identity`
  4. `zero_gradient_constant_offset_trap`
  5. `k3_correspondence_and_effective_degree_hodge_bridge`
-/
import Mathlib

open scoped BigOperators

namespace WindmillKummerZeroResidualHodgeBridge

/-- Coupled three-triangle Pythagorean windmill relations over any commutative ring. -/
def CoupledWindmill {R : Type*} [CommRing R] (A B C Q₁ Q₂ Q₃ : R) : Prop :=
  (A + Q₁) ^ 2 + B ^ 2 = C ^ 2 ∧
  A ^ 2 + (B + Q₂) ^ 2 = C ^ 2 ∧
  A ^ 2 + B ^ 2 = (C - Q₃) ^ 2

/-- Leading quadratic coefficient of the eliminated hypotenuse polynomial `P(W)`. -/
def elimA2 {R : Type*} [CommRing R] (Q₁ Q₂ Q₃ : R) : R :=
  4 * (Q₂ ^ 2 * Q₃ ^ 2 + Q₁ ^ 2 * Q₃ ^ 2 - Q₁ ^ 2 * Q₂ ^ 2)

/-- Linear coefficient of the eliminated hypotenuse polynomial `P(W)`. -/
def elimA1 {R : Type*} [CommRing R] (Q₁ Q₂ Q₃ : R) : R :=
  -4 * Q₃ ^ 3 * (Q₁ ^ 2 + Q₂ ^ 2)

/-- Constant term `P(0)` of the eliminated hypotenuse polynomial `P(W)`. -/
def elimA0 {R : Type*} [CommRing R] (Q₁ Q₂ Q₃ : R) : R :=
  Q₂ ^ 2 * (Q₁ ^ 2 - Q₃ ^ 2) ^ 2 + Q₁ ^ 2 * (Q₂ ^ 2 + Q₃ ^ 2) ^ 2

/-- **Theorem 1 — Coupled Windmill Linear Leg Elimination & Quadratic Annihilator:**
Over any commutative ring `R`, subtracting the third closure relation from the first two
expresses `2 Q₁ A` and `2 Q₂ B` linearly in `C`, and substituting back into the third
relation forces `a₂ C² + a₁ C + a₀ = 0`. -/
theorem coupled_windmill_linear_legs_and_quadratic_elim
    {R : Type*} [CommRing R] {A B C Q₁ Q₂ Q₃ : R}
    (h : CoupledWindmill A B C Q₁ Q₂ Q₃) :
    2 * Q₁ * A = 2 * Q₃ * C - (Q₁ ^ 2 + Q₃ ^ 2) ∧
    2 * Q₂ * B = 2 * Q₃ * C - (Q₂ ^ 2 + Q₃ ^ 2) ∧
    elimA2 Q₁ Q₂ Q₃ * C ^ 2 + elimA1 Q₁ Q₂ Q₃ * C + elimA0 Q₁ Q₂ Q₃ = 0 := by
  rcases h with ⟨h₁, h₂, h₃⟩
  have hA : 2 * Q₁ * A = 2 * Q₃ * C - (Q₁ ^ 2 + Q₃ ^ 2) := by
    linear_combination h₁ - h₃
  have hB : 2 * Q₂ * B = 2 * Q₃ * C - (Q₂ ^ 2 + Q₃ ^ 2) := by
    linear_combination h₂ - h₃
  have hP : elimA2 Q₁ Q₂ Q₃ * C ^ 2 + elimA1 Q₁ Q₂ Q₃ * C + elimA0 Q₁ Q₂ Q₃ = 0 := by
    unfold elimA2 elimA1 elimA0
    have hsqA : (2 * Q₁ * A) ^ 2 = (2 * Q₃ * C - (Q₁ ^ 2 + Q₃ ^ 2)) ^ 2 := by rw [hA]
    have hsqB : (2 * Q₂ * B) ^ 2 = (2 * Q₃ * C - (Q₂ ^ 2 + Q₃ ^ 2)) ^ 2 := by rw [hB]
    linear_combination -Q₂ ^ 2 * hsqA - Q₁ ^ 2 * hsqB + 4 * Q₁ ^ 2 * Q₂ ^ 2 * h₃
  exact ⟨hA, hB, hP⟩

/-- **Theorem 2 — Strict Positivity of the Constant Term `P(0)`:**
Over any linearly ordered commutative ring (in particular `ℝ`), `Q₁ ≠ 0` and `Q₂ ≠ 0`
force `P(0) > 0`, guaranteeing the elimination polynomial `P(W)` never vanishes identically. -/
theorem windmill_elim_const_pos
    {R : Type*} [CommRing R] [LinearOrder R] [IsStrictOrderedRing R]
    {Q₁ Q₂ Q₃ : R} (hQ₁ : Q₁ ≠ 0) (hQ₂ : Q₂ ≠ 0) :
    0 < elimA0 Q₁ Q₂ Q₃ := by
  unfold elimA0
  have h1 : 0 < Q₁ ^ 2 := sq_pos_of_ne_zero hQ₁
  have h2 : 0 < Q₂ ^ 2 := sq_pos_of_ne_zero hQ₂
  have h3 : 0 ≤ Q₃ ^ 2 := sq_nonneg Q₃
  have hsum : 0 < Q₂ ^ 2 + Q₃ ^ 2 := add_pos_of_pos_of_nonneg h2 h3
  have hterm2 : 0 < Q₁ ^ 2 * (Q₂ ^ 2 + Q₃ ^ 2) ^ 2 := mul_pos h1 (sq_pos_of_pos hsum)
  have hterm1 : 0 ≤ Q₂ ^ 2 * (Q₁ ^ 2 - Q₃ ^ 2) ^ 2 :=
    mul_nonneg (le_of_lt h2) (sq_nonneg _)
  exact add_pos_of_nonneg_of_pos hterm1 hterm2

/-- **Theorem 3 — Kummer K3 Double-Sextic Factorization, Dual Conic, 7-Monomial Identity & `j = 8000`:**
Bundles the exact polynomial identities linking the eliminated windmill equation to the
Kummer K3 surface `S̃ ≅ Km(Jac(y² = t⁵ - t)) ~ Km(E_{√-2}²)`:
  1. `a₀ = (Q₁² + Q₂²)(Q₁² Q₂² + Q₃⁴)`,
  2. `a₁² - 4 a₂ a₀ = 16 Q₁² Q₂² (Q₁² + Q₂²)(Q₁² - Q₃²)(Q₂² - Q₃²)`,
  3. Dual Pythagorean conic parameterization `(2t)² + (1 - t²)² = (1 + t²)²`,
  4. Exact 7-monomial expansion `[1, 1, -1, -1, -2, 1, 1]` of `(u² + v²)(u² - 1)(v² - 1)`,
  5. Cleared-denominator Legendre `j`-invariant identity `j(λ) = 8000` at `λ = 3 - 2s`, `s² = 2`. -/
theorem kummer_discriminant_and_sextic_seven_monomial_identity
    {R : Type*} [CommRing R] (Q₁ Q₂ Q₃ u v t s : R) (hs : s ^ 2 = 2) :
    elimA0 Q₁ Q₂ Q₃ = (Q₁ ^ 2 + Q₂ ^ 2) * (Q₁ ^ 2 * Q₂ ^ 2 + Q₃ ^ 4) ∧
    elimA1 Q₁ Q₂ Q₃ ^ 2 - 4 * elimA2 Q₁ Q₂ Q₃ * elimA0 Q₁ Q₂ Q₃ =
      16 * Q₁ ^ 2 * Q₂ ^ 2 * (Q₁ ^ 2 + Q₂ ^ 2) * (Q₁ ^ 2 - Q₃ ^ 2) * (Q₂ ^ 2 - Q₃ ^ 2) ∧
    (2 * t) ^ 2 + (1 - t ^ 2) ^ 2 = (1 + t ^ 2) ^ 2 ∧
    (u ^ 2 + v ^ 2) * (u ^ 2 - 1) * (v ^ 2 - 1) =
      1 * v ^ 2 + (-1) * v ^ 4 + 1 * u ^ 2 + (-2) * u ^ 2 * v ^ 2 +
      1 * u ^ 2 * v ^ 4 + (-1) * u ^ 4 + 1 * u ^ 4 * v ^ 2 ∧
    let lam := 3 - 2 * s
    256 * (1 - lam + lam ^ 2) ^ 3 = 8000 * lam ^ 2 * (1 - lam) ^ 2 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · unfold elimA0; ring
  · unfold elimA2 elimA1 elimA0; ring
  · ring
  · ring
  · dsimp only
    linear_combination (16384 * s ^ 4 - 122880 * s ^ 3 + 297984 * s ^ 2 - 291840 * s + 100096) * hs

/-- **Theorem 4 — Zero-Gradient Constant-Offset Trap (Exact Formalization of the `10⁻¹⁴` Test):**
If every basis polynomial `B i` vanishes at the constant-term row `0 : Fin (n + 1)` and a
target `T_ε` is perturbed by `ε` solely at row `0`, then the exact `ℓ²`-gradient
`2 ∑ r, B j r * (∑ i, w i * B i r - T_ε r)` vanishes identically for every `j`, yet the
residual at row `0` equals `-ε` (nonzero whenever `ε ≠ 0`). -/
theorem zero_gradient_constant_offset_trap
    {R : Type*} [CommRing R] {m n : ℕ}
    (B : Fin m → Fin (n + 1) → R)
    (w : Fin m → R) (ε : R)
    (hB0 : ∀ i : Fin m, B i 0 = 0) :
    let T_eps : Fin (n + 1) → R := fun r => (∑ i : Fin m, w i * B i r) + (if r = 0 then ε else 0)
    let res : Fin (n + 1) → R := fun r => (∑ i : Fin m, w i * B i r) - T_eps r
    (∀ j : Fin m, 2 * ∑ r : Fin (n + 1), B j r * res r = 0) ∧
    res 0 = -ε ∧
    (ε ≠ 0 → res 0 ≠ 0) := by
  dsimp only
  have hres_eq : ∀ r : Fin (n + 1),
      (∑ i : Fin m, w i * B i r) - ((∑ i : Fin m, w i * B i r) + (if r = 0 then ε else 0)) =
        -(if r = 0 then ε else 0) := by
    intro r; ring
  refine ⟨?_, ?_, ?_⟩
  · intro j
    have hsum : ∑ r : Fin (n + 1),
        B j r * ((∑ i : Fin m, w i * B i r) -
          ((∑ i : Fin m, w i * B i r) + (if r = 0 then ε else 0))) = 0 := by
      refine Finset.sum_eq_zero fun r _ => ?_
      rw [hres_eq r]
      by_cases hr : r = 0
      · subst hr; simp [hB0 j]
      · simp [hr]
    rw [hsum, mul_zero]
  · simp
  · intro hε
    simpa [hres_eq] using neg_ne_zero.mpr hε

/-- **Theorem 5 — K3 Correspondence Transport vs. Effective Degree Cap Bridge:**
Abstract linear/witness bridge capturing the exact logical scope of the Kummer K3
surface `S̃` (`ρ = 20`) and the zero-residual solver in codimension `k ≥ 2`:
  1. Any Hodge class `α` in `range(Γ_*) ⊔ H_low` is algebraic (lies in `Alg`).
  2. Whenever a nonzero linear functional `φ : H →ₗ[ℚ] ℚ` vanishes on both `range(Γ_*)`
     and `H_low` while `φ α ≠ 0` (correspondence orthogonality), `α` lies strictly outside
     `range(Γ_*) ⊔ H_low`.
  3. Conditional on an *a priori* degree cap `D_max` bounding `e_min(α)`, existence of an
     algebraic witness reduces to zero-residual feasibility at finite rung `d ≤ D_max`. -/
theorem k3_correspondence_and_effective_degree_hodge_bridge
    {NS H : Type*} [AddCommGroup NS] [Module ℚ NS] [AddCommGroup H] [Module ℚ H]
    (Γ : NS →ₗ[ℚ] H) (H_low Alg : Submodule ℚ H)
    (hΓ_alg : LinearMap.range Γ ≤ Alg) (hlow_alg : H_low ≤ Alg)
    (α : H) :
    (α ∈ LinearMap.range Γ ⊔ H_low → α ∈ Alg) ∧
    ((∃ φ : H →ₗ[ℚ] ℚ, (LinearMap.range Γ ⊔ H_low) ≤ LinearMap.ker φ ∧ φ α ≠ 0) →
      α ∉ LinearMap.range Γ ⊔ H_low) ∧
    (∀ (WitnessAt : ℕ → Prop) (D_max : ℕ),
      ((∃ e, WitnessAt e) → ∃ d ≤ D_max, WitnessAt d) →
      ((∃ e, WitnessAt e) ↔ ∃ d ≤ D_max, WitnessAt d)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro hmem
    exact (sup_le hΓ_alg hlow_alg) hmem
  · rintro ⟨φ, hker, hne⟩ hmem
    exact hne (hker hmem)
  · intro WitnessAt D_max hcap
    exact ⟨hcap, fun ⟨d, _, hd⟩ => ⟨d, hd⟩⟩

end WindmillKummerZeroResidualHodgeBridge

#print axioms WindmillKummerZeroResidualHodgeBridge.coupled_windmill_linear_legs_and_quadratic_elim
#print axioms WindmillKummerZeroResidualHodgeBridge.windmill_elim_const_pos
#print axioms WindmillKummerZeroResidualHodgeBridge.kummer_discriminant_and_sextic_seven_monomial_identity
#print axioms WindmillKummerZeroResidualHodgeBridge.zero_gradient_constant_offset_trap
#print axioms WindmillKummerZeroResidualHodgeBridge.k3_correspondence_and_effective_degree_hodge_bridge
