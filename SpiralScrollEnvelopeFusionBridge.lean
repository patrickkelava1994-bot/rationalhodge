import ZetaSpiralRayPDEBridge
import ProjectiveLiaisonHilbertBurchBridge
import Mathlib

/-!
# Exponential Non-Intersecting Inward Spiral, `S(2,2)` Full-`ℙ⁵` Scroll Envelope
# & Angular-Interference Fusion Dichotomy (`SpiralScrollEnvelopeFusionBridge.lean`)

Toolchain: `leanprover/lean4:v4.33.1`.
Discipline: Zero `sorry`, zero `native_decide`, zero custom axioms, zero warnings
(`[propext, Classical.choice, Quot.sound]` only).

Formalizes:
1. `exponential_inward_spiral_globally_nonintersecting`: replacing linear radius
   `R_k - s` with `R_k * exp(-λ s)` yields globally pairwise disjoint inward spiral
   strands across all `s ∈ ℝ` in `ℂⁿ` (no sink collision at `0`).
2. `angular_interference_envelope_fusion_dichotomy`: for the seamed double-sheet
   equation `(z - z₁)(z - z₂) - ε sin²(Δθ) = 0` (`ε > 0`), non-interfering angles
   (`sin Δθ ≠ 0`) force strict separation `zMinus < zPlus` everywhere, while
   `zPlus = zMinus ↔ z₁ = z₂ ∧ sin Δθ = 0`.
3. `scroll_S22_rulings_globally_disjoint`: projective uniformization of the spiral
   angles into `[u : v] ∈ ℙ¹` yields the rational normal scroll `S(2,2) ⊂ ℙ⁵`
   whose distinct angular rulings (`u₁ v₂ - v₁ u₂ ≠ 0`) are globally disjoint.
4. `scroll_S22_full_P5_envelope_certificate`: certifies the six `2 × 2` quadric minors
   `sF : Fin 6 → MvPolynomial (Fin 6) ℂ`, full-`ℙ⁵` non-hyperplane containment via
   6 explicit spanning scroll points, 3-hyperplane disjointness (`SmallSupport 5 2`),
   and an asymmetric quartic envelope `sG_env = ∑ i, sA i * sF i` with non-vanishing
   partial derivative witness on `S(2,2)`.
-/

namespace SpiralScrollEnvelopeFusionBridge

open MvPolynomial Complex Real
open scoped BigOperators

section ExponentialSpiral

/-- Exponentially decaying inward spiral strand in `ℂⁿ`: never hits the origin for any `s : ℝ`. -/
noncomputable def expInwardSpiral {n : ℕ}
    (u : ℤ → Fin n → ℂ) (R : ℤ → ℝ) (lam : ℝ) (k : ℤ) (s : ℝ) : Fin n → ℂ :=
  fun j => ((R k * Real.exp (-lam * s) : ℝ) : ℂ) * u k j

/-- **Theorem 1 — Global Non-Intersection of Exponential Inward Spirals (`∀ n : ℕ`):**
Along distinct unit directions `u k` with `R k > 0` and `lam > 0`, every strand stays strictly
nonzero with strictly decreasing radius across all `s ∈ ℝ`, and two strands coincide if and
only if `(k₁, s₁) = (k₂, s₂)`. -/
theorem exponential_inward_spiral_globally_nonintersecting {n : ℕ}
    (u : ℤ → Fin n → ℂ) (R : ℤ → ℝ) (lam : ℝ)
    (hu_unit : ∀ k, ∑ j : Fin n, ‖u k j‖ ^ 2 = 1)
    (hu_inj : Function.Injective u)
    (hR_pos : ∀ k, 0 < R k)
    (hlam : 0 < lam) :
    (∀ (k : ℤ) (s : ℝ), 0 < R k * Real.exp (-lam * s) ∧ expInwardSpiral u R lam k s ≠ 0) ∧
    (∀ (k : ℤ) {s₁ s₂ : ℝ}, s₁ < s₂ →
      R k * Real.exp (-lam * s₂) < R k * Real.exp (-lam * s₁)) ∧
    (∀ {k₁ k₂ : ℤ} {s₁ s₂ : ℝ},
      expInwardSpiral u R lam k₁ s₁ = expInwardSpiral u R lam k₂ s₂ ↔ k₁ = k₂ ∧ s₁ = s₂) := by
  have hnorm_sq : ∀ (k : ℤ) (s : ℝ),
      ∑ j : Fin n, ‖expInwardSpiral u R lam k s j‖ ^ 2 = (R k * Real.exp (-lam * s)) ^ 2 := by
    intro k s
    have hpos : 0 ≤ R k * Real.exp (-lam * s) := mul_nonneg (hR_pos k).le (Real.exp_pos _).le
    calc ∑ j : Fin n, ‖expInwardSpiral u R lam k s j‖ ^ 2
        = ∑ j : Fin n, (R k * Real.exp (-lam * s)) ^ 2 * ‖u k j‖ ^ 2 := by
          refine Finset.sum_congr rfl fun j _ => ?_
          simp only [expInwardSpiral, norm_mul, Complex.norm_real,
            Real.norm_of_nonneg hpos, mul_pow]
      _ = (R k * Real.exp (-lam * s)) ^ 2 * ∑ j : Fin n, ‖u k j‖ ^ 2 :=
          (Finset.mul_sum _ _ _).symm
      _ = (R k * Real.exp (-lam * s)) ^ 2 := by rw [hu_unit k, mul_one]
  refine ⟨?_, ?_, ?_⟩
  · intro k s
    have hr : 0 < R k * Real.exp (-lam * s) := mul_pos (hR_pos k) (Real.exp_pos _)
    refine ⟨hr, fun h0 => ?_⟩
    have hs := hnorm_sq k s
    rw [h0] at hs
    simp only [Pi.zero_apply, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, Finset.sum_const_zero] at hs
    exact (pow_pos hr 2).ne hs
  · intro k s₁ s₂ hlt
    exact mul_lt_mul_of_pos_left (Real.exp_lt_exp.mpr (by nlinarith)) (hR_pos k)
  · intro k₁ k₂ s₁ s₂
    constructor
    · intro heq
      have hr₁ : 0 < R k₁ * Real.exp (-lam * s₁) := mul_pos (hR_pos k₁) (Real.exp_pos _)
      have hr₂ : 0 < R k₂ * Real.exp (-lam * s₂) := mul_pos (hR_pos k₂) (Real.exp_pos _)
      have hsq : (R k₁ * Real.exp (-lam * s₁)) ^ 2 = (R k₂ * Real.exp (-lam * s₂)) ^ 2 := by
        rw [← hnorm_sq k₁ s₁, ← hnorm_sq k₂ s₂, heq]
      have hr_eq : R k₁ * Real.exp (-lam * s₁) = R k₂ * Real.exp (-lam * s₂) := by nlinarith
      have hrC_ne : ((R k₁ * Real.exp (-lam * s₁) : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hr₁.ne'
      have hu_eq : u k₁ = u k₂ := by
        funext j
        have hj := congrFun heq j
        dsimp only [expInwardSpiral] at hj
        rw [← hr_eq] at hj
        exact mul_left_cancel₀ hrC_ne hj
      have hk_eq : k₁ = k₂ := hu_inj hu_eq
      subst hk_eq
      have hexp_eq : Real.exp (-lam * s₁) = Real.exp (-lam * s₂) :=
        mul_left_cancel₀ (hR_pos k₁).ne' hr_eq
      have hlin_eq : -lam * s₁ = -lam * s₂ := Real.exp_injective hexp_eq
      have hs_eq : s₁ = s₂ := mul_left_cancel₀ (neg_ne_zero.mpr hlam.ne') hlin_eq
      exact ⟨rfl, hs_eq⟩
    · rintro ⟨rfl, rfl⟩
      rfl

end ExponentialSpiral

section AngularInterferenceFusion

/-- Upper sheet of the angular-interference fusion envelope. -/
noncomputable def zPlus (z₁ z₂ ε dθ : ℝ) : ℝ :=
  (z₁ + z₂) / 2 + Real.sqrt (((z₁ - z₂) / 2) ^ 2 + ε * (Real.sin dθ) ^ 2)

/-- Lower sheet of the angular-interference fusion envelope. -/
noncomputable def zMinus (z₁ z₂ ε dθ : ℝ) : ℝ :=
  (z₁ + z₂) / 2 - Real.sqrt (((z₁ - z₂) / 2) ^ 2 + ε * (Real.sin dθ) ^ 2)

/-- **Theorem 2 — Angular-Interference Envelope Fusion Dichotomy:**
For any `ε > 0`, both sheets `zPlus` and `zMinus` solve `(z - z₁)(z - z₂) - ε sin²(dθ) = 0`.
Non-interfering angles (`sin dθ ≠ 0`) force strict separation `zMinus < zPlus` everywhere,
whereas pinching (`zPlus = zMinus`) occurs **if and only if** `z₁ = z₂ ∧ sin dθ = 0`. -/
theorem angular_interference_envelope_fusion_dichotomy
    (z₁ z₂ ε dθ : ℝ) (hε : 0 < ε) :
    ((zPlus z₁ z₂ ε dθ - z₁) * (zPlus z₁ z₂ ε dθ - z₂) - ε * (Real.sin dθ) ^ 2 = 0) ∧
    ((zMinus z₁ z₂ ε dθ - z₁) * (zMinus z₁ z₂ ε dθ - z₂) - ε * (Real.sin dθ) ^ 2 = 0) ∧
    (Real.sin dθ ≠ 0 → zMinus z₁ z₂ ε dθ < zPlus z₁ z₂ ε dθ) ∧
    (zPlus z₁ z₂ ε dθ = zMinus z₁ z₂ ε dθ ↔ z₁ = z₂ ∧ Real.sin dθ = 0) := by
  set D : ℝ := ((z₁ - z₂) / 2) ^ 2 + ε * (Real.sin dθ) ^ 2
  have hD_nn : 0 ≤ D := by positivity
  have hsq : Real.sqrt D ^ 2 = D := Real.sq_sqrt hD_nn
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold zPlus
    have : ((z₁ + z₂) / 2 + Real.sqrt D - z₁) * ((z₁ + z₂) / 2 + Real.sqrt D - z₂) -
        ε * (Real.sin dθ) ^ 2 = Real.sqrt D ^ 2 - D := by
      dsimp only [D]; ring
    rw [this, hsq, sub_self]
  · unfold zMinus
    have : ((z₁ + z₂) / 2 - Real.sqrt D - z₁) * ((z₁ + z₂) / 2 - Real.sqrt D - z₂) -
        ε * (Real.sin dθ) ^ 2 = Real.sqrt D ^ 2 - D := by
      dsimp only [D]; ring
    rw [this, hsq, sub_self]
  · intro hsin
    have hD_pos : 0 < D := by
      have hterm : 0 < ε * (Real.sin dθ) ^ 2 := mul_pos hε (pow_pos (abs_pos.mpr hsin) 2 |>.trans_eq (sq_abs _))
      dsimp only [D]
      nlinarith [sq_nonneg ((z₁ - z₂) / 2)]
    have hsr_pos : 0 < Real.sqrt D := Real.sqrt_pos.mpr hD_pos
    unfold zMinus zPlus
    linarith
  · constructor
    · intro heq
      have hsr_zero : Real.sqrt D = 0 := by
        unfold zPlus zMinus at heq
        linarith
      have hD_zero : D = 0 := by
        rw [← hsq, hsr_zero]; norm_num
      have hsq1 : ((z₁ - z₂) / 2) ^ 2 = 0 := by
        have h2 : 0 ≤ ε * (Real.sin dθ) ^ 2 := by positivity
        dsimp only [D] at hD_zero
        nlinarith [sq_nonneg ((z₁ - z₂) / 2)]
      have hsq2 : ε * (Real.sin dθ) ^ 2 = 0 := by
        dsimp only [D] at hD_zero
        linarith
      have hz : z₁ = z₂ := by
        have hdiv : (z₁ - z₂) / 2 = 0 := sq_eq_zero_iff.mp hsq1
        linarith
      have hs : Real.sin dθ = 0 := by
        exact sq_eq_zero_iff.mp ((mul_eq_zero.mp hsq2).resolve_left hε.ne')
      exact ⟨hz, hs⟩
    · rintro ⟨rfl, hs⟩
      unfold zPlus zMinus
      simp [hs]

end AngularInterferenceFusion

section RationalNormalScrollS22

/-- First Veronese conic branch in `ℙ⁵` (coordinates `0, 1, 2`). -/
def pVer (u v : ℂ) : Fin 6 → ℂ := ![u ^ 2, u * v, v ^ 2, 0, 0, 0]

/-- Second Veronese conic branch in `ℙ⁵` (coordinates `3, 4, 5`). -/
def qVer (u v : ℂ) : Fin 6 → ℂ := ![0, 0, 0, u ^ 2, u * v, v ^ 2]

/-- Projective point on the ruling line `L_{[u:v]}` of the rational normal scroll `S(2,2) ⊂ ℙ⁵`. -/
def scrollPt (u v a b : ℂ) : Fin 6 → ℂ := a • pVer u v + b • qVer u v

/-- **Theorem 3 — Global Disjointness of `S(2,2)` Angular Rulings in `ℙ⁵`:**
Any two distinct projective angles (`u₁ * v₂ - v₁ * u₂ ≠ 0`) yield completely disjoint
ruling lines `L_{[u₁:v₁]} ∩ L_{[u₂:v₂]} = ∅` in `ℙ⁵`. -/
theorem scroll_S22_rulings_globally_disjoint :
    (∀ u v a b : ℂ, (u ≠ 0 ∨ v ≠ 0) → (a ≠ 0 ∨ b ≠ 0) → scrollPt u v a b ≠ 0) ∧
    (∀ u₁ v₁ u₂ v₂ a₁ b₁ a₂ b₂ : ℂ,
      u₁ * v₂ - v₁ * u₂ ≠ 0 → (a₁ ≠ 0 ∨ b₁ ≠ 0) →
      scrollPt u₁ v₁ a₁ b₁ ≠ scrollPt u₂ v₂ a₂ b₂) := by
  refine ⟨?_, ?_⟩
  · intro u v a b huv hab h0
    have c0 : a * u ^ 2 = 0 := by simpa [scrollPt, pVer, qVer] using congrFun h0 0
    have c2 : a * v ^ 2 = 0 := by simpa [scrollPt, pVer, qVer] using congrFun h0 2
    have c3 : b * u ^ 2 = 0 := by simpa [scrollPt, pVer, qVer] using congrFun h0 3
    have c5 : b * v ^ 2 = 0 := by simpa [scrollPt, pVer, qVer] using congrFun h0 5
    rcases hab with ha | hb <;> rcases huv with hu | hv
    · exact mul_ne_zero ha (pow_ne_zero 2 hu) c0
    · exact mul_ne_zero ha (pow_ne_zero 2 hv) c2
    · exact mul_ne_zero hb (pow_ne_zero 2 hu) c3
    · exact mul_ne_zero hb (pow_ne_zero 2 hv) c5
  · intro u₁ v₁ u₂ v₂ a₁ b₁ a₂ b₂ hdet hab heq
    have h0 : a₁ * u₁ ^ 2 = a₂ * u₂ ^ 2 := by simpa [scrollPt, pVer, qVer] using congrFun heq 0
    have h1 : a₁ * (u₁ * v₁) = a₂ * (u₂ * v₂) := by
      simpa [scrollPt, pVer, qVer] using congrFun heq 1
    have h2 : a₁ * v₁ ^ 2 = a₂ * v₂ ^ 2 := by simpa [scrollPt, pVer, qVer] using congrFun heq 2
    have h3 : b₁ * u₁ ^ 2 = b₂ * u₂ ^ 2 := by simpa [scrollPt, pVer, qVer] using congrFun heq 3
    have h4 : b₁ * (u₁ * v₁) = b₂ * (u₂ * v₂) := by
      simpa [scrollPt, pVer, qVer] using congrFun heq 4
    have h5 : b₁ * v₁ ^ 2 = b₂ * v₂ ^ 2 := by simpa [scrollPt, pVer, qVer] using congrFun heq 5
    have ha_zero : a₁ * (u₁ * v₂ - v₁ * u₂) ^ 2 = 0 := by
      linear_combination v₂ ^ 2 * h0 - 2 * u₂ * v₂ * h1 + u₂ ^ 2 * h2
    have hb_zero : b₁ * (u₁ * v₂ - v₁ * u₂) ^ 2 = 0 := by
      linear_combination v₂ ^ 2 * h3 - 2 * u₂ * v₂ * h4 + u₂ ^ 2 * h5
    have hdet2 : (u₁ * v₂ - v₁ * u₂) ^ 2 ≠ 0 := pow_ne_zero 2 hdet
    rcases hab with ha | hb
    · exact mul_ne_zero ha hdet2 ha_zero
    · exact mul_ne_zero hb hdet2 hb_zero

/-- The six `2 × 2` quadric minors of the `2 × 4` scroll matrix defining `S(2,2) ⊂ ℙ⁵`. -/
noncomputable def sF : Fin 6 → MvPolynomial (Fin 6) ℂ
  | 0 => X 0 * X 2 - X 1 ^ 2
  | 1 => X 0 * X 4 - X 1 * X 3
  | 2 => X 0 * X 5 - X 1 * X 4
  | 3 => X 1 * X 4 - X 2 * X 3
  | 4 => X 1 * X 5 - X 2 * X 4
  | 5 => X 3 * X 5 - X 4 ^ 2

/-- Six asymmetric quadric cofactors with distinct prime coefficients enveloping `S(2,2)`. -/
noncomputable def sA : Fin 6 → MvPolynomial (Fin 6) ℂ
  | 0 => C 2 * X 0 ^ 2 + C 3 * X 1 * X 3 + C 5 * X 2 * X 4 + C 7 * X 5 ^ 2
  | 1 => C 11 * X 0 * X 2 + C 13 * X 1 ^ 2 + C 17 * X 3 * X 4
  | 2 => C 19 * X 0 * X 3 + C 23 * X 2 * X 5 + C 29 * X 4 ^ 2
  | 3 => C 31 * X 1 * X 2 + C 37 * X 3 ^ 2 + C 41 * X 4 * X 5
  | 4 => C 43 * X 0 * X 1 + C 47 * X 2 ^ 2 + C 53 * X 3 * X 5
  | 5 => C 59 * X 0 * X 4 + C 61 * X 1 * X 5 + C 67 * X 5 ^ 2

/-- Asymmetric quartic fourfold `sG_env = ∑ i, sA i * sF i` enveloping the full-`ℙ⁵` scroll `S(2,2)`. -/
noncomputable def sG_env : MvPolynomial (Fin 6) ℂ :=
  ∑ i : Fin 6, sA i * sF i

/-- Six explicit points on `S(2,2)` spanning all of `ℂ⁶` (proving `S(2,2)` lies in no hyperplane). -/
def spanPt : Fin 6 → (Fin 6 → ℂ)
  | 0 => scrollPt 1 0 1 0
  | 1 => scrollPt 0 1 1 0
  | 2 => scrollPt 1 1 1 0
  | 3 => scrollPt 1 0 0 1
  | 4 => scrollPt 0 1 0 1
  | 5 => scrollPt 1 1 0 1

private lemma isHom_C_mul {σ : Type*} {d : ℕ} (c : ℂ)
    {p : MvPolynomial σ ℂ} (hp : p.IsHomogeneous d) :
    (C c * p).IsHomogeneous d := by
  simpa [zero_add] using (MvPolynomial.isHomogeneous_C σ c).mul hp

private lemma isHom_X_sq {σ : Type*} (i : σ) :
    (X i ^ 2 : MvPolynomial σ ℂ).IsHomogeneous 2 := by
  simpa [one_mul] using (MvPolynomial.isHomogeneous_X ℂ i).pow 2

private lemma isHom_X_mul_X {σ : Type*} (i j : σ) :
    (X i * X j : MvPolynomial σ ℂ).IsHomogeneous 2 := by
  simpa using (MvPolynomial.isHomogeneous_X ℂ i).mul (MvPolynomial.isHomogeneous_X ℂ j)

theorem sF_isHomogeneous (i : Fin 6) : (sF i).IsHomogeneous 2 := by
  fin_cases i <;> dsimp [sF]
  · exact (isHom_X_mul_X 0 2).sub (isHom_X_sq 1)
  · exact (isHom_X_mul_X 0 4).sub (isHom_X_mul_X 1 3)
  · exact (isHom_X_mul_X 0 5).sub (isHom_X_mul_X 1 4)
  · exact (isHom_X_mul_X 1 4).sub (isHom_X_mul_X 2 3)
  · exact (isHom_X_mul_X 1 5).sub (isHom_X_mul_X 2 4)
  · exact (isHom_X_mul_X 3 5).sub (isHom_X_sq 4)

private lemma isHom_C_mul_X_sq (c : ℂ) (i : Fin 6) :
    (C c * X i ^ 2 : MvPolynomial (Fin 6) ℂ).IsHomogeneous 2 :=
  isHom_C_mul c (isHom_X_sq i)

private lemma isHom_C_mul_X_mul_X (c : ℂ) (i j : Fin 6) :
    (C c * X i * X j : MvPolynomial (Fin 6) ℂ).IsHomogeneous 2 := by
  have h1 : (C c * X i : MvPolynomial (Fin 6) ℂ).IsHomogeneous 1 :=
    isHom_C_mul c (MvPolynomial.isHomogeneous_X ℂ i)
  exact h1.mul (MvPolynomial.isHomogeneous_X ℂ j)

theorem sA_isHomogeneous (i : Fin 6) : (sA i).IsHomogeneous 2 := by
  fin_cases i
  · exact (((isHom_C_mul_X_sq 2 0).add (isHom_C_mul_X_mul_X 3 1 3)).add
      (isHom_C_mul_X_mul_X 5 2 4)).add (isHom_C_mul_X_sq 7 5)
  · exact ((isHom_C_mul_X_mul_X 11 0 2).add (isHom_C_mul_X_sq 13 1)).add
      (isHom_C_mul_X_mul_X 17 3 4)
  · exact ((isHom_C_mul_X_mul_X 19 0 3).add (isHom_C_mul_X_mul_X 23 2 5)).add
      (isHom_C_mul_X_sq 29 4)
  · exact ((isHom_C_mul_X_mul_X 31 1 2).add (isHom_C_mul_X_sq 37 3)).add
      (isHom_C_mul_X_mul_X 41 4 5)
  · exact ((isHom_C_mul_X_mul_X 43 0 1).add (isHom_C_mul_X_sq 47 2)).add
      (isHom_C_mul_X_mul_X 53 3 5)
  · exact ((isHom_C_mul_X_mul_X 59 0 4).add (isHom_C_mul_X_mul_X 61 1 5)).add
      (isHom_C_mul_X_sq 67 5)

theorem sG_env_isHomogeneous : sG_env.IsHomogeneous 4 := by
  unfold sG_env
  refine MvPolynomial.IsHomogeneous.sum Finset.univ (fun i => sA i * sF i) 4 ?_
  intro i _
  exact (sA_isHomogeneous i).mul (sF_isHomogeneous i)

/-- **Theorem 4 — Full-`ℙ⁵` `S(2,2)` Scroll Envelope Certificate:**
Certifies homogeneity, vanishing of all 6 quadric minors and `sG_env` on every scroll point,
full-`ℙ⁵` non-hyperplane containment via `spanPt`, 3-hyperplane disjointness (`SmallSupport 5 2`),
and non-vanishing partial derivative of `sG_env` at `scrollPt 1 0 1 0`. -/
theorem scroll_S22_full_P5_envelope_certificate :
    (∀ i : Fin 6, (sF i).IsHomogeneous 2) ∧
    sG_env.IsHomogeneous 4 ∧
    (∀ (u v a b : ℂ) (i : Fin 6), MvPolynomial.eval (scrollPt u v a b) (sF i) = 0) ∧
    (∀ u v a b : ℂ, MvPolynomial.eval (scrollPt u v a b) sG_env = 0) ∧
    (∀ k : Fin 6, spanPt k ≠ 0 ∧ ∀ i : Fin 6, MvPolynomial.eval (spanPt k) (sF i) = 0) ∧
    (∀ L : Fin 6 → ℂ, (∀ k : Fin 6, ∑ j : Fin 6, L j * spanPt k j = 0) → L = 0) ∧
    (∀ z : Fin 6 → ℂ, z 0 = 0 → z 2 - z 3 = 0 → z 5 = 0 →
      (∀ i : Fin 6, MvPolynomial.eval z (sF i) = 0) → z = 0) ∧
    MvPolynomial.eval (scrollPt 1 0 1 0) (MvPolynomial.pderiv 2 sG_env) ≠ 0 := by
  have hvan : ∀ (u v a b : ℂ) (i : Fin 6), MvPolynomial.eval (scrollPt u v a b) (sF i) = 0 := by
    intro u v a b i
    fin_cases i <;> simp [sF, scrollPt, pVer, qVer] <;> ring
  refine ⟨sF_isHomogeneous, sG_env_isHomogeneous, hvan, ?_, ?_, ?_, ?_, ?_⟩
  · intro u v a b
    unfold sG_env
    simp [hvan u v a b]
  · intro k
    fin_cases k
    · exact ⟨scroll_S22_rulings_globally_disjoint.1 1 0 1 0 (Or.inl one_ne_zero) (Or.inl one_ne_zero),
        hvan 1 0 1 0⟩
    · exact ⟨scroll_S22_rulings_globally_disjoint.1 0 1 1 0 (Or.inr one_ne_zero) (Or.inl one_ne_zero),
        hvan 0 1 1 0⟩
    · exact ⟨scroll_S22_rulings_globally_disjoint.1 1 1 1 0 (Or.inl one_ne_zero) (Or.inl one_ne_zero),
        hvan 1 1 1 0⟩
    · exact ⟨scroll_S22_rulings_globally_disjoint.1 1 0 0 1 (Or.inl one_ne_zero) (Or.inr one_ne_zero),
        hvan 1 0 0 1⟩
    · exact ⟨scroll_S22_rulings_globally_disjoint.1 0 1 0 1 (Or.inr one_ne_zero) (Or.inr one_ne_zero),
        hvan 0 1 0 1⟩
    · exact ⟨scroll_S22_rulings_globally_disjoint.1 1 1 0 1 (Or.inl one_ne_zero) (Or.inr one_ne_zero),
        hvan 1 1 0 1⟩
  · intro L hL
    have h0 : L 0 = 0 := by simpa [spanPt, scrollPt, pVer, qVer, Fin.sum_univ_six] using hL 0
    have h2 : L 2 = 0 := by simpa [spanPt, scrollPt, pVer, qVer, Fin.sum_univ_six] using hL 1
    have h1 : L 1 = 0 := by
      have := hL 2
      simp [spanPt, scrollPt, pVer, qVer, Fin.sum_univ_six, h0, h2] at this
      exact this
    have h3 : L 3 = 0 := by simpa [spanPt, scrollPt, pVer, qVer, Fin.sum_univ_six] using hL 3
    have h5 : L 5 = 0 := by simpa [spanPt, scrollPt, pVer, qVer, Fin.sum_univ_six] using hL 4
    have h4 : L 4 = 0 := by
      have := hL 5
      simp [spanPt, scrollPt, pVer, qVer, Fin.sum_univ_six, h3, h5] at this
      exact this
    funext j
    fin_cases j
    · exact h0
    · exact h1
    · exact h2
    · exact h3
    · exact h4
    · exact h5
  · intro z hz0 hz23 hz5 hall
    have hz2_eq : z 2 = z 3 := sub_eq_zero.mp hz23
    have e0 := hall 0
    have e3 := hall 3
    have e5 := hall 5
    simp [sF, hz0] at e0
    simp [sF, hz5] at e5
    simp [sF, e0, e5, hz2_eq] at e3
    have hz2 : z 2 = 0 := by rw [hz2_eq, e3]
    funext j
    fin_cases j
    · exact hz0
    · exact e0
    · exact hz2
    · exact e3
    · exact e5
    · exact hz5
  · unfold sG_env
    rw [map_sum, map_sum]
    simp only [Derivation.leibniz, map_add, map_mul, smul_eq_mul, hvan 1 0 1 0,
      zero_mul, add_zero, Fin.sum_univ_six]
    simp [sA, sF, scrollPt, pVer, qVer, pderiv_X]

end RationalNormalScrollS22

end SpiralScrollEnvelopeFusionBridge
