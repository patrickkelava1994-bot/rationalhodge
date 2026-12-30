import SetTheoreticAsymmetricPDEBridge
import Mathlib

/-!
# 6D Clifford Hexeract (`Q₆`, 64 Blades) PDE & Certified Armijo–PL Backprop
(`CliffordHexeractCertifiedPDEReduction.lean`)

Toolchain: `leanprover/lean4:v4.33.1`.
Discipline: Zero `sorry`, zero `sorryAx`, zero `native_decide`, zero custom axioms,
zero warnings (`[propext, Classical.choice, Quot.sound]` only).

Formalizes four theorems backing the Clifford Hexeract + Argon-10 + GLOVE
certified-backpropagation PDE learner:
1. `hexeract_64_blade_grade_partition_and_walsh_involution`
2. `hexeract_fractional_laplacian_compresses_higher_grades`
3. `clifford_skew_bivector_commutator_preserves_norm_and_breaks_symmetry`
4. `certified_armijo_pl_backprop_convergence_and_conjunctive_lockin`
-/

namespace CliffordHexeractCertifiedPDEReduction

open scoped BigOperators

section HexeractBladesAndFWHT

/-- Binary coordinate of Hexeract blade `v ∈ Fin 64` along axis `d ∈ Fin 6`. -/
def hexBit (v : Fin 64) (d : Fin 6) : ℕ := (v.val / 2 ^ d.val) % 2

/-- Clifford Hamming grade (number of active axes) of Hexeract blade `v ∈ Fin 64`. -/
def hammingGrade (v : Fin 64) : ℕ := ∑ d : Fin 6, hexBit v d

/-- Exact Walsh–Hadamard eigenvalue of the weighted 6D Hexeract Laplacian. -/
noncomputable def hexLapEigenvalue (g : Fin 6 → ℝ) (v : Fin 64) : ℝ :=
  2 * ∑ d : Fin 6, (hexBit v d : ℝ) * g d

/-- Implicit resolvent damping factor `1 / (1 + dt * λ_v)` on blade `v`. -/
noncomputable def hexResolventFactor (dt : ℝ) (g : Fin 6 → ℝ) (v : Fin 64) : ℝ :=
  1 / (1 + dt * hexLapEigenvalue g v)

/-- **Theorem 1 — 64-Blade Grade Partition & Exact Walsh–Hadamard Butterfly Involution:**
Certifies `|Q₆| = 2⁶`, every blade grade lies in `[0, 6]` with scalar blade `0` at grade `0`
and pseudoscalar blade `63` at grade `6`, and proves exact involution + Parseval energy
conservation for the normalized 2-point Walsh–Hadamard butterfly underlying FWHT. -/
theorem hexeract_64_blade_grade_partition_and_walsh_involution (a b : ℝ) :
    let w₀ : ℝ := (a + b) / Real.sqrt 2
    let w₁ : ℝ := (a - b) / Real.sqrt 2
    Fintype.card (Fin 64) = 2 ^ 6 ∧
    (∀ v : Fin 64, hammingGrade v ≤ 6) ∧
    hammingGrade ⟨0, by decide⟩ = 0 ∧
    hammingGrade ⟨63, by decide⟩ = 6 ∧
    (w₀ + w₁) / Real.sqrt 2 = a ∧
    (w₀ - w₁) / Real.sqrt 2 = b ∧
    w₀ ^ 2 + w₁ ^ 2 = a ^ 2 + b ^ 2 := by
  intro w₀ w₁
  have hsq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  have hne : Real.sqrt 2 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
  have hgrade_le : ∀ v : Fin 64, hammingGrade v ≤ 6 := fun v => by
    unfold hammingGrade hexBit
    calc (∑ d : Fin 6, (v.val / 2 ^ d.val) % 2)
        ≤ ∑ _d : Fin 6, 1 := Finset.sum_le_sum fun d _ =>
            Nat.le_of_lt_succ (Nat.mod_lt _ (by norm_num))
      _ = 6 := by simp
  have hsq2 : (Real.sqrt 2) ^ 2 = 2 := by rw [sq, hsq]
  refine ⟨by norm_num, hgrade_le, by decide, by decide, ?_, ?_, ?_⟩
  · dsimp only [w₀, w₁]
    field_simp [hne]
    rw [hsq2]; ring
  · dsimp only [w₀, w₁]
    field_simp [hne]
    rw [hsq2]; ring
  · dsimp only [w₀, w₁]
    field_simp [hne]
    rw [hsq2]; ring

/-- **Theorem 2 — Fractional Hexeract Laplacian Compresses Higher Grades Faster:**
For uniform axis conductance `g₀ > 0` and step size `dt > 0`, the resolvent factor
`1 / (1 + dt * λ_v)` strictly damps higher-grade multi-equation blades (`v_high`)
more strongly than lower-grade single-hypersurface blades (`v_low`), driving
grade-3 multi-equation energy onto grade-1 Cartier divisor blades. -/
theorem hexeract_fractional_laplacian_compresses_higher_grades
    (g₀ dt : ℝ) (hg₀ : 0 < g₀) (hdt : 0 < dt)
    (v_low v_high : Fin 64)
    (hgrade : hammingGrade v_low < hammingGrade v_high) :
    hexLapEigenvalue (fun _ => g₀) ⟨0, by decide⟩ = 0 ∧
    hexLapEigenvalue (fun _ => g₀) v_low < hexLapEigenvalue (fun _ => g₀) v_high ∧
    0 < hexResolventFactor dt (fun _ => g₀) v_high ∧
    hexResolventFactor dt (fun _ => g₀) v_high < hexResolventFactor dt (fun _ => g₀) v_low ∧
    hexResolventFactor dt (fun _ => g₀) v_low ≤ 1 := by
  have heig_eq : ∀ v : Fin 64,
      hexLapEigenvalue (fun _ => g₀) v = 2 * g₀ * (hammingGrade v : ℝ) := fun v => by
    unfold hexLapEigenvalue hammingGrade
    rw [← Finset.sum_mul, Nat.cast_sum]
    ring
  have h0 : hexLapEigenvalue (fun _ => g₀) ⟨0, by decide⟩ = 0 := by
    rw [heig_eq, show hammingGrade ⟨0, by decide⟩ = 0 by decide]
    simp
  have hlt_cast : (hammingGrade v_low : ℝ) < (hammingGrade v_high : ℝ) := by
    exact_mod_cast hgrade
  have heig_lt : hexLapEigenvalue (fun _ => g₀) v_low <
      hexLapEigenvalue (fun _ => g₀) v_high := by
    rw [heig_eq, heig_eq]
    have h2g : 0 < 2 * g₀ := by linarith
    exact mul_lt_mul_of_pos_left hlt_cast h2g
  have heig_low_nn : 0 ≤ hexLapEigenvalue (fun _ => g₀) v_low := by
    rw [heig_eq]; positivity
  have hd_low_ge1 : 1 ≤ 1 + dt * hexLapEigenvalue (fun _ => g₀) v_low := by
    have : 0 ≤ dt * hexLapEigenvalue (fun _ => g₀) v_low := mul_nonneg hdt.le heig_low_nn
    linarith
  have hd_low_pos : 0 < 1 + dt * hexLapEigenvalue (fun _ => g₀) v_low := by linarith
  have hd_lt : 1 + dt * hexLapEigenvalue (fun _ => g₀) v_low <
      1 + dt * hexLapEigenvalue (fun _ => g₀) v_high := by
    have := mul_lt_mul_of_pos_left heig_lt hdt
    linarith
  have hd_high_pos : 0 < 1 + dt * hexLapEigenvalue (fun _ => g₀) v_high := by linarith
  refine ⟨h0, heig_lt, div_pos one_pos hd_high_pos, ?_, ?_⟩
  · exact one_div_lt_one_div_of_lt hd_low_pos hd_lt
  · exact (div_le_one hd_low_pos).mpr hd_low_ge1

end HexeractBladesAndFWHT

section CliffordBivectorSymmetryBreak

/-- **Theorem 3 — Skew-Symmetric Clifford `spin(3,3)` Bivector Commutator:**
1. Every real skew-symmetric generator `B` (`Bᵀ = -B`) is strictly orthogonal to
   the state (`⟨ψ, B ψ⟩ = 0`), guaranteeing zero spurious energy injection.
2. On any nonzero symmetric pair `(x, x)` (`x ≠ 0`), the canonical bivector rotation
   `(x, y) ↦ (-y, x)` preserves squared norm while producing nonzero asymmetry
   charge `(-x) - x = -2x ≠ 0`. -/
theorem clifford_skew_bivector_commutator_preserves_norm_and_breaks_symmetry
    {N : ℕ} (B : Matrix (Fin N) (Fin N) ℝ) (ψ : Fin N → ℝ)
    (hSkew : B.transpose = -B) (x : ℝ) (hx : x ≠ 0) :
    (∑ i : Fin N, ψ i * (∑ j : Fin N, B i j * ψ j)) = 0 ∧
    (-x) ^ 2 + x ^ 2 = x ^ 2 + x ^ 2 ∧
    (-x) - x = -2 * x ∧
    (-x) - x ≠ 0 := by
  have hB_skew : ∀ i j : Fin N, B j i = -B i j := fun i j => by
    have := congrFun (congrFun hSkew i) j
    simpa [Matrix.transpose_apply] using this
  let S : ℝ := ∑ i : Fin N, ψ i * (∑ j : Fin N, B i j * ψ j)
  have hneg : S = -S := by
    calc S = ∑ i : Fin N, ∑ j : Fin N, ψ i * B i j * ψ j := by
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun j _ => by ring
      _ = ∑ j : Fin N, ∑ i : Fin N, ψ i * B i j * ψ j := Finset.sum_comm
      _ = ∑ j : Fin N, ∑ i : Fin N, -(ψ j * B j i * ψ i) := by
            refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
            rw [hB_skew i j]; ring
      _ = -∑ j : Fin N, ∑ i : Fin N, ψ j * B j i * ψ i := by
            simp_rw [Finset.sum_neg_distrib]
      _ = -S := by
            congr 1
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun i _ => by ring
  refine ⟨by linarith, by ring, by ring, ?_⟩
  intro h0
  exact hx (by linarith)

end CliffordBivectorSymmetryBreak

section CertifiedArmijoPLAndLockIn

/-- **Theorem 4 — Certified Armijo–PL Backprop Convergence & GLOVE Integer Lock-In:**
1. Along any sequence satisfying Armijo sufficient decrease
   `L(t + 1) ≤ L(t) - c₁ α ‖∇L(t)‖²` and the Polyak–Łojasiewicz (PL) inequality
   `2 μ (L(t) - L*) ≤ ‖∇L(t)‖²` (`0 < c₁, α, μ`, `2 μ c₁ α < 1`), the loss is
   monotonically non-increasing and contracts linearly at exact rate
   `(1 - 2 μ c₁ α) ^ T`.
2. Any hard conjunctive enclosure `[L_cap, U_cap]` with width `< 1 / D` contains
   at most one rational number `p / D` (`p ∈ ℤ`), guaranteeing unique exact integer
   lock-in. -/
theorem certified_armijo_pl_backprop_convergence_and_conjunctive_lockin
    (L_seq grad_sq : ℕ → ℝ) (L_star c₁ α μ : ℝ)
    (hc₁ : 0 < c₁) (hα : 0 < α) (hμ : 0 < μ)
    (hrate : 2 * μ * c₁ * α < 1)
    (hlower : ∀ t : ℕ, L_star ≤ L_seq t)
    (harmijo : ∀ t : ℕ, L_seq (t + 1) ≤ L_seq t - c₁ * α * grad_sq t)
    (hpl : ∀ t : ℕ, 2 * μ * (L_seq t - L_star) ≤ grad_sq t)
    (D : ℕ) (hD : 0 < D) (L_cap U_cap : ℝ) (p₁ p₂ : ℤ)
    (hw : U_cap - L_cap < 1 / (D : ℝ))
    (hp₁ : L_cap ≤ (p₁ : ℝ) / (D : ℝ) ∧ (p₁ : ℝ) / (D : ℝ) ≤ U_cap)
    (hp₂ : L_cap ≤ (p₂ : ℝ) / (D : ℝ) ∧ (p₂ : ℝ) / (D : ℝ) ≤ U_cap) :
    (∀ t : ℕ, L_seq (t + 1) ≤ L_seq t) ∧
    (∀ T : ℕ, L_seq T - L_star ≤ (1 - 2 * μ * c₁ * α) ^ T * (L_seq 0 - L_star)) ∧
    p₁ = p₂ := by
  have hcα_pos : 0 < c₁ * α := mul_pos hc₁ hα
  have hmono : ∀ t : ℕ, L_seq (t + 1) ≤ L_seq t := fun t => by
    have hgrad_nn : 0 ≤ grad_sq t := le_trans (by
      have : 0 ≤ L_seq t - L_star := by linarith [hlower t]
      positivity) (hpl t)
    have : 0 ≤ c₁ * α * grad_sq t := mul_nonneg hcα_pos.le hgrad_nn
    linarith [harmijo t]
  have hcontr : ∀ T : ℕ, L_seq T - L_star ≤
      (1 - 2 * μ * c₁ * α) ^ T * (L_seq 0 - L_star) := by
    intro T
    induction T with
    | zero => simp
    | succ t ih =>
      have hstep : L_seq (t + 1) - L_star ≤
          (1 - 2 * μ * c₁ * α) * (L_seq t - L_star) := by
        have h1 := harmijo t
        have h2 := mul_le_mul_of_nonneg_left (hpl t) hcα_pos.le
        nlinarith
      have hfac_nn : 0 ≤ 1 - 2 * μ * c₁ * α := by linarith
      calc L_seq (t + 1) - L_star
          ≤ (1 - 2 * μ * c₁ * α) * (L_seq t - L_star) := hstep
        _ ≤ (1 - 2 * μ * c₁ * α) *
              ((1 - 2 * μ * c₁ * α) ^ t * (L_seq 0 - L_star)) :=
            mul_le_mul_of_nonneg_left ih hfac_nn
        _ = (1 - 2 * μ * c₁ * α) ^ (t + 1) * (L_seq 0 - L_star) := by ring
  have hD_pos : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD
  have hdiff_div : |(p₁ : ℝ) / (D : ℝ) - (p₂ : ℝ) / (D : ℝ)| < 1 / (D : ℝ) := by
    rw [abs_lt]
    constructor <;> linarith [hp₁.1, hp₁.2, hp₂.1, hp₂.2, hw]
  have hdiff_r : |(p₁ : ℝ) - (p₂ : ℝ)| < 1 := by
    have hmul := mul_lt_mul_of_pos_right hdiff_div hD_pos
    rw [← sub_div, abs_div, abs_of_pos hD_pos, div_mul_cancel₀ _ hD_pos.ne',
        one_div_mul_cancel hD_pos.ne'] at hmul
    exact hmul
  have hdiff_z : |(p₁ - p₂ : ℤ)| < 1 := by exact_mod_cast hdiff_r
  have hbounds := abs_lt.mp hdiff_z
  exact ⟨hmono, hcontr, by omega⟩

end CertifiedArmijoPLAndLockIn

end CliffordHexeractCertifiedPDEReduction
