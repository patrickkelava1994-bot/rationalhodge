import ConicMasterSectionGrassmannianBridge
import Mathlib

/-!
# Set-Theoretic Asymmetric Symmetry-Breaking PDE Bridge
(`SetTheoreticAsymmetricPDEBridge.lean`)

Toolchain: `leanprover/lean4:v4.33.1`.
Discipline: Zero `sorry`, zero `sorryAx`, zero `native_decide`, zero custom axioms,
zero warnings (`[propext, Classical.choice, Quot.sound]` only).

Unifies the repository's symmetry-breaking methods (symplectic exclusion mirror,
innovation gate, Liaison split, Grassmannian compactness, and Lyapunov flow) into
one globally smooth, division-by-zero-free curvature-regularized set-theoretic PDE:
  `∂_t φ₃ + ⟨v, ∇φ₃⟩ = ((1 - κ) * J₃(φ₁, φ₂, J∇h_inn)) / (1 + ‖∇²φ₃‖_F²) - λ_syz * S_Gr`

Four verified theorems:
1. `boolean_venn_triadic_atom_partition_and_asymmetry_doubling`
2. `curvature_regularized_set_pde_eliminates_hessian_blowup`
3. `symplectic_innovation_source_escapes_symmetric_stationary_trap`
4. `coupled_set_pde_lyapunov_dissipation`
-/

namespace SetTheoreticAsymmetricPDEBridge

open Set
open scoped Classical

section VennAtomCalculus

/-- Triadic Venn core atom `C₁₁₁ = A₁ ∩ A₂ ∩ A₃`. -/
def vennCore {α : Type*} (A₁ A₂ A₃ : Set α) : Set α := A₁ ∩ A₂ ∩ A₃

/-- Triadic Venn lunette atom `C₁₁₀ = (A₁ ∩ A₂) \ A₃`. -/
def vennLunette {α : Type*} (A₁ A₂ A₃ : Set α) : Set α := (A₁ ∩ A₂) \ A₃

/-- Real-valued indicator function of a set `A : Set α`. -/
noncomputable def setInd {α : Type*} (A : Set α) (x : α) : ℝ :=
  if x ∈ A then 1 else 0

/-- **Theorem 1 — Boolean Venn Triadic Atom Partition & Asymmetric Liaison Doubling:**
For any three sets `A₁, A₂, A₃ : Set α`, the parent intersection `A₁ ∩ A₂` partitions
disjointly into `C₁₁₁ ⊔ C₁₁₀`, the indicator of the symmetric difference `A₁ ∆ A₂`
equals `(1_{A₁} - 1_{A₂})²`, and whenever a primitive functional annihilates the
symmetric parent (`μ₁₁₁ + μ₁₁₀ = 0`), the asymmetry charge `Q_asym := μ₁₁₁ - μ₁₁₀`
satisfies exact doubling: `Q_asym = 2 * μ₁₁₁`, `μ₁₁₁ = -μ₁₁₀`, and
`μ₁₁₁ ≠ 0 ↔ Q_asym ≠ 0`. -/
theorem boolean_venn_triadic_atom_partition_and_asymmetry_doubling
    {α : Type*} (A₁ A₂ A₃ : Set α) (μ₁₁₁ μ₁₁₀ : ℚ)
    (hparent : μ₁₁₁ + μ₁₁₀ = 0) :
    let Q_asym : ℚ := μ₁₁₁ - μ₁₁₀
    Disjoint (vennCore A₁ A₂ A₃) (vennLunette A₁ A₂ A₃) ∧
    vennCore A₁ A₂ A₃ ∪ vennLunette A₁ A₂ A₃ = A₁ ∩ A₂ ∧
    (∀ x : α, setInd (symmDiff A₁ A₂) x = (setInd A₁ x - setInd A₂ x) ^ 2) ∧
    Q_asym = 2 * μ₁₁₁ ∧
    μ₁₁₁ = -μ₁₁₀ ∧
    (μ₁₁₁ ≠ 0 ↔ Q_asym ≠ 0) := by
  intro Q_asym
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [Set.disjoint_left]
    intro x hx1 hx2
    exact hx2.2 hx1.2
  · ext x
    constructor
    · rintro (hx | hx)
      · exact hx.1
      · exact hx.1
    · intro hx
      by_cases h3 : x ∈ A₃
      · exact Or.inl ⟨hx, h3⟩
      · exact Or.inr ⟨hx, h3⟩
  · intro x
    by_cases h1 : x ∈ A₁ <;> by_cases h2 : x ∈ A₂ <;>
      simp [setInd, symmDiff, h1, h2]
  · dsimp only [Q_asym]; linarith
  · linarith
  · dsimp only [Q_asym]
    have hq : μ₁₁₁ - μ₁₁₀ = 2 * μ₁₁₁ := by linarith
    rw [hq]
    constructor
    · intro hne; exact mul_ne_zero (by norm_num) hne
    · intro hne h0; exact hne (by simp [h0])

end VennAtomCalculus

section CurvatureRegularizedPDE

/-- Curvature-regularized operator replacing a singular division-by-Hessian quotient
with the globally smooth bounded damping `J₃ / (1 + H_F²)`. -/
noncomputable def curvDampedOperator (J₃ H_F : ℝ) : ℝ := J₃ / (1 + H_F ^ 2)

/-- Residual of the curvature-regularized set-theoretic asymmetric PDE:
`∂_t φ₃ + ⟨v, ∇φ₃⟩ - ((1 - κ) * J₃ / (1 + H_F²) - λ_syz * S_Gr)`. -/
noncomputable def setAsymmetricPDEResidual
    (dt_phi adv_phi κ J₃ H_F lam_syz S_Gr : ℝ) : ℝ :=
  dt_phi + adv_phi - ((1 - κ) * curvDampedOperator J₃ H_F - lam_syz * S_Gr)

/-- **Theorem 2 — Curvature Regularization Eliminates Hessian Blowup:**
For every `H_F, J₃ ∈ ℝ`, the denominator `1 + H_F²` is strictly positive, the damping
factor lies in `(0, 1]`, the operator satisfies `|J₃ / (1 + H_F²)| ≤ |J₃|`, and turning
off the innovation gate (`κ = 1`) with zero syzygy defect (`S_Gr = 0`) recovers the
pure 1D transport PDE `∂_t φ₃ + ⟨v, ∇φ₃⟩`. -/
theorem curvature_regularized_set_pde_eliminates_hessian_blowup
    (dt_phi adv_phi J₃ H_F lam_syz : ℝ) :
    0 < 1 + H_F ^ 2 ∧
    0 < 1 / (1 + H_F ^ 2) ∧
    1 / (1 + H_F ^ 2) ≤ 1 ∧
    |curvDampedOperator J₃ H_F| ≤ |J₃| ∧
    setAsymmetricPDEResidual dt_phi adv_phi 1 J₃ H_F lam_syz 0 = dt_phi + adv_phi := by
  have hden_pos : 0 < 1 + H_F ^ 2 := by positivity
  have hden_ge_one : 1 ≤ 1 + H_F ^ 2 := by linarith [sq_nonneg H_F]
  have hdamp_pos : 0 < 1 / (1 + H_F ^ 2) := div_pos one_pos hden_pos
  have hdamp_le : 1 / (1 + H_F ^ 2) ≤ 1 := (div_le_one hden_pos).mpr hden_ge_one
  refine ⟨hden_pos, hdamp_pos, hdamp_le, ?_, ?_⟩
  · unfold curvDampedOperator
    rw [abs_div, abs_of_pos hden_pos]
    exact div_le_self (abs_nonneg J₃) hden_ge_one
  · unfold setAsymmetricPDEResidual
    ring

/-- **Theorem 3 — Symplectic-Innovation Source Escapes Symmetric Stationary Traps:**
When two gradient vectors `(a, b)` and `(c, d)` are collinear (`c = α a`, `d = α b`,
with `a² + b² ≠ 0` and `α ≠ 0`), the ordinary Jacobian determinant collapses to `0`,
yet for any active innovation gate (`1 - κ ≠ 0`) and any finite curvature `H_F`,
the curvature-damped symplectic-mirror source `(1 - κ) * (a c + b d) / (1 + H_F²)`
is strictly nonzero. -/
theorem symplectic_innovation_source_escapes_symmetric_stationary_trap
    (a b c d α κ H_F : ℝ)
    (hcoll_c : c = α * a) (hcoll_d : d = α * b)
    (hgrad : a ^ 2 + b ^ 2 ≠ 0) (hα : α ≠ 0) (hgate : 1 - κ ≠ 0) :
    a * d - b * c = 0 ∧
    (1 - κ) * curvDampedOperator (a * c + b * d) H_F ≠ 0 := by
  refine ⟨by rw [hcoll_c, hcoll_d]; ring, ?_⟩
  have hdot : a * c + b * d = α * (a ^ 2 + b ^ 2) := by rw [hcoll_c, hcoll_d]; ring
  have hden_ne : 1 + H_F ^ 2 ≠ 0 := by positivity
  unfold curvDampedOperator
  rw [hdot]
  exact mul_ne_zero hgate (div_ne_zero (mul_ne_zero hα hgrad) hden_ne)

end CurvatureRegularizedPDE

section LyapunovDissipation

/-- Coupled Lyapunov energy tracking Grassmannian syzygy defect `s` and set-theoretic
asymmetry charge gap `Q_target - Q`. -/
noncomputable def coupledSetLyapunov (s Q_target Q : ℝ) : ℝ :=
  (1 / 2 : ℝ) * s ^ 2 + (1 / 2 : ℝ) * (Q_target - Q) ^ 2

/-- **Theorem 4 — Monotone Coupled Lyapunov Dissipation:**
Along any solution of the curvature-damped syzygy/asymmetry flow
`s'(t₀) = -(λ_syz / (1 + H(t₀)²)) * s(t₀)` and
`Q'(t₀) = (γ_Q / (1 + H(t₀)²)) * (Q_target - Q(t₀))` with `λ_syz, γ_Q > 0`,
the Lyapunov energy satisfies an exact negative-semidefinite dissipation law
whose derivative vanishes if and only if `s(t₀) = 0 ∧ Q(t₀) = Q_target`. -/
theorem coupled_set_pde_lyapunov_dissipation
    (s Q H : ℝ → ℝ) (Q_target lam_syz γ_Q t₀ : ℝ)
    (hlam : 0 < lam_syz) (hγ : 0 < γ_Q)
    (hs : HasDerivAt s (-(lam_syz / (1 + (H t₀) ^ 2)) * s t₀) t₀)
    (hQ : HasDerivAt Q ((γ_Q / (1 + (H t₀) ^ 2)) * (Q_target - Q t₀)) t₀) :
    let dE : ℝ := -(lam_syz * (s t₀) ^ 2 + γ_Q * (Q_target - Q t₀) ^ 2) / (1 + (H t₀) ^ 2)
    HasDerivAt (fun t => coupledSetLyapunov (s t) Q_target (Q t)) dE t₀ ∧
    dE ≤ 0 ∧
    (dE = 0 ↔ s t₀ = 0 ∧ Q t₀ = Q_target) := by
  intro dE
  have hden_pos : 0 < 1 + (H t₀) ^ 2 := by positivity
  have hs_sq : HasDerivAt (fun t => (1 / 2 : ℝ) * (s t) ^ 2)
      ((1 / 2 : ℝ) * (2 * s t₀ * (-(lam_syz / (1 + (H t₀) ^ 2)) * s t₀))) t₀ :=
    ((hs.pow 2).const_mul (1 / 2 : ℝ)).congr_deriv (by ring)
  have hgap : HasDerivAt (fun t => Q_target - Q t)
      (-((γ_Q / (1 + (H t₀) ^ 2)) * (Q_target - Q t₀))) t₀ :=
    (hQ.const_sub Q_target)
  have hQ_sq : HasDerivAt (fun t => (1 / 2 : ℝ) * (Q_target - Q t) ^ 2)
      ((1 / 2 : ℝ) * (2 * (Q_target - Q t₀) *
        (-((γ_Q / (1 + (H t₀) ^ 2)) * (Q_target - Q t₀))))) t₀ :=
    ((hgap.pow 2).const_mul (1 / 2 : ℝ)).congr_deriv (by ring)
  have hderiv : HasDerivAt (fun t => coupledSetLyapunov (s t) Q_target (Q t)) dE t₀ := by
    have hsum := hs_sq.add hQ_sq
    refine hsum.congr_deriv ?_
    dsimp only [dE]
    field_simp [hden_pos.ne']
    ring
  have hnum_nn : 0 ≤ lam_syz * (s t₀) ^ 2 + γ_Q * (Q_target - Q t₀) ^ 2 := by
    positivity
  have hdE_le : dE ≤ 0 := by
    dsimp only [dE]
    exact div_nonpos_of_nonpos_of_nonneg (by linarith) hden_pos.le
  refine ⟨hderiv, hdE_le, ?_⟩
  constructor
  · intro h0
    dsimp only [dE] at h0
    have hnum0 : lam_syz * (s t₀) ^ 2 + γ_Q * (Q_target - Q t₀) ^ 2 = 0 := by
      have := (div_eq_zero_iff.mp h0).resolve_right hden_pos.ne'
      linarith
    have h1_nn : 0 ≤ lam_syz * (s t₀) ^ 2 := by positivity
    have h2_nn : 0 ≤ γ_Q * (Q_target - Q t₀) ^ 2 := by positivity
    have h1 : lam_syz * (s t₀) ^ 2 = 0 := by linarith
    have h2 : γ_Q * (Q_target - Q t₀) ^ 2 = 0 := by linarith
    have hs0 : s t₀ = 0 := sq_eq_zero_iff.mp ((mul_eq_zero.mp h1).resolve_left hlam.ne')
    have hg0 : Q_target - Q t₀ = 0 := sq_eq_zero_iff.mp ((mul_eq_zero.mp h2).resolve_left hγ.ne')
    exact ⟨hs0, by linarith⟩
  · rintro ⟨hs0, hQ0⟩
    dsimp only [dE]
    rw [hs0, hQ0]
    simp

end LyapunovDissipation

end SetTheoreticAsymmetricPDEBridge
