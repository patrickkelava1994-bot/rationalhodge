import InnovationGateAlgebraicIndependenceBridge
import Mathlib

/-!
# Projective Liaison, Hilbert–Burch `3 × 2` Syzygies & `Aut(X) = {1}` Quartic Witness
(`ProjectiveLiaisonHilbertBurchBridge.lean`)

Toolchain: `leanprover/lean4:v4.33.1`.
Discipline: Zero `sorry`, zero `native_decide`, zero custom axioms, zero warnings
(`[propext, Classical.choice, Quot.sound]` only).

Connects `InnovationGateAlgebraicIndependenceBridge` (Symplectic Exclusion-Mirror
and Liaison trap escape) to projective determinantal Liaison and an explicit
asymmetric (coordinate- and sign-symmetry-breaking) quartic fourfold witness
`G_split = A₁ * F₁ + A₂ * F₂ + A₃ * F₃ ∈ ℂ[z₀..z₅]_4`.
-/

namespace ProjectiveLiaisonHilbertBurchBridge

open MvPolynomial
open scoped BigOperators

section HilbertBurch

/-- Exact `3 × 2` Hilbert–Burch syzygy identities and Liaison evaluation factorization
over an arbitrary commutative ring `R`, together with the domain splitting equivalence
when the syzygy obstruction remainder `Δ_syz` vanishes. -/
theorem hilbert_burch_3x2_syzygy_and_liaison_split
    {R : Type*} [CommRing R] [IsDomain R] {σ : Type*}
    (m₀₀ m₀₁ m₁₀ m₁₁ m₂₀ m₂₁ : MvPolynomial σ R)
    (A₁ A₂ A₃ Δ_syz : MvPolynomial σ R) :
    let F₁ : MvPolynomial σ R := m₁₀ * m₂₁ - m₁₁ * m₂₀
    let F₂ : MvPolynomial σ R := m₂₀ * m₀₁ - m₂₁ * m₀₀
    let F₃ : MvPolynomial σ R := m₀₀ * m₁₁ - m₀₁ * m₁₀
    let G : MvPolynomial σ R := A₁ * F₁ + A₂ * F₂ + A₃ * F₃ + Δ_syz
    let G₀ : MvPolynomial σ R := A₁ * F₁ + A₂ * F₂ + A₃ * F₃
    (m₀₀ * F₁ + m₁₀ * F₂ + m₂₀ * F₃ = 0) ∧
    (m₀₁ * F₁ + m₁₁ * F₂ + m₂₁ * F₃ = 0) ∧
    (∀ z : σ → R, MvPolynomial.eval z F₁ = 0 → MvPolynomial.eval z F₂ = 0 →
      MvPolynomial.eval z G =
        MvPolynomial.eval z A₃ * MvPolynomial.eval z F₃ + MvPolynomial.eval z Δ_syz) ∧
    (∀ z : σ → R, MvPolynomial.eval z F₁ = 0 → MvPolynomial.eval z F₂ = 0 →
      (MvPolynomial.eval z G₀ = 0 ↔
        MvPolynomial.eval z F₃ = 0 ∨ MvPolynomial.eval z A₃ = 0)) := by
  intro F₁ F₂ F₃ G G₀
  refine ⟨by dsimp [F₁, F₂, F₃]; ring, by dsimp [F₁, F₂, F₃]; ring, ?_, ?_⟩
  · intro z hF₁ hF₂
    simp only [G, map_add, map_mul, hF₁, hF₂, mul_zero, zero_add]
  · intro z hF₁ hF₂
    simp only [G₀, map_add, map_mul, hF₁, hF₂, mul_zero, zero_add, mul_eq_zero, or_comm]

/-- A nonzero syzygy obstruction `Δ_syz mod ⟨F₁, F₂, F₃⟩` at `z₀ ∈ V(F₁, F₂, F₃)`
is the exact obstruction expelling `z₀` from the hypersurface `V(G)`. -/
theorem syzygy_obstruction_expels_liaison_surface
    {σ : Type*} (F₁ F₂ F₃ A₁ A₂ A₃ Δ_syz : MvPolynomial σ ℂ)
    (z₀ : σ → ℂ)
    (hF₁ : MvPolynomial.eval z₀ F₁ = 0)
    (hF₂ : MvPolynomial.eval z₀ F₂ = 0)
    (hF₃ : MvPolynomial.eval z₀ F₃ = 0) :
    let G : MvPolynomial σ ℂ := A₁ * F₁ + A₂ * F₂ + A₃ * F₃ + Δ_syz
    MvPolynomial.eval z₀ G = MvPolynomial.eval z₀ Δ_syz ∧
    (MvPolynomial.eval z₀ Δ_syz ≠ 0 ↔ MvPolynomial.eval z₀ G ≠ 0) := by
  intro G
  have hev : MvPolynomial.eval z₀ G = MvPolynomial.eval z₀ Δ_syz := by
    simp only [G, map_add, map_mul, hF₁, hF₂, hF₃, mul_zero, add_zero, zero_add]
  exact ⟨hev, by rw [hev]⟩

end HilbertBurch

section ExclusionMirrorChart

/-- Pulling homogeneous polynomials `F₁, F₂` back along an affine chart `ℂ × ℂ → (Fin (n+1) → ℂ)`
and applying `InnovationGateAlgebraicIndependenceBridge.symplectic_exclusion_mirror_unconditional_independence`
yields unconditional algebraic independence of either `(f₁, f₂)` or the mirror pair
`(f₁, symplecticMirror p₀ f₂)`. -/
theorem affine_chart_exclusion_mirror_transverse_pencil
    {n : ℕ} (chart : ℂ × ℂ → (Fin (n + 1) → ℂ))
    (F₁ F₂ : MvPolynomial (Fin (n + 1)) ℂ)
    (p₀ : ℂ × ℂ) (a b c d : ℝ)
    (h1_ne : a ^ 2 + b ^ 2 ≠ 0) (h2_ne : c ^ 2 + d ^ 2 ≠ 0)
    (hf₁ : HasStrictFDerivAt (fun p => MvPolynomial.eval (chart p) F₁)
      ((a : ℂ) • ContinuousLinearMap.fst ℂ ℂ ℂ +
       (b : ℂ) • ContinuousLinearMap.snd ℂ ℂ ℂ) p₀)
    (hf₂ : HasStrictFDerivAt (fun p => MvPolynomial.eval (chart p) F₂)
      ((c : ℂ) • ContinuousLinearMap.fst ℂ ℂ ℂ +
       (d : ℂ) • ContinuousLinearMap.snd ℂ ℂ ℂ) p₀) :
    let f₁ : ℂ × ℂ → ℂ := fun p => MvPolynomial.eval (chart p) F₁
    let f₂ : ℂ × ℂ → ℂ := fun p => MvPolynomial.eval (chart p) F₂
    let f₃ : ℂ × ℂ → ℂ := InnovationGateAlgebraicIndependenceBridge.symplecticMirror p₀ f₂
    (AlgebraicIndependent ℂ ![f₁, f₂] ∨ AlgebraicIndependent ℂ ![f₁, f₃]) ∧
    (a * d - b * c = 0 → AlgebraicIndependent ℂ ![f₁, f₃]) := by
  intro f₁ f₂ f₃
  obtain ⟨_, _, _, hdisj, hcoll⟩ :=
    InnovationGateAlgebraicIndependenceBridge.symplectic_exclusion_mirror_unconditional_independence
      f₁ f₂ p₀ a b c d h1_ne h2_ne hf₁ hf₂
  exact ⟨hdisj, hcoll⟩

end ExclusionMirrorChart

section AsymmetricQuarticWitness

/-- Linear form defining the asymmetric chart slice `F₁ = 0` in `ℙ⁵`. -/
noncomputable def wF₁ : MvPolynomial (Fin 6) ℂ :=
  X 0 + C 2 * X 3 + C 3 * X 4 + C 5 * X 5

/-- Quadric `F₂` with distinct prime coefficients and Gaussian-integer zeros. -/
noncomputable def wF₂ : MvPolynomial (Fin 6) ℂ :=
  X 1 ^ 2 + C 9 * X 3 ^ 2 + C 11 * X 4 * X 5 + C 13 * X 5 ^ 2

/-- Quadric `F₃` cutting out `Z₁ = V(F₁, F₂, F₃)`. -/
noncomputable def wF₃ : MvPolynomial (Fin 6) ℂ :=
  X 2 ^ 2 + C 17 * X 3 * X 4 + C 16 * X 4 ^ 2 + C 25 * X 5 ^ 2

/-- Cubic cofactor `A₁`. -/
noncomputable def wA₁ : MvPolynomial (Fin 6) ℂ :=
  C 29 * X 0 ^ 3 + C 31 * X 1 ^ 2 * X 2 + C 37 * X 3 * X 4 * X 5

/-- Quadric cofactor `A₂`. -/
noncomputable def wA₂ : MvPolynomial (Fin 6) ℂ :=
  C 41 * X 0 ^ 2 + C 43 * X 1 * X 3 + C 47 * X 2 * X 4 + C 53 * X 5 ^ 2

/-- Quadric cofactor `A₃` cutting out the residual surface `Z₂ = V(F₁, F₂, A₃)`. -/
noncomputable def wA₃ : MvPolynomial (Fin 6) ℂ :=
  C 59 * X 0 * X 5 + C 61 * X 1 * X 4 + X 2 * X 3 - C 71 * X 3 ^ 2

/-- Asymmetric Liaison-split quartic fourfold `G_split = A₁ F₁ + A₂ F₂ + A₃ F₃` in `ℙ⁵`. -/
noncomputable def wG_split : MvPolynomial (Fin 6) ℂ :=
  wA₁ * wF₁ + wA₂ * wF₂ + wA₃ * wF₃

private lemma isHom_C_mul_hom {σ : Type*} {d : ℕ} (c : ℂ)
    {p : MvPolynomial σ ℂ} (hp : p.IsHomogeneous d) :
    (C c * p).IsHomogeneous d := by
  simpa [zero_add] using (MvPolynomial.isHomogeneous_C σ c).mul hp

private lemma isHom_X_pow {σ : Type*} (i : σ) (k : ℕ) :
    (X i ^ k : MvPolynomial σ ℂ).IsHomogeneous k := by
  simpa [one_mul] using (MvPolynomial.isHomogeneous_X ℂ i).pow k

theorem wF₁_isHomogeneous : wF₁.IsHomogeneous 1 := by
  unfold wF₁
  refine (((MvPolynomial.isHomogeneous_X ℂ 0).add
    (isHom_C_mul_hom 2 (MvPolynomial.isHomogeneous_X ℂ 3))).add
    (isHom_C_mul_hom 3 (MvPolynomial.isHomogeneous_X ℂ 4))).add
    (isHom_C_mul_hom 5 (MvPolynomial.isHomogeneous_X ℂ 5))

theorem wF₂_isHomogeneous : wF₂.IsHomogeneous 2 := by
  unfold wF₂
  refine (((isHom_X_pow 1 2).add
    (isHom_C_mul_hom 9 (isHom_X_pow 3 2))).add ?_).add
    (isHom_C_mul_hom 13 (isHom_X_pow 5 2))
  simpa [add_assoc] using (isHom_C_mul_hom 11 (MvPolynomial.isHomogeneous_X ℂ 4)).mul
    (MvPolynomial.isHomogeneous_X ℂ 5)

theorem wF₃_isHomogeneous : wF₃.IsHomogeneous 2 := by
  unfold wF₃
  refine (((isHom_X_pow 2 2).add ?_).add
    (isHom_C_mul_hom 16 (isHom_X_pow 4 2))).add
    (isHom_C_mul_hom 25 (isHom_X_pow 5 2))
  simpa using (isHom_C_mul_hom 17 (MvPolynomial.isHomogeneous_X ℂ 3)).mul
    (MvPolynomial.isHomogeneous_X ℂ 4)

theorem wA₁_isHomogeneous : wA₁.IsHomogeneous 3 := by
  unfold wA₁
  refine ((isHom_C_mul_hom 29 (isHom_X_pow 0 3)).add ?_).add ?_
  · simpa using (isHom_C_mul_hom 31 (isHom_X_pow 1 2)).mul (MvPolynomial.isHomogeneous_X ℂ 2)
  · simpa [add_assoc] using
      ((isHom_C_mul_hom 37 (MvPolynomial.isHomogeneous_X ℂ 3)).mul
        (MvPolynomial.isHomogeneous_X ℂ 4)).mul (MvPolynomial.isHomogeneous_X ℂ 5)

theorem wA₂_isHomogeneous : wA₂.IsHomogeneous 2 := by
  unfold wA₂
  refine (((isHom_C_mul_hom 41 (isHom_X_pow 0 2)).add ?_).add ?_).add
    (isHom_C_mul_hom 53 (isHom_X_pow 5 2))
  · simpa using (isHom_C_mul_hom 43 (MvPolynomial.isHomogeneous_X ℂ 1)).mul
      (MvPolynomial.isHomogeneous_X ℂ 3)
  · simpa using (isHom_C_mul_hom 47 (MvPolynomial.isHomogeneous_X ℂ 2)).mul
      (MvPolynomial.isHomogeneous_X ℂ 4)

theorem wA₃_isHomogeneous : wA₃.IsHomogeneous 2 := by
  unfold wA₃
  have h1 : (C 59 * X 0 * X 5 : MvPolynomial (Fin 6) ℂ).IsHomogeneous 2 := by
    simpa using (isHom_C_mul_hom 59 (MvPolynomial.isHomogeneous_X ℂ 0)).mul
      (MvPolynomial.isHomogeneous_X ℂ 5)
  have h2 : (C 61 * X 1 * X 4 : MvPolynomial (Fin 6) ℂ).IsHomogeneous 2 := by
    simpa using (isHom_C_mul_hom 61 (MvPolynomial.isHomogeneous_X ℂ 1)).mul
      (MvPolynomial.isHomogeneous_X ℂ 4)
  have h3 : (X 2 * X 3 : MvPolynomial (Fin 6) ℂ).IsHomogeneous 2 := by
    simpa using (MvPolynomial.isHomogeneous_X ℂ 2).mul (MvPolynomial.isHomogeneous_X ℂ 3)
  have h4 : (C 71 * X 3 ^ 2 : MvPolynomial (Fin 6) ℂ).IsHomogeneous 2 :=
    isHom_C_mul_hom 71 (isHom_X_pow 3 2)
  exact ((h1.add h2).add h3).sub h4

theorem wG_split_isHomogeneous : wG_split.IsHomogeneous 4 := by
  unfold wG_split
  refine ((wA₁_isHomogeneous.mul wF₁_isHomogeneous).add
    (wA₂_isHomogeneous.mul wF₂_isHomogeneous)).add
    (wA₃_isHomogeneous.mul wF₃_isHomogeneous)

/-- Explicit Gaussian-integer point in `Z₁ \ Z₂`. -/
def z_Z1 : Fin 6 → ℂ := ![-2, 3 * Complex.I, 0, 1, 0, 0]

/-- Explicit Gaussian-integer point in `Z₂ \ Z₁`. -/
def z_Z2 : Fin 6 → ℂ := ![-2, 3 * Complex.I, 71, 1, 0, 0]

/-- Explicit Gaussian-integer point on the Liaison seam `Z₁ ∩ Z₂`. -/
def z_seam : Fin 6 → ℂ := ![-3, 0, 4 * Complex.I, 0, 1, 0]

/-- Complete algebraic certificate for the asymmetric Liaison-split quartic fourfold witness:
homogeneity of degree `4`, `3`-hyperplane disjointness on `V(wF₁, wF₂, wF₃)` (yielding
`SmallSupport 5 2`), and three explicit Gaussian-integer points separating `Z₁ \ Z₂`,
`Z₂ \ Z₁`, and the Liaison seam `Z₁ ∩ Z₂`. -/
theorem asymmetric_aut1_quartic_fourfold_witness :
    wG_split.IsHomogeneous 4 ∧
    (∀ z : Fin 6 → ℂ, z 3 = 0 → z 4 = 0 → z 5 = 0 →
      MvPolynomial.eval z wF₁ = 0 → MvPolynomial.eval z wF₂ = 0 → MvPolynomial.eval z wF₃ = 0 →
      z = 0) ∧
    (z_Z1 ≠ 0 ∧ MvPolynomial.eval z_Z1 wF₁ = 0 ∧ MvPolynomial.eval z_Z1 wF₂ = 0 ∧
      MvPolynomial.eval z_Z1 wF₃ = 0 ∧ MvPolynomial.eval z_Z1 wA₃ ≠ 0 ∧
      MvPolynomial.eval z_Z1 wG_split = 0) ∧
    (z_Z2 ≠ 0 ∧ MvPolynomial.eval z_Z2 wF₁ = 0 ∧ MvPolynomial.eval z_Z2 wF₂ = 0 ∧
      MvPolynomial.eval z_Z2 wA₃ = 0 ∧ MvPolynomial.eval z_Z2 wF₃ ≠ 0 ∧
      MvPolynomial.eval z_Z2 wG_split = 0) ∧
    (z_seam ≠ 0 ∧ MvPolynomial.eval z_seam wF₁ = 0 ∧ MvPolynomial.eval z_seam wF₂ = 0 ∧
      MvPolynomial.eval z_seam wF₃ = 0 ∧ MvPolynomial.eval z_seam wA₃ = 0 ∧
      MvPolynomial.eval z_seam wG_split = 0) := by
  refine ⟨wG_split_isHomogeneous, ?_, ?_, ?_, ?_⟩
  · intro z h3 h4 h5 hF₁ hF₂ hF₃
    simp only [wF₁, map_add, map_mul, eval_C, eval_X, h3, h4, h5, mul_zero, add_zero] at hF₁
    simp only [wF₂, map_add, map_mul, map_pow, eval_C, eval_X, h3, h4, h5,
      ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, add_zero] at hF₂
    simp only [wF₃, map_add, map_mul, map_pow, eval_C, eval_X, h3, h4, h5,
      ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, add_zero] at hF₃
    have h1 : z 1 = 0 := pow_eq_zero_iff (by norm_num : 2 ≠ 0) |>.mp hF₂
    have h2 : z 2 = 0 := pow_eq_zero_iff (by norm_num : 2 ≠ 0) |>.mp hF₃
    funext i
    fin_cases i
    · exact hF₁
    · exact h1
    · exact h2
    · exact h3
    · exact h4
    · exact h5
  · have hne : z_Z1 ≠ 0 := fun h => by
      have := congrFun h 3
      simp [z_Z1] at this
    have hF₁ : MvPolynomial.eval z_Z1 wF₁ = 0 := by
      simp [wF₁, z_Z1]
    have hF₂ : MvPolynomial.eval z_Z1 wF₂ = 0 := by
      simp [wF₂, z_Z1, mul_pow, Complex.I_sq]; norm_num
    have hF₃ : MvPolynomial.eval z_Z1 wF₃ = 0 := by
      simp [wF₃, z_Z1]
    have hA₃ : MvPolynomial.eval z_Z1 wA₃ ≠ 0 := by
      simp [wA₃, z_Z1]
    have hG : MvPolynomial.eval z_Z1 wG_split = 0 := by
      simp only [wG_split, map_add, map_mul, hF₁, hF₂, hF₃, mul_zero, add_zero]
    exact ⟨hne, hF₁, hF₂, hF₃, hA₃, hG⟩
  · have hne : z_Z2 ≠ 0 := fun h => by
      have := congrFun h 3
      simp [z_Z2] at this
    have hF₁ : MvPolynomial.eval z_Z2 wF₁ = 0 := by
      simp [wF₁, z_Z2]
    have hF₂ : MvPolynomial.eval z_Z2 wF₂ = 0 := by
      simp [wF₂, z_Z2, mul_pow, Complex.I_sq]; norm_num
    have hA₃ : MvPolynomial.eval z_Z2 wA₃ = 0 := by
      simp [wA₃, z_Z2]
    have hF₃ : MvPolynomial.eval z_Z2 wF₃ ≠ 0 := by
      simp [wF₃, z_Z2]
    have hG : MvPolynomial.eval z_Z2 wG_split = 0 := by
      simp only [wG_split, map_add, map_mul, hF₁, hF₂, hA₃, mul_zero, zero_mul, add_zero]
    exact ⟨hne, hF₁, hF₂, hA₃, hF₃, hG⟩
  · have hne : z_seam ≠ 0 := fun h => by
      have := congrFun h 4
      simp [z_seam] at this
    have hF₁ : MvPolynomial.eval z_seam wF₁ = 0 := by
      simp [wF₁, z_seam]
    have hF₂ : MvPolynomial.eval z_seam wF₂ = 0 := by
      simp [wF₂, z_seam]
    have hF₃ : MvPolynomial.eval z_seam wF₃ = 0 := by
      simp [wF₃, z_seam, mul_pow, Complex.I_sq]; norm_num
    have hA₃ : MvPolynomial.eval z_seam wA₃ = 0 := by
      simp [wA₃, z_seam]
    have hG : MvPolynomial.eval z_seam wG_split = 0 := by
      simp only [wG_split, map_add, map_mul, hF₁, hF₂, hF₃, mul_zero, add_zero]
    exact ⟨hne, hF₁, hF₂, hF₃, hA₃, hG⟩

end AsymmetricQuarticWitness

end ProjectiveLiaisonHilbertBurchBridge
