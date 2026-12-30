import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic

/-!
# Generate the required-dimensional level section from an n-dimensional gradient

`df : V →ₗ[K] K` is the differential (gradient covector) of one scalar equation
at a regular point.  Given a target level-section dimension `m`, this constructs
an `(m+1)`-dimensional linear slice `U` on which `df` is still nonzero.  The
restricted level equation has tangent space `ker (df | U)`, whose dimension is
exactly `m`.

For the OMA H1 branch, the chain `u` has degree `2*k+2`, so its geometric cycle
dimension is `m = k+1` over `K = ℂ`.  The generator therefore takes a
`(k+2)`-dimensional slice of the ambient n-dimensional chart and produces a
`(k+1)`-dimensional level section.  The OMA support ceiling is `j+1`; its
hypothesis `k+1 ≤ j` gives `k+2 ≤ j+1`, so this generated section fits the
required dimension bound.

This file proves the exact linear-algebraic/tangent-space generator.  It does
not yet prove that the local section is a closed projective algebraic cycle or
that its product pairing with the OMA cochain is nonzero; those are separate
globalization and detection obligations.
-/

noncomputable section

namespace HodgeGradientSurfaceSlice

variable {K V : Type*}
variable [Field K] [AddCommGroup V] [Module K V]
variable [FiniteDimensional K V]

/-- A nonzero scalar-valued linear functional is onto its one-dimensional
codomain. -/
lemma surjective_of_ne_zero (f : V →ₗ[K] K) (hf : f ≠ 0) :
    Function.Surjective f := by
  obtain ⟨x, hx⟩ : ∃ x : V, f x ≠ 0 := by
    by_contra h
    push Not at h
    exact hf (LinearMap.ext h)
  intro y
  refine ⟨(f x)⁻¹ • (y • x), ?_⟩
  calc
    f ((f x)⁻¹ • (y • x)) = (f x)⁻¹ • (y • f x) := by simp
    _ = y := by
      simp only [smul_eq_mul]
      calc
        (f x)⁻¹ * (y * f x) = ((f x)⁻¹ * f x) * y := by ring
        _ = y := by simp [hx]

/-- Generate a transverse `(m+1)`-plane from a nonzero n-dimensional gradient.
The level section cut out inside that plane has an exactly `m`-dimensional
tangent space.  In the Hodge application, instantiate `m := k+1`. -/
theorem generate_level_section
    (df : V →ₗ[K] K) (hdf : df ≠ 0) (m : ℕ)
    (hV : m + 1 ≤ Module.finrank K V) :
    ∃ (U : Submodule K V) (x₀ : U),
      Module.finrank K U = m + 1 ∧
      df (x₀ : V) ≠ 0 ∧
      Module.finrank K (LinearMap.ker (df.comp U.subtype)) = m := by
  classical
  obtain ⟨x, hx⟩ : ∃ x : V, df x ≠ 0 := by
    by_contra h
    push Not at h
    exact hdf (LinearMap.ext h)

  have hdf_surj : Function.Surjective df := surjective_of_ne_zero df hdf
  have hdf_range : LinearMap.range df = ⊤ := LinearMap.range_eq_top.mpr hdf_surj
  have hker_dim : m ≤ Module.finrank K (LinearMap.ker df) := by
    have hrank := df.finrank_range_add_finrank_ker
    rw [hdf_range] at hrank
    simp at hrank
    omega

  -- A finite basis of ker(df) supplies m independent tangent directions.
  let B : Module.Basis (Fin (Module.finrank K (LinearMap.ker df))) K
      (LinearMap.ker df) := Module.finBasis K (LinearMap.ker df)
  let e : Fin m → Fin (Module.finrank K (LinearMap.ker df)) := fun i =>
    ⟨i.val, Nat.lt_of_lt_of_le i.isLt hker_dim⟩
  have he : Function.Injective e := by
    intro i j hij
    exact Fin.ext (congrArg Fin.val hij)
  let w : Fin m → V := fun i => (B (e i) : LinearMap.ker df)

  have hwKer : LinearIndependent K (fun i : Fin m => B (e i)) :=
    B.linearIndependent.comp e he
  have hw : LinearIndependent K w := by
    dsimp [w]
    exact hwKer.map' (LinearMap.ker df).subtype (by simp)

  have hw_mem : ∀ i : Fin m, w i ∈ LinearMap.ker df := by
    intro i
    exact (B (e i)).property
  have hspan : Submodule.span K (Set.range w) ≤ LinearMap.ker df := by
    apply Submodule.span_le.2
    rintro y ⟨i, rfl⟩
    exact hw_mem i

  -- The gradient direction is transverse to all m selected kernel directions.
  have horth : ∀ (a : K) (y : V),
      y ∈ Submodule.span K (Set.range w) → a • x + y = 0 → a = 0 := by
    intro a y hy heq
    have hy0 : df y = 0 := LinearMap.mem_ker.mp (hspan hy)
    have heq' := congrArg df heq
    have hmul : a * df x = 0 := by
      simpa [map_add, map_smul, hy0, smul_eq_mul] using heq'
    exact (mul_eq_zero.mp hmul).resolve_right hx

  have hli : LinearIndependent K (Fin.cons x w : Fin (m + 1) → V) :=
    LinearIndependent.finCons' x w hw horth
  let U : Submodule K V :=
    Submodule.span K (Set.range (Fin.cons x w : Fin (m + 1) → V))
  have hUdim : Module.finrank K U = m + 1 := by
    dsimp [U]
    simpa using (finrank_span_eq_card hli)
  have hxU : x ∈ U := by
    apply Submodule.subset_span
    exact ⟨0, by simp⟩
  let x₀ : U := ⟨x, hxU⟩
  let dfU : U →ₗ[K] K := df.comp U.subtype
  have hdfU : dfU x₀ ≠ 0 := by
    simpa [dfU, x₀] using hx
  have hdfU_ne : dfU ≠ 0 := by
    intro hz
    have hz' := congrArg (fun g : U →ₗ[K] K => g x₀) hz
    exact hdfU (by simpa using hz')
  have hdfU_surj : Function.Surjective dfU :=
    surjective_of_ne_zero dfU hdfU_ne
  have hdfU_range : LinearMap.range dfU = ⊤ :=
    LinearMap.range_eq_top.mpr hdfU_surj
  have hdim_tangent : Module.finrank K (LinearMap.ker dfU) = m := by
    have hrank := dfU.finrank_range_add_finrank_ker
    rw [hdfU_range] at hrank
    rw [hUdim] at hrank
    simp at hrank
    omega
  exact ⟨U, x₀, hUdim, hdfU, hdim_tangent⟩

/-- The tangent space of the generated level section is precisely the kernel
of the gradient restricted to the generated slice. -/
lemma level_tangent_eq_kernel
    (df : V →ₗ[K] K) (U : Submodule K V) :
    LinearMap.ker (df.comp U.subtype) =
      Submodule.comap U.subtype (LinearMap.ker df) := by
  rfl

end HodgeGradientSurfaceSlice
