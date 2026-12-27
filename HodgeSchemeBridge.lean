import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.RingTheory.Ideal.Operations
import Mathlib.LinearAlgebra.Basis.Basic
import Mathlib.Tactic.NormNum
import HodgeGeometry
import HodgeProjectors

namespace WST.Hodge.SchemeBridge
open WST.Hodge.Geometry

section Ideals
variable {R : Type} [CommRing R]

theorem three_factor_mem (F f1 f2 f3 g1 g2 g3 : R)
    (h : F = f1*g1 + f2*g2 + f3*g3) :
    F ∈ Ideal.span ({f1,f2,f3} : Set R) := by
  let I : Ideal R := Ideal.span ({f1,f2,f3} : Set R)
  have h1 : f1 ∈ I := Ideal.subset_span (by simp)
  have h2 : f2 ∈ I := Ideal.subset_span (by simp)
  have h3 : f3 ∈ I := Ideal.subset_span (by simp)
  have p1 : f1*g1 ∈ I := by simpa [mul_comm] using I.mul_mem_left g1 h1
  have p2 : f2*g2 ∈ I := by simpa [mul_comm] using I.mul_mem_left g2 h2
  have p3 : f3*g3 ∈ I := by simpa [mul_comm] using I.mul_mem_left g3 h3
  rw [h]
  exact I.add_mem (I.add_mem p1 p2) p3

theorem linear_ideal (a b c d e f m : R) (hm : m^6 = -1) :
    fermat a b c d e f ∈ Ideal.span
      ({(lineF a b m : R), (lineF c d m : R), (lineF e f m : R)} : Set R) :=
  three_factor_mem _ _ _ _ _ _ _ (linear_ideal_certificate a b c d e f m hm)

theorem aoki_ideal (a b c d e f m r i : R)
    (hm : m^6 = -1) (hr : r^3 = 2) (hi : i^2 = -1) :
    fermat a b c d e f ∈ Ideal.span
      ({(quadF a b c r : R), (b^3+c^3+i*d^3 : R), (lineF e f m : R)} : Set R) :=
  three_factor_mem _ _ _ _ _ _ _ (aoki_ideal_certificate a b c d e f m r i hm hr hi)

theorem type3_ideal (a b c d e f r i : R) (hr : r^3 = 2) (hi : i^2 = -1) :
    fermat a b c d e f ∈ Ideal.span
      ({(quadF a b c r : R), (quadF d e f r : R), (b^3+c^3+i*(e^3+f^3) : R)} : Set R) :=
  three_factor_mem _ _ _ _ _ _ _ (type3_ideal_certificate a b c d e f r i hr hi)
end Ideals

section Polynomial
variable {K : Type} [Field K] [CharZero K]
abbrev Poly (K : Type*) [CommRing K] := MvPolynomial (Fin 6) K
noncomputable def x (j : Fin 6) : Poly K := MvPolynomial.X j
noncomputable def F : Poly K := fermat (x 0) (x 1) (x 2) (x 3) (x 4) (x 5)
noncomputable def linearIdeal (m : K) : Ideal (Poly K) :=
  Ideal.span ({(lineF (x 0) (x 1) (MvPolynomial.C m) : Poly K),
              (lineF (x 2) (x 3) (MvPolynomial.C m) : Poly K),
              (lineF (x 4) (x 5) (MvPolynomial.C m) : Poly K)} : Set (Poly K))
noncomputable def aokiIdeal (m r i : K) : Ideal (Poly K) :=
  Ideal.span ({(quadF (x 0) (x 1) (x 2) (MvPolynomial.C r) : Poly K),
              ((x 1)^3+(x 2)^3+MvPolynomial.C i*(x 3)^3 : Poly K),
              (lineF (x 4) (x 5) (MvPolynomial.C m) : Poly K)} : Set (Poly K))
noncomputable def type3Ideal (r i : K) : Ideal (Poly K) :=
  Ideal.span ({(quadF (x 0) (x 1) (x 2) (MvPolynomial.C r) : Poly K),
              (quadF (x 3) (x 4) (x 5) (MvPolynomial.C r) : Poly K),
              ((x 1)^3+(x 2)^3+MvPolynomial.C i*((x 4)^3+(x 5)^3) : Poly K)} : Set (Poly K))

theorem linear_polynomial_containment (m : K) (hm : m^6 = -1) :
    Ideal.span ({F} : Set (Poly K)) ≤ linearIdeal m := by
  apply Ideal.span_le.mpr
  intro p hp
  have e : p = F := Set.mem_singleton_iff.mp hp
  subst p
  change fermat (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) ∈ linearIdeal m
  exact linear_ideal _ _ _ _ _ _ _ (by simpa using congrArg (MvPolynomial.C : K →+* Poly K) hm)

theorem aoki_polynomial_containment (m r i : K)
    (hm : m^6 = -1) (hr : r^3 = 2) (hi : i^2 = -1) :
    Ideal.span ({F} : Set (Poly K)) ≤ aokiIdeal m r i := by
  apply Ideal.span_le.mpr
  intro p hp
  have e : p = F := Set.mem_singleton_iff.mp hp
  subst p
  exact aoki_ideal _ _ _ _ _ _ _ _ _
    (by simpa using congrArg (MvPolynomial.C : K →+* Poly K) hm)
    (by simpa [map_ofNat] using congrArg (MvPolynomial.C : K →+* Poly K) hr)
    (by simpa using congrArg (MvPolynomial.C : K →+* Poly K) hi)

theorem type3_polynomial_containment (r i : K) (hr : r^3 = 2) (hi : i^2 = -1) :
    Ideal.span ({F} : Set (Poly K)) ≤ type3Ideal r i := by
  apply Ideal.span_le.mpr
  intro p hp
  have e : p = F := Set.mem_singleton_iff.mp hp
  subst p
  exact type3_ideal _ _ _ _ _ _ _ _
    (by simpa [map_ofNat] using congrArg (MvPolynomial.C : K →+* Poly K) hr)
    (by simpa using congrArg (MvPolynomial.C : K →+* Poly K) hi)

theorem fermat_gradient_nonsingular (a b c d e f : K)
    (h0 : 6*a^5 = 0) (h1 : 6*b^5 = 0) (h2 : 6*c^5 = 0)
    (h3 : 6*d^5 = 0) (h4 : 6*e^5 = 0) (h5 : 6*f^5 = 0) :
    a=0 ∧ b=0 ∧ c=0 ∧ d=0 ∧ e=0 ∧ f=0 := by
  have h6 : (6:K) ≠ 0 := by norm_num
  have kill (v : K) (h : 6*v^5=0) : v=0 := by
    have hpow : v^5=0 := (mul_eq_zero.mp h).resolve_left h6
    exact (pow_eq_zero_iff (show (5 : ℕ) ≠ 0 by norm_num)).mp hpow
  exact ⟨kill a h0,kill b h1,kill c h2,kill d h3,kill e h4,kill f h5⟩
end Polynomial

-- Abstract comparison interface: the cycle class and the basis are supplied
-- as data. No axiom asserts that these are actual Chow/Betti objects.
section Comparison
variable {C H : Type} [AddCommGroup C] [Module ℚ C]
  [AddCommGroup H] [Module ℚ H] {ι : Type}
theorem cycle_class_surjective_of_basis (cl : C →ₗ[ℚ] H)
    (b : Module.Basis ι ℚ H) (cycle : ι → C) (comp : ∀ j, cl (cycle j) = b j) :
    Function.Surjective cl := by
  have hs : Submodule.span ℚ (Set.range b) ≤ LinearMap.range cl := by
    apply Submodule.span_le.mpr
    rintro _ ⟨j,rfl⟩
    exact ⟨cycle j,comp j⟩
  rw [b.span_eq] at hs
  intro y
  exact hs (show y ∈ (⊤ : Submodule ℚ H) from Submodule.mem_top)
end Comparison

#print axioms linear_polynomial_containment
#print axioms aoki_polynomial_containment
#print axioms type3_polynomial_containment
#print axioms fermat_gradient_nonsingular
#print axioms cycle_class_surjective_of_basis
end WST.Hodge.SchemeBridge
