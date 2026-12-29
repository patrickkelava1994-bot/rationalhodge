import Mathlib

/-!
# Nonzero frame-kernel seed from explicit coordinates

This file isolates the exact algebraic form needed to witness
`ChSymbols.genericFrameKernel ≠ ⊥`.

A certificate consists of:
* a basis of the finite-dimensional symbol/frame space;
* the actual linear frame map;
* a finitely supported, nonzero coordinate vector;
* an exact proof that the frame map annihilates the corresponding vector.

The nontriviality of the kernel is then proved, rather than supplied as a
hypothesis.  No Hodge-conjecture or cycle-algebraicity assumption occurs here.
The geometric interpretation of the basis vectors remains the responsibility
of the importing project.
-/

namespace Proposal.NonzeroFrameKernelSeed

universe u v w

variable {ι : Type u} {V : Type v} {W : Type w}

/--
An explicit coordinate witness for a nonzero element of the kernel of a
linear frame map.  For the cycle-Hesse target, instantiate `ι := Fin 38`.

`frame_cancellation` is an exact coordinate relation, not the assertion that
the kernel is nontrivial.  `coefficients_ne_zero` and basis injectivity prove
the resulting vector is nonzero.
-/
structure CoordinateKernelSeed
    (ι : Type u) (V : Type v) (W : Type w)
    [AddCommGroup V] [Module ℚ V]
    [AddCommGroup W] [Module ℚ W] where
  basis : Basis ι ℚ V
  frameMap : V →ₗ[ℚ] W
  coefficients : ι →₀ ℚ
  coefficients_ne_zero : coefficients ≠ 0
  frame_cancellation :
    frameMap (basis.repr.symm coefficients) = 0

variable [AddCommGroup V] [Module ℚ V]
variable [AddCommGroup W] [Module ℚ W]

/-- The vector represented by the certificate's explicit coordinates. -/
def candidate (C : CoordinateKernelSeed ι V W) : V :=
  C.basis.repr.symm C.coefficients

/-- The coordinate witness is nonzero because its coordinate vector is. -/
theorem candidate_ne_zero (C : CoordinateKernelSeed ι V W) :
    candidate C ≠ 0 := by
  intro h
  have h' : C.basis.repr.symm C.coefficients = 0 := h
  have hcoeff : C.coefficients = 0 := by
    apply C.basis.repr.symm.injective
    simpa using h'
  exact C.coefficients_ne_zero hcoeff

/-- The explicit cancellation relation places the candidate in the kernel. -/
theorem candidate_mem_ker (C : CoordinateKernelSeed ι V W) :
    candidate C ∈ LinearMap.ker C.frameMap := by
  change C.frameMap (C.basis.repr.symm C.coefficients) = 0
  exact C.frame_cancellation

/--
A concrete coordinate certificate proves the frame kernel is nontrivial.
This is the theorem to apply after instantiating the actual cycle-Hesse frame
matrix and its 38 coordinate basis.
-/
theorem frameKernel_ne_bot (C : CoordinateKernelSeed ι V W) :
    LinearMap.ker C.frameMap ≠ ⊥ := by
  intro hbot
  have hmem : candidate C ∈ LinearMap.ker C.frameMap := candidate_mem_ker C
  have hzero : candidate C = 0 := by
    simpa [hbot] using hmem
  exact candidate_ne_zero C hzero

/-- Dimension-38 specialization: `Fin 38` is the coordinate index. -/
abbrev CycleHesse38Seed (V : Type v) (W : Type w)
    [AddCommGroup V] [Module ℚ V]
    [AddCommGroup W] [Module ℚ W] :=
  CoordinateKernelSeed (Fin 38) V W

/-- The dimension-38 certificate gives a nonzero generic-frame kernel. -/
theorem cycleHesse38_genericFrameKernel_ne_bot
    (C : CycleHesse38Seed V W) :
    LinearMap.ker C.frameMap ≠ ⊥ :=
  frameKernel_ne_bot C

#print axioms candidate_ne_zero
#print axioms candidate_mem_ker
#print axioms frameKernel_ne_bot
#print axioms cycleHesse38_genericFrameKernel_ne_bot

end Proposal.NonzeroFrameKernelSeed
