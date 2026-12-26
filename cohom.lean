import FermatHodgeBridgeCore
import StacksFrontier.AlgebraicGeometry.ProjPolyChart.Cover
import StacksFrontier.AlgebraicGeometry.ProjectiveSpace.Cohomology.HypersurfaceCohomology
import Weil.AlgebraicGeometry.ComplexPoints.Betti.Inputs

namespace FermatHodgeBridge
namespace AxiomMathBackend

open CategoryTheory Opposite MvPolynomial TensorProduct
open AlgebraicGeometry
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading projToSpecCoeff)
open AlgebraicGeometry.ProjectiveSpectrum.Proj (twistingSheafModule degreeSection)

attribute [local instance] MvPolynomial.gradedAlgebra

/-- The homogeneous Fermat polynomial `∑ᵢ xᵢ^m` in `ℂ[x₀, ..., x_{n+1}]`. -/
def fermatPolynomial (m n : Nat) : polyGrading ℂ (n + 1) m :=
  ⟨∑ i : Fin (n + 2), X i ^ m,
    (mem_homogeneousSubmodule _ _).2
      (IsHomogeneous.sum _ _ _ fun i _ => by
        simpa using (isHomogeneous_X ℂ i).pow m)⟩

/-- The ideal sheaf of the Fermat hypersurface in `ℙ^{n+1}_ℂ`. -/
def fermatIdealSheaf (m n : Nat) :
    (Proj (polyGrading ℂ (n + 1))).IdealSheafData :=
  zeroScheme (Proj (polyGrading ℂ (n + 1)))
    (twistingSheafModule (polyGrading ℂ (n + 1)) ((m : ℕ) : ℤ))
    (degreeSection (polyGrading ℂ (n + 1)) m (fermatPolynomial m n))

/-- The Fermat hypersurface `X_m^n = V(∑ x_i^m)` as a scheme over `Spec ℂ`. -/
def FermatScheme (m n : Nat) : Scheme.{0} :=
  (fermatIdealSheaf m n).subscheme

/-- The closed immersion of `X_m^n` into projective space. -/
def FermatScheme_toProjectiveSpace (m n : Nat) :
    FermatScheme m n ⟶ Proj (polyGrading ℂ (n + 1)) :=
  (fermatIdealSheaf m n).subschemeι

/-- The structure morphism `X_m^n ⟶ Spec ℂ`. -/
def FermatScheme_toSpec (m n : Nat) :
    FermatScheme m n ⟶ Spec (.of ℂ) :=
  FermatScheme_toProjectiveSpace m n ≫ projToSpecCoeff ℂ (n + 1)

/--
Rational analytic Betti cohomology candidate `H^n(X_m^n(ℂ), ℚ)`, obtained by
tensoring integral analytic cohomology with `ℚ`.

This is only the cohomology carrier. It does not yet define the Hodge subspace,
the algebraic-cycle image, or Shioda character eigenspaces.
-/
noncomputable def FermatBettiCohom (m n : Nat) : Type :=
  TensorProduct ℤ
    (Scheme.analyticCohomologyConstant (FermatScheme_toSpec m n)
      (AddCommGrpCat.of ℤ) n) ℚ

end AxiomMathBackend
end FermatHodgeBridge
