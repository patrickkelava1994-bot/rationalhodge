/-!
HodgeRepresentationAudit.lean

A signature-level audit of the geometric representation gap in this repository.

Run from the rationalhodge Lake project:
  lake env lean HodgeRepresentationAudit.lean

This file intentionally does not claim a new Hodge theorem. It prints the
relevant declarations so Lean exposes which ingredients are assumptions and
which are proved theorems. In particular, it checks the abstract Fermat bridge,
the exact missing Fermat cycle-class identification, and the OMA master reduction.
-/

import FermatFourfoldHodge
import FermatHodgeBridgeCore
import hodge241
import hodge243

/-! ## A. Arithmetic certificates -/
#check FermatFourfoldHodge.IsHodge
#check FermatFourfoldHodge.IsAlgCert
#check FermatFourfoldHodge.fermat_fourfold_hodge_all_m_3_to_18
#check FermatFourfoldHodge.cert_m20_all_8_orbits
#check FermatFourfoldHodge.cert_m22_all_3_orbits
#print axioms FermatFourfoldHodge.fermat_fourfold_hodge_all_m_3_to_18
#print axioms FermatFourfoldHodge.cert_m20_all_8_orbits
#print axioms FermatFourfoldHodge.cert_m22_all_3_orbits

/-! ## B. The cohomology/cycle bridge is an abstract input structure -/
#print FermatHodgeBridge.FermatCohomologyBridge
#check FermatHodgeBridge.FermatCohomologyBridge.HodgeSpace
#check FermatHodgeBridge.FermatCohomologyBridge.AlgCycles
#check FermatHodgeBridge.FermatCohomologyBridge.Eigenspace
#check FermatHodgeBridge.isAlgCert_le_algCycles
#check FermatHodgeBridge.fermat_fourfold_hodge_conjecture_3_to_18
#print axioms FermatHodgeBridge.fermat_fourfold_hodge_conjecture_3_to_18

/-!
Audit interpretation:
`FermatCohomologyBridge` provides abstract submodules named HodgeSpace and
AlgCycles, together with hypotheses relating character eigenspaces to them.
The structure does not itself construct an actual Chow group, Betti cohomology
object, or cycle-class map from Chow to Betti cohomology.
-/


/-! ## C. The exact missing Fermat geometric obligation

If the repository's abstract `AlgCycles` submodule were identified with the
range of a genuine cycle-class map from a rational cycle group, the finite
Fermat theorem would immediately become a statement about actual represented
classes. The following theorem isolates that precise extra hypothesis. -/

section ActualCycleClassObligation
variable {Cohom : Nat → Nat → Type}
  [∀ m n, AddCommGroup (Cohom m n)]
  [∀ m n, Module ℚ (Cohom m n)]

theorem fermat_hodge_classes_represented_if_algCycles_is_cycleClass_range
    (B : FermatHodgeBridge.FermatCohomologyBridge Cohom)
    (m : Nat) (hm3 : 3 ≤ m) (hm18 : m ≤ 18)
    (HodgeClasses : Submodule ℚ (Cohom m 4))
    (hHodgeSpace : HodgeClasses = B.HodgeSpace m 4)
    (CycleGroup : Type) [AddCommGroup CycleGroup] [Module ℚ CycleGroup]
    (cycleClass : CycleGroup →ₗ[ℚ] Cohom m 4)
    (hAlgCycles : B.AlgCycles m 4 = LinearMap.range cycleClass) :
    HodgeClasses ≤ LinearMap.range cycleClass := by
  rw [hHodgeSpace, ← hAlgCycles]
  exact FermatHodgeBridge.fermat_fourfold_hodge_conjecture_3_to_18 B m hm3 hm18

end ActualCycleClassObligation

#check fermat_hodge_classes_represented_if_algCycles_is_cycleClass_range
#print axioms fermat_hodge_classes_represented_if_algCycles_is_cycleClass_range

/-!
The repository also contains `HodgeSchemeBridge.lean`. Its generic
`cycle_class_surjective_of_basis` lemma assumes a linear map, a target basis,
cycle preimages of every basis vector, and proofs of the image equalities.
It proves surjectivity from those data; it does not construct the geometric
cycle-class map or those preimages. See that source module directly.
-/

/-! ## E. The OMA support theorem is a conditional reduction -/
#check OMAHodgeConjectureBridgeAndReductionArchitecture.HasOMAHodgeSupport
#check OMAHodgeConjectureBridgeAndReductionArchitecture.IsOMAHodgeCycle
#check OMAHodgeConjectureBridgeAndReductionArchitecture.oma_hodge_master_reduction_theorem
#print axioms OMAHodgeConjectureBridgeAndReductionArchitecture.oma_hodge_master_reduction_theorem

/-! ## F. Projective algebraic-set layer -/
#check OMADualSurfaceSetAlgebraAndJacobianIndependenceBridge.HSpace
#check OMADualSurfaceSetAlgebraAndJacobianIndependenceBridge.ProjAlg
#check OMADualSurfaceSetAlgebraAndJacobianIndependenceBridge.SmallSupport

/-!
The `hodge243` layer formalizes projective algebraic subsets and a
small-support predicate on the ambient projective coordinate model. It does
not by itself identify all rational Hodge classes with classes of actual
algebraic cycles.
-/
