/-!
HodgeFrontierAokiAudit.lean

Overlay for patrickkelava1994-bot/rationalhodge (main, snapshot 2026-12-28).

Purpose:
* expose the current Shioda/Aoki finite certificate results;
* extend the Aoki d=4 and d=5 standard-element base cases through
  permutation and Galois scaling;
* record the degree-35 sixfold witness without misclassifying it as a
  fourfold certificate;
* isolate, as explicit hypotheses, the actual Chow-to-Betti identification
  still needed to turn abstract AlgCycles into represented cohomology classes.

This file intentionally has no `sorry`, `admit`, `axiom`, or `native_decide`.
It imports the repository's existing proofs; it does not re-prove the source.

Run from the repository root:
  lake env lean HodgeFrontierAokiAudit.lean
-/

import FermatFourfoldHodge
import FermatHodgeBridgeCore

open FermatFourfoldHodge

namespace HodgeFrontierAokiAudit

/-! ## 1. Pin the source declarations this overlay builds on. -/
#check FermatFourfoldHodge.IsHodge
#check FermatFourfoldHodge.IsAlgCert
#check FermatFourfoldHodge.aokiStdOdd
#check FermatFourfoldHodge.aokiStdEven
#check FermatFourfoldHodge.isHodge_aokiStdOdd
#check FermatFourfoldHodge.isHodge_aokiStdEven
#check FermatFourfoldHodge.aoki4_fourfold_family
#check FermatFourfoldHodge.aoki5_fourfold_family
#check FermatFourfoldHodge.fermat_fourfold_hodge_all_m_3_to_18
#check FermatFourfoldHodge.cert_m20_all_8_orbits
#check FermatFourfoldHodge.cert_m22_all_3_orbits
#check FermatFourfoldHodge.aoki_xi35_isHodge_and_hasZST

/-! ## 2. Aoki fourfold standard elements, with the closure operations exposed. -/

theorem aoki_even_standard_is_certified
    {m a : Nat}
    (h4m : 4 ∣ m) (ha0 : 0 < a) (ham : a < m)
    (hndvd : ¬ (m ∣ 4 * a)) :
    IsAlgCert m (aokiStdEven m 4 a) := by
  exact (aoki4_fourfold_family h4m ha0 ham hndvd).2.2

theorem aoki_odd_standard_is_certified
    {m a : Nat}
    (h5m : 5 ∣ m) (ha0 : 0 < a) (ham : a < m)
    (hndvd : ¬ (m ∣ 5 * a)) :
    IsAlgCert m (aokiStdOdd m 5 a) := by
  exact (aoki5_fourfold_family h5m ha0 ham hndvd).2.2

theorem aoki_even_permutation_is_certified
    {m a : Nat} {α : List Nat}
    (h4m : 4 ∣ m) (ha0 : 0 < a) (ham : a < m)
    (hndvd : ¬ (m ∣ 4 * a))
    (hp : α.Perm (aokiStdEven m 4 a)) :
    IsAlgCert m α := by
  exact IsAlgCert.perm hp (aoki_even_standard_is_certified h4m ha0 ham hndvd)

theorem aoki_odd_permutation_is_certified
    {m a : Nat} {α : List Nat}
    (h5m : 5 ∣ m) (ha0 : 0 < a) (ham : a < m)
    (hndvd : ¬ (m ∣ 5 * a))
    (hp : α.Perm (aokiStdOdd m 5 a)) :
    IsAlgCert m α := by
  exact IsAlgCert.perm hp (aoki_odd_standard_is_certified h5m ha0 ham hndvd)

theorem aoki_even_galois_scale_is_certified
    {m a t : Nat}
    (h4m : 4 ∣ m) (ha0 : 0 < a) (ham : a < m)
    (hndvd : ¬ (m ∣ 4 * a))
    (ht0 : 0 < t) (htm : t < m) (ht : Nat.gcd t m = 1) :
    IsAlgCert m ((aokiStdEven m 4 a).map fun x => (t * x) % m) := by
  exact IsAlgCert.scale ht0 htm ht
    (aoki_even_standard_is_certified h4m ha0 ham hndvd)

theorem aoki_odd_galois_scale_is_certified
    {m a t : Nat}
    (h5m : 5 ∣ m) (ha0 : 0 < a) (ham : a < m)
    (hndvd : ¬ (m ∣ 5 * a))
    (ht0 : 0 < t) (htm : t < m) (ht : Nat.gcd t m = 1) :
    IsAlgCert m ((aokiStdOdd m 5 a).map fun x => (t * x) % m) := by
  exact IsAlgCert.scale ht0 htm ht
    (aoki_odd_standard_is_certified h5m ha0 ham hndvd)

/-! ## 3. Generic certificate soundness and vanishing-pair reduction. -/

theorem every_certificate_is_hodge
    {m : Nat} {α : List Nat} (h : IsAlgCert m α) : IsHodge m α :=
  isAlgCert_isHodge h

theorem append_vanishing_pair_iff_certificate
    {m x : Nat} {α : List Nat}
    (hm : 2 ≤ m) (hx0 : 0 < x) (hxm : x < m) :
    IsAlgCert m α ↔ IsAlgCert m (α ++ [x, m - x]) :=
  isAlgCert_lift_vp hm hx0 hxm

/-! ## 4. Existing finite exhaustive fourfold lanes. -/

/-- Every type-(2,2) Shioda character in this finite degree interval has an
    `IsAlgCert` derivation in the repository's certificate calculus. -/
theorem finite_all_fourfold_characters_3_to_18
    (m : Nat) (hm3 : 3 ≤ m) (hm18 : m ≤ 18)
    (α : List Nat) (hlen : α.length = 6) (hh : IsHodge m α) :
    IsAlgCert m α :=
  fermat_fourfold_hodge_all_m_3_to_18 m hm3 hm18 α hlen hh

/-- Repository-supplied exhaustive primitive-orbit certificate lane at degree 20. -/
theorem degree20_all_eight_primitive_orbits_are_certified :=
  cert_m20_all_8_orbits

/-- Repository-supplied exhaustive primitive-orbit certificate lane at degree 22. -/
theorem degree22_all_three_primitive_orbits_are_certified :=
  cert_m22_all_3_orbits


/-! ## 5. The degree-33 exceptional character and its level-66 arithmetic lift.

The following finite identities are the arithmetic core of the level-lifted
argument described in Jumagulov's 2026 preprint. The geometry of the joining
correspondences, Aoki/da Silva cycle constructions, and finite morphism
pushforward/pullback is not supplied by these list identities alone.
-/

def degree33Witness : List Nat := [1, 4, 16, 22, 25, 31]
def degree66Lift : List Nat := [2, 8, 32, 44, 50, 62]
def degree66Delta : List Nat := [1, 65, 25, 41]
def degree66S : List Nat := [2, 8, 32, 41, 50, 65]
def degree66Q : List Nat := [1, 25, 44, 62]
def degree66Beta : List Nat := [2, 32, 65, 33]
def degree66Gamma : List Nat := [8, 41, 50, 33]

theorem degree33_witness_is_hodge : IsHodge 33 degree33Witness := by
  exact checkIsHodge_sound (by decide)

theorem degree66_lift_is_hodge : IsHodge 66 degree66Lift := by
  exact checkIsHodge_sound (by decide)

theorem degree66_delta_is_surface_hodge : IsHodge 66 degree66Delta := by
  exact checkIsHodge_sound (by decide)

theorem degree66_s_is_hodge : IsHodge 66 degree66S := by
  exact checkIsHodge_sound (by decide)

theorem degree66_q_is_surface_hodge : IsHodge 66 degree66Q := by
  exact checkIsHodge_sound (by decide)

theorem degree66_beta_is_surface_hodge : IsHodge 66 degree66Beta := by
  exact checkIsHodge_sound (by decide)

theorem degree66_gamma_is_surface_hodge : IsHodge 66 degree66Gamma := by
  exact checkIsHodge_sound (by decide)

/-- The level-66 lifted character plus two vanishing pairs is the same
    multiset as `S` plus the grade-2 quadruple `Q`. -/
theorem degree33_lift_pair_partition :
    List.Perm (degree66Lift ++ degree66Delta) (degree66S ++ degree66Q) := by
  exact checkPerm_sound (by decide)

/-- The two grade-2 surface characters share the distinguished self-pair 33;
    deleting that pair gives the six-entry character `S` by the glue operation. -/
theorem degree66_s_self_pair_partition :
    List.Perm (degree66S ++ [33, 33]) (degree66Beta ++ degree66Gamma) := by
  exact checkPerm_sound (by decide)

/-- The `S` block is certified in the repository's abstract certificate
    calculus by gluing the two grade-2 surface certificates along 33. -/
theorem degree66_s_is_certificate : IsAlgCert 66 degree66S := by
  have hBeta : IsAlgCert 66 degree66Beta :=
    IsAlgCert.surface (by decide) degree66_beta_is_surface_hodge
  have hGamma : IsAlgCert 66 degree66Gamma :=
    IsAlgCert.surface (by decide) degree66_gamma_is_surface_hodge
  have hGlue : IsAlgCert 66 ([2, 32, 65] ++ [8, 41, 50]) := by
    exact IsAlgCert.glueNonzero (by decide) (by decide) hBeta hGamma
  exact IsAlgCert.perm
    (checkPerm_sound (by decide :
      checkPerm degree66S ([2, 32, 65] ++ [8, 41, 50]) = true)) hGlue

/-- The level-66 lift is certified after adjoining the two vanishing pairs.
    `Q` is a grade-2 surface character, hence a surface certificate. -/
theorem degree66_lift_plus_delta_is_certificate :
    IsAlgCert 66 (degree66Lift ++ degree66Delta) := by
  have hQ : IsAlgCert 66 degree66Q :=
    IsAlgCert.surface (by decide) degree66_q_is_surface_hodge
  have hJoined : IsAlgCert 66 (degree66S ++ degree66Q) :=
    IsAlgCert.joinZero degree66_s_is_certificate hQ
  exact IsAlgCert.perm degree33_lift_pair_partition hJoined

/-- Cancel the two appended complementary pairs, one at a time. -/
theorem degree66_lift_is_certificate : IsAlgCert 66 degree66Lift := by
  have hAfterSecond : IsAlgCert 66 (degree66Lift ++ [1, 65]) := by
    exact IsAlgCert.cancelVP (by decide) (by decide)
      degree66_lift_plus_delta_is_certificate
  exact IsAlgCert.cancelVP (by decide) (by decide) hAfterSecond

/-- **Degree-33 exceptional witness certificate.** The arithmetic character
    at level 33 is certified by lifting it to level 66, constructing the
    certificate there, then applying the existing Fermat-ascent constructor.

    This is a formalization of the finite certificate-calculus route; it is
    not, by itself, the geometric construction of the cycle-class maps and
    correspondences used to justify the constructors in actual cohomology. -/
theorem degree33_exceptional_witness_is_certificate :
    IsAlgCert 33 degree33Witness := by
  have hLift : IsAlgCert 66 (degree33Witness.map (2 * ·)) := by
    simpa [degree33Witness, degree66Lift] using degree66_lift_is_certificate
  exact IsAlgCert.ascent (by decide) (by decide)
    degree33_witness_is_hodge hLift

/-! ## 6. The second degree-33 residual is quasi-decomposable.

The pair `(12,21)` augments this character to two grade-2 quadruples. The
existing `glueNonzero` constructor turns those two surface certificates into
an `IsAlgCert` for the six-entry character. -/

def degree33QuasiRep : List Nat := [1, 4, 15, 23, 26, 30]
def degree33QuasiLeft : List Nat := [1, 23, 30, 12]
def degree33QuasiRight : List Nat := [4, 15, 26, 21]

theorem degree33_quasi_left_is_hodge : IsHodge 33 degree33QuasiLeft := by
  exact checkIsHodge_sound (by decide)

theorem degree33_quasi_right_is_hodge : IsHodge 33 degree33QuasiRight := by
  exact checkIsHodge_sound (by decide)

theorem degree33_quasi_residual_is_certificate : IsAlgCert 33 degree33QuasiRep := by
  have hLeft : IsAlgCert 33 degree33QuasiLeft :=
    IsAlgCert.surface (by decide) degree33_quasi_left_is_hodge
  have hRight : IsAlgCert 33 degree33QuasiRight :=
    IsAlgCert.surface (by decide) degree33_quasi_right_is_hodge
  have hGlue : IsAlgCert 33 ([1, 23, 30] ++ [4, 15, 26]) := by
    exact IsAlgCert.glueNonzero (by decide) (by decide) hLeft hRight
  exact IsAlgCert.perm
    (checkPerm_sound (by decide :
      checkPerm degree33QuasiRep ([1, 23, 30] ++ [4, 15, 26]) = true)) hGlue

/-! ## 7. Degree-35 sixfold witness: state exactly what is proved. -/

/-- The repository's degree-35 witness is an eight-entry (3,3)-character and
    contains a zero-sum triple. This is deliberately not stated as a
    fourfold `IsAlgCert` theorem. -/
theorem degree35_xi35_hodge_and_zero_sum_triple :=
  aoki_xi35_isHodge_and_hasZST

/-! ## 8. The actual cycle-class bridge, stated as a conditional theorem. -/

section ActualCycleClass

variable {Cohom : Nat → Nat → Type}
  [∀ m n, AddCommGroup (Cohom m n)]
  [∀ m n, Module ℚ (Cohom m n)]

/-- If the repository's abstract `HodgeSpace` really is the intended Hodge
    subspace, and its `AlgCycles` really is the range of an actual linear
    Chow-to-Betti cycle-class map, then the finite Fermat theorem gives actual
    cycle-class representation for degrees 3 through 18.

    The two identifications are explicit inputs. This theorem does not
    construct them and must not be presented as an unconditional geometric
    Hodge-conjecture proof. -/
theorem actual_fourfold_hodge_classes_are_cycle_classes_if_identified
    (B : FermatHodgeBridge.FermatCohomologyBridge Cohom)
    (m : Nat) (hm3 : 3 ≤ m) (hm18 : m ≤ 18)
    (HodgeClasses : Submodule ℚ (Cohom m 4))
    (hHodge : HodgeClasses = B.HodgeSpace m 4)
    (CycleGroup : Type) [AddCommGroup CycleGroup] [Module ℚ CycleGroup]
    (cycleClass : CycleGroup →ₗ[ℚ] Cohom m 4)
    (hCycles : B.AlgCycles m 4 = LinearMap.range cycleClass) :
    HodgeClasses ≤ LinearMap.range cycleClass := by
  rw [hHodge, ← hCycles]
  exact FermatHodgeBridge.fermat_fourfold_hodge_conjecture_3_to_18 B m hm3 hm18

/-- The degree-33 exceptional eigenspace is mapped into the actual cycle-class
    range once the abstract `AlgCycles` field is identified with a genuine
    cycle-class range. The `B` structure still carries all its geometric
    obligations as explicit fields. -/
theorem degree33_exceptional_eigenspace_in_cycleClass_range
    (B : FermatHodgeBridge.FermatCohomologyBridge Cohom)
    (CycleGroup : Type) [AddCommGroup CycleGroup] [Module ℚ CycleGroup]
    (cycleClass : CycleGroup →ₗ[ℚ] Cohom 33 4)
    (hCycles : B.AlgCycles 33 4 = LinearMap.range cycleClass) :
    B.Eigenspace 33 4 degree33Witness ≤ LinearMap.range cycleClass := by
  rw [← hCycles]
  simpa [degree33Witness] using
    (FermatHodgeBridge.isAlgCert_le_algCycles B degree33_exceptional_witness_is_certificate)

/-- Same conditional bridge for the quasi-decomposable second degree-33 orbit. -/
theorem degree33_quasi_eigenspace_in_cycleClass_range
    (B : FermatHodgeBridge.FermatCohomologyBridge Cohom)
    (CycleGroup : Type) [AddCommGroup CycleGroup] [Module ℚ CycleGroup]
    (cycleClass : CycleGroup →ₗ[ℚ] Cohom 33 4)
    (hCycles : B.AlgCycles 33 4 = LinearMap.range cycleClass) :
    B.Eigenspace 33 4 degree33QuasiRep ≤ LinearMap.range cycleClass := by
  rw [← hCycles]
  simpa [degree33QuasiRep] using
    (FermatHodgeBridge.isAlgCert_le_algCycles B degree33_quasi_residual_is_certificate)

end ActualCycleClass

/-! ## 9. Axiom audit for the added declarations. -/
#print axioms aoki_even_standard_is_certified
#print axioms aoki_odd_standard_is_certified
#print axioms aoki_even_permutation_is_certified
#print axioms aoki_odd_permutation_is_certified
#print axioms aoki_even_galois_scale_is_certified
#print axioms aoki_odd_galois_scale_is_certified
#print axioms finite_all_fourfold_characters_3_to_18
#print axioms degree33_exceptional_witness_is_certificate
#print axioms degree33_quasi_residual_is_certificate
#print axioms degree33_exceptional_eigenspace_in_cycleClass_range
#print axioms degree33_quasi_eigenspace_in_cycleClass_range
#print axioms actual_fourfold_hodge_classes_are_cycle_classes_if_identified

end HodgeFrontierAokiAudit
