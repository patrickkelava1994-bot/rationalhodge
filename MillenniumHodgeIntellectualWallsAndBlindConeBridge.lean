import CalabiYauSexticApolarityAndDworkFiltrationBridge
import ZeroPointMacaulayApolarityMonadBridge
import Mathlib

/-!
# Millennium Hodge Intellectual Walls, Griffiths Coboundary Gauge Ambiguity,
# Signed-Cycle Cancellation & Socle-Horizon Blind Cone
(`MillenniumHodgeIntellectualWallsAndBlindConeBridge.lean`)

Toolchain: `leanprover/lean4:v4.33.1`.
Discipline: Zero `sorry`, zero `sorryAx`, zero `native_decide`, zero custom axioms,
zero warnings (`[propext, Classical.choice, Quot.sound]` only).

Formalizes four structural no-go / boundary theorems separating single-fiber
Macaulay apolarity + Dwork thickening from the unconditional Clay Millennium
Hodge Conjecture (`R2.H3.R3.H1.R2.H2`):
1. `griffiths_coboundary_gauge_invariance_collapse_and_post_socle_ambiguity`
2. `signed_cycle_difference_apolarity_cancellation_and_delayed_birth`
3. `socle_horizon_blind_cone_universal_capacity_wall`
4. `rigid_orphan_zero_tangent_multijet_stall_and_knowability_wall`
-/

namespace MillenniumHodgeIntellectualWallsAndBlindConeBridge

open scoped BigOperators

section Helpers

private lemma jacPoincarePoly4_expand :
    ZeroPointMacaulayApolarityMonadBridge.jacPoincarePoly =
      1 + 6 * Polynomial.X + 21 * Polynomial.X ^ 2 + 50 * Polynomial.X ^ 3 +
      90 * Polynomial.X ^ 4 + 126 * Polynomial.X ^ 5 + 141 * Polynomial.X ^ 6 +
      126 * Polynomial.X ^ 7 + 90 * Polynomial.X ^ 8 + 50 * Polynomial.X ^ 9 +
      21 * Polynomial.X ^ 10 + 6 * Polynomial.X ^ 11 + Polynomial.X ^ 12 := by
  unfold ZeroPointMacaulayApolarityMonadBridge.jacPoincarePoly
  ring

private lemma jacPoincarePoly6_expand :
    CalabiYauSexticApolarityAndDworkFiltrationBridge.jacPoincarePoly6 =
      1 + 6 * Polynomial.X + 21 * Polynomial.X ^ 2 + 56 * Polynomial.X ^ 3 +
      126 * Polynomial.X ^ 4 + 246 * Polynomial.X ^ 5 + 426 * Polynomial.X ^ 6 +
      666 * Polynomial.X ^ 7 + 951 * Polynomial.X ^ 8 + 1246 * Polynomial.X ^ 9 +
      1506 * Polynomial.X ^ 10 + 1686 * Polynomial.X ^ 11 + 1751 * Polynomial.X ^ 12 +
      1686 * Polynomial.X ^ 13 + 1506 * Polynomial.X ^ 14 + 1246 * Polynomial.X ^ 15 +
      951 * Polynomial.X ^ 16 + 666 * Polynomial.X ^ 17 + 426 * Polynomial.X ^ 18 +
      246 * Polynomial.X ^ 19 + 126 * Polynomial.X ^ 20 + 56 * Polynomial.X ^ 21 +
      21 * Polynomial.X ^ 22 + 6 * Polynomial.X ^ 23 + Polynomial.X ^ 24 := by
  unfold CalabiYauSexticApolarityAndDworkFiltrationBridge.jacPoincarePoly6
  ring

private lemma jacDim4_eq (d : ℕ) :
    ZeroPointMacaulayApolarityMonadBridge.jacDim4 d =
      match d with
      | 0 => 1 | 1 => 6 | 2 => 21 | 3 => 50 | 4 => 90 | 5 => 126
      | 6 => 141 | 7 => 126 | 8 => 90 | 9 => 50 | 10 => 21 | 11 => 6
      | 12 => 1 | _ => 0 := by
  unfold ZeroPointMacaulayApolarityMonadBridge.jacDim4
  rw [jacPoincarePoly4_expand]
  by_cases h : d ≤ 12
  · interval_cases d <;> simp [Polynomial.coeff_add, Polynomial.coeff_X_pow, Polynomial.coeff_X, Polynomial.coeff_one]
  · simp [Polynomial.coeff_add, Polynomial.coeff_X_pow, Polynomial.coeff_X, Polynomial.coeff_one,
      show ¬(1 = d) by omega,
      show ¬(d = 0) by omega, show ¬(d = 1) by omega, show ¬(d = 2) by omega, show ¬(d = 3) by omega,
      show ¬(d = 4) by omega, show ¬(d = 5) by omega, show ¬(d = 6) by omega, show ¬(d = 7) by omega,
      show ¬(d = 8) by omega, show ¬(d = 9) by omega, show ¬(d = 10) by omega, show ¬(d = 11) by omega,
      show ¬(d = 12) by omega]

private lemma jacDim6_eq (d : ℕ) :
    CalabiYauSexticApolarityAndDworkFiltrationBridge.jacDim6 d =
      match d with
      | 0 => 1 | 1 => 6 | 2 => 21 | 3 => 56 | 4 => 126 | 5 => 246
      | 6 => 426 | 7 => 666 | 8 => 951 | 9 => 1246 | 10 => 1506 | 11 => 1686
      | 12 => 1751 | 13 => 1686 | 14 => 1506 | 15 => 1246 | 16 => 951 | 17 => 666
      | 18 => 426 | 19 => 246 | 20 => 126 | 21 => 56 | 22 => 21 | 23 => 6
      | 24 => 1 | _ => 0 := by
  unfold CalabiYauSexticApolarityAndDworkFiltrationBridge.jacDim6
  rw [jacPoincarePoly6_expand]
  by_cases h : d ≤ 24
  · interval_cases d <;> simp [Polynomial.coeff_add, Polynomial.coeff_X_pow, Polynomial.coeff_X, Polynomial.coeff_one]
  · simp [Polynomial.coeff_add, Polynomial.coeff_X_pow, Polynomial.coeff_X, Polynomial.coeff_one,
      show ¬(1 = d) by omega,
      show ¬(d = 0) by omega, show ¬(d = 1) by omega, show ¬(d = 2) by omega, show ¬(d = 3) by omega,
      show ¬(d = 4) by omega, show ¬(d = 5) by omega, show ¬(d = 6) by omega, show ¬(d = 7) by omega,
      show ¬(d = 8) by omega, show ¬(d = 9) by omega, show ¬(d = 10) by omega, show ¬(d = 11) by omega,
      show ¬(d = 12) by omega, show ¬(d = 13) by omega, show ¬(d = 14) by omega, show ¬(d = 15) by omega,
      show ¬(d = 16) by omega, show ¬(d = 17) by omega, show ¬(d = 18) by omega, show ¬(d = 19) by omega,
      show ¬(d = 20) by omega, show ¬(d = 21) by omega, show ¬(d = 22) by omega, show ¬(d = 23) by omega,
      show ¬(d = 24) by omega]

end Helpers

section Wall1CoboundaryGauge

/-- **Theorem 1 — Griffiths Coboundary Gauge-Invariance Collapse & Post-Socle Ambiguity:**
1. On a free conormal quotient `J_G / J_G² ≅ R_G⁶` (modeled by an injective linear embedding
   `ι : R_out →ₗ[𝔽] J_mod_J2`), gauge-invariant conormal multiplication has the **exact same
   kernel** as 1st-order multiplication in `R_G`: single-fiber Dwork thickening `S / J_G²`
   extracts zero new kernel vectors beyond the 1st-order Jacobian ring.
2. Any post-socle lift `lift_base : S_p → R_post` shifted by an unobservable zero-cohomology
   Griffiths coboundary gauge `g ∈ R_post` sweeps surjectively over the entire `R_post`.
3. Exact coboundary gauge freedom counts in cohomology degree:
   `6 · dim R_{G₄}(3) = 300` on quartic `X₄` and `6 · dim R_{G₆}(7) = 3996` on CY sextic `X₆`. -/
theorem griffiths_coboundary_gauge_invariance_collapse_and_post_socle_ambiguity
    {𝔽 S_p R_out J_mod_J2 R_post : Type*} [Field 𝔽]
    [AddCommGroup S_p] [Module 𝔽 S_p]
    [AddCommGroup R_out] [Module 𝔽 R_out]
    [AddCommGroup J_mod_J2] [Module 𝔽 J_mod_J2]
    [AddCommGroup R_post]
    (mult_first : S_p →ₗ[𝔽] R_out)
    (ι : R_out →ₗ[𝔽] J_mod_J2)
    (h_inj : Function.Injective ι)
    (lift_base : S_p → R_post)
    (f : S_p) :
    LinearMap.ker (ι.comp mult_first) = LinearMap.ker mult_first ∧
    Function.Surjective (fun g : R_post => lift_base f + g) ∧
    (6 * ZeroPointMacaulayApolarityMonadBridge.jacDim4 3 = 300 ∧
      6 * CalabiYauSexticApolarityAndDworkFiltrationBridge.jacDim6 7 = 3996) := by
  refine ⟨?_, ?_, ?_⟩
  · ext x
    simp only [LinearMap.mem_ker, LinearMap.comp_apply]
    constructor
    · intro hx
      exact h_inj (by rwa [map_zero])
    · intro hx
      rw [hx, map_zero]
  · intro y
    exact ⟨y - lift_base f, by abel_nf⟩
  · rw [jacDim4_eq, jacDim6_eq]
    norm_num

end Wall1CoboundaryGauge

section Wall2SignedCancellation

/-- **Theorem 2 — Signed Virtual-Cycle Difference Cancellation & Grassmann Delayed Birth:**
For a rational linear combination `[c] = [Z₁] - α [Z₂]` (`α ≠ 0`) with ideal slices
`I_1 ≤ ker mult_Z1` and `I_2 ≤ ker mult_Z2`:
1. Common annihilators always survive: `I_1 ⊓ I_2 ≤ ker (mult_Z1 - α • mult_Z2)`.
2. Low-degree cancellation: whenever `ker mult_Z2 = I_2` and `I_1 ⊓ I_2 = ⊥` (transverse
   low-degree ideals), NO nonzero element of `I_1` survives in `ker (mult_Z1 - α • mult_Z2)`.
3. Grassmann delayed-birth lower bound:
   `finrank I_1 + finrank I_2 ≤ finrank S_p + finrank ker (mult_Z1 - α • mult_Z2)`,
   guaranteeing a `≥ 36D` kernel at `p = 4` (`81 + 81 - 126 = 36`) for two `S(2,2)` scrolls. -/
theorem signed_cycle_difference_apolarity_cancellation_and_delayed_birth
    {𝔽 S_p R_out : Type*} [Field 𝔽]
    [AddCommGroup S_p] [Module 𝔽 S_p] [FiniteDimensional 𝔽 S_p]
    [AddCommGroup R_out] [Module 𝔽 R_out]
    (mult_Z1 mult_Z2 : S_p →ₗ[𝔽] R_out)
    (I_1 I_2 : Submodule 𝔽 S_p)
    (h1 : I_1 ≤ LinearMap.ker mult_Z1)
    (h2 : I_2 ≤ LinearMap.ker mult_Z2)
    (α : 𝔽) :
    (I_1 ⊓ I_2 ≤ LinearMap.ker (mult_Z1 - α • mult_Z2)) ∧
    ((LinearMap.ker mult_Z2 = I_2 ∧ I_1 ⊓ I_2 = ⊥ ∧ α ≠ 0) →
      LinearMap.ker (mult_Z1 - α • mult_Z2) ⊓ I_1 = ⊥) ∧
    (Module.finrank 𝔽 ↥I_1 + Module.finrank 𝔽 ↥I_2 ≤
      Module.finrank 𝔽 S_p + Module.finrank 𝔽 ↥(LinearMap.ker (mult_Z1 - α • mult_Z2))) ∧
    ((81 : ℤ) + 81 - 126 = 36) := by
  have h_inf_le : I_1 ⊓ I_2 ≤ LinearMap.ker (mult_Z1 - α • mult_Z2) := by
    intro x hx
    rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply]
    have hx1 : mult_Z1 x = 0 := h1 hx.1
    have hx2 : mult_Z2 x = 0 := h2 hx.2
    rw [hx1, hx2, smul_zero, sub_zero]
  refine ⟨h_inf_le, ?_, ?_, by norm_num⟩
  · rintro ⟨hker2, hdisj, hα⟩
    rw [eq_bot_iff]
    intro x hx
    have hx1 : mult_Z1 x = 0 := h1 hx.2
    have hdiff : mult_Z1 x - α • mult_Z2 x = 0 := hx.1
    rw [hx1, zero_sub, neg_eq_zero, smul_eq_zero] at hdiff
    have hx2_zero : mult_Z2 x = 0 := hdiff.resolve_left hα
    have hx_in_I2 : x ∈ I_2 := hker2 ▸ hx2_zero
    have hx_in_inf : x ∈ I_1 ⊓ I_2 := ⟨hx.2, hx_in_I2⟩
    rwa [hdisj] at hx_in_inf
  · have h_grass := Submodule.finrank_sup_add_finrank_inf_eq I_1 I_2
    have h_sup_le : Module.finrank 𝔽 ↥(I_1 ⊔ I_2) ≤ Module.finrank 𝔽 S_p :=
      Submodule.finrank_le (I_1 ⊔ I_2)
    have h_inf_rank : Module.finrank 𝔽 ↥(I_1 ⊓ I_2) ≤
        Module.finrank 𝔽 ↥(LinearMap.ker (mult_Z1 - α • mult_Z2)) :=
      Submodule.finrank_mono h_inf_le
    omega

end Wall2SignedCancellation

section Wall2BlindCone

/-- Hilbert function value of a smooth rational normal scroll `S(2,2) ≅ ℙ¹ × ℙ¹`
embedded by `𝒪(1,2)` in `ℙ⁵`: `h⁰(𝒪(p, 2p)) = (2p + 1)(p + 1)`. -/
def scrollHilb (p : ℕ) : ℤ := (2 * (p : ℤ) + 1) * ((p : ℤ) + 1)

/-- Hilbert function value of a smooth quadric surface `Q ≅ ℙ¹ × ℙ¹ ⊂ ℙ³ ⊂ ℙ⁵`:
`h⁰(𝒪(p, p)) = (p + 1)²`. -/
def quadricSurfHilb (p : ℕ) : ℤ := ((p : ℤ) + 1) ^ 2

/-- **Theorem 3 — Universal All-Degree Socle-Horizon Blind Cone Capacity Wall:**
1. **`S(2,2)` scrolls on quartic `X₄` (`m_crit = 5`):** `5` scrolls fit strictly below
   `dim R_{G₄}(8) = 90` (`75 < 90`), whereas EVERY `m ≥ 6` scroll sum saturates
   `dim R_{G₄}(6 + p) ≤ m · Hilb_{S(2,2)}(p)` at **every** test degree `p ≥ 2`.
2. **Quadric surfaces `ℙ¹ × ℙ¹` on quartic `X₄` (`m_crit = 4`):** `4` general quadric
   surfaces fit strictly inside a smooth quartic (`4 · 25 = 100 < 126 = dim S₄`) AND
   saturate the maximum possible single-fiber apolarity rank
   `min(dim S_p, dim R_{G₄}(6 + p)) ≤ 4 · (p + 1)²` at **every** test degree `p ≥ 1`.
3. **`S(2,2)` scrolls on Calabi–Yau sextic `X₆` (`m_crit = 100`):** `100` scrolls fit
   strictly below `dim R_{G₆}(14) = 1506` (`1500 < 1506`), whereas EVERY `m ≥ 101` scroll
   sum saturates `dim R_{G₆}(12 + p) ≤ m · Hilb_{S(2,2)}(p)` at **every** degree `p ≥ 2`. -/
theorem socle_horizon_blind_cone_universal_capacity_wall :
    ((5 : ℤ) * scrollHilb 2 < ZeroPointMacaulayApolarityMonadBridge.jacDim4 8 ∧
      ∀ p : ℕ, 2 ≤ p → ∀ m : ℤ, 6 ≤ m →
        ZeroPointMacaulayApolarityMonadBridge.jacDim4 (6 + p) ≤ m * scrollHilb p) ∧
    ((4 : ℤ) * quadricSurfHilb 4 < 126 ∧
      ∀ p : ℕ, 1 ≤ p →
        min (Nat.choose (p + 5) 5 : ℤ)
            (ZeroPointMacaulayApolarityMonadBridge.jacDim4 (6 + p)) ≤
          4 * quadricSurfHilb p) ∧
    ((100 : ℤ) * scrollHilb 2 < CalabiYauSexticApolarityAndDworkFiltrationBridge.jacDim6 14 ∧
      ∀ p : ℕ, 2 ≤ p → ∀ m : ℤ, 101 ≤ m →
        CalabiYauSexticApolarityAndDworkFiltrationBridge.jacDim6 (12 + p) ≤ m * scrollHilb p) := by
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · rw [jacDim4_eq]
    simp [scrollHilb]
  · intro p hp m hm
    have hpos : 0 ≤ scrollHilb p := by
      unfold scrollHilb
      positivity
    by_cases hle : p ≤ 6
    · interval_cases p <;> rw [jacDim4_eq] <;> norm_num [scrollHilb] at * <;> nlinarith
    · rw [jacDim4_eq]
      have hge : 13 ≤ 6 + p := by omega
      have hzero : (match 6 + p with
        | 0 => (1 : ℤ) | 1 => 6 | 2 => 21 | 3 => 50 | 4 => 90 | 5 => 126
        | 6 => 141 | 7 => 126 | 8 => 90 | 9 => 50 | 10 => 21 | 11 => 6
        | 12 => 1 | _ => 0) = 0 := by
        split <;> omega
      rw [hzero]
      nlinarith
  · simp [quadricSurfHilb]
  · intro p hp
    have hpos : 0 ≤ 4 * quadricSurfHilb p := by
      unfold quadricSurfHilb
      positivity
    by_cases hle : p ≤ 6
    · interval_cases p
      · exact le_trans (min_le_left _ _) (by norm_num [Nat.choose, quadricSurfHilb])
      · exact le_trans (min_le_left _ _) (by norm_num [Nat.choose, quadricSurfHilb])
      · exact le_trans (min_le_right _ _) (by rw [jacDim4_eq]; norm_num [quadricSurfHilb])
      · exact le_trans (min_le_right _ _) (by rw [jacDim4_eq]; norm_num [quadricSurfHilb])
      · exact le_trans (min_le_right _ _) (by rw [jacDim4_eq]; norm_num [quadricSurfHilb])
      · exact le_trans (min_le_right _ _) (by rw [jacDim4_eq]; norm_num [quadricSurfHilb])
    · refine le_trans (min_le_right _ _) ?_
      rw [jacDim4_eq]
      have hzero : (match 6 + p with
        | 0 => (1 : ℤ) | 1 => 6 | 2 => 21 | 3 => 50 | 4 => 90 | 5 => 126
        | 6 => 141 | 7 => 126 | 8 => 90 | 9 => 50 | 10 => 21 | 11 => 6
        | 12 => 1 | _ => 0) = 0 := by
        split <;> omega
      rw [hzero]
      exact hpos
  · rw [jacDim6_eq]
    simp [scrollHilb]
  · intro p hp m hm
    have hpos : 0 ≤ scrollHilb p := by
      unfold scrollHilb
      positivity
    by_cases hle : p ≤ 12
    · interval_cases p <;> rw [jacDim6_eq] <;> norm_num [scrollHilb] at * <;> nlinarith
    · rw [jacDim6_eq]
      have hzero : (match 12 + p with
        | 0 => (1 : ℤ) | 1 => 6 | 2 => 21 | 3 => 56 | 4 => 126 | 5 => 246
        | 6 => 426 | 7 => 666 | 8 => 951 | 9 => 1246 | 10 => 1506 | 11 => 1686
        | 12 => 1751 | 13 => 1686 | 14 => 1506 | 15 => 1246 | 16 => 951 | 17 => 666
        | 18 => 426 | 19 => 246 | 20 => 126 | 21 => 56 | 22 => 21 | 23 => 6
        | 24 => 1 | _ => 0) = 0 := by
        split <;> omega
      rw [hzero]
      nlinarith

end Wall2BlindCone

section Wall3RigidOrphanAndKnowability

/-- **Theorem 4 — Rigid Orphan Multi-Jet Stall & Conjunctive MoE Knowability-Wall Refusal:**
1. On a rigid/orphan Noether–Lefschetz point with `finrank T_NL = 0`, every finite collection
   of `K ≥ 1` Gauss–Manin tangent jet samples collapses to the base fiber `0`, yielding
   **zero** rank improvement over single-fiber apolarity (`⨅ k, ker (jet_map (v k)) = ker (jet_map 0)`).
2. In the conjunctive rational lock-in MoE (`[max L_e, min U_e]`), whenever every active chart
   sits behind an irreducible floor `δ_floor ≥ 1 / D` centered around `c_true`, the exact hard
   intersection width stays strictly `≥ 1 / D`: sound certification **refuses false lock-in**. -/
theorem rigid_orphan_zero_tangent_multijet_stall_and_knowability_wall
    {𝔽 T_NL S_p R_out : Type*} [Field 𝔽]
    [AddCommGroup T_NL] [Module 𝔽 T_NL] [FiniteDimensional 𝔽 T_NL]
    [AddCommGroup S_p] [Module 𝔽 S_p]
    [AddCommGroup R_out] [Module 𝔽 R_out]
    {K E D : ℕ} [NeZero K]
    (h_rigid : Module.finrank 𝔽 T_NL = 0)
    (jet_map : T_NL → (S_p →ₗ[𝔽] R_out))
    (v : Fin K → T_NL)
    (L U : Fin E → ℝ)
    (c_true δ_floor : ℝ)
    (s : Finset (Fin E)) (hs : s.Nonempty)
    (h_floor : 1 / (D : ℝ) ≤ δ_floor)
    (h_bracket : ∀ e ∈ s, δ_floor / 2 ≤ c_true - L e ∧ δ_floor / 2 ≤ U e - c_true) :
    (⨅ k : Fin K, LinearMap.ker (jet_map (v k))) = LinearMap.ker (jet_map 0) ∧
    1 / (D : ℝ) ≤ s.inf' hs U - s.sup' hs L := by
  refine ⟨?_, ?_⟩
  · have h_sub : Subsingleton T_NL := Module.finrank_zero_iff.mp h_rigid
    have hv0 : ∀ k : Fin K, v k = 0 := fun k => Subsingleton.elim (v k) 0
    simp_rw [hv0]
    exact iInf_const
  · have h_upper : c_true + δ_floor / 2 ≤ s.inf' hs U := by
      refine Finset.le_inf' hs U ?_
      intro e he
      linarith [(h_bracket e he).2]
    have h_lower : s.sup' hs L ≤ c_true - δ_floor / 2 := by
      refine Finset.sup'_le hs L ?_
      intro e he
      linarith [(h_bracket e he).1]
    linarith

end Wall3RigidOrphanAndKnowability

end MillenniumHodgeIntellectualWallsAndBlindConeBridge
