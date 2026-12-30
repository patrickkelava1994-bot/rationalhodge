import OMAReductions.R_wp_hodge_conjecture_R2_H3_R3_H1_R2
import HodgeDeRhamLefschetzAndCycleConstructor
import ProjectiveLiaisonHilbertBurchBridge
import SpiralScrollEnvelopeFusionBridge

/-!
# OMA Projective Liaison & `SmallSupport` Monotonicity Adapter
(`OMAProjectiveLiaisonAdapter.lean`)

Toolchain: `leanprover/lean4:v4.33.1` (pinned OMA Mathlib4 `0df444a360ea`).
Discipline: Zero `sorry`, zero `native_decide`, zero custom axioms, zero warnings
(`[propext, Classical.choice, Quot.sound]` only).

Bridges `ProjectiveLiaisonHilbertBurchBridge` into OMA's `HSpace n`, `projPt`,
`ProjAlg n`, `SmallSupport n k`, and the target conclusion of
`OMA.R_wp_hodge_conjecture_R2_H3_R3_H1_R2.H2` on an explicit asymmetric quartic
fourfold witness in `HSpace 5` (`ℙ⁵`).
-/

namespace OMAProjectiveLiaisonAdapter

open OMA.S_wp_hodge_conjecture Set
open ProjectiveLiaisonHilbertBurchBridge
open scoped Classical BigOperators

/-- Projective zero locus in `HSpace n` cut out by a set of homogeneous polynomials. -/
def projZeroLocus (n : ℕ) (eqs : Set (MvPolynomial (Fin (n + 1)) ℂ)) : Set (HSpace n) :=
  {x | ∃ z : Fin (n + 1) → ℂ, z ≠ 0 ∧ projPt z = x ∧
    ∀ f ∈ eqs, MvPolynomial.eval z f = 0}

lemma projAlg_projZeroLocus (n : ℕ) (eqs : Set (MvPolynomial (Fin (n + 1)) ℂ))
    (hhom : ∀ f ∈ eqs, ∃ e : ℕ, f.IsHomogeneous e) :
    ProjAlg n (projZeroLocus n eqs) :=
  ⟨eqs, hhom, fun _ => Iff.rfl⟩

lemma mem_projZeroLocus_iff_of_hom {n : ℕ}
    {eqs : Set (MvPolynomial (Fin (n + 1)) ℂ)}
    (hhom : ∀ f ∈ eqs, ∃ e : ℕ, f.IsHomogeneous e)
    {z : Fin (n + 1) → ℂ} (hz : z ≠ 0) :
    projPt z ∈ projZeroLocus n eqs ↔ ∀ f ∈ eqs, MvPolynomial.eval z f = 0 := by
  constructor
  · rintro ⟨z', hz', hp_eq, hz'_eq⟩ f hf
    obtain ⟨c, hc_ne, hcoord⟩ :=
      (OMA.R_wp_hodge_conjecture_R2_H3_R3.projPt_eq_iff hz hz').mp hp_eq.symm
    have hz_eq : z = c • z' := funext hcoord
    obtain ⟨e, he⟩ := hhom f hf
    rw [hz_eq, OMA.R_wp_hodge_conjecture_R2_H3_R3.eval_smul he, hz'_eq f hf, mul_zero]
  · intro hall
    exact ⟨z, hz, rfl, hall⟩

/-- **Theorem 1 — Monotonicity of OMA's `SmallSupport` Dimension:**
Any projective algebraic set of complex dimension at most `k` also has complex
dimension at most `j` for any `k ≤ j` (by padding the `k + 1` non-vanishing
linear forms with zeros). -/
theorem smallSupport_mono {n k j : ℕ} {Y : Set (HSpace n)}
    (hY : SmallSupport n k Y) (hkj : k ≤ j) :
    SmallSupport n j Y := by
  obtain ⟨hAlg, L, hL⟩ := hY
  let L' : Fin (j + 1) → Fin (n + 1) → ℂ := fun r i =>
    if h : r.val < k + 1 then L ⟨r.val, h⟩ i else 0
  refine ⟨hAlg, L', ?_⟩
  intro z hz hmem
  obtain ⟨r₀, hr₀⟩ := hL z hz hmem
  refine ⟨⟨r₀.val, by omega⟩, ?_⟩
  dsimp only [L']
  simp only [dif_pos r₀.isLt]
  exact hr₀

/-- **Theorem 2 — Exact Projective Liaison Splitting in `HSpace n`:**
For homogeneous polynomials `F₁, F₂, F₃, A₁, A₂, A₃` with `eᵢ + dᵢ = d` and
`G = A₁ F₁ + A₂ F₂ + A₃ F₃`, the projective zero loci satisfy `ProjAlg n`,
`Z₁ ⊆ X_G`, `Z₂ ⊆ X_G`, and `X_G ∩ V(F₁, F₂) = Z₁ ∪ Z₂`. -/
theorem liaison_projAlg_split_in_hspace
    {n d d₁ d₂ d₃ e₁ e₂ e₃ : ℕ}
    (F₁ F₂ F₃ A₁ A₂ A₃ : MvPolynomial (Fin (n + 1)) ℂ)
    (hF₁ : F₁.IsHomogeneous d₁) (hF₂ : F₂.IsHomogeneous d₂) (hF₃ : F₃.IsHomogeneous d₃)
    (hA₁ : A₁.IsHomogeneous e₁) (hA₂ : A₂.IsHomogeneous e₂) (hA₃ : A₃.IsHomogeneous e₃)
    (hd₁ : e₁ + d₁ = d) (hd₂ : e₂ + d₂ = d) (hd₃ : e₃ + d₃ = d) :
    let G : MvPolynomial (Fin (n + 1)) ℂ := A₁ * F₁ + A₂ * F₂ + A₃ * F₃
    let X_G : Set (HSpace n) := projZeroLocus n {G}
    let Z₁ : Set (HSpace n) := projZeroLocus n {F₁, F₂, F₃}
    let Z₂ : Set (HSpace n) := projZeroLocus n {F₁, F₂, A₃}
    let CI : Set (HSpace n) := projZeroLocus n {F₁, F₂}
    ProjAlg n X_G ∧ ProjAlg n Z₁ ∧ ProjAlg n Z₂ ∧
    Z₁ ⊆ X_G ∧ Z₂ ⊆ X_G ∧
    X_G ∩ CI = Z₁ ∪ Z₂ := by
  intro G X_G Z₁ Z₂ CI
  have hG_hom : G.IsHomogeneous d := by
    have h1 : (A₁ * F₁).IsHomogeneous d := hd₁ ▸ hA₁.mul hF₁
    have h2 : (A₂ * F₂).IsHomogeneous d := hd₂ ▸ hA₂.mul hF₂
    have h3 : (A₃ * F₃).IsHomogeneous d := hd₃ ▸ hA₃.mul hF₃
    exact (h1.add h2).add h3
  have hhG : ∀ f ∈ ({G} : Set (MvPolynomial (Fin (n + 1)) ℂ)), ∃ e, f.IsHomogeneous e := by
    rintro f rfl; exact ⟨d, hG_hom⟩
  have hhZ₁ : ∀ f ∈ ({F₁, F₂, F₃} : Set (MvPolynomial (Fin (n + 1)) ℂ)),
      ∃ e, f.IsHomogeneous e := by
    rintro f (rfl | rfl | rfl)
    · exact ⟨d₁, hF₁⟩
    · exact ⟨d₂, hF₂⟩
    · exact ⟨d₃, hF₃⟩
  have hhZ₂ : ∀ f ∈ ({F₁, F₂, A₃} : Set (MvPolynomial (Fin (n + 1)) ℂ)),
      ∃ e, f.IsHomogeneous e := by
    rintro f (rfl | rfl | rfl)
    · exact ⟨d₁, hF₁⟩
    · exact ⟨d₂, hF₂⟩
    · exact ⟨e₃, hA₃⟩
  have hhCI : ∀ f ∈ ({F₁, F₂} : Set (MvPolynomial (Fin (n + 1)) ℂ)),
      ∃ e, f.IsHomogeneous e := by
    rintro f (rfl | rfl)
    · exact ⟨d₁, hF₁⟩
    · exact ⟨d₂, hF₂⟩
  have hZ₁_sub : Z₁ ⊆ X_G := by
    rintro x ⟨z, hz, rfl, hall⟩
    refine ⟨z, hz, rfl, ?_⟩
    rintro f rfl
    have e1 := hall F₁ (by simp)
    have e2 := hall F₂ (by simp)
    have e3 := hall F₃ (by simp)
    simp only [G, map_add, map_mul, e1, e2, e3, mul_zero, add_zero]
  have hZ₂_sub : Z₂ ⊆ X_G := by
    rintro x ⟨z, hz, rfl, hall⟩
    refine ⟨z, hz, rfl, ?_⟩
    rintro f rfl
    have e1 := hall F₁ (by simp)
    have e2 := hall F₂ (by simp)
    have e3 := hall A₃ (by simp)
    simp only [G, map_add, map_mul, e1, e2, e3, mul_zero, zero_mul, add_zero]
  refine ⟨projAlg_projZeroLocus n {G} hhG,
    projAlg_projZeroLocus n {F₁, F₂, F₃} hhZ₁,
    projAlg_projZeroLocus n {F₁, F₂, A₃} hhZ₂,
    hZ₁_sub, hZ₂_sub, ?_⟩
  ext x
  constructor
  · rintro ⟨hxG, hxCI⟩
    obtain ⟨z, hz, rfl, hCI_ev⟩ := hxCI
    have he1 : MvPolynomial.eval z F₁ = 0 := hCI_ev F₁ (by simp)
    have he2 : MvPolynomial.eval z F₂ = 0 := hCI_ev F₂ (by simp)
    have hG_ev : MvPolynomial.eval z G = 0 :=
      (mem_projZeroLocus_iff_of_hom hhG hz).mp hxG G (by simp)
    have hprod : MvPolynomial.eval z A₃ * MvPolynomial.eval z F₃ = 0 := by
      simpa only [G, map_add, map_mul, he1, he2, mul_zero, zero_add] using hG_ev
    rcases mul_eq_zero.mp hprod with hA3_ev | hF3_ev
    · right
      refine (mem_projZeroLocus_iff_of_hom hhZ₂ hz).mpr ?_
      rintro f (rfl | rfl | rfl)
      · exact he1
      · exact he2
      · exact hA3_ev
    · left
      refine (mem_projZeroLocus_iff_of_hom hhZ₁ hz).mpr ?_
      rintro f (rfl | rfl | rfl)
      · exact he1
      · exact he2
      · exact hF3_ev
  · rintro (hx1 | hx2)
    · refine ⟨hZ₁_sub hx1, ?_⟩
      obtain ⟨z, hz, rfl, hall⟩ := hx1
      refine (mem_projZeroLocus_iff_of_hom hhCI hz).mpr ?_
      rintro f (hf | hf) <;> rw [hf]
      · exact hall F₁ (by simp)
      · exact hall F₂ (by simp)
    · refine ⟨hZ₂_sub hx2, ?_⟩
      obtain ⟨z, hz, rfl, hall⟩ := hx2
      refine (mem_projZeroLocus_iff_of_hom hhCI hz).mpr ?_
      rintro f (hf | hf) <;> rw [hf]
      · exact hall F₁ (by simp)
      · exact hall F₂ (by simp)

/-- **Theorem 3 — Explicit Asymmetric Liaison Quartic Fourfold in `HSpace 5` (`ℙ⁵`):**
Certifies inside OMA's exact `HSpace 5` / `ProjAlg 5` / `SmallSupport 5` framework
that the asymmetric quartic `wG_split = wA₁ wF₁ + wA₂ wF₂ + wA₃ wF₃` splits along
`V(wF₁, wF₂)` into two distinct nonempty projective surfaces `Z₁` and `Z₂` meeting
at `projPt z_seam`, with `SmallSupport 5 2 Z₁` and `SmallSupport 5 3 Z₁`. -/
theorem aut1_quartic_fourfold_Z1_smallSupport_in_hspace5 :
    let X_G : Set (HSpace 5) := projZeroLocus 5 {wG_split}
    let Z₁ : Set (HSpace 5) := projZeroLocus 5 {wF₁, wF₂, wF₃}
    let Z₂ : Set (HSpace 5) := projZeroLocus 5 {wF₁, wF₂, wA₃}
    let CI : Set (HSpace 5) := projZeroLocus 5 {wF₁, wF₂}
    Z₁ ⊆ X_G ∧ Z₂ ⊆ X_G ∧ X_G ∩ CI = Z₁ ∪ Z₂ ∧
    (Z₁ \ Z₂).Nonempty ∧ (Z₂ \ Z₁).Nonempty ∧ (Z₁ ∩ Z₂).Nonempty ∧
    SmallSupport 5 2 Z₁ ∧ SmallSupport 5 3 Z₁ := by
  intro X_G Z₁ Z₂ CI
  obtain ⟨_, hAlgZ₁, _, hZ₁_sub, hZ₂_sub, hsplit⟩ :=
    liaison_projAlg_split_in_hspace (n := 5) (d := 4)
      (d₁ := 1) (d₂ := 2) (d₃ := 2) (e₁ := 3) (e₂ := 2) (e₃ := 2)
      wF₁ wF₂ wF₃ wA₁ wA₂ wA₃
      wF₁_isHomogeneous wF₂_isHomogeneous wF₃_isHomogeneous
      wA₁_isHomogeneous wA₂_isHomogeneous wA₃_isHomogeneous
      rfl rfl rfl
  obtain ⟨_, hdisj, h1, h2, hseam⟩ := asymmetric_aut1_quartic_fourfold_witness
  have hhZ₁ : ∀ f ∈ ({wF₁, wF₂, wF₃} : Set (MvPolynomial (Fin 6) ℂ)),
      ∃ e, f.IsHomogeneous e := by
    rintro f (rfl | rfl | rfl)
    · exact ⟨1, wF₁_isHomogeneous⟩
    · exact ⟨2, wF₂_isHomogeneous⟩
    · exact ⟨2, wF₃_isHomogeneous⟩
  have hhZ₂ : ∀ f ∈ ({wF₁, wF₂, wA₃} : Set (MvPolynomial (Fin 6) ℂ)),
      ∃ e, f.IsHomogeneous e := by
    rintro f (rfl | rfl | rfl)
    · exact ⟨1, wF₁_isHomogeneous⟩
    · exact ⟨2, wF₂_isHomogeneous⟩
    · exact ⟨2, wA₃_isHomogeneous⟩
  have hZ₁_only : (Z₁ \ Z₂).Nonempty := by
    refine ⟨projPt z_Z1, ?_, ?_⟩
    · refine (mem_projZeroLocus_iff_of_hom hhZ₁ h1.1).mpr ?_
      rintro f (rfl | rfl | rfl)
      · exact h1.2.1
      · exact h1.2.2.1
      · exact h1.2.2.2.1
    · intro hmem
      exact h1.2.2.2.2.1 ((mem_projZeroLocus_iff_of_hom hhZ₂ h1.1).mp hmem wA₃ (by simp))
  have hZ₂_only : (Z₂ \ Z₁).Nonempty := by
    refine ⟨projPt z_Z2, ?_, ?_⟩
    · refine (mem_projZeroLocus_iff_of_hom hhZ₂ h2.1).mpr ?_
      rintro f (rfl | rfl | rfl)
      · exact h2.2.1
      · exact h2.2.2.1
      · exact h2.2.2.2.1
    · intro hmem
      exact h2.2.2.2.2.1 ((mem_projZeroLocus_iff_of_hom hhZ₁ h2.1).mp hmem wF₃ (by simp))
  have hZ_seam : (Z₁ ∩ Z₂).Nonempty := by
    refine ⟨projPt z_seam, ?_, ?_⟩
    · refine (mem_projZeroLocus_iff_of_hom hhZ₁ hseam.1).mpr ?_
      rintro f (rfl | rfl | rfl)
      · exact hseam.2.1
      · exact hseam.2.2.1
      · exact hseam.2.2.2.1
    · refine (mem_projZeroLocus_iff_of_hom hhZ₂ hseam.1).mpr ?_
      rintro f (rfl | rfl | rfl)
      · exact hseam.2.1
      · exact hseam.2.2.1
      · exact hseam.2.2.2.2.1
  let L : Fin 3 → Fin 6 → ℂ := fun r i =>
    if i.val = r.val + 3 then 1 else 0
  have hSm2 : SmallSupport 5 2 Z₁ := by
    refine ⟨hAlgZ₁, L, ?_⟩
    intro z hz hmem
    by_contra hnone
    push Not at hnone
    have h3 : z 3 = 0 := by
      have := hnone 0
      simpa [L, Fin.sum_univ_six] using this
    have h4 : z 4 = 0 := by
      have := hnone 1
      simpa [L, Fin.sum_univ_six] using this
    have h5 : z 5 = 0 := by
      have := hnone 2
      simpa [L, Fin.sum_univ_six] using this
    have hall := (mem_projZeroLocus_iff_of_hom hhZ₁ hz).mp hmem
    exact hz (hdisj z h3 h4 h5 (hall wF₁ (by simp)) (hall wF₂ (by simp)) (hall wF₃ (by simp)))
  exact ⟨hZ₁_sub, hZ₂_sub, hsplit, hZ₁_only, hZ₂_only, hZ_seam,
    hSm2, smallSupport_mono hSm2 (by norm_num : 2 ≤ 3)⟩

/-- **Theorem 4 — Conditional Liaison Bridge to `OMA.R_wp_hodge_conjecture_R2_H3_R3_H1_R2.H2`:**
Whenever a Liaison component `Z₁ ⊆ X` with `SmallSupport n k Z₁` (`k ≤ j`) carries a
`2k`-cycle `a₁` whose complete-intersection partner `a₂` satisfies `L (a₁ + a₂) = 0`,
we have `L a₁ = -L a₂`, and if `L a₁ ≠ 0` (equivalently `L a₂ ≠ 0`), then `Z₁` directly
satisfies the existential conclusion of `OMA.R_wp_hodge_conjecture_R2_H3_R3_H1_R2.H2`. -/
theorem liaison_split_satisfies_R2_H3_R3_H1_R2_H2_conclusion
    {n k j : ℕ} (X Z₁ : Set (HSpace n)) (hkj : k ≤ j)
    (hZ₁X : Z₁ ⊆ X) (hSm : SmallSupport n k Z₁)
    (L : Chain (2 * k) (HSpace n) →ₗ[ℚ] ℚ)
    (a₁ a₂ : Chain (2 * k) (HSpace n))
    (ha₁_in : ChainIn Z₁ a₁) (ha₁_cyc : IsCycle a₁)
    (hCI_zero : L (a₁ + a₂) = 0) :
    L a₁ = -L a₂ ∧
    (L a₁ ≠ 0 ↔ L a₂ ≠ 0) ∧
    (L a₁ ≠ 0 →
      ∃ Z : Set (HSpace n), Z ⊆ X ∧ SmallSupport n j Z ∧
        ∃ a₀ : Chain (2 * k) (HSpace n), ChainIn Z a₀ ∧ IsCycle a₀ ∧ L a₀ ≠ 0) := by
  have hneg : L a₁ = -L a₂ := by
    have hadd : L a₁ + L a₂ = 0 := by rwa [← map_add]
    exact eq_neg_of_add_eq_zero_left hadd
  refine ⟨hneg, by rw [hneg, neg_ne_zero], ?_⟩
  intro hne
  exact ⟨Z₁, hZ₁X, smallSupport_mono hSm hkj, a₁, ha₁_in, ha₁_cyc, hne⟩

/-- **Theorem 5 — Full-`ℙ⁵` Rational Normal Scroll `S(2,2)` in `HSpace 5`:**
Upgrades the hyperplane-trapped Liaison witness to the full-`ℙ⁵`, non-degenerate
scroll `Z_S22 = V(sF₁..sF₆)` enveloped inside the asymmetric quartic fourfold
`X_S22 = V(sG_env)`: certifies `ProjAlg 5`, `Z_S22 ⊆ X_S22`, `SmallSupport 5 2 Z_S22`,
`SmallSupport 5 3 Z_S22`, and that **no** nonzero projective hyperplane contains `Z_S22`. -/
theorem full_P5_scroll_S22_smallSupport_and_nonHyperplane_in_hspace5 :
    let eqs_S22 : Set (MvPolynomial (Fin 6) ℂ) :=
      Set.range SpiralScrollEnvelopeFusionBridge.sF
    let X_S22 : Set (HSpace 5) :=
      projZeroLocus 5 {SpiralScrollEnvelopeFusionBridge.sG_env}
    let Z_S22 : Set (HSpace 5) := projZeroLocus 5 eqs_S22
    ProjAlg 5 X_S22 ∧ ProjAlg 5 Z_S22 ∧ Z_S22 ⊆ X_S22 ∧
    SmallSupport 5 2 Z_S22 ∧ SmallSupport 5 3 Z_S22 ∧
    (∀ L : Fin 6 → ℂ, L ≠ 0 →
      ∃ x ∈ Z_S22, ∀ z : Fin 6 → ℂ, z ≠ 0 → projPt z = x →
        (∑ j : Fin 6, L j * z j) ≠ 0) := by
  intro eqs_S22 X_S22 Z_S22
  obtain ⟨hsF_hom, hsG_hom, _, _, hspan_mem, hspan_full, hdisj, _⟩ :=
    SpiralScrollEnvelopeFusionBridge.scroll_S22_full_P5_envelope_certificate
  have hhG : ∀ f ∈ ({SpiralScrollEnvelopeFusionBridge.sG_env} : Set (MvPolynomial (Fin 6) ℂ)),
      ∃ e, f.IsHomogeneous e := by
    rintro f rfl; exact ⟨4, hsG_hom⟩
  have hhS : ∀ f ∈ eqs_S22, ∃ e, f.IsHomogeneous e := by
    rintro f ⟨i, rfl⟩; exact ⟨2, hsF_hom i⟩
  have hAlgX : ProjAlg 5 X_S22 := projAlg_projZeroLocus 5 _ hhG
  have hAlgZ : ProjAlg 5 Z_S22 := projAlg_projZeroLocus 5 _ hhS
  have hSub : Z_S22 ⊆ X_S22 := by
    rintro x ⟨z, hz, rfl, hall⟩
    refine ⟨z, hz, rfl, ?_⟩
    rintro f rfl
    unfold SpiralScrollEnvelopeFusionBridge.sG_env
    rw [map_sum]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [map_mul, hall (SpiralScrollEnvelopeFusionBridge.sF i) ⟨i, rfl⟩, mul_zero]
  let Lsup : Fin 3 → Fin 6 → ℂ := fun r i =>
    match r.val, i.val with
    | 0, 0 => 1
    | 1, 2 => 1
    | 1, 3 => -1
    | 2, 5 => 1
    | _, _ => 0
  have hSm2 : SmallSupport 5 2 Z_S22 := by
    refine ⟨hAlgZ, Lsup, ?_⟩
    intro z hz hmem
    by_contra hnone
    push Not at hnone
    have hz0 : z 0 = 0 := by
      have := hnone 0
      simpa [Lsup, Fin.sum_univ_six] using this
    have hz23 : z 2 - z 3 = 0 := by
      have := hnone 1
      simp [Lsup, Fin.sum_univ_six] at this
      linear_combination this
    have hz5 : z 5 = 0 := by
      have := hnone 2
      simpa [Lsup, Fin.sum_univ_six] using this
    have hall := (mem_projZeroLocus_iff_of_hom hhS hz).mp hmem
    exact hz (hdisj z hz0 hz23 hz5 (fun i => hall _ ⟨i, rfl⟩))
  refine ⟨hAlgX, hAlgZ, hSub, hSm2, smallSupport_mono hSm2 (by norm_num : 2 ≤ 3), ?_⟩
  intro L hL_ne
  have hex_k : ∃ k : Fin 6, (∑ j : Fin 6, L j * SpiralScrollEnvelopeFusionBridge.spanPt k j) ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hL_ne (hspan_full L hall)
  obtain ⟨k, hk⟩ := hex_k
  have hmem_k : projPt (SpiralScrollEnvelopeFusionBridge.spanPt k) ∈ Z_S22 := by
    refine (mem_projZeroLocus_iff_of_hom hhS (hspan_mem k).1).mpr ?_
    rintro f ⟨i, rfl⟩
    exact (hspan_mem k).2 i
  refine ⟨projPt (SpiralScrollEnvelopeFusionBridge.spanPt k), hmem_k, ?_⟩
  intro z hz hp_eq
  obtain ⟨c, hc_ne, hcoord⟩ :=
    (OMA.R_wp_hodge_conjecture_R2_H3_R3.projPt_eq_iff hz (hspan_mem k).1).mp hp_eq
  have hsum_eq : (∑ j : Fin 6, L j * z j) =
      c * ∑ j : Fin 6, L j * SpiralScrollEnvelopeFusionBridge.spanPt k j := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hcoord j]
    ring
  rw [hsum_eq]
  exact mul_ne_zero hc_ne hk

end OMAProjectiveLiaisonAdapter
