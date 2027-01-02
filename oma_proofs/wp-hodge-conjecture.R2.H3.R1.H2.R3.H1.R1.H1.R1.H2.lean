import OMAReductions.R_wp_hodge_conjecture_R2_H3_R1_H2_R3_H1_R1_H1_R1
import Mathlib

-- Proof of step wp-hodge-conjecture.R2.H3.R1.H2.R3.H1.R1.H1.R1.H2

/-!
# Weighted `ℓ¹`-Dominated Hahn-Banach Extension over `ℚ`

Proves `OMA.R_wp_hodge_conjecture_R2_H3_R1_H2_R3_H1_R1_H1_R1.H2` unconditionally via
Zorn's lemma for sublinear `ℚ`-homogeneous functionals `p(x) = ∑ i, |x i| * w i` on `I →₀ ℚ`.
-/

open scoped Classical BigOperators

namespace WP.WeightedL1HahnBanachQ

private noncomputable def wnorm {I : Type*} (w : I → ℝ) (x : I →₀ ℚ) : ℝ :=
  ∑ i ∈ x.support, |(x i : ℝ)| * w i

private lemma wnorm_nonneg {I : Type*} {w : I → ℝ} (hw : ∀ i, 0 ≤ w i) (x : I →₀ ℚ) :
    0 ≤ wnorm w x :=
  Finset.sum_nonneg fun i _ => mul_nonneg (abs_nonneg _) (hw i)

private lemma wnorm_zero {I : Type*} (w : I → ℝ) : wnorm w 0 = 0 := by
  simp [wnorm]

private lemma wnorm_neg {I : Type*} (w : I → ℝ) (x : I →₀ ℚ) :
    wnorm w (-x) = wnorm w x := by
  unfold wnorm
  rw [Finsupp.support_neg]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp

private lemma wnorm_eq_sum_of_subset {I : Type*} (w : I → ℝ) (x : I →₀ ℚ)
    {s : Finset I} (hs : x.support ⊆ s) :
    wnorm w x = ∑ i ∈ s, |(x i : ℝ)| * w i := by
  unfold wnorm
  refine Finset.sum_subset hs fun i _ hi => ?_
  have hx0 : x i = 0 := Finsupp.notMem_support_iff.mp hi
  simp [hx0]

private lemma wnorm_add_le {I : Type*} {w : I → ℝ} (hw : ∀ i, 0 ≤ w i)
    (x y : I →₀ ℚ) :
    wnorm w (x + y) ≤ wnorm w x + wnorm w y := by
  let s := x.support ∪ y.support
  have hxy : (x + y).support ⊆ s := Finsupp.support_add
  rw [wnorm_eq_sum_of_subset w (x + y) hxy,
      wnorm_eq_sum_of_subset w x Finset.subset_union_left,
      wnorm_eq_sum_of_subset w y Finset.subset_union_right,
      ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [← add_mul]
  refine mul_le_mul_of_nonneg_right ?_ (hw i)
  simpa [Finsupp.add_apply] using abs_add_le (x i : ℝ) (y i : ℝ)

private lemma wnorm_smul_pos {I : Type*} (w : I → ℝ) {q : ℚ} (hq : 0 < q) (x : I →₀ ℚ) :
    wnorm w (q • x) = (q : ℝ) * wnorm w x := by
  have hs : (q • x).support ⊆ x.support := Finsupp.support_smul
  rw [wnorm_eq_sum_of_subset w (q • x) hs, wnorm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hqr : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
  simp only [Finsupp.smul_apply, smul_eq_mul, Rat.cast_mul, abs_mul, abs_of_pos hqr, mul_assoc]

private lemma wnorm_single_one_le {I : Type*} (w : I → ℝ) (i : I) :
    wnorm w (Finsupp.single i 1) = w i := by
  have hsupp : (Finsupp.single i (1 : ℚ)).support = {i} :=
    Finsupp.support_single i one_ne_zero
  unfold wnorm
  rw [hsupp]
  simp

private structure PartExt {I : Type*} (V : Submodule ℚ (I →₀ ℚ))
    (f : (I →₀ ℚ) →ₗ[ℚ] ℝ) (w : I → ℝ) where
  W : Submodule ℚ (I →₀ ℚ)
  g : W →ₗ[ℚ] ℝ
  hVW : V ≤ W
  hext : ∀ a (ha : a ∈ V), g ⟨a, hVW ha⟩ = f a
  hbnd : ∀ x : W, g x ≤ wnorm w x.1

private def extLe {I : Type*} {V : Submodule ℚ (I →₀ ℚ)}
    {f : (I →₀ ℚ) →ₗ[ℚ] ℝ} {w : I → ℝ} (e₁ e₂ : PartExt V f w) : Prop :=
  ∃ h : e₁.W ≤ e₂.W, ∀ x : e₁.W, e₂.g ⟨x.1, h x.2⟩ = e₁.g x

private instance {I : Type*} (V : Submodule ℚ (I →₀ ℚ))
    (f : (I →₀ ℚ) →ₗ[ℚ] ℝ) (w : I → ℝ) : Preorder (PartExt V f w) where
  le := extLe
  le_refl e := ⟨le_rfl, fun _ => rfl⟩
  le_trans e₁ e₂ e₃ h₁₂ h₂₃ := by
    obtain ⟨le₁₂, eq₁₂⟩ := h₁₂
    obtain ⟨le₂₃, eq₂₃⟩ := h₂₃
    exact ⟨le₁₂.trans le₂₃, fun x => (eq₂₃ ⟨x.1, le₁₂ x.2⟩).trans (eq₁₂ x)⟩

private lemma one_step_extend {I : Type*} {V : Submodule ℚ (I →₀ ℚ)}
    {f : (I →₀ ℚ) →ₗ[ℚ] ℝ} {w : I → ℝ} (hw : ∀ i, 0 ≤ w i)
    (m : PartExt V f w) {x : I →₀ ℚ} (hx : x ∉ m.W) :
    ∃ m' : PartExt V f w, m ≤ m' ∧ x ∈ m'.W := by
  let A : Set ℝ := Set.range fun v : m.W => -wnorm w (v.1 - x) + m.g v
  have hA_ne : A.Nonempty := ⟨-wnorm w (0 - x) + m.g 0, 0, rfl⟩
  have hA_bdd : BddAbove A := by
    refine ⟨wnorm w x, ?_⟩
    rintro _ ⟨v, rfl⟩
    have hv := m.hbnd v
    have htr : wnorm w v.1 ≤ wnorm w (v.1 - x) + wnorm w x := by
      simpa [sub_add_cancel] using wnorm_add_le hw (v.1 - x) x
    linarith
  let α : ℝ := sSup A
  have hα_lo : ∀ v : m.W, -wnorm w (v.1 - x) + m.g v ≤ α :=
    fun v => le_csSup hA_bdd ⟨v, rfl⟩
  have hα_hi : ∀ u : m.W, α ≤ wnorm w (u.1 + x) - m.g u := by
    intro u
    refine csSup_le hA_ne ?_
    rintro _ ⟨v, rfl⟩
    have huv : m.g u + m.g v ≤ wnorm w (u.1 + v.1) := by
      simpa only [map_add, Submodule.coe_add] using m.hbnd (u + v)
    have hsum : wnorm w (u.1 + v.1) ≤ wnorm w (u.1 + x) + wnorm w (v.1 - x) := by
      have heq : (u.1 + x) + (v.1 - x) = u.1 + v.1 := by abel
      rw [← heq]
      exact wnorm_add_le hw (u.1 + x) (v.1 - x)
    change -wnorm w (v.1 - x) + m.g v ≤ wnorm w (u.1 + x) - m.g u
    linarith
  let W' : Submodule ℚ (I →₀ ℚ) := m.W ⊔ Submodule.span ℚ ({x} : Set (I →₀ ℚ))
  have hsplit : ∀ z : W', ∃ (v : m.W) (q : ℚ), z.1 = v.1 + q • x := by
    intro z
    obtain ⟨a, ha, b, hb, hab⟩ := Submodule.mem_sup.mp z.2
    obtain ⟨q, rfl⟩ := Submodule.mem_span_singleton.mp hb
    exact ⟨⟨a, ha⟩, q, hab.symm⟩
  have huniq : ∀ (v₁ v₂ : m.W) (q₁ q₂ : ℚ),
      v₁.1 + q₁ • x = v₂.1 + q₂ • x → v₁ = v₂ ∧ q₁ = q₂ := by
    intro v₁ v₂ q₁ q₂ heq
    have hq : q₁ = q₂ := by
      by_contra hne
      have hdiff : (q₁ - q₂) • x = v₂.1 - v₁.1 := by
        rw [sub_smul]
        have h' : q₁ • x + v₁.1 = q₂ • x + v₂.1 := by
          simpa [add_comm] using heq
        exact sub_eq_of_eq_add' (eq_sub_of_add_eq' h' |>.symm ▸ by abel)
      have hsub_mem : (q₁ - q₂) • x ∈ m.W := hdiff ▸ m.W.sub_mem v₂.2 v₁.2
      have hinv : (q₁ - q₂)⁻¹ • ((q₁ - q₂) • x) ∈ m.W := m.W.smul_mem _ hsub_mem
      rw [smul_smul, inv_mul_cancel₀ (sub_ne_zero.mpr hne), one_smul] at hinv
      exact hx hinv
    subst hq
    refine ⟨Subtype.ext (add_right_cancel heq), rfl⟩
  let val (z : W') : ℝ :=
    let v := (hsplit z).choose
    let q := (hsplit z).choose_spec.choose
    m.g v + (q : ℝ) * α
  have hval_spec : ∀ (z : W') (v : m.W) (q : ℚ), z.1 = v.1 + q • x →
      val z = m.g v + (q : ℝ) * α := by
    intro z v q heq
    dsimp only [val]
    have hch := (hsplit z).choose_spec.choose_spec
    obtain ⟨hv, hq⟩ := huniq _ v _ q (hch.symm.trans heq)
    rw [hq, hv]
  let g' : W' →ₗ[ℚ] ℝ :=
    { toFun := val
      map_add' := fun z₁ z₂ => by
        obtain ⟨v₁, q₁, h₁⟩ := hsplit z₁
        obtain ⟨v₂, q₂, h₂⟩ := hsplit z₂
        rw [hval_spec (z₁ + z₂) (v₁ + v₂) (q₁ + q₂) (by
              change z₁.1 + z₂.1 = (v₁.1 + v₂.1) + (q₁ + q₂) • x
              rw [h₁, h₂, add_smul]; abel),
            hval_spec z₁ v₁ q₁ h₁, hval_spec z₂ v₂ q₂ h₂, map_add]
        push_cast; ring
      map_smul' := fun r z => by
        obtain ⟨v, q, h⟩ := hsplit z
        rw [hval_spec (r • z) (r • v) (r * q) (by
              change r • z.1 = r • v.1 + (r * q) • x
              rw [h, smul_add, smul_smul]),
            hval_spec z v q h, map_smul]
        simp only [Rat.smul_def, RingHom.id_apply]
        push_cast; ring }
  have hbnd' : ∀ z : W', g' z ≤ wnorm w z.1 := by
    intro z
    obtain ⟨v, q, h⟩ := hsplit z
    change val z ≤ wnorm w z.1
    rw [hval_spec z v q h, h]
    rcases lt_trichotomy q 0 with hneg | rfl | hpos
    · have hpos' : 0 < -q := neg_pos.mpr hneg
      have hlo := hα_lo ((-q)⁻¹ • v)
      have hmul := mul_le_mul_of_nonneg_left hlo (show (0 : ℝ) ≤ ((-q : ℚ) : ℝ) by exact_mod_cast hpos'.le)
      have hsm : ((-q : ℚ) : ℝ) * wnorm w (((-q)⁻¹ • v).1 - x) = wnorm w (v.1 + q • x) := by
        rw [← wnorm_smul_pos w hpos']
        congr 1
        simp only [SetLike.val_smul, smul_sub, smul_smul,
          mul_inv_cancel₀ hpos'.ne', one_smul, neg_smul, sub_neg_eq_add]
      have hgm : ((-q : ℚ) : ℝ) * m.g ((-q)⁻¹ • v) = m.g v := by
        rw [map_smul]
        simp only [Rat.smul_def, Rat.cast_neg, Rat.cast_inv]
        have hne : (q : ℝ) ≠ 0 := by exact_mod_cast hneg.ne
        field_simp [hne]
      have hqr : ((-q : ℚ) : ℝ) = -(q : ℝ) := by push_cast; rfl
      rw [hqr] at hmul hsm hgm
      linarith
    · simpa using m.hbnd v
    · have hhi := hα_hi (q⁻¹ • v)
      have hmul := mul_le_mul_of_nonneg_left hhi (show (0 : ℝ) ≤ (q : ℝ) by exact_mod_cast hpos.le)
      have hsm : (q : ℝ) * wnorm w ((q⁻¹ • v).1 + x) = wnorm w (v.1 + q • x) := by
        rw [← wnorm_smul_pos w hpos]
        congr 1
        simp only [SetLike.val_smul, smul_add, smul_smul, mul_inv_cancel₀ hpos.ne', one_smul]
      have hgm : (q : ℝ) * m.g (q⁻¹ • v) = m.g v := by
        rw [map_smul]
        simp only [Rat.smul_def, Rat.cast_inv]
        have hne : (q : ℝ) ≠ 0 := by exact_mod_cast hpos.ne'
        field_simp [hne]
      linarith
  let hle : m.W ≤ W' := le_sup_left
  let m' : PartExt V f w :=
    { W := W'
      g := g'
      hVW := m.hVW.trans hle
      hext := fun a ha => by
        change val ⟨a, (m.hVW.trans hle) ha⟩ = f a
        rw [hval_spec _ ⟨a, m.hVW ha⟩ 0 (by simp)]
        simpa using m.hext a ha
      hbnd := hbnd' }
  refine ⟨m', ⟨hle, fun v => ?_⟩, Submodule.mem_sup_right (Submodule.mem_span_singleton_self x)⟩
  change val ⟨v.1, hle v.2⟩ = m.g v
  rw [hval_spec _ v 0 (by simp)]
  simp

end WP.WeightedL1HahnBanachQ

theorem OMA.solution : OMA.R_wp_hodge_conjecture_R2_H3_R1_H2_R3_H1_R1_H1_R1.H2 := by
  intro I V f w hw hbound
  let p := WP.WeightedL1HahnBanachQ.wnorm w
  let e₀ : WP.WeightedL1HahnBanachQ.PartExt V f w :=
    { W := V
      g := f.comp V.subtype
      hVW := le_rfl
      hext := fun _ _ => rfl
      hbnd := fun x => (le_abs_self (f x.1)).trans (hbound x.1 x.2) }
  let S : Set (WP.WeightedL1HahnBanachQ.PartExt V f w) := {e | e₀ ≤ e}
  have hzorn : ∃ m, Maximal (fun e => e ∈ S) m := by
    refine zorn_le₀ S fun c hc hchain => ?_
    rcases c.eq_empty_or_nonempty with rfl | hne
    · exact ⟨e₀, show e₀ ≤ e₀ from le_rfl, fun _ h => False.elim h⟩
    · have : Nonempty c := hne.to_subtype
      have hdir : Directed (· ≤ ·) (fun e : c => e.1.W) := by
        intro e₁ e₂
        rcases hchain.total e₁.2 e₂.2 with h12 | h21
        · exact ⟨e₂, h12.choose, le_rfl⟩
        · exact ⟨e₁, le_rfl, h21.choose⟩
      let Wub : Submodule ℚ (I →₀ ℚ) := ⨆ e : c, e.1.W
      have hmem : ∀ z : Wub, ∃ e : c, z.1 ∈ e.1.W := fun z =>
        (Submodule.mem_iSup_of_directed (fun e : c => e.1.W) hdir).mp z.2
      have hagree : ∀ (e₁ e₂ : c) (x : I →₀ ℚ) (h₁ : x ∈ e₁.1.W) (h₂ : x ∈ e₂.1.W),
          e₁.1.g ⟨x, h₁⟩ = e₂.1.g ⟨x, h₂⟩ := by
        intro e₁ e₂ x h₁ h₂
        rcases hchain.total e₁.2 e₂.2 with ⟨hle, heq⟩ | ⟨hle, heq⟩
        · exact (heq ⟨x, h₁⟩).symm
        · exact heq ⟨x, h₂⟩
      let val (z : Wub) : ℝ :=
        let e := (hmem z).choose
        e.1.g ⟨z.1, (hmem z).choose_spec⟩
      have hval : ∀ (z : Wub) (e : c) (he : z.1 ∈ e.1.W), val z = e.1.g ⟨z.1, he⟩ :=
        fun z e he => hagree _ e z.1 _ he
      let gub : Wub →ₗ[ℚ] ℝ :=
        { toFun := val
          map_add' := fun z₁ z₂ => by
            obtain ⟨e₁, h₁⟩ := hmem z₁
            obtain ⟨e₂, h₂⟩ := hmem z₂
            obtain ⟨e, he₁, he₂⟩ := hdir e₁ e₂
            rw [hval z₁ e (he₁ h₁), hval z₂ e (he₂ h₂),
                hval (z₁ + z₂) e (e.1.W.add_mem (he₁ h₁) (he₂ h₂))]
            exact map_add e.1.g ⟨z₁.1, he₁ h₁⟩ ⟨z₂.1, he₂ h₂⟩
          map_smul' := fun r z => by
            obtain ⟨e, h⟩ := hmem z
            rw [hval z e h, hval (r • z) e (e.1.W.smul_mem r h)]
            exact map_smul e.1.g r ⟨z.1, h⟩ }
      obtain ⟨e₁, he₁⟩ := hne
      have he₀_le : e₀ ≤ {
          W := Wub
          g := gub
          hVW := e₁.hVW.trans (le_iSup (fun e : c => e.1.W) ⟨e₁, he₁⟩)
          hext := fun a ha => by
            change val ⟨a, _⟩ = f a
            have he1a : a ∈ e₁.W := e₁.hVW ha
            rw [hval _ ⟨e₁, he₁⟩ he1a]
            exact e₁.hext a ha
          hbnd := fun z => by
            change val z ≤ WP.WeightedL1HahnBanachQ.wnorm w z.1
            obtain ⟨e, he⟩ := hmem z
            rw [hval z e he]
            exact e.1.hbnd ⟨z.1, he⟩ } := by
        obtain ⟨hle0, heq0⟩ := hc he₁
        refine ⟨hle0.trans (le_iSup (fun e : c => e.1.W) ⟨e₁, he₁⟩), fun x => ?_⟩
        change val ⟨x.1, _⟩ = e₀.g x
        rw [hval _ ⟨e₁, he₁⟩ (hle0 x.2)]
        exact heq0 x
      refine ⟨{ W := Wub
                g := gub
                hVW := e₁.hVW.trans (le_iSup (fun e : c => e.1.W) ⟨e₁, he₁⟩)
                hext := fun a ha => by
                  change val ⟨a, _⟩ = f a
                  rw [hval _ ⟨e₁, he₁⟩ (e₁.hVW ha)]
                  exact e₁.hext a ha
                hbnd := fun z => by
                  change val z ≤ WP.WeightedL1HahnBanachQ.wnorm w z.1
                  obtain ⟨e, he⟩ := hmem z
                  rw [hval z e he]
                  exact e.1.hbnd ⟨z.1, he⟩ }, he₀_le, ?_⟩
      intro e he
      refine ⟨le_iSup (fun e : c => e.1.W) ⟨e, he⟩, fun x => ?_⟩
      change val ⟨x.1, _⟩ = e.g x
      exact hval _ ⟨e, he⟩ x.2
  obtain ⟨m, hm_max⟩ := hzorn
  have htop : m.W = ⊤ := by
    by_contra hne
    have hex : ∃ x : I →₀ ℚ, x ∉ m.W := by
      by_contra hall
      push Not at hall
      apply hne
      ext x
      simp [hall x]
    obtain ⟨x, hx⟩ := hex
    obtain ⟨m', hmm', hxm'⟩ := WP.WeightedL1HahnBanachQ.one_step_extend hw m hx
    have hm'_in_S : m' ∈ S := le_trans hm_max.prop hmm'
    have hm'_le_m : m' ≤ m := hm_max.le_of_ge hm'_in_S hmm'
    exact hx (hm'_le_m.choose hxm')
  let incl : (I →₀ ℚ) →ₗ[ℚ] m.W :=
    { toFun := fun x => ⟨x, htop ▸ Submodule.mem_top⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun r x => by simp }
  let g_full : (I →₀ ℚ) →ₗ[ℚ] ℝ := m.g.comp incl
  refine ⟨g_full, fun a ha => m.hext a ha, fun i => ?_⟩
  have hpos : g_full (Finsupp.single i 1) ≤ w i := by
    calc g_full (Finsupp.single i 1)
        ≤ WP.WeightedL1HahnBanachQ.wnorm w (Finsupp.single i 1) := m.hbnd _
      _ = w i := WP.WeightedL1HahnBanachQ.wnorm_single_one_le w i
  have hneg : -g_full (Finsupp.single i 1) ≤ w i := by
    calc -g_full (Finsupp.single i 1)
        = g_full (-Finsupp.single i 1) := (map_neg g_full _).symm
      _ ≤ WP.WeightedL1HahnBanachQ.wnorm w (-Finsupp.single i 1) := m.hbnd _
      _ = WP.WeightedL1HahnBanachQ.wnorm w (Finsupp.single i 1) :=
          WP.WeightedL1HahnBanachQ.wnorm_neg w _
      _ = w i := WP.WeightedL1HahnBanachQ.wnorm_single_one_le w i
  exact abs_le.mpr ⟨by linarith, hpos⟩
