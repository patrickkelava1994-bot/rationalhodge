import OMAReductions.R_wp_hodge_conjecture_R2_H3_R3
import Mathlib

-- Reduction wp-hodge-conjecture.R2.H3.R3.H1.R2 of step
-- wp-hodge-conjecture.R2.H3.R3.H1

/-!
# Segre Kronecker Eilenberg-Zilber Reduction of `R2.H3.R3.H1` to Single-Variety `j`-Support

Eliminates all Segre ambient spaces `HSpace N`, tensor bijections `e`, factor projections
`F, P`, `ℙ¹(ℂ)` cochains `α`, `(2k + 2)`-dimensional product chains `u`, and Alexander-Whitney
front/back face pairings `(a, b)` from `OMA.R_wp_hodge_conjecture_R2_H3_R3.H1`:

1. **Segre Algebraicity, Cauchy-Convolution `SmallSupport N (j + 1)`, and Partial-Trace Recovery:**
   For `N = 2 * n + 1` and `e : Fin (n + 1) × Fin 2 ≃ Fin (N + 1)`, proves inline that for any
   `Z ⊆ X` with `SmallSupport n j Z`, the Segre product `Y = Segre(Z × ℙ¹)` satisfies
   `SmallSupport N (j + 1) Y` via `j + 2` Cauchy-convolution linear forms, and the global
   continuous partial-trace maps `F : C(HSpace N, HSpace n)` and `P : C(HSpace N, HSpace 1)`
   recover `projPt z` and `projPt w` on every pure tensor and Kronecker product matrix.
2. **Explicit `(2, 2k)`-Shuffle Eilenberg-Zilber Product Cycle & Alexander-Whitney Pairing:**
   Constructs the explicit bilinear `(2, m + 1)`-shuffle chain product
   `ezProd e : Chain 2 (HSpace 1) →ₗ[ℚ] Chain (m + 1) (HSpace n) →ₗ[ℚ] Chain (m + 3) (HSpace N)`,
   proves the Leibniz boundary identity
   `boundary (m + 2) (ezProd e z a₀) = ezProd1 e (boundary 1 z) a₀ + ezProd e z (boundary m a₀)`
   via fixed-point-free diagonal-jump involution (`Finset.sum_involution`), and proves that for
   a degenerate-face-normalized `ℙ¹` orientation pair `(z, α)` (`H1`) and a single-variety
   `j`-supported `2k`-cycle `a₀` on `Z ⊆ X` with `L a₀ ≠ 0` (`H2`), the product cycle
   `u = ezProd e z a₀` lies in `Y`, satisfies `IsCycle u`, and evaluates under the
   Alexander-Whitney pairing to `(α z) * (L a₀) ≠ 0`.
-/

namespace OMA.R_wp_hodge_conjecture_R2_H3_R3_H1_R2

open OMA.S_wp_hodge_conjecture Set
open scoped Classical BigOperators

/-- Degenerate-face-normalized rational top-degree orientation class on `ℙ¹(ℂ) ⊆ HSpace 1`. -/
def H1 : Prop :=
  let D : Set (HSpace 1) := {v | ∃ w : Fin 2 → ℂ, w ≠ 0 ∧ projPt w = v}
  ∃ z : Chain 2 (HSpace 1), ChainIn D z ∧ IsCycle z ∧
    ∃ α : Chain 2 (HSpace 1) →ₗ[ℚ] ℚ,
      (∀ b : Chain 3 (HSpace 1), ChainIn D b → α (boundary 2 b) = 0) ∧
      (∀ s : Simplex 2 (HSpace 1), z s ≠ 0 →
        ∀ m : Fin 3 → Fin 3, (∀ i : Fin 3, m i ≠ 2) →
          α (Finsupp.single (s.comp ⟨_root_.stdSimplex.map m,
            _root_.stdSimplex.continuous_map m⟩) 1) = 0) ∧
      α z ≠ 0

/-- Single-variety `j`-supported cycle detection on `X` for Hodge `2k`-cycles. -/
def H2 : Prop :=
  ∀ (n d : ℕ) (X : Set (HSpace n)), SmoothProj n d X →
    ∀ k j : ℕ, k + 1 ≤ j → j + 1 ≤ d → j + 1 ≤ 2 * k →
    ∀ c : Chain (2 * k) (HSpace n), ChainIn X c → IsSmoothChain c → IsCycle c →
    (∀ ω, OffDiagonalTest X d k ω → period ω c = 0) →
    (∃ Y, Y ⊆ X ∧ SmallSupport n (j + 1) Y ∧
      ∃ a : Chain (2 * k) (HSpace n), ChainIn Y a ∧ IsCycle a ∧
        ∃ b, ChainIn X b ∧ boundary (2 * k) b = c - a) →
    ∀ L : Chain (2 * k) (HSpace n) →ₗ[ℚ] ℚ,
      (∀ b, ChainIn X b → L (boundary (2 * k) b) = 0) → L c ≠ 0 →
    ∃ Z : Set (HSpace n), Z ⊆ X ∧ SmallSupport n j Z ∧
      ∃ a₀ : Chain (2 * k) (HSpace n), ChainIn Z a₀ ∧ IsCycle a₀ ∧ L a₀ ≠ 0

/-! ## Section 1. Segre Partial Traces, Kronecker Product, and Cauchy-Convolution `SmallSupport` -/

section SegreGeometry

private noncomputable def normSqSum {n : ℕ} (z : Fin (n + 1) → ℂ) : ℂ :=
  ∑ i : Fin (n + 1), z i * star (z i)

private theorem normSqSum_ne_zero {n : ℕ} {z : Fin (n + 1) → ℂ} (hz : z ≠ 0) :
    normSqSum z ≠ 0 :=
  OMA.R_wp_hodge_conjecture_R2.normSum_ne_zero' hz

private theorem matrixTrace_projPt {n : ℕ} {z : Fin (n + 1) → ℂ} (hz : z ≠ 0) :
    (∑ i : Fin (n + 1), projPt z (i, i)) = 1 := by
  have hne : normSqSum z ≠ 0 := normSqSum_ne_zero hz
  unfold projPt
  rw [← Finset.sum_div]
  exact div_self hne

private noncomputable def omaFactorMap {n N : ℕ}
    (e : Fin (n + 1) × Fin 2 ≃ Fin (N + 1)) (A : HSpace N) : HSpace n :=
  fun ij => ∑ a : Fin 2, A (e (ij.1, a), e (ij.2, a))

private noncomputable def omaParameterMap {n N : ℕ}
    (e : Fin (n + 1) × Fin 2 ≃ Fin (N + 1)) (A : HSpace N) : HSpace 1 :=
  fun ab => ∑ i : Fin (n + 1), A (e (i, ab.1), e (i, ab.2))

private noncomputable def omaFactorMapC {n N : ℕ}
    (e : Fin (n + 1) × Fin 2 ≃ Fin (N + 1)) : C(HSpace N, HSpace n) :=
  ⟨omaFactorMap e, continuous_pi fun ij =>
    continuous_finsetSum Finset.univ fun a _ => continuous_apply (e (ij.1, a), e (ij.2, a))⟩

private noncomputable def omaParameterMapC {n N : ℕ}
    (e : Fin (n + 1) × Fin 2 ≃ Fin (N + 1)) : C(HSpace N, HSpace 1) :=
  ⟨omaParameterMap e, continuous_pi fun ab =>
    continuous_finsetSum Finset.univ fun i _ => continuous_apply (e (i, ab.1), e (i, ab.2))⟩

private noncomputable def kroneckerMap {n N : ℕ}
    (e : Fin (n + 1) × Fin 2 ≃ Fin (N + 1)) (v : HSpace 1) (x : HSpace n) : HSpace N :=
  fun hk => x ((e.symm hk.1).1, (e.symm hk.2).1) * v ((e.symm hk.1).2, (e.symm hk.2).2)

private theorem continuous_kroneckerMap {n N : ℕ}
    (e : Fin (n + 1) × Fin 2 ≃ Fin (N + 1)) :
    Continuous (fun vx : HSpace 1 × HSpace n => kroneckerMap e vx.1 vx.2) := by
  refine continuous_pi fun hk => ?_
  exact ((continuous_apply ((e.symm hk.1).1, (e.symm hk.2).1)).comp continuous_snd).mul
    ((continuous_apply ((e.symm hk.1).2, (e.symm hk.2).2)).comp continuous_fst)

private theorem normSqSum_segre_flatten {n N : ℕ}
    (e : Fin (n + 1) × Fin 2 ≃ Fin (N + 1))
    (z : Fin (n + 1) → ℂ) (w : Fin 2 → ℂ) :
    normSqSum (fun h : Fin (N + 1) => z (e.symm h).1 * w (e.symm h).2) =
      normSqSum z * normSqSum w := by
  unfold normSqSum
  rw [Equiv.sum_comp e.symm (fun p : Fin (n + 1) × Fin 2 => (z p.1 * w p.2) * star (z p.1 * w p.2))]
  rw [Fintype.sum_prod_type]
  calc
    (∑ i : Fin (n + 1), ∑ a : Fin 2, (z i * w a) * star (z i * w a))
        = ∑ i : Fin (n + 1), (z i * star (z i)) * (∑ a : Fin 2, w a * star (w a)) := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun a _ => by rw [star_mul']; ring
    _ = (∑ i : Fin (n + 1), z i * star (z i)) * (∑ a : Fin 2, w a * star (w a)) := by
          rw [← Finset.sum_mul]

private theorem projPt_segre_eq_kronecker {n N : ℕ}
    (e : Fin (n + 1) × Fin 2 ≃ Fin (N + 1))
    (z : Fin (n + 1) → ℂ) (w : Fin 2 → ℂ) :
    projPt (fun h => z (e.symm h).1 * w (e.symm h).2) =
      kroneckerMap e (projPt w) (projPt z) := by
  funext hk
  have hden := normSqSum_segre_flatten e z w
  unfold normSqSum at hden
  dsimp only [projPt, kroneckerMap]
  rw [hden, div_mul_div_comm]
  congr 1
  simp only [star_mul']
  ring

private theorem omaFactorMap_kronecker {n N : ℕ}
    (e : Fin (n + 1) × Fin 2 ≃ Fin (N + 1))
    {w : Fin 2 → ℂ} (hw : w ≠ 0) (x : HSpace n) :
    omaFactorMapC e (kroneckerMap e (projPt w) x) = x := by
  funext ij
  change (∑ a : Fin 2, kroneckerMap e (projPt w) x (e (ij.1, a), e (ij.2, a))) = x ij
  simp only [kroneckerMap, Equiv.symm_apply_apply, ← Finset.mul_sum,
    matrixTrace_projPt hw, mul_one]

private theorem omaParameterMap_kronecker {n N : ℕ}
    (e : Fin (n + 1) × Fin 2 ≃ Fin (N + 1))
    (v : HSpace 1) {z : Fin (n + 1) → ℂ} (hz : z ≠ 0) :
    omaParameterMapC e (kroneckerMap e v (projPt z)) = v := by
  funext ab
  change (∑ i : Fin (n + 1), kroneckerMap e v (projPt z) (e (i, ab.1), e (i, ab.2))) = v ab
  simp only [kroneckerMap, Equiv.symm_apply_apply, ← Finset.sum_mul,
    matrixTrace_projPt hz, one_mul]

private theorem oma_partial_traces_recover_segre {n N : ℕ}
    (e : Fin (n + 1) × Fin 2 ≃ Fin (N + 1))
    {z : Fin (n + 1) → ℂ} {w : Fin 2 → ℂ} (hz : z ≠ 0) (hw : w ≠ 0) :
    omaFactorMapC e (projPt (fun h => z (e.symm h).1 * w (e.symm h).2)) = projPt z ∧
    omaParameterMapC e (projPt (fun h => z (e.symm h).1 * w (e.symm h).2)) = projPt w := by
  rw [projPt_segre_eq_kronecker]
  exact ⟨omaFactorMap_kronecker e hw (projPt z), omaParameterMap_kronecker e (projPt w) hz⟩

private def segreP1Set {n N : ℕ} (e : Fin (n + 1) × Fin 2 ≃ Fin (N + 1))
    (Z : Set (HSpace n)) : Set (HSpace N) :=
  {y : HSpace N | ∃ (z : Fin (n + 1) → ℂ) (w : Fin 2 → ℂ),
    z ≠ 0 ∧ w ≠ 0 ∧ projPt z ∈ Z ∧
    projPt (fun h => z (e.symm h).1 * w (e.symm h).2) = y}

private theorem isHomogeneous_rename_fin {σ τ : Type*} {d : ℕ}
    {f : MvPolynomial σ ℂ} (hf : f.IsHomogeneous d) (φ : σ → τ) :
    (MvPolynomial.rename φ f).IsHomogeneous d := by
  rw [f.as_sum, map_sum]
  refine MvPolynomial.IsHomogeneous.sum _ _ _ fun m hm => ?_
  have hdeg : (Finsupp.weight 1) m = d := hf (MvPolynomial.mem_support_iff.mp hm)
  rw [MvPolynomial.rename_monomial]
  intro k hk
  rw [MvPolynomial.coeff_monomial] at hk
  split_ifs at hk with hkm
  · subst hkm
    rw [Finsupp.weight_apply] at hdeg ⊢
    rw [Finsupp.sum_mapDomain_index (fun _ => by simp) (fun _ _ _ => by simp)]
    exact hdeg
  · exact absurd rfl hk

private theorem projAlg_segre_P1 {n N : ℕ}
    (e : Fin (n + 1) × Fin 2 ≃ Fin (N + 1))
    {Z : Set (HSpace n)} (hZ : ProjAlg n Z) :
    ProjAlg N (segreP1Set e Z) := by
  obtain ⟨EZ, hEZ_hom, hEZ_iff⟩ := hZ
  let minors : Set (MvPolynomial (Fin (N + 1)) ℂ) :=
    {F | ∃ i₁ i₂ : Fin (n + 1),
      F = MvPolynomial.X (e (i₁, 0)) * MvPolynomial.X (e (i₂, 1)) -
          MvPolynomial.X (e (i₁, 1)) * MvPolynomial.X (e (i₂, 0))}
  let cols : Set (MvPolynomial (Fin (N + 1)) ℂ) :=
    {F | ∃ (a : Fin 2) (f : MvPolynomial (Fin (n + 1)) ℂ),
      f ∈ EZ ∧ F = MvPolynomial.rename (fun i => e (i, a)) f}
  refine ⟨minors ∪ cols, ?_, ?_⟩
  · intro F hF
    rcases hF with ⟨i₁, i₂, rfl⟩ | ⟨a, f, hf, rfl⟩
    · exact ⟨2, ((MvPolynomial.isHomogeneous_X ℂ _).mul (MvPolynomial.isHomogeneous_X ℂ _)).sub
        ((MvPolynomial.isHomogeneous_X ℂ _).mul (MvPolynomial.isHomogeneous_X ℂ _))⟩
    · obtain ⟨d, hd⟩ := hEZ_hom f hf
      exact ⟨d, isHomogeneous_rename_fin hd _⟩
  · intro y
    constructor
    · rintro ⟨z, w, _, hw, hzZ, rfl⟩
      obtain ⟨z', hz', hpz', hfz'⟩ := (hEZ_iff (projPt z)).mp hzZ
      let q : Fin (N + 1) → ℂ := fun h => z' (e.symm h).1 * w (e.symm h).2
      have hq_ne : q ≠ 0 := by
        obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hz'
        obtain ⟨a₀, ha₀⟩ := Function.ne_iff.mp hw
        intro h0
        have := congrFun h0 (e (i₀, a₀))
        simp only [q, Equiv.symm_apply_apply, Pi.zero_apply] at this
        exact mul_ne_zero hi₀ ha₀ this
      have hp_eq : projPt q = projPt (fun h => z (e.symm h).1 * w (e.symm h).2) := by
        rw [projPt_segre_eq_kronecker, projPt_segre_eq_kronecker, hpz']
      refine ⟨q, hq_ne, hp_eq, ?_⟩
      intro F hF
      rcases hF with ⟨i₁, i₂, rfl⟩ | ⟨a, f, hf, rfl⟩
      · simp only [map_sub, map_mul, MvPolynomial.eval_X, q, Equiv.symm_apply_apply]
        ring
      · obtain ⟨d, hd⟩ := hEZ_hom f hf
        rw [MvPolynomial.eval_rename]
        have hcol : (q ∘ fun i => e (i, a)) = (w a) • z' := by
          funext i; simp [q, mul_comm]
        rw [hcol, OMA.R_wp_hodge_conjecture_R2_H3_R3.eval_smul hd, hfz' f hf, mul_zero]
    · rintro ⟨q, hq_ne, rfl, hq_eq⟩
      obtain ⟨h₀, hh₀⟩ := Function.ne_iff.mp hq_ne
      obtain ⟨i₀, a₀, hc⟩ : ∃ (i₀ : Fin (n + 1)) (a₀ : Fin 2), q (e (i₀, a₀)) ≠ 0 :=
        ⟨(e.symm h₀).1, (e.symm h₀).2, by simpa using hh₀⟩
      let z : Fin (n + 1) → ℂ := fun i => q (e (i, a₀))
      let w : Fin 2 → ℂ := fun a => q (e (i₀, a))
      have hz_ne : z ≠ 0 := fun h0 => hc (congrFun h0 i₀)
      have hw_ne : w ≠ 0 := fun h0 => hc (congrFun h0 a₀)
      have hmin : ∀ i₁ i₂ : Fin (n + 1),
          q (e (i₁, 0)) * q (e (i₂, 1)) = q (e (i₁, 1)) * q (e (i₂, 0)) := by
        intro i₁ i₂
        have h0 := hq_eq _ (Or.inl ⟨i₁, i₂, rfl⟩)
        simp only [map_sub, map_mul, MvPolynomial.eval_X] at h0
        exact sub_eq_zero.mp h0
      have hfac : ∀ (i : Fin (n + 1)) (a : Fin 2),
          q (e (i, a)) * q (e (i₀, a₀)) = z i * w a := by
        intro i a
        fin_cases a <;> fin_cases a₀ <;> dsimp [z, w]
        · exact hmin i i₀
        · exact (hmin i i₀).symm
      have hq_smul : q (e (i₀, a₀)) • q = fun h => z (e.symm h).1 * w (e.symm h).2 := by
        funext h
        simp only [Pi.smul_apply, smul_eq_mul]
        have := hfac (e.symm h).1 (e.symm h).2
        rw [Prod.eta, Equiv.apply_symm_apply] at this
        rw [mul_comm]; exact this
      have hz_in : projPt z ∈ Z := by
        refine (hEZ_iff (projPt z)).mpr ⟨z, hz_ne, rfl, ?_⟩
        intro f hf
        have h0 := hq_eq _ (Or.inr ⟨a₀, f, hf, rfl⟩)
        rwa [MvPolynomial.eval_rename] at h0
      exact ⟨z, w, hz_ne, hw_ne, hz_in,
        by rw [← hq_smul, OMA.R_wp_hodge_conjecture_R2.projPt_smul q hc]⟩

private theorem smallSupport_segre_P1 {n N j : ℕ}
    (e : Fin (n + 1) × Fin 2 ≃ Fin (N + 1))
    {Z : Set (HSpace n)} (hZ : SmallSupport n j Z) :
    SmallSupport N (j + 1) (segreP1Set e Z) := by
  refine ⟨projAlg_segre_P1 e hZ.1, ?_⟩
  obtain ⟨L, hL⟩ := hZ.2
  let M : Fin (j + 2) → Fin (N + 1) → ℂ := fun r h =>
    let p := e.symm h
    if p.2.val = 0 then
      if hlt : r.val < j + 1 then L ⟨r.val, hlt⟩ p.1 else 0
    else
      if hpos : 0 < r.val then L ⟨r.val - 1, by omega⟩ p.1 else 0
  refine ⟨M, ?_⟩
  intro q hq hqY
  rcases hqY with ⟨z, w, hz, hw, hzZ, hp_eq⟩
  let q₀ : Fin (N + 1) → ℂ := fun h => z (e.symm h).1 * w (e.symm h).2
  have hq₀_ne : q₀ ≠ 0 := by
    obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hz
    obtain ⟨a₀, ha₀⟩ := Function.ne_iff.mp hw
    intro h0
    have := congrFun h0 (e (i₀, a₀))
    simp only [q₀, Equiv.symm_apply_apply, Pi.zero_apply] at this
    exact mul_ne_zero hi₀ ha₀ this
  obtain ⟨c, hc_ne, hq_coord⟩ :=
    (OMA.R_wp_hodge_conjecture_R2_H3_R3.projPt_eq_iff hq hq₀_ne).mp hp_eq.symm
  have hq_eq : q = c • q₀ := funext hq_coord
  let α : Fin (j + 1) → ℂ := fun s => ∑ i : Fin (n + 1), L s i * z i
  have hex_α : ∃ s : Fin (j + 1), α s ≠ 0 := hL z hz hzZ
  have hconv : ∀ r : Fin (j + 2),
      (∑ h : Fin (N + 1), M r h * q₀ h) =
        (if hlt : r.val < j + 1 then α ⟨r.val, hlt⟩ * w 0 else 0) +
        (if hpos : 0 < r.val then α ⟨r.val - 1, by omega⟩ * w 1 else 0) := by
    intro r
    rw [Equiv.sum_comp e.symm (fun p : Fin (n + 1) × Fin 2 =>
      (if p.2.val = 0 then if hlt : r.val < j + 1 then L ⟨r.val, hlt⟩ p.1 else 0
       else if hpos : 0 < r.val then L ⟨r.val - 1, by omega⟩ p.1 else 0) * (z p.1 * w p.2))]
    rw [Fintype.sum_prod_type_right, Fin.sum_univ_two]
    simp only [Fin.val_zero, Fin.val_one, ↓reduceIte, one_ne_zero]
    congr 1
    · split_ifs with hlt
      · simp only [α, Finset.sum_mul, mul_assoc]
      · simp
    · split_ifs with hpos
      · simp only [α, Finset.sum_mul, mul_assoc]
      · simp
  suffices hex_r : ∃ r : Fin (j + 2), (∑ h : Fin (N + 1), M r h * q₀ h) ≠ 0 by
    obtain ⟨r, hr⟩ := hex_r
    refine ⟨r, ?_⟩
    rw [hq_eq]
    have hsc : (∑ h : Fin (N + 1), M r h * (c • q₀) h) = c * ∑ h : Fin (N + 1), M r h * q₀ h := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun h _ => by simp [Pi.smul_apply, smul_eq_mul]; ring
    rw [hsc]
    exact mul_ne_zero hc_ne hr
  by_cases hw0 : w 0 ≠ 0
  · let P : ℕ → Prop := fun k => ∃ hk : k < j + 1, α ⟨k, hk⟩ ≠ 0
    have hP : ∃ k, P k := by obtain ⟨s, hs⟩ := hex_α; exact ⟨s.val, s.isLt, hs⟩
    let k₀ := Nat.find hP
    obtain ⟨hk₀_lt, hα_k₀⟩ := Nat.find_spec hP
    refine ⟨⟨k₀, by omega⟩, ?_⟩
    rw [hconv]
    dsimp only
    rw [dif_pos hk₀_lt]
    by_cases hk0 : k₀ = 0
    · have hα0 : α ⟨0, Nat.zero_lt_succ j⟩ ≠ 0 := by
        convert hα_k₀
        exact hk0.symm
      simp only [hk0, lt_self_iff_false, ↓reduceDIte, add_zero]
      exact mul_ne_zero hα0 hw0
    · have hpos : 0 < k₀ := Nat.pos_of_ne_zero hk0
      simp only [dif_pos hpos]
      have hprev_zero : α ⟨k₀ - 1, by omega⟩ = 0 := by
        by_contra hne
        exact Nat.find_min hP (by omega : k₀ - 1 < k₀) ⟨by omega, hne⟩
      rw [hprev_zero, zero_mul, add_zero]
      exact mul_ne_zero hα_k₀ hw0
  · have hw0_eq : w 0 = 0 := Classical.not_not.mp hw0
    have hw1 : w 1 ≠ 0 := by
      intro hw1_eq
      apply hw
      funext a; fin_cases a
      · exact hw0_eq
      · exact hw1_eq
    let P : ℕ → Prop := fun m => ∃ hm : m < j + 1, α ⟨j - m, by omega⟩ ≠ 0
    have hP : ∃ m, P m := by
      obtain ⟨s, hs⟩ := hex_α
      refine ⟨j - s.val, by omega, ?_⟩
      have hjs : j - (j - s.val) = s.val := by omega
      simpa [Fin.ext_iff, hjs] using hs
    let m₀ := Nat.find hP
    obtain ⟨_, hα_top⟩ := Nat.find_spec hP
    let k₁ := j - m₀
    refine ⟨⟨k₁ + 1, by omega⟩, ?_⟩
    rw [hconv]
    have hpos : 0 < k₁ + 1 := by omega
    simp only [dif_pos hpos, Nat.add_sub_cancel]
    have hfirst_zero : (if hlt : k₁ + 1 < j + 1 then α ⟨k₁ + 1, hlt⟩ * w 0 else 0) = 0 := by
      split_ifs with hlt
      · rw [hw0_eq, mul_zero]
      · rfl
    rw [hfirst_zero, zero_add]
    exact mul_ne_zero hα_top hw1

end SegreGeometry

/-! ## Section 2. Explicit `(2, t)`-Shuffle Eilenberg-Zilber Product & Boundary Identity -/

section EilenbergZilberShuffle

private noncomputable def prodSimplex {n N a b l : ℕ}
    (e : Fin (n + 1) × Fin 2 ≃ Fin (N + 1))
    (σ : Simplex a (HSpace 1)) (τ : Simplex b (HSpace n))
    (μ : Fin (l + 1) → Fin (a + 1)) (ν : Fin (l + 1) → Fin (b + 1)) :
    Simplex l (HSpace N) :=
  ⟨fun t => kroneckerMap e (σ (_root_.stdSimplex.map μ t)) (τ (_root_.stdSimplex.map ν t)),
    (continuous_kroneckerMap e).comp
      ((σ.continuous.comp (_root_.stdSimplex.continuous_map μ)).prodMk
        (τ.continuous.comp (_root_.stdSimplex.continuous_map ν)))⟩

private theorem prodSimplex_face {n N a b l : ℕ}
    (e : Fin (n + 1) × Fin 2 ≃ Fin (N + 1))
    (σ : Simplex a (HSpace 1)) (τ : Simplex b (HSpace n))
    (μ : Fin (l + 2) → Fin (a + 1)) (ν : Fin (l + 2) → Fin (b + 1))
    (k : Fin (l + 2)) :
    simplexFace (prodSimplex e σ τ μ ν) k =
      prodSimplex e σ τ (μ ∘ k.succAbove) (ν ∘ k.succAbove) := by
  apply ContinuousMap.ext
  intro t
  simp only [prodSimplex, simplexFace, ContinuousMap.comp_apply, ContinuousMap.coe_mk,
    _root_.stdSimplex.map_comp_apply]

private theorem prodSimplex_face_left {n N a b l : ℕ}
    (e : Fin (n + 1) × Fin 2 ≃ Fin (N + 1))
    (σ : Simplex (a + 1) (HSpace 1)) (τ : Simplex b (HSpace n))
    (i : Fin (a + 2)) (μ : Fin (l + 1) → Fin (a + 1)) (ν : Fin (l + 1) → Fin (b + 1)) :
    prodSimplex e (simplexFace σ i) τ μ ν =
      prodSimplex e σ τ (i.succAbove ∘ μ) ν := by
  apply ContinuousMap.ext
  intro t
  simp only [prodSimplex, simplexFace, ContinuousMap.comp_apply, ContinuousMap.coe_mk,
    _root_.stdSimplex.map_comp_apply]

private theorem prodSimplex_face_right {n N a b l : ℕ}
    (e : Fin (n + 1) × Fin 2 ≃ Fin (N + 1))
    (σ : Simplex a (HSpace 1)) (τ : Simplex (b + 1) (HSpace n))
    (j : Fin (b + 2)) (μ : Fin (l + 1) → Fin (a + 1)) (ν : Fin (l + 1) → Fin (b + 1)) :
    prodSimplex e σ (simplexFace τ j) μ ν =
      prodSimplex e σ τ μ (j.succAbove ∘ ν) := by
  apply ContinuousMap.ext
  intro t
  simp only [prodSimplex, simplexFace, ContinuousMap.comp_apply, ContinuousMap.coe_mk,
    _root_.stdSimplex.map_comp_apply]

private def mu2 {t : ℕ} (p q : Fin (t + 2)) (i : Fin (t + 3)) : Fin 3 :=
  if i.val ≤ p.val then 0 else if i.val ≤ q.val then 1 else 2

private def nu2 {t : ℕ} (p q : Fin (t + 2)) (i : Fin (t + 3)) : Fin (t + 1) :=
  if i.val ≤ p.val then ⟨min i.val t, by omega⟩
  else if i.val ≤ q.val then ⟨min (i.val - 1) t, by omega⟩
  else ⟨i.val - 2, by omega⟩

private def mu1 {t : ℕ} (p : Fin (t + 1)) (i : Fin (t + 2)) : Fin 2 :=
  if i.val ≤ p.val then 0 else 1

private def nu1 {t : ℕ} (p : Fin (t + 1)) (i : Fin (t + 2)) : Fin (t + 1) :=
  if i.val ≤ p.val then ⟨min i.val t, by omega⟩
  else ⟨i.val - 1, by omega⟩

private noncomputable def ezAtom {n N t : ℕ}
    (e : Fin (n + 1) × Fin 2 ≃ Fin (N + 1))
    (σ : Simplex 2 (HSpace 1)) (τ : Simplex t (HSpace n)) :
    Chain (t + 2) (HSpace N) :=
  ∑ pq ∈ Finset.univ.filter (fun pq : Fin (t + 2) × Fin (t + 2) => pq.1.val < pq.2.val),
    ((-1 : ℚ) ^ (pq.1.val + pq.2.val + 1)) •
      Finsupp.single (prodSimplex e σ τ (mu2 pq.1 pq.2) (nu2 pq.1 pq.2)) (1 : ℚ)

private noncomputable def ezAtom1 {n N t : ℕ}
    (e : Fin (n + 1) × Fin 2 ≃ Fin (N + 1))
    (η : Simplex 1 (HSpace 1)) (τ : Simplex t (HSpace n)) :
    Chain (t + 1) (HSpace N) :=
  ∑ p : Fin (t + 1),
    ((-1 : ℚ) ^ p.val) •
      Finsupp.single (prodSimplex e η τ (mu1 p) (nu1 p)) (1 : ℚ)

private noncomputable def ezProd {n N t : ℕ}
    (e : Fin (n + 1) × Fin 2 ≃ Fin (N + 1)) :
    Chain 2 (HSpace 1) →ₗ[ℚ] Chain t (HSpace n) →ₗ[ℚ] Chain (t + 2) (HSpace N) :=
  Finsupp.linearCombination ℚ fun σ =>
    Finsupp.linearCombination ℚ fun τ => ezAtom e σ τ

private noncomputable def ezProd1 {n N t : ℕ}
    (e : Fin (n + 1) × Fin 2 ≃ Fin (N + 1)) :
    Chain 1 (HSpace 1) →ₗ[ℚ] Chain t (HSpace n) →ₗ[ℚ] Chain (t + 1) (HSpace N) :=
  Finsupp.linearCombination ℚ fun η =>
    Finsupp.linearCombination ℚ fun τ => ezAtom1 e η τ

set_option maxHeartbeats 2000000 in
private theorem boundary_ezAtom {n N m : ℕ}
    (e : Fin (n + 1) × Fin 2 ≃ Fin (N + 1))
    (σ : Simplex 2 (HSpace 1)) (τ : Simplex (m + 1) (HSpace n)) :
    boundary (m + 2) (ezAtom e σ τ) =
      ezProd1 e (boundary 1 (Finsupp.single σ 1)) (Finsupp.single τ 1) +
      ezProd e (Finsupp.single σ 1) (boundary m (Finsupp.single τ 1)) := by
  let term : Fin (m + 3) × Fin (m + 3) × Fin (m + 4) → Chain (m + 2) (HSpace N) := fun x =>
    ((-1 : ℚ) ^ (x.1.val + x.2.1.val + 1 + x.2.2.val)) •
      Finsupp.single (prodSimplex e σ τ (mu2 x.1 x.2.1 ∘ x.2.2.succAbove)
        (nu2 x.1 x.2.1 ∘ x.2.2.succAbove)) (1 : ℚ)
  let T : Finset (Fin (m + 3) × Fin (m + 3) × Fin (m + 4)) :=
    Finset.univ.filter fun x => x.1.val < x.2.1.val
  have hLHS : boundary (m + 2) (ezAtom e σ τ) = ∑ x ∈ T, term x := by
    unfold ezAtom
    rw [map_sum]
    have hexp :
        (∑ pq ∈ Finset.univ.filter (fun pq : Fin (m + 3) × Fin (m + 3) => pq.1.val < pq.2.val),
          boundary (m + 2) (((-1 : ℚ) ^ (pq.1.val + pq.2.val + 1)) •
            Finsupp.single (prodSimplex e σ τ (mu2 pq.1 pq.2) (nu2 pq.1 pq.2)) 1)) =
        ∑ pq ∈ Finset.univ.filter (fun pq : Fin (m + 3) × Fin (m + 3) => pq.1.val < pq.2.val),
          ∑ k : Fin (m + 4), term (pq.1, pq.2, k) := by
      refine Finset.sum_congr rfl fun pq _ => ?_
      rw [map_smul, OMA.R_wp_hodge_conjecture_R2_H3_R3.boundary_atom, Finset.smul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [prodSimplex_face, smul_smul, ← pow_add]
    rw [hexp]
    let ev : ((Fin (m + 3) × Fin (m + 3)) × Fin (m + 4)) ≃
        (Fin (m + 3) × Fin (m + 3) × Fin (m + 4)) :=
      { toFun := fun y => (y.1.1, y.1.2, y.2)
        invFun := fun x => ((x.1, x.2.1), x.2.2)
        left_inv := fun y => by cases y; rfl
        right_inv := fun x => by rcases x with ⟨_, _, _⟩; rfl }
    rw [← Finset.sum_product']
    refine Finset.sum_bij (fun y _ => ev y) ?_ ?_ ?_ ?_
    · intro y hy
      rcases Finset.mem_product.mp hy with ⟨hy1, _⟩
      simpa [T, ev] using (Finset.mem_filter.mp hy1).2
    · intro y₁ _ y₂ _ h; exact ev.injective h
    · intro x hx
      refine ⟨ev.symm x, ?_, ev.apply_symm_apply x⟩
      rw [Finset.mem_product]
      exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hx).2⟩,
        Finset.mem_univ _⟩
    · intro y _; rfl
  rw [hLHS]
  let F0 := T.filter fun x => x.1.val = 0 ∧ x.2.2.val = 0
  let F1 := T.filter fun x => x.2.1.val = x.1.val + 1 ∧ x.2.2.val = x.1.val + 1
  let F2 := T.filter fun x => x.2.1.val = m + 2 ∧ x.2.2.val = m + 3
  let Cancel := T.filter fun x =>
    (x.2.2.val = x.1.val + 1 ∧ x.1.val + 1 < x.2.1.val) ∨
    (x.2.2.val = x.1.val ∧ 1 ≤ x.1.val) ∨
    (x.2.2.val = x.2.1.val + 1 ∧ x.2.1.val < m + 2) ∨
    (x.2.2.val = x.2.1.val ∧ x.1.val + 1 < x.2.1.val)
  let Ftau := T.filter fun x =>
    x.2.2.val ≠ x.1.val ∧ x.2.2.val ≠ x.1.val + 1 ∧
    x.2.2.val ≠ x.2.1.val ∧ x.2.2.val ≠ x.2.1.val + 1
  have hU : F0 ∪ F1 ∪ F2 ∪ Cancel ∪ Ftau = T := by
    ext ⟨p, q, k⟩
    simp only [F0, F1, F2, Cancel, Ftau, T, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
      true_and]
    have hp := p.isLt; have hq := q.isLt; have hk := k.isLt
    omega
  have hD1 : Disjoint F0 F1 := by
    rw [Finset.disjoint_left]; rintro ⟨p, q, k⟩ h1 h2
    simp only [F0, F1, Finset.mem_filter] at h1 h2; omega
  have hD2 : Disjoint (F0 ∪ F1) F2 := by
    rw [Finset.disjoint_left]; rintro ⟨p, q, k⟩ h1 h2
    simp only [F0, F1, F2, Finset.mem_union, Finset.mem_filter] at h1 h2; omega
  have hD3 : Disjoint (F0 ∪ F1 ∪ F2) Cancel := by
    rw [Finset.disjoint_left]; rintro ⟨p, q, k⟩ h1 h2
    simp only [F0, F1, F2, Cancel, T, Finset.mem_union, Finset.mem_filter] at h1 h2; omega
  have hD4 : Disjoint (F0 ∪ F1 ∪ F2 ∪ Cancel) Ftau := by
    rw [Finset.disjoint_left]; rintro ⟨p, q, k⟩ h1 h2
    simp only [F0, F1, F2, Cancel, Ftau, Finset.mem_union, Finset.mem_filter] at h1 h2; omega
  rw [← hU, Finset.sum_union hD4, Finset.sum_union hD3, Finset.sum_union hD2, Finset.sum_union hD1]
  have hCancel : ∑ x ∈ Cancel, term x = 0 := by
    let ι₁ : Fin (m + 3) × Fin (m + 3) × Fin (m + 4) → Fin (m + 3) := fun x =>
      if x.2.2.val = x.1.val + 1 ∧ x.1.val + 1 < x.2.1.val then
        ⟨min (x.1.val + 1) (m + 2), by omega⟩
      else if x.2.2.val = x.1.val ∧ 1 ≤ x.1.val then
        ⟨x.1.val - 1, by omega⟩
      else x.1
    let ι₂ : Fin (m + 3) × Fin (m + 3) × Fin (m + 4) → Fin (m + 3) := fun x =>
      if x.2.2.val = x.1.val + 1 ∧ x.1.val + 1 < x.2.1.val then x.2.1
      else if x.2.2.val = x.1.val ∧ 1 ≤ x.1.val then x.2.1
      else if x.2.2.val = x.2.1.val + 1 ∧ x.2.1.val < m + 2 then
        ⟨min (x.2.1.val + 1) (m + 2), by omega⟩
      else
        ⟨x.2.1.val - 1, by omega⟩
    let ι : Fin (m + 3) × Fin (m + 3) × Fin (m + 4) →
        Fin (m + 3) × Fin (m + 3) × Fin (m + 4) := fun x => (ι₁ x, ι₂ x, x.2.2)
    apply Finset.sum_involution (fun x _ => ι x)
    · rintro ⟨p, q, k⟩ hx
      have hp := p.isLt; have hq := q.isLt; have hk := k.isLt
      have hmem : p.val < q.val ∧ (
          (k.val = p.val + 1 ∧ p.val + 1 < q.val) ∨
          (k.val = p.val ∧ 1 ≤ p.val) ∨
          (k.val = q.val + 1 ∧ q.val < m + 2) ∨
          (k.val = q.val ∧ p.val + 1 < q.val)) := by
        simpa only [Cancel, T, Finset.mem_filter, Finset.mem_univ, true_and] using hx
      have hmu : mu2 (ι₁ (p, q, k)) (ι₂ (p, q, k)) ∘ k.succAbove =
          mu2 p q ∘ k.succAbove := by
        funext a; apply Fin.ext
        have ha := a.isLt
        dsimp only [ι₁, ι₂, mu2, Function.comp_apply]
        simp only [Fin.succAbove, Fin.lt_def, Fin.val_castSucc, Fin.val_succ,
          apply_ite Fin.val, Fin.val_zero, Fin.val_one]
        change (if _ then 0 else if _ then 1 else 2) = (if _ then 0 else if _ then 1 else 2)
        split_ifs at * <;> omega
      have hnu : nu2 (ι₁ (p, q, k)) (ι₂ (p, q, k)) ∘ k.succAbove =
          nu2 p q ∘ k.succAbove := by
        funext a; apply Fin.ext
        have ha := a.isLt
        dsimp only [ι₁, ι₂, nu2, Function.comp_apply]
        simp only [Fin.succAbove, Fin.lt_def, Fin.val_castSucc, Fin.val_succ,
          apply_ite Fin.val]
        split_ifs at * <;> omega
      have hsign : (-1 : ℚ) ^ ((ι₁ (p, q, k)).val + (ι₂ (p, q, k)).val + 1 + k.val) =
          -((-1 : ℚ) ^ (p.val + q.val + 1 + k.val)) := by
        rcases hmem with ⟨hpq, h1 | h2 | h3 | h4⟩
        · have he : (ι₁ (p, q, k)).val + (ι₂ (p, q, k)).val + 1 + k.val =
              (p.val + q.val + 1 + k.val) + 1 := by
            dsimp only [ι₁, ι₂]; simp only [apply_ite Fin.val]; split_ifs; omega
          rw [he, pow_succ]; ring
        · have he : p.val + q.val + 1 + k.val =
              ((ι₁ (p, q, k)).val + (ι₂ (p, q, k)).val + 1 + k.val) + 1 := by
            dsimp only [ι₁, ι₂]; simp only [apply_ite Fin.val]; split_ifs <;> omega
          rw [he, pow_succ]; ring
        · have he : (ι₁ (p, q, k)).val + (ι₂ (p, q, k)).val + 1 + k.val =
              (p.val + q.val + 1 + k.val) + 1 := by
            dsimp only [ι₁, ι₂]; simp only [apply_ite Fin.val]; split_ifs <;> omega
          rw [he, pow_succ]; ring
        · have he : p.val + q.val + 1 + k.val =
              ((ι₁ (p, q, k)).val + (ι₂ (p, q, k)).val + 1 + k.val) + 1 := by
            dsimp only [ι₁, ι₂]; simp only [apply_ite Fin.val]; split_ifs <;> omega
          rw [he, pow_succ]; ring
      dsimp only [term, ι]
      rw [hmu, hnu, hsign, neg_smul, add_neg_cancel]
    · rintro ⟨p, q, k⟩ hx _ heq
      have hp := p.isLt; have hq := q.isLt; have hk := k.isLt
      have hmem : p.val < q.val ∧ (
          (k.val = p.val + 1 ∧ p.val + 1 < q.val) ∨
          (k.val = p.val ∧ 1 ≤ p.val) ∨
          (k.val = q.val + 1 ∧ q.val < m + 2) ∨
          (k.val = q.val ∧ p.val + 1 < q.val)) := by
        simpa only [Cancel, T, Finset.mem_filter, Finset.mem_univ, true_and] using hx
      have h1 : (ι₁ (p, q, k)).val = p.val := congrArg (fun z => z.1.val) heq
      have h2 : (ι₂ (p, q, k)).val = q.val := congrArg (fun z => z.2.1.val) heq
      dsimp only [ι₁, ι₂] at h1 h2
      simp only [apply_ite Fin.val] at h1 h2
      split_ifs at h1 h2 <;> omega
    · rintro ⟨p, q, k⟩ hx
      have hp := p.isLt; have hq := q.isLt; have hk := k.isLt
      have hmem : p.val < q.val ∧ (
          (k.val = p.val + 1 ∧ p.val + 1 < q.val) ∨
          (k.val = p.val ∧ 1 ≤ p.val) ∨
          (k.val = q.val + 1 ∧ q.val < m + 2) ∨
          (k.val = q.val ∧ p.val + 1 < q.val)) := by
        simpa only [Cancel, T, Finset.mem_filter, Finset.mem_univ, true_and] using hx
      simp only [Cancel, T, Finset.mem_filter, Finset.mem_univ, true_and]
      dsimp only [ι, ι₁, ι₂]
      simp only [apply_ite Fin.val]
      split_ifs <;> omega
    · rintro ⟨p, q, k⟩ hx
      have hp := p.isLt; have hq := q.isLt; have hk := k.isLt
      have hmem : p.val < q.val ∧ (
          (k.val = p.val + 1 ∧ p.val + 1 < q.val) ∨
          (k.val = p.val ∧ 1 ≤ p.val) ∨
          (k.val = q.val + 1 ∧ q.val < m + 2) ∨
          (k.val = q.val ∧ p.val + 1 < q.val)) := by
        simpa only [Cancel, T, Finset.mem_filter, Finset.mem_univ, true_and] using hx
      apply Prod.ext
      · apply Fin.ext
        change (ι₁ (ι₁ (p, q, k), ι₂ (p, q, k), k)).val = p.val
        dsimp only [ι₁, ι₂]; simp only [apply_ite Fin.val]; split_ifs <;> omega
      · apply Prod.ext
        · apply Fin.ext
          change (ι₂ (ι₁ (p, q, k), ι₂ (p, q, k), k)).val = q.val
          dsimp only [ι₁, ι₂]; simp only [apply_ite Fin.val]; split_ifs <;> omega
        · rfl
  have hF0 : ∑ x ∈ F0, term x = ezAtom1 e (simplexFace σ 0) τ := by
    unfold ezAtom1
    symm
    refine Finset.sum_bij (fun p : Fin (m + 2) => fun _ =>
      ((0 : Fin (m + 3)), p.succ, (0 : Fin (m + 4)))) ?_ ?_ ?_ ?_
    · intro p _
      simp only [F0, T, Finset.mem_filter, Finset.mem_univ, true_and]
      change 0 < p.val + 1 ∧ 0 = 0 ∧ 0 = 0
      omega
    · intro p₁ _ p₂ _ h
      exact Fin.succ_injective _ (Prod.mk.inj (Prod.mk.inj h).2).1
    · rintro ⟨p, q, k⟩ hx
      simp only [F0, T, Finset.mem_filter, Finset.mem_univ, true_and] at hx
      have hq := q.isLt
      refine ⟨⟨q.val - 1, by omega⟩, Finset.mem_univ _, ?_⟩
      apply Prod.ext (Fin.ext (by simp [hx.2.1]))
      apply Prod.ext (Fin.ext (by simp; omega)) (Fin.ext (by simp [hx.2.2]))
    · intro p _
      dsimp only [term]
      rw [prodSimplex_face_left]
      have hmu : (0 : Fin 3).succAbove ∘ mu1 p =
          mu2 (0 : Fin (m + 3)) p.succ ∘ (0 : Fin (m + 4)).succAbove := by
        funext a
        dsimp only [Function.comp_apply, mu1, mu2]
        rw [Fin.succAbove_zero]
        by_cases hap : a.val ≤ p.val
        · rw [if_pos hap, if_neg (by simp), if_pos (by simp; omega)]; decide
        · rw [if_neg hap, if_neg (by simp), if_neg (by simp; omega)]; decide
      have hnu : nu1 p = nu2 (0 : Fin (m + 3)) p.succ ∘ (0 : Fin (m + 4)).succAbove := by
        funext a; apply Fin.ext
        have hp := p.isLt; have ha := a.isLt
        simp only [nu1, nu2, Function.comp_apply, Fin.succAbove_zero, Fin.val_succ, Fin.val_zero,
          apply_ite Fin.val]
        (split_ifs <;> simp_all); omega
      have hpow : (-1 : ℚ) ^ p.val = (-1 : ℚ) ^ (0 + p.succ.val + 1 + 0) := by
        simp only [Fin.val_succ, zero_add, add_zero]
        rw [show p.val + 1 + 1 = p.val + 2 from rfl, pow_add]; norm_num
      rw [hmu, hnu, hpow]
      rfl
  have hF1 : ∑ x ∈ F1, term x = -ezAtom1 e (simplexFace σ 1) τ := by
    unfold ezAtom1
    rw [← Finset.sum_neg_distrib]
    symm
    refine Finset.sum_bij (fun p : Fin (m + 2) => fun _ =>
      (p.castSucc, p.succ, p.castSucc.succ)) ?_ ?_ ?_ ?_
    · intro p _
      simp only [F1, T, Finset.mem_filter, Finset.mem_univ, true_and]
      change p.val < p.val + 1 ∧ p.val + 1 = p.val + 1 ∧ p.val + 1 = p.val + 1
      omega
    · intro p₁ _ p₂ _ h
      exact Fin.castSucc_injective _ (Prod.mk.inj h).1
    · rintro ⟨p, q, k⟩ hx
      simp only [F1, T, Finset.mem_filter, Finset.mem_univ, true_and] at hx
      have hq := q.isLt
      refine ⟨⟨p.val, by omega⟩, Finset.mem_univ _, ?_⟩
      apply Prod.ext (Fin.ext (by simp))
      apply Prod.ext (Fin.ext (by simp [hx.2.1])) (Fin.ext (by simp [hx.2.2]))
    · intro p _
      dsimp only [term]
      rw [prodSimplex_face_left, ← neg_smul]
      have hmu : (1 : Fin 3).succAbove ∘ mu1 p =
          mu2 p.castSucc p.succ ∘ p.castSucc.succ.succAbove := by
        funext a
        dsimp only [Function.comp_apply, mu1, mu2]
        by_cases hap : a.val ≤ p.val
        · have hlt : a.castSucc < p.castSucc.succ := by
            simp only [Fin.lt_def, Fin.val_castSucc, Fin.val_succ]; omega
          rw [if_pos hap, Fin.succAbove_of_castSucc_lt _ _ hlt, if_pos (by simp [hap])]; decide
        · have hle : p.castSucc.succ ≤ a.castSucc := by
            simp only [Fin.le_def, Fin.val_castSucc, Fin.val_succ]; omega
          rw [if_neg hap, Fin.succAbove_of_le_castSucc _ _ hle,
            if_neg (by simp; omega), if_neg (by simp; omega)]; decide
      have hnu : nu1 p = nu2 p.castSucc p.succ ∘ p.castSucc.succ.succAbove := by
        funext a; apply Fin.ext
        have hp := p.isLt; have ha := a.isLt
        simp only [nu1, nu2, Function.comp_apply, Fin.succAbove, Fin.lt_def,
          Fin.val_castSucc, Fin.val_succ, apply_ite Fin.val]
        split_ifs at * <;> simp_all <;> omega
      have hpow : -((-1 : ℚ) ^ p.val) =
          (-1 : ℚ) ^ (p.castSucc.val + p.succ.val + 1 + p.castSucc.succ.val) := by
        simp only [Fin.val_castSucc, Fin.val_succ]
        have he : p.val + (p.val + 1) + 1 + (p.val + 1) = p.val + (2 * p.val + 3) := by omega
        rw [he, pow_add, show 2 * p.val + 3 = 2 * (p.val + 1) + 1 by omega,
          pow_add, pow_mul]; norm_num
      rw [hmu, hnu, hpow]
  have hF2 : ∑ x ∈ F2, term x = ezAtom1 e (simplexFace σ 2) τ := by
    unfold ezAtom1
    symm
    refine Finset.sum_bij (fun p : Fin (m + 2) => fun _ =>
      (p.castSucc, Fin.last (m + 2), Fin.last (m + 3))) ?_ ?_ ?_ ?_
    · intro p _
      have hp := p.isLt
      simp only [F2, T, Finset.mem_filter, Finset.mem_univ, true_and]
      change p.val < m + 2 ∧ m + 2 = m + 2 ∧ m + 3 = m + 3
      omega
    · intro p₁ _ p₂ _ h
      exact Fin.castSucc_injective _ (Prod.mk.inj h).1
    · rintro ⟨p, q, k⟩ hx
      simp only [F2, T, Finset.mem_filter, Finset.mem_univ, true_and] at hx
      refine ⟨⟨p.val, by omega⟩, Finset.mem_univ _, ?_⟩
      apply Prod.ext (Fin.ext (by simp))
      apply Prod.ext (Fin.ext (by simp [hx.2.1])) (Fin.ext (by simp [hx.2.2]))
    · intro p _
      dsimp only [term]
      rw [prodSimplex_face_left]
      have hmu : (2 : Fin 3).succAbove ∘ mu1 p =
          mu2 p.castSucc (Fin.last (m + 2)) ∘ (Fin.last (m + 3)).succAbove := by
        funext a
        have ha := a.isLt
        dsimp only [Function.comp_apply, mu1, mu2]
        rw [Fin.succAbove_last]
        by_cases hap : a.val ≤ p.val
        · rw [if_pos hap, if_pos (by simp [hap])]; decide
        · rw [if_neg hap, if_neg (by simp [hap]), if_pos (by simp; omega)]; decide
      have hnu : nu1 p = nu2 p.castSucc (Fin.last (m + 2)) ∘ (Fin.last (m + 3)).succAbove := by
        funext a; apply Fin.ext
        have hp := p.isLt; have ha := a.isLt
        simp only [nu1, nu2, Function.comp_apply, Fin.succAbove_last,
          Fin.val_castSucc, Fin.val_last, apply_ite Fin.val]
        (split_ifs at * <;> simp_all); omega
      have hpow : (-1 : ℚ) ^ p.val =
          (-1 : ℚ) ^ (p.castSucc.val + (Fin.last (m + 2)).val + 1 + (Fin.last (m + 3)).val) := by
        simp only [Fin.val_castSucc, Fin.val_last]
        have he : p.val + (m + 2) + 1 + (m + 3) = p.val + 2 * (m + 3) := by omega
        rw [he, pow_add, pow_mul]; norm_num
      rw [hmu, hnu, hpow]
  have hFtau : ∑ x ∈ Ftau, term x =
      ezProd e (Finsupp.single σ 1) (boundary m (Finsupp.single τ 1)) := by
    let Tprev := Finset.univ.filter (fun pq : Fin (m + 2) × Fin (m + 2) => pq.1.val < pq.2.val)
    have hRHS2 : ezProd e (Finsupp.single σ 1) (boundary m (Finsupp.single τ 1)) =
        ∑ y ∈ Tprev ×ˢ (Finset.univ : Finset (Fin (m + 2))),
          ((-1 : ℚ) ^ (y.1.1.val + y.1.2.val + 1 + y.2.val + 2)) •
            Finsupp.single (prodSimplex e σ (simplexFace τ y.2)
              (mu2 y.1.1 y.1.2) (nu2 y.1.1 y.1.2)) 1 := by
      simp only [ezProd, Finsupp.linearCombination_single, one_smul,
        OMA.R_wp_hodge_conjecture_R2_H3_R3.boundary_atom, map_sum, map_smul, ezAtom,
        Finset.smul_sum, smul_smul]
      rw [Finset.sum_product, Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun pq _ => ?_
      congr 1
      rw [pow_add, pow_add]; norm_num; ring
    rw [hRHS2]
    symm
    let φ₁ : (Fin (m + 2) × Fin (m + 2)) × Fin (m + 2) → Fin (m + 3) := fun y =>
      if y.2.val ≤ y.1.1.val then y.1.1.succ else y.1.1.castSucc
    let φ₂ : (Fin (m + 2) × Fin (m + 2)) × Fin (m + 2) → Fin (m + 3) := fun y =>
      if y.2.val ≤ y.1.1.val then y.1.2.succ
      else if y.2.val < y.1.2.val then y.1.2.succ
      else y.1.2.castSucc
    let φ₃ : (Fin (m + 2) × Fin (m + 2)) × Fin (m + 2) → Fin (m + 4) := fun y =>
      if y.2.val ≤ y.1.1.val then ⟨y.2.val, by omega⟩
      else if y.2.val < y.1.2.val then ⟨y.2.val + 1, by omega⟩
      else ⟨y.2.val + 2, by omega⟩
    let φ : (Fin (m + 2) × Fin (m + 2)) × Fin (m + 2) →
        Fin (m + 3) × Fin (m + 3) × Fin (m + 4) := fun y => (φ₁ y, φ₂ y, φ₃ y)
    refine Finset.sum_bij (fun y _ => φ y) ?_ ?_ ?_ ?_
    · rintro ⟨⟨p', q'⟩, j⟩ hy
      have hp' := p'.isLt; have hq' := q'.isLt; have hj := j.isLt
      have hpq' : p'.val < q'.val := (Finset.mem_filter.mp (Finset.mem_product.mp hy).1).2
      simp only [Ftau, T, Finset.mem_filter, Finset.mem_univ, true_and]
      dsimp only [φ, φ₁, φ₂, φ₃]
      simp only [apply_ite Fin.val, Fin.val_succ, Fin.val_castSucc]
      split_ifs <;> omega
    · rintro ⟨⟨p₁, q₁⟩, j₁⟩ hy₁ ⟨⟨p₂, q₂⟩, j₂⟩ hy₂ heq
      have hpq₁ : p₁.val < q₁.val := (Finset.mem_filter.mp (Finset.mem_product.mp hy₁).1).2
      have hpq₂ : p₂.val < q₂.val := (Finset.mem_filter.mp (Finset.mem_product.mp hy₂).1).2
      have h1 : (φ₁ ((p₁, q₁), j₁)).val = (φ₁ ((p₂, q₂), j₂)).val :=
        congrArg (fun z => z.1.val) heq
      have h2 : (φ₂ ((p₁, q₁), j₁)).val = (φ₂ ((p₂, q₂), j₂)).val :=
        congrArg (fun z => z.2.1.val) heq
      have h3 : (φ₃ ((p₁, q₁), j₁)).val = (φ₃ ((p₂, q₂), j₂)).val :=
        congrArg (fun z => z.2.2.val) heq
      dsimp only [φ₁, φ₂, φ₃] at h1 h2 h3
      simp only [apply_ite Fin.val, Fin.val_succ, Fin.val_castSucc] at h1 h2 h3
      have hp_eq : p₁.val = p₂.val := by split_ifs at h1 h2 h3 <;> omega
      have hq_eq : q₁.val = q₂.val := by split_ifs at h1 h2 h3 <;> omega
      have hj_eq : j₁.val = j₂.val := by split_ifs at h1 h2 h3 <;> omega
      exact Prod.ext (Prod.ext (Fin.ext hp_eq) (Fin.ext hq_eq)) (Fin.ext hj_eq)
    · rintro ⟨p, q, k⟩ hx
      have hp := p.isLt; have hq := q.isLt; have hk := k.isLt
      have hmem : p.val < q.val ∧ k.val ≠ p.val ∧ k.val ≠ p.val + 1 ∧
          k.val ≠ q.val ∧ k.val ≠ q.val + 1 := by
        simpa only [Ftau, T, Finset.mem_filter, Finset.mem_univ, true_and] using hx
      by_cases hkp : k.val < p.val
      · refine ⟨((⟨p.val - 1, by omega⟩, ⟨q.val - 1, by omega⟩), ⟨k.val, by omega⟩), ?_, ?_⟩
        · simp only [Tprev, Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and, and_true]
          omega
        · apply Prod.ext
          · apply Fin.ext; dsimp only [φ, φ₁]; simp only [apply_ite Fin.val, Fin.val_succ, Fin.val_castSucc]; split_ifs <;> omega
          · apply Prod.ext
            · apply Fin.ext; dsimp only [φ, φ₂]; simp only [apply_ite Fin.val, Fin.val_succ, Fin.val_castSucc]; split_ifs <;> omega
            · apply Fin.ext; dsimp only [φ, φ₃]; simp only [apply_ite Fin.val]; split_ifs <;> omega
      · by_cases hkq : k.val < q.val
        · refine ⟨((⟨p.val, by omega⟩, ⟨q.val - 1, by omega⟩), ⟨k.val - 1, by omega⟩), ?_, ?_⟩
          · simp only [Tprev, Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and, and_true]
            omega
          · apply Prod.ext
            · apply Fin.ext; dsimp only [φ, φ₁]; simp only [apply_ite Fin.val, Fin.val_succ, Fin.val_castSucc]; split_ifs <;> omega
            · apply Prod.ext
              · apply Fin.ext; dsimp only [φ, φ₂]; simp only [apply_ite Fin.val, Fin.val_succ, Fin.val_castSucc]; split_ifs <;> omega
              · apply Fin.ext; dsimp only [φ, φ₃]; simp only [apply_ite Fin.val]; split_ifs <;> omega
        · refine ⟨((⟨p.val, by omega⟩, ⟨q.val, by omega⟩), ⟨k.val - 2, by omega⟩), ?_, ?_⟩
          · simp only [Tprev, Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and, and_true]
            exact hmem.1
          · apply Prod.ext
            · apply Fin.ext; dsimp only [φ, φ₁]; simp only [apply_ite Fin.val, Fin.val_succ, Fin.val_castSucc]; split_ifs <;> omega
            · apply Prod.ext
              · apply Fin.ext; dsimp only [φ, φ₂]; simp only [apply_ite Fin.val, Fin.val_succ, Fin.val_castSucc]; split_ifs <;> omega
              · apply Fin.ext; dsimp only [φ, φ₃]; simp only [apply_ite Fin.val]; split_ifs <;> omega
    · rintro ⟨⟨p', q'⟩, j⟩ hy
      have hp' := p'.isLt; have hq' := q'.isLt; have hj := j.isLt
      have hpq' : p'.val < q'.val := (Finset.mem_filter.mp (Finset.mem_product.mp hy).1).2
      dsimp only [term, φ]
      rw [prodSimplex_face_right]
      have hpow : p'.val + q'.val + 1 + j.val + 2 =
          (φ₁ ((p', q'), j)).val + (φ₂ ((p', q'), j)).val + 1 +
            (φ₃ ((p', q'), j)).val := by
        dsimp only [φ₁, φ₂, φ₃]
        simp only [apply_ite Fin.val, Fin.val_succ, Fin.val_castSucc]
        split_ifs <;> omega
      have hmu : mu2 p' q' =
          mu2 (φ₁ ((p', q'), j)) (φ₂ ((p', q'), j)) ∘
            (φ₃ ((p', q'), j)).succAbove := by
        funext a; apply Fin.ext
        have ha := a.isLt
        dsimp only [φ₁, φ₂, φ₃, mu2, Function.comp_apply]
        simp only [Fin.succAbove, Fin.lt_def, Fin.val_castSucc, Fin.val_succ,
          apply_ite Fin.val, Fin.val_zero, Fin.val_one]
        change (if _ then 0 else if _ then 1 else 2) = (if _ then 0 else if _ then 1 else 2)
        split_ifs at * <;> omega
      have hnu : j.succAbove ∘ nu2 p' q' =
          nu2 (φ₁ ((p', q'), j)) (φ₂ ((p', q'), j)) ∘
            (φ₃ ((p', q'), j)).succAbove := by
        funext a; apply Fin.ext
        have ha := a.isLt
        dsimp only [φ₁, φ₂, φ₃, nu2, Function.comp_apply]
        simp only [Fin.succAbove, Fin.lt_def, Fin.val_castSucc, Fin.val_succ,
          apply_ite Fin.val]
        split_ifs at * <;> omega
      rw [hpow, hmu, hnu]
  have hF012 : ezAtom1 e (simplexFace σ 0) τ + (-ezAtom1 e (simplexFace σ 1) τ) +
      ezAtom1 e (simplexFace σ 2) τ =
      ezProd1 e (boundary 1 (Finsupp.single σ 1)) (Finsupp.single τ 1) := by
    rw [OMA.R_wp_hodge_conjecture_R2_H3_R3.boundary_atom]
    change _ = ezProd1 e (∑ i : Fin 3, ((-1 : ℚ) ^ i.val) • Finsupp.single (simplexFace σ i) 1)
      (Finsupp.single τ 1)
    rw [Fin.sum_univ_three]
    simp only [ezProd1, map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
      Finsupp.linearCombination_single, Fin.val_zero, Fin.val_one, Fin.val_two]
    norm_num
    try abel
  rw [hF0, hF1, hF2, hCancel, add_zero, hFtau, hF012]

private theorem boundary_ezProd {n N m : ℕ}
    (e : Fin (n + 1) × Fin 2 ≃ Fin (N + 1))
    (z : Chain 2 (HSpace 1)) (a₀ : Chain (m + 1) (HSpace n)) :
    boundary (m + 2) (ezProd e z a₀) =
      ezProd1 e (boundary 1 z) a₀ + ezProd e z (boundary m a₀) := by
  induction z using Finsupp.induction_linear with
  | zero => simp
  | add z₁ z₂ hz₁ hz₂ =>
    simp only [map_add, LinearMap.add_apply, hz₁, hz₂]
    abel
  | single σ p =>
    have hsp : Finsupp.single σ p = p • Finsupp.single σ (1 : ℚ) := by
      simp [Finsupp.smul_single]
    simp only [hsp, map_smul, LinearMap.smul_apply, ← smul_add]
    congr 1
    induction a₀ using Finsupp.induction_linear with
    | zero => simp
    | add a₁ a₂ ha₁ ha₂ =>
      simp only [map_add, ha₁, ha₂]
      abel
    | single τ q =>
      have hsq : Finsupp.single τ q = q • Finsupp.single τ (1 : ℚ) := by
        simp [Finsupp.smul_single]
      simp only [hsq, map_smul, ← smul_add]
      congr 1
      have hez : ezProd e (Finsupp.single σ 1) (Finsupp.single τ 1) = ezAtom e σ τ := by
        simp [ezProd, Finsupp.linearCombination_single]
      rw [hez, boundary_ezAtom]

private theorem ezProd_chainIn {n N t : ℕ}
    (e : Fin (n + 1) × Fin 2 ≃ Fin (N + 1))
    {Z : Set (HSpace n)} (hZ_alg : ProjAlg n Z)
    {z : Chain 2 (HSpace 1)}
    (hz : ChainIn {v | ∃ w : Fin 2 → ℂ, w ≠ 0 ∧ projPt w = v} z)
    {a₀ : Chain t (HSpace n)} (ha₀ : ChainIn Z a₀) :
    ChainIn (segreP1Set e Z) (ezProd e z a₀) := by
  obtain ⟨EZ, _, hEZ⟩ := hZ_alg
  apply OMA.R_wp_hodge_conjecture_R2_H3_R3.linear_in (ezProd e z) a₀
  intro τ hτ
  have h1 : ezProd e z (Finsupp.single τ 1) =
      (Finsupp.linearCombination ℚ fun σ => ezAtom e σ τ) z := by
    rw [← OMA.R_wp_hodge_conjecture_R2_H3_R3.atom_decomp z, map_sum, map_sum,
      LinearMap.sum_apply]
    refine Finset.sum_congr rfl fun σ _ => ?_
    simp [ezProd, Finsupp.linearCombination_single]
  rw [h1]
  apply OMA.R_wp_hodge_conjecture_R2_H3_R3.linear_in
    (Finsupp.linearCombination ℚ fun σ => ezAtom e σ τ) z
  intro σ hσ
  rw [Finsupp.linearCombination_single, one_smul]
  intro s hs x
  have hmem_pq : ∃ pq ∈ Finset.univ.filter
      (fun pq : Fin (t + 2) × Fin (t + 2) => pq.1.val < pq.2.val),
      s = prodSimplex e σ τ (mu2 pq.1 pq.2) (nu2 pq.1 pq.2) := by
    by_contra hnone
    push Not at hnone
    apply hs
    unfold ezAtom
    rw [Finsupp.finsetSum_apply]
    refine Finset.sum_eq_zero fun pq hpq => ?_
    rw [Finsupp.smul_apply, Finsupp.single_eq_of_ne (hnone pq hpq), smul_zero]
  obtain ⟨pq, _, rfl⟩ := hmem_pq
  obtain ⟨w, hw, hpw⟩ := hz σ hσ (_root_.stdSimplex.map (mu2 pq.1 pq.2) x)
  have hτZ : τ (_root_.stdSimplex.map (nu2 pq.1 pq.2) x) ∈ Z :=
    ha₀ τ hτ (_root_.stdSimplex.map (nu2 pq.1 pq.2) x)
  obtain ⟨z', hz', hpz', _⟩ := (hEZ _).mp hτZ
  refine ⟨z', w, hz', hw, hpz'.symm ▸ hτZ, ?_⟩
  change projPt (fun h => z' (e.symm h).1 * w (e.symm h).2) =
    kroneckerMap e (σ (_root_.stdSimplex.map (mu2 pq.1 pq.2) x))
      (τ (_root_.stdSimplex.map (nu2 pq.1 pq.2) x))
  rw [projPt_segre_eq_kronecker, hpw, hpz']

private theorem ezProd_aw_pairing {n N t : ℕ}
    (e : Fin (n + 1) × Fin 2 ≃ Fin (N + 1))
    {Z : Set (HSpace n)} (hZ_alg : ProjAlg n Z)
    {z : Chain 2 (HSpace 1)}
    (hz : ChainIn {v | ∃ w : Fin 2 → ℂ, w ≠ 0 ∧ projPt w = v} z)
    {α : Chain 2 (HSpace 1) →ₗ[ℚ] ℚ}
    (hα_deg : ∀ s : Simplex 2 (HSpace 1), z s ≠ 0 →
      ∀ m : Fin 3 → Fin 3, (∀ i : Fin 3, m i ≠ 2) →
        α (Finsupp.single (s.comp ⟨_root_.stdSimplex.map m,
          _root_.stdSimplex.continuous_map m⟩) 1) = 0)
    {a₀ : Chain t (HSpace n)} (ha₀ : ChainIn Z a₀)
    (L : Chain t (HSpace n) →ₗ[ℚ] ℚ) :
    let a : C(BarySimplex 2, BarySimplex (t + 2)) :=
      ⟨_root_.stdSimplex.map (fun i : Fin 3 => (⟨i.val, by omega⟩ : Fin (t + 3))),
        _root_.stdSimplex.continuous_map _⟩
    let b : C(BarySimplex t, BarySimplex (t + 2)) :=
      ⟨_root_.stdSimplex.map (fun i : Fin (t + 1) => (⟨2 + i.val, by omega⟩ : Fin (t + 3))),
        _root_.stdSimplex.continuous_map _⟩
    Finsupp.linearCombination ℚ (fun s : Simplex (t + 2) (HSpace N) =>
      α (Finsupp.single ((omaParameterMapC e).comp (s.comp a)) 1) *
        L (Finsupp.single ((omaFactorMapC e).comp (s.comp b)) 1))
      (ezProd e z a₀) = (α z) * (L a₀) := by
  intro a b
  obtain ⟨EZ, _, hEZ⟩ := hZ_alg
  let Φ : Chain (t + 2) (HSpace N) →ₗ[ℚ] ℚ :=
    Finsupp.linearCombination ℚ fun s : Simplex (t + 2) (HSpace N) =>
      α (Finsupp.single ((omaParameterMapC e).comp (s.comp a)) 1) *
        L (Finsupp.single ((omaFactorMapC e).comp (s.comp b)) 1)
  change Φ (ezProd e z a₀) = (α z) * (L a₀)
  have hatom : ∀ σ ∈ z.support, ∀ τ ∈ a₀.support,
      Φ (ezAtom e σ τ) = α (Finsupp.single σ 1) * L (Finsupp.single τ 1) := by
    intro σ hσ τ hτ
    have hσ_ne : z σ ≠ 0 := Finsupp.mem_support_iff.mp hσ
    have hτ_ne : a₀ τ ≠ 0 := Finsupp.mem_support_iff.mp hτ
    unfold ezAtom
    rw [map_sum]
    let pq0 : Fin (t + 2) × Fin (t + 2) := (⟨0, by omega⟩, ⟨1, by omega⟩)
    have hpq0 : pq0 ∈ Finset.univ.filter
        (fun pq : Fin (t + 2) × Fin (t + 2) => pq.1.val < pq.2.val) := by
      simp [pq0]
    rw [Finset.sum_eq_single pq0]
    · rw [map_smul, smul_eq_mul]
      have hpow0 : (-1 : ℚ) ^ (pq0.1.val + pq0.2.val + 1) = 1 := by
        simp [pq0]
      rw [hpow0, one_mul]
      dsimp only [Φ]
      rw [Finsupp.linearCombination_single, smul_eq_mul, one_mul]
      have hPa : (omaParameterMapC e).comp
          ((prodSimplex e σ τ (mu2 pq0.1 pq0.2) (nu2 pq0.1 pq0.2)).comp a) = σ := by
        apply ContinuousMap.ext
        intro x
        obtain ⟨z', hz', hpz', _⟩ :=
          (hEZ _).mp (ha₀ τ hτ_ne (_root_.stdSimplex.map (nu2 pq0.1 pq0.2) (a x)))
        change omaParameterMapC e (kroneckerMap e
          (σ (_root_.stdSimplex.map (mu2 pq0.1 pq0.2) (a x)))
          (τ (_root_.stdSimplex.map (nu2 pq0.1 pq0.2) (a x)))) = σ x
        rw [← hpz', omaParameterMap_kronecker e _ hz']
        change σ (_root_.stdSimplex.map (mu2 pq0.1 pq0.2)
          (_root_.stdSimplex.map (fun i : Fin 3 => (⟨i.val, by omega⟩ : Fin (t + 3))) x)) = σ x
        rw [_root_.stdSimplex.map_comp_apply]
        have hid : (mu2 pq0.1 pq0.2 ∘ fun i : Fin 3 => (⟨i.val, by omega⟩ : Fin (t + 3))) = id := by
          funext i; apply Fin.ext
          have hi := i.isLt
          simp only [mu2, pq0, Function.comp_apply, id_eq, apply_ite Fin.val,
            Fin.val_zero, Fin.val_one]
          change (if i.val ≤ 0 then 0 else if i.val ≤ 1 then 1 else 2) = i.val
          split_ifs <;> omega
        rw [hid, _root_.stdSimplex.map_id_apply]
      have hFb : (omaFactorMapC e).comp
          ((prodSimplex e σ τ (mu2 pq0.1 pq0.2) (nu2 pq0.1 pq0.2)).comp b) = τ := by
        apply ContinuousMap.ext
        intro x
        obtain ⟨w, hw, hpw⟩ := hz σ hσ_ne (_root_.stdSimplex.map (mu2 pq0.1 pq0.2) (b x))
        change omaFactorMapC e (kroneckerMap e
          (σ (_root_.stdSimplex.map (mu2 pq0.1 pq0.2) (b x)))
          (τ (_root_.stdSimplex.map (nu2 pq0.1 pq0.2) (b x)))) = τ x
        rw [← hpw, omaFactorMap_kronecker e hw]
        change τ (_root_.stdSimplex.map (nu2 pq0.1 pq0.2)
          (_root_.stdSimplex.map (fun i : Fin (t + 1) => (⟨2 + i.val, by omega⟩ : Fin (t + 3))) x)) = τ x
        rw [_root_.stdSimplex.map_comp_apply]
        have hid : (nu2 pq0.1 pq0.2 ∘ fun i : Fin (t + 1) =>
            (⟨2 + i.val, by omega⟩ : Fin (t + 3))) = id := by
          funext i; apply Fin.ext
          simp only [nu2, pq0, Function.comp_apply, id_eq, apply_ite Fin.val]
          split_ifs <;> omega
        rw [hid, _root_.stdSimplex.map_id_apply]
      rw [hPa, hFb]
    · intro pq hpq hne
      have hlt : pq.1.val < pq.2.val := (Finset.mem_filter.mp hpq).2
      have hq2 : 2 ≤ pq.2.val := by
        by_contra hlt2
        apply hne
        exact Prod.ext (Fin.ext (by dsimp only [pq0]; omega))
          (Fin.ext (by dsimp only [pq0]; omega))
      rw [map_smul, smul_eq_mul]
      dsimp only [Φ]
      rw [Finsupp.linearCombination_single, smul_eq_mul, one_mul]
      let m_front : Fin 3 → Fin 3 := fun i => mu2 pq.1 pq.2 ⟨i.val, by omega⟩
      have hPa_deg : (omaParameterMapC e).comp
          ((prodSimplex e σ τ (mu2 pq.1 pq.2) (nu2 pq.1 pq.2)).comp a) =
          σ.comp ⟨_root_.stdSimplex.map m_front, _root_.stdSimplex.continuous_map m_front⟩ := by
        apply ContinuousMap.ext
        intro x
        obtain ⟨z', hz', hpz', _⟩ :=
          (hEZ _).mp (ha₀ τ hτ_ne (_root_.stdSimplex.map (nu2 pq.1 pq.2) (a x)))
        change omaParameterMapC e (kroneckerMap e
          (σ (_root_.stdSimplex.map (mu2 pq.1 pq.2) (a x)))
          (τ (_root_.stdSimplex.map (nu2 pq.1 pq.2) (a x)))) =
          σ (_root_.stdSimplex.map m_front x)
        rw [← hpz', omaParameterMap_kronecker e _ hz']
        change σ (_root_.stdSimplex.map (mu2 pq.1 pq.2)
          (_root_.stdSimplex.map (fun i : Fin 3 => (⟨i.val, by omega⟩ : Fin (t + 3))) x)) = _
        rw [_root_.stdSimplex.map_comp_apply]
        rfl
      have hm_ne2 : ∀ i : Fin 3, m_front i ≠ 2 := by
        intro i hi
        have := congrArg Fin.val hi
        have hi_lt := i.isLt
        simp only [m_front, mu2, apply_ite Fin.val, Fin.val_zero, Fin.val_one] at this
        change (if i.val ≤ pq.1.val then 0 else if i.val ≤ pq.2.val then 1 else 2) = 2 at this
        split_ifs at this <;> omega
      rw [hPa_deg, hα_deg σ hσ_ne m_front hm_ne2, zero_mul, mul_zero]
    · intro hnot; exact (hnot hpq0).elim
  conv_lhs => rw [← OMA.R_wp_hodge_conjecture_R2_H3_R3.atom_decomp z,
    ← OMA.R_wp_hodge_conjecture_R2_H3_R3.atom_decomp a₀]
  simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul]
  have hL_sum : L a₀ = ∑ τ ∈ a₀.support, a₀ τ * L (Finsupp.single τ 1) := by
    conv_lhs => rw [← OMA.R_wp_hodge_conjecture_R2_H3_R3.atom_decomp a₀]
    rw [map_sum]
    refine Finset.sum_congr rfl fun τ _ => by rw [map_smul, smul_eq_mul]
  have hα_sum : α z = ∑ σ ∈ z.support, z σ * α (Finsupp.single σ 1) := by
    conv_lhs => rw [← OMA.R_wp_hodge_conjecture_R2_H3_R3.atom_decomp z]
    rw [map_sum]
    refine Finset.sum_congr rfl fun σ _ => by rw [map_smul, smul_eq_mul]
  rw [mul_comm (α z) (L a₀), hL_sum, hα_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun τ hτ => ?_
  rw [Finset.mul_sum z.support, Finset.mul_sum z.support]
  refine Finset.sum_congr rfl fun σ hσ => ?_
  have hez : ezProd e (Finsupp.single σ 1) (Finsupp.single τ 1) = ezAtom e σ τ := by
    simp [ezProd, Finsupp.linearCombination_single]
  rw [hez, hatom σ hσ τ hτ]
  ring

end EilenbergZilberShuffle

/-! ## Section 3. Main Reduction Theorem `H1 → H2 → OMA.R_wp_hodge_conjecture_R2_H3_R3.H1` -/

theorem main : H1 → H2 → OMA.R_wp_hodge_conjecture_R2_H3_R3.H1 := by
  intro hP1 hSingle n d X hX k j hkj hjd hj2k _r _B _S c hcX hcSm hcCyc hPer hStart L hL_bd hLc
  obtain ⟨z_P1, hz_in, hz_cyc, α, hα_bd, hα_deg, hα_ne⟩ := hP1
  obtain ⟨Z, hZX, hZ_small, a₀, ha₀_in, ha₀_cyc, hLa₀⟩ :=
    hSingle n d X hX k j hkj hjd hj2k c hcX hcSm hcCyc hPer hStart L hL_bd hLc
  let N : ℕ := 2 * n + 1
  let e : Fin (n + 1) × Fin 2 ≃ Fin (N + 1) :=
    Fintype.equivOfCardEq (by simp [N]; omega)
  let Y : Set (HSpace N) := segreP1Set e Z
  let F : C(HSpace N, HSpace n) := omaFactorMapC e
  let P : C(HSpace N, HSpace 1) := omaParameterMapC e
  let u : Chain (2 * k + 2) (HSpace N) := ezProd e z_P1 a₀
  refine ⟨N, e, Y, F, P, α, u,
    smallSupport_segre_P1 e hZ_small, ?_, ?_, hα_bd,
    ezProd_chainIn e hZ_small.1 hz_in ha₀_in, ?_, ?_⟩
  · intro y hy
    rcases hy with ⟨z, w, hz, hw, hzZ, rfl⟩
    obtain ⟨hF, hP⟩ := oma_partial_traces_recover_segre e hz hw
    exact ⟨z, w, hz, hw, rfl, hZX hzZ, hF, hP⟩
  · intro z w hz hw
    exact (oma_partial_traces_recover_segre e hz hw).2
  · have hk_pos : 1 ≤ 2 * k := by omega
    obtain ⟨m, hm⟩ : ∃ m : ℕ, 2 * k = m + 1 := ⟨2 * k - 1, by omega⟩
    have hu_cyc : ∀ (r : ℕ) (hrm : r = m + 1) (a' : Chain r (HSpace n)),
        IsCycle a' → IsCycle (ezProd e z_P1 a') := by
      rintro _ rfl a' ha'
      change boundary (m + 2) (ezProd e z_P1 a') = 0
      change boundary 1 z_P1 = 0 at hz_cyc
      change boundary m a' = 0 at ha'
      rw [boundary_ezProd, hz_cyc, ha', map_zero, LinearMap.zero_apply, map_zero, add_zero]
    exact hu_cyc (2 * k) hm a₀ ha₀_cyc
  · rw [ezProd_aw_pairing e hZ_small.1 hz_in hα_deg ha₀_in L]
    exact mul_ne_zero hα_ne hLa₀

end OMA.R_wp_hodge_conjecture_R2_H3_R3_H1_R2
