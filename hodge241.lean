import Mathlib

namespace OMAHodgeConjectureBridgeAndReductionArchitecture

section OMAHodgeFramework

variable
  {HSpace : ℕ → Type}
  (SmoothProj : (n d : ℕ) → Set (HSpace n) → Prop)
  (SmallSupport : (n k : ℕ) → Set (HSpace n) → Prop)
  (Chain : ℕ → ℕ → Type)
  [∀ m n, AddCommGroup (Chain m n)]
  [∀ m n, Module ℚ (Chain m n)]
  (ChainIn : ∀ {m n}, Set (HSpace n) → Chain m n → Prop)
  (IsSmoothChain : ∀ {m n}, Chain m n → Prop)
  (IsCycle : ∀ {m n}, Chain m n → Prop)
  (AmbientForm : ℕ → ℕ → Type)
  (OffDiagonalTest : ∀ {n}, Set (HSpace n) → ℕ → (k : ℕ) → AmbientForm n (2 * k) → Prop)
  (period : ∀ {n m}, AmbientForm n m → Chain m n → ℂ)
  (boundary : ∀ (n m : ℕ), Chain (m + 1) n → Chain m n)

def HasOMAHodgeSupport {n : ℕ} (X : Set (HSpace n)) (k : ℕ) (c : Chain (2 * k) n) : Prop :=
  ∃ Y : Set (HSpace n), Y ⊆ X ∧ SmallSupport n k Y ∧
    ∃ a : Chain (2 * k) n, ChainIn Y a ∧ IsCycle a ∧
      ∃ b : Chain (2 * k + 1) n, ChainIn X b ∧ boundary n (2 * k) b = c - a

def IsOMAHodgeCycle {n : ℕ} (X : Set (HSpace n)) (d k : ℕ) (c : Chain (2 * k) n) : Prop :=
  ChainIn X c ∧ IsSmoothChain c ∧ IsCycle c ∧
    ∀ ω : AmbientForm n (2 * k), OffDiagonalTest X d k ω → period ω c = 0

theorem oma_hodge_edge_k0
    (h_bd_zero : ∀ {n m}, boundary n m 0 = 0)
    (h_in_zero : ∀ {n m} (S : Set (HSpace n)), ChainIn (m := m) S 0)
    (h_supp0 : ∀ {n} (X : Set (HSpace n)) (c : Chain 0 n),
      ChainIn X c → ∃ Y, Y ⊆ X ∧ SmallSupport n 0 Y ∧ ChainIn Y c)
    {n : ℕ} (X : Set (HSpace n)) (c : Chain 0 n)
    (hc_in : ChainIn X c) (hc_cyc : IsCycle c) :
    HasOMAHodgeSupport SmallSupport Chain ChainIn IsCycle boundary X 0 c := by
  obtain ⟨Y, hYX, hYs, hYc⟩ := h_supp0 X c hc_in
  refine ⟨Y, hYX, hYs, c, hYc, hc_cyc, 0, h_in_zero X, ?_⟩
  rw [h_bd_zero, sub_self]

theorem oma_hodge_edge_kd
    (h_bd_zero : ∀ {n m}, boundary n m 0 = 0)
    (h_in_zero : ∀ {n m} (S : Set (HSpace n)), ChainIn (m := m) S 0)
    (h_proj_supp : ∀ {n d} (X : Set (HSpace n)), SmoothProj n d X → SmallSupport n d X)
    {n d : ℕ} (X : Set (HSpace n)) (hX : SmoothProj n d X) (c : Chain (2 * d) n)
    (hc_in : ChainIn X c) (hc_cyc : IsCycle c) :
    HasOMAHodgeSupport SmallSupport Chain ChainIn IsCycle boundary X d c := by
  refine ⟨X, Set.Subset.refl X, h_proj_supp X hX, c, hc_in, hc_cyc, 0, h_in_zero X, ?_⟩
  rw [h_bd_zero, sub_self]

theorem oma_hodge_zero
    (h_bd_zero : ∀ {n m}, boundary n m 0 = 0)
    (h_in_zero : ∀ {n m} (S : Set (HSpace n)), ChainIn (m := m) S 0)
    (h_cyc_zero : ∀ {n m}, IsCycle (0 : Chain m n))
    (h_supp_empty : ∀ {n k}, SmallSupport n k ∅)
    {n k : ℕ} (X : Set (HSpace n)) :
    HasOMAHodgeSupport SmallSupport Chain ChainIn IsCycle boundary X k 0 := by
  refine ⟨∅, Set.empty_subset X, h_supp_empty, 0, h_in_zero ∅, h_cyc_zero, 0, h_in_zero X, ?_⟩
  rw [h_bd_zero, sub_self]

theorem oma_hodge_add
    (h_bd_add : ∀ {n m} (b₁ b₂ : Chain (m + 1) n), boundary n m (b₁ + b₂) = boundary n m b₁ + boundary n m b₂)
    (h_in_add : ∀ {n m} {S : Set (HSpace n)} {c₁ c₂ : Chain m n}, ChainIn S c₁ → ChainIn S c₂ → ChainIn S (c₁ + c₂))
    (h_in_mono : ∀ {n m} {S₁ S₂ : Set (HSpace n)} {c : Chain m n}, S₁ ⊆ S₂ → ChainIn S₁ c → ChainIn S₂ c)
    (h_cyc_add : ∀ {n m} {c₁ c₂ : Chain m n}, IsCycle c₁ → IsCycle c₂ → IsCycle (c₁ + c₂))
    (h_supp_union : ∀ {n k} {Y₁ Y₂ : Set (HSpace n)},
      SmallSupport n k Y₁ → SmallSupport n k Y₂ → SmallSupport n k (Y₁ ∪ Y₂))
    {n k : ℕ} {X : Set (HSpace n)} {c₁ c₂ : Chain (2 * k) n}
    (h₁ : HasOMAHodgeSupport SmallSupport Chain ChainIn IsCycle boundary X k c₁)
    (h₂ : HasOMAHodgeSupport SmallSupport Chain ChainIn IsCycle boundary X k c₂) :
    HasOMAHodgeSupport SmallSupport Chain ChainIn IsCycle boundary X k (c₁ + c₂) := by
  rcases h₁ with ⟨Y₁, hY₁X, hY₁s, a₁, ha₁_in, ha₁_cyc, b₁, hb₁_in, hb₁_eq⟩
  rcases h₂ with ⟨Y₂, hY₂X, hY₂s, a₂, ha₂_in, ha₂_cyc, b₂, hb₂_in, hb₂_eq⟩
  refine ⟨Y₁ ∪ Y₂, Set.union_subset hY₁X hY₂X, h_supp_union hY₁s hY₂s,
          a₁ + a₂,
          h_in_add (h_in_mono Set.subset_union_left ha₁_in) (h_in_mono Set.subset_union_right ha₂_in),
          h_cyc_add ha₁_cyc ha₂_cyc,
          b₁ + b₂,
          h_in_add hb₁_in hb₂_in, ?_⟩
  rw [h_bd_add, hb₁_eq, hb₂_eq]
  abel

theorem oma_hodge_smul
    (h_bd_smul : ∀ {n m} (q : ℚ) (b : Chain (m + 1) n), boundary n m (q • b) = q • boundary n m b)
    (h_in_smul : ∀ {n m} {S : Set (HSpace n)} (q : ℚ) {c : Chain m n}, ChainIn S c → ChainIn S (q • c))
    (h_cyc_smul : ∀ {n m} (q : ℚ) {c : Chain m n}, IsCycle c → IsCycle (q • c))
    {n k : ℕ} {X : Set (HSpace n)} (q : ℚ) {c : Chain (2 * k) n}
    (h : HasOMAHodgeSupport SmallSupport Chain ChainIn IsCycle boundary X k c) :
    HasOMAHodgeSupport SmallSupport Chain ChainIn IsCycle boundary X k (q • c) := by
  rcases h with ⟨Y, hYX, hYs, a, ha_in, ha_cyc, b, hb_in, hb_eq⟩
  refine ⟨Y, hYX, hYs, q • a, h_in_smul q ha_in, h_cyc_smul q ha_cyc, q • b, h_in_smul q hb_in, ?_⟩
  rw [h_bd_smul, hb_eq, smul_sub]

theorem oma_hodge_list_rational_span
    (h_bd_zero : ∀ {n m}, boundary n m 0 = 0)
    (h_bd_add : ∀ {n m} (b₁ b₂ : Chain (m + 1) n), boundary n m (b₁ + b₂) = boundary n m b₁ + boundary n m b₂)
    (h_bd_smul : ∀ {n m} (q : ℚ) (b : Chain (m + 1) n), boundary n m (q • b) = q • boundary n m b)
    (h_in_zero : ∀ {n m} (S : Set (HSpace n)), ChainIn (m := m) S 0)
    (h_in_add : ∀ {n m} {S : Set (HSpace n)} {c₁ c₂ : Chain m n}, ChainIn S c₁ → ChainIn S c₂ → ChainIn S (c₁ + c₂))
    (h_in_smul : ∀ {n m} {S : Set (HSpace n)} (q : ℚ) {c : Chain m n}, ChainIn S c → ChainIn S (q • c))
    (h_in_mono : ∀ {n m} {S₁ S₂ : Set (HSpace n)} {c : Chain m n}, S₁ ⊆ S₂ → ChainIn S₁ c → ChainIn S₂ c)
    (h_cyc_zero : ∀ {n m}, IsCycle (0 : Chain m n))
    (h_cyc_add : ∀ {n m} {c₁ c₂ : Chain m n}, IsCycle c₁ → IsCycle c₂ → IsCycle (c₁ + c₂))
    (h_cyc_smul : ∀ {n m} (q : ℚ) {c : Chain m n}, IsCycle c → IsCycle (q • c))
    (h_supp_empty : ∀ {n k}, SmallSupport n k ∅)
    (h_supp_union : ∀ {n k} {Y₁ Y₂ : Set (HSpace n)},
      SmallSupport n k Y₁ → SmallSupport n k Y₂ → SmallSupport n k (Y₁ ∪ Y₂))
    {n k : ℕ} (X : Set (HSpace n)) (L : List (ℚ × Chain (2 * k) n))
    (hL : ∀ p ∈ L, HasOMAHodgeSupport SmallSupport Chain ChainIn IsCycle boundary X k p.2) :
    HasOMAHodgeSupport SmallSupport Chain ChainIn IsCycle boundary X k
      (L.map (fun p => p.1 • p.2)).sum := by
  induction L with
  | nil =>
    simp only [List.map_nil, List.sum_nil]
    exact oma_hodge_zero SmallSupport Chain ChainIn IsCycle boundary
      h_bd_zero h_in_zero h_cyc_zero h_supp_empty X
  | cons hd tl ih =>
    simp only [List.map_cons, List.sum_cons]
    have h_hd := oma_hodge_smul SmallSupport Chain ChainIn IsCycle boundary
      h_bd_smul h_in_smul h_cyc_smul hd.1 (hL hd (by simp))
    have h_tl := ih (fun p hp => hL p (by simp [hp]))
    exact oma_hodge_add SmallSupport Chain ChainIn IsCycle boundary
      h_bd_add h_in_add h_in_mono h_cyc_add h_supp_union h_hd h_tl

theorem oma_hodge_master_reduction_theorem
    (h_bd_zero : ∀ {n m}, boundary n m 0 = 0)
    (h_in_zero : ∀ {n m} (S : Set (HSpace n)), ChainIn (m := m) S 0)
    (h_proj_supp : ∀ {n d} (X : Set (HSpace n)), SmoothProj n d X → SmallSupport n d X)
    (h_supp0 : ∀ {n} (X : Set (HSpace n)) (c : Chain 0 n),
      ChainIn X c → ∃ Y, Y ⊆ X ∧ SmallSupport n 0 Y ∧ ChainIn Y c)
    (h_H1_lefschetz_11 :
      ∀ (n d : ℕ) (X : Set (HSpace n)), SmoothProj n d X → 2 ≤ d →
        ∀ c : Chain (2 * (d - 1)) n, IsOMAHodgeCycle Chain ChainIn IsSmoothChain IsCycle AmbientForm OffDiagonalTest period X d (d - 1) c →
          HasOMAHodgeSupport SmallSupport Chain ChainIn IsCycle boundary X (d - 1) c)
    (h_H2_hard_lefschetz_curves :
      ∀ (n d : ℕ) (X : Set (HSpace n)), SmoothProj n d X → 3 ≤ d →
        ∀ c : Chain (2 * 1) n, IsOMAHodgeCycle Chain ChainIn IsSmoothChain IsCycle AmbientForm OffDiagonalTest period X d 1 c →
          HasOMAHodgeSupport SmallSupport Chain ChainIn IsCycle boundary X 1 c)
    (h_H3_millennium_core :
      ∀ (n d : ℕ) (X : Set (HSpace n)), SmoothProj n d X →
        ∀ k : ℕ, 2 ≤ k → k + 2 ≤ d →
          ∀ c : Chain (2 * k) n, IsOMAHodgeCycle Chain ChainIn IsSmoothChain IsCycle AmbientForm OffDiagonalTest period X d k c →
            HasOMAHodgeSupport SmallSupport Chain ChainIn IsCycle boundary X k c) :
    ∀ (n d : ℕ) (X : Set (HSpace n)), SmoothProj n d X →
    ∀ k : ℕ, k ≤ d →
    ∀ c : Chain (2 * k) n, ChainIn X c → IsSmoothChain c → IsCycle c →
    (∀ ω : AmbientForm n (2 * k), OffDiagonalTest X d k ω → period ω c = 0) →
    HasOMAHodgeSupport SmallSupport Chain ChainIn IsCycle boundary X k c := by
  intro n d X hX k hkd c hc_in hc_sm hc_cyc hper
  by_cases hk0 : k = 0
  · subst hk0
    exact oma_hodge_edge_k0 SmallSupport Chain ChainIn IsCycle boundary
      h_bd_zero h_in_zero h_supp0 X c hc_in hc_cyc
  · by_cases hkeqd : k = d
    · subst hkeqd
      exact oma_hodge_edge_kd SmoothProj SmallSupport Chain ChainIn IsCycle boundary
        h_bd_zero h_in_zero h_proj_supp X hX c hc_in hc_cyc
    · by_cases hkd1 : k = d - 1
      · subst hkd1
        exact h_H1_lefschetz_11 n d X hX (by omega) c ⟨hc_in, hc_sm, hc_cyc, hper⟩
      · by_cases hk1 : k = 1
        · subst hk1
          exact h_H2_hard_lefschetz_curves n d X hX (by omega) c ⟨hc_in, hc_sm, hc_cyc, hper⟩
        · exact h_H3_millennium_core n d X hX k (by omega) (by omega) c ⟨hc_in, hc_sm, hc_cyc, hper⟩

end OMAHodgeFramework

end OMAHodgeConjectureBridgeAndReductionArchitecture

#print axioms OMAHodgeConjectureBridgeAndReductionArchitecture.oma_hodge_list_rational_span
#print axioms OMAHodgeConjectureBridgeAndReductionArchitecture.oma_hodge_master_reduction_theorem
