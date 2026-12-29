import Proposal.ChMonomials
import Proposal.ChMultiplication
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Prod
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Data.Finset.Max

/-!
# Three-layer orbit multiplication, unimodular middle layer, and strict growth for `cycle-hesse`

Certifies over every field `K` of characteristic `∉ {2, 3, 5}`:
1. Unimodular middle-layer spanning (`S1 * S1_inv = 1`) and separation (`S2_inv * S2 = 1`);
2. Rectangular domination trees (depth ≤ 2, `μ = id`, root `0`) for both `M2 f * M1 e`
   and `M1 fᵀ * M2 eᵀ`;
3. The full three-layer opposite-prime dichotomy `nonsplit_dichotomy_3layer`.
-/

set_option autoImplicit false
noncomputable section

namespace CycleHesse.StrictGrowth3

open CycleHesse.Monomials CycleHesse.Multiplication
open scoped BigOperators

section OrderedMaps

variable {K I J : Type*} [Field K] [Fintype I] [Fintype J]
  [LinearOrder I] [LinearOrder J]

def Leads (x : I → K) (i : I) : Prop :=
  x i ≠ 0 ∧ ∀ j, i < j → x j = 0

private theorem exists_leading (x : I → K) (hx : x ≠ 0) : ∃ i, Leads x i := by
  classical
  let s : Finset I := Finset.univ.filter (fun i => x i ≠ 0)
  have hs : s.Nonempty := by
    by_contra hn
    apply hx
    funext i
    by_contra hi
    exact hn ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩⟩
  refine ⟨s.max' hs, (Finset.mem_filter.mp (s.max'_mem hs)).2, ?_⟩
  intro j hj
  by_contra hn
  exact (not_le_of_gt hj) (s.le_max' _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hn⟩))

def pivots (W : Submodule K (I → K)) : Finset I := by
  classical
  exact Finset.univ.filter (fun i => ∃ x : W, Leads x.val i)

theorem mem_pivots (W : Submodule K (I → K)) (i : I) :
    i ∈ pivots W ↔ ∃ x : W, Leads x.val i := by
  classical
  simp only [pivots, Finset.mem_filter, Finset.mem_univ, true_and]

theorem card_pivots (W : Submodule K (I → K)) :
    (pivots W).card = Module.finrank K W := by
  classical
  let S := pivots W
  let r : W →ₗ[K] (S → K) :=
    { toFun := fun x i => x.val i.val
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hr : Function.Injective r := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro x hx
    by_contra hne
    have hval : x.val ≠ 0 := fun h => hne (Subtype.ext h)
    obtain ⟨i, hi⟩ := exists_leading x.val hval
    have him : i ∈ S := (mem_pivots W i).mpr ⟨x, hi⟩
    have h0 : x.val i = 0 := congrFun hx ⟨i, him⟩
    exact hi.1 h0
  have hle1 : Module.finrank K W ≤ S.card := by
    have := LinearMap.finrank_le_finrank_of_injective hr
    simpa only [Module.finrank_fintype_fun_eq_card, Fintype.card_coe] using this
  have hle2 : S.card ≤ Module.finrank K W := by
    have hex : ∀ i : S, ∃ x : W, Leads x.val i.val := fun i => (mem_pivots W i.val).mp i.property
    choose v hv using hex
    have hli : LinearIndependent K v := by
      rw [Fintype.linearIndependent_iff]
      intro c hc
      by_contra hne
      let t : Finset S := Finset.univ.filter (fun i => c i ≠ 0)
      have ht : t.Nonempty := by
        by_contra hn
        apply hne; intro i; by_contra hi
        exact hn ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩⟩
      let m : S := t.max' ht
      have hm_ne : c m ≠ 0 := (Finset.mem_filter.mp (t.max'_mem ht)).2
      have h0 : (∑ i : S, c i • (v i).val) m.val = 0 := by
        have := congrArg (fun x : W => x.val m.val) hc
        simpa only [Submodule.coe_sum, SetLike.val_smul, Finset.sum_apply,
          Pi.smul_apply, smul_eq_mul, Submodule.coe_zero, Pi.zero_apply] using this
      rw [Finset.sum_apply] at h0
      rw [Finset.sum_eq_single m] at h0
      · exact mul_ne_zero hm_ne (hv m).1 (by simpa only [Pi.smul_apply, smul_eq_mul] using h0)
      · intro i _ him
        by_cases hci : c i = 0
        · simp [hci]
        · have him_lt : i < m := lt_of_le_of_ne
            (t.le_max' i (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hci⟩)) him
          have : (v i).val m.val = 0 := (hv i).2 m.val him_lt
          simp [this]
      · exact fun h => (h (Finset.mem_univ m)).elim
    simpa only [Fintype.card_coe] using hli.fintype_card_le_finrank
  exact le_antisymm hle2 hle1

def Dominates (M : Matrix J I K) (i : I) (j : J) : Prop :=
  M j i ≠ 0 ∧ ∀ k l, k ≤ i → j ≤ l → (k ≠ i ∨ l ≠ j) → M l k = 0

omit [Fintype J] in
theorem leading_mulVec {M : Matrix J I K} {x : I → K} {i : I} {j : J}
    (hx : Leads x i) (hM : Dominates M i j) : Leads (M.mulVec x) j := by
  classical
  constructor
  · change (∑ k, M j k * x k) ≠ 0
    rw [Finset.sum_eq_single i]
    · exact mul_ne_zero hM.1 hx.1
    · intro k _ hki
      rcases lt_or_gt_of_ne hki with hk | hk
      · rw [hM.2 k j hk.le le_rfl (Or.inl hki), zero_mul]
      · rw [hx.2 k hk, mul_zero]
    · exact fun hn => (hn (Finset.mem_univ i)).elim
  · intro l hl
    change (∑ k, M l k * x k) = 0
    apply Finset.sum_eq_zero
    intro k _
    by_cases hk : k ≤ i
    · rw [hM.2 k l hk hl.le (Or.inr hl.ne'), zero_mul]
    · rw [hx.2 k (lt_of_not_ge hk), mul_zero]

theorem pivot_image {D : Type*} (M : D → Matrix J I K)
    (U : Submodule K (I → K)) (T : Submodule K (J → K))
    (hm : ∀ d x, x ∈ U → (M d).mulVec x ∈ T)
    {i : I} {j : J} (hi : i ∈ pivots U) (d : D) (hd : Dominates (M d) i j) :
    j ∈ pivots T := by
  obtain ⟨x, hx⟩ := (mem_pivots U i).mp hi
  exact (mem_pivots T j).mpr ⟨⟨_, hm d x x.property⟩, leading_mulVec hx hd⟩

end OrderedMaps

section UnimodularMiddle

def piv1 : Fin 26 → Fin 8 × Fin 6 :=
  ![(0, 2), (0, 4), (0, 5), (1, 2), (1, 4), (1, 5), (2, 1), (2, 2),
    (2, 3), (2, 4), (2, 5), (3, 1), (3, 2), (3, 4), (4, 2), (4, 3),
    (4, 5), (5, 0), (5, 3), (5, 4), (5, 5), (6, 2), (6, 3), (6, 5),
    (7, 3), (7, 5)]

def piv2 : Fin 26 → Fin 8 × Fin 6 :=
  ![(0, 0), (0, 1), (0, 2), (0, 4), (0, 5), (1, 0), (1, 1), (1, 2),
    (1, 4), (1, 5), (2, 0), (2, 1), (2, 3), (2, 4), (3, 0), (3, 1),
    (3, 2), (3, 3), (4, 1), (4, 2), (4, 3), (4, 4), (5, 1), (5, 2),
    (5, 4), (6, 3)]

def S1 : Matrix (Fin 26) (Fin 26) ℤ :=
  Matrix.of fun i j => M1 (piv1 j).1 i (piv1 j).2

def S2 : Matrix (Fin 26) (Fin 26) ℤ :=
  Matrix.of fun i j => M2 (piv2 i).1 (piv2 i).2 j

def S1_inv : Matrix (Fin 26) (Fin 26) ℤ :=
  !![
    1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    0, 0, -1, 0, 0, -1, 0, 0, 0, 0, 0, 1, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    0, 0, 0, -1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 1, 0, 0, 1, 1, 0, 1, 0, -1, 0, 0, 0, 0;
    0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    0, 0, 0, 1, 0, 0, 1, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, -1, -2, 0, 0, 0, -2, 0, -1, 0, 1, 1, 0, 0, 0;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    0, 0, 0, 0, 0, 0, 0, 0, 0, -2, 0, 0, 1, 2, 0, 0, 0, 2, 1, 1, 0, -1, -1, 0, 0, 0;
    0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0;
    0, 0, 1, 0, 0, 1, 0, 0, 0, 0, -1, -1, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, -1, 0, 0, -1, -1, 0, 0, 0, 1, 0, 0, 0, 0;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, -1, 0, 0, 0, -1, 0, -1, 0, 1, 0, 0, 0, 0;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 1, 1, 0, 0, 0, 1, 0, 1, 0, -1, 0, 0, 0, 0;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 1, 0;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 1, 0, 0;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1
  ]

def S2_inv : Matrix (Fin 26) (Fin 26) ℤ :=
  !![
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 1, 1, 0, 0, 0, 0, -1, 0, 1, 0, 0, 0, 0, 0, -1, -1;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0;
    0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0;
    0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, -1, 0, 0, 0, 0, 1, 0, -1, 0, 0, 0, 0, 0, 1, 1;
    0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 1, 0, 0, 0, 0, -1, 0, 1, 0, 0, 0, 0, 0, -1, 0;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0;
    0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    -1, 1, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0;
    -1, 1, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1, -1, 1, 0, 0, 0, 0;
    0, -1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    1, -1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0;
    1, -1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 1, -1, 0, 0, 0, 0;
    0, 0, -1, -1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0
  ]

theorem S1_unimodular : S1 * S1_inv = 1 := by decide +kernel
theorem S2_unimodular : S2_inv * S2 = 1 := by decide +kernel

end UnimodularMiddle

section DominationWitnesses

def compFast (e f : Fin 8) (a c : Fin 6) : ℤ :=
  (M2 f * M1 e) c a

def revCompFast (e f : Fin 8) (c a : Fin 6) : ℤ :=
  ((M1 f).transpose * (M2 e).transpose) a c

abbrev DomInt (M : Fin 6 → Fin 6 → ℤ) (i j : Fin 6) : Prop :=
  (M i j = 1 ∨ M i j = 2) ∧ ∀ k l : Fin 6, k ≤ i → j ≤ l → (k ≠ i ∨ l ≠ j) → M k l = 0

def fwdFromParent : Fin 6 → Fin 6 := ![0, 0, 1, 0, 0, 0]
def fwdToParent   : Fin 6 → Fin 6 := ![0, 0, 0, 0, 0, 1]
def fwdBaseWitness : Fin 6 → Fin 8 × Fin 8 := ![(2, 3), (2, 3), (3, 4), (2, 6), (0, 7), (0, 7)]
def fwdFromWitness : Fin 6 → Fin 8 × Fin 8 := ![(2, 3), (1, 5), (3, 3), (6, 6), (1, 7), (5, 7)]
def fwdToWitness   : Fin 6 → Fin 8 × Fin 8 := ![(2, 3), (1, 3), (0, 3), (2, 2), (2, 4), (0, 1)]

def revFromParent : Fin 6 → Fin 6 := ![0, 0, 0, 0, 0, 1]
def revToParent   : Fin 6 → Fin 6 := ![0, 0, 0, 1, 0, 0]
def revBaseWitness : Fin 6 → Fin 8 × Fin 8 := ![(2, 3), (2, 3), (3, 4), (2, 6), (0, 7), (0, 7)]
def revFromWitness : Fin 6 → Fin 8 × Fin 8 := ![(2, 3), (1, 3), (0, 3), (2, 2), (2, 4), (0, 1)]
def revToWitness   : Fin 6 → Fin 8 × Fin 8 := ![(2, 3), (1, 5), (5, 5), (2, 7), (1, 7), (5, 7)]

theorem fwdFrom_root : ∀ i, fwdFromParent^[2] i = 0 := by decide +kernel
theorem fwdTo_root   : ∀ i, fwdToParent^[2] i = 0 := by decide +kernel
theorem revFrom_root : ∀ i, revFromParent^[2] i = 0 := by decide +kernel
theorem revTo_root   : ∀ i, revToParent^[2] i = 0 := by decide +kernel

theorem fwdBase_verified : ∀ i, DomInt (compFast (fwdBaseWitness i).1 (fwdBaseWitness i).2) i i := by
  decide +kernel
theorem fwdFrom_verified : ∀ i, DomInt (compFast (fwdFromWitness i).1 (fwdFromWitness i).2) (fwdFromParent i) i := by
  decide +kernel
theorem fwdTo_verified   : ∀ i, DomInt (compFast (fwdToWitness i).1 (fwdToWitness i).2) i (fwdToParent i) := by
  decide +kernel

theorem revBase_verified : ∀ i, DomInt (revCompFast (revBaseWitness i).1 (revBaseWitness i).2) i i := by
  decide +kernel
theorem revFrom_verified : ∀ i, DomInt (revCompFast (revFromWitness i).1 (revFromWitness i).2) (revFromParent i) i := by
  decide +kernel
theorem revTo_verified   : ∀ i, DomInt (revCompFast (revToWitness i).1 (revToWitness i).2) i (revToParent i) := by
  decide +kernel

private theorem closed_eq_univ_2 (p q : Fin 6 → Fin 6)
    (hp : ∀ i, p^[2] i = 0) (hq : ∀ i, q^[2] i = 0)
    (S : Finset (Fin 6)) (hs : S.Nonempty)
    (hfrom : ∀ i, p i ∈ S → i ∈ S) (hto : ∀ i, i ∈ S → q i ∈ S) :
    S = Finset.univ := by
  obtain ⟨i, hi⟩ := hs
  have h0 : (0 : Fin 6) ∈ S := by
    have h1 := hto i hi
    have h2 := hto (q i) h1
    have hqi : q (q i) = 0 := by simpa only [Function.iterate_succ_apply', Function.iterate_zero_apply] using hq i
    rwa [hqi] at h2
  ext j
  simp only [Finset.mem_univ, iff_true]
  have h1 : p j ∈ S := by
    have hpj : p (p j) = 0 := by
      simpa only [Function.iterate_succ_apply', Function.iterate_zero_apply] using hp j
    exact hfrom (p j) (hpj ▸ h0)
  exact hfrom j h1

theorem growth_of_domination {K D : Type*} [Field K]
    (M : D → Matrix (Fin 6) (Fin 6) K)
    (p q : Fin 6 → Fin 6) (hp : ∀ i, p^[2] i = 0) (hq : ∀ i, q^[2] i = 0)
    (dBase dFrom dTo : Fin 6 → D)
    (hBase : ∀ i, Dominates (M (dBase i)) i i)
    (hFrom : ∀ i, Dominates (M (dFrom i)) (p i) i)
    (hTo   : ∀ i, Dominates (M (dTo i)) i (q i))
    (U T : Submodule K (Fin 6 → K))
    (hm : ∀ d x, x ∈ U → (M d).mulVec x ∈ T) :
    Module.finrank K U ≤ Module.finrank K T ∧
      (U ≠ ⊥ → U ≠ ⊤ → Module.finrank K U < Module.finrank K T) := by
  have hsub : pivots U ⊆ pivots T := fun i hi =>
    pivot_image M U T hm hi (dBase i) (hBase i)
  have hle : Module.finrank K U ≤ Module.finrank K T := by
    rw [← card_pivots U, ← card_pivots T]
    exact Finset.card_le_card hsub
  refine ⟨hle, fun hb ht => ?_⟩
  by_contra hlt
  have heq : pivots U = pivots T := Finset.eq_of_subset_of_card_le hsub (by
    rw [card_pivots U, card_pivots T]; omega)
  have hne : (pivots U).Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro he
    have h0 : Module.finrank K U = 0 := by rw [← card_pivots U, he, Finset.card_empty]
    exact hb (Submodule.finrank_eq_zero.mp h0)
  have huniv : pivots U = Finset.univ := closed_eq_univ_2 p q hp hq (pivots U) hne
    (fun i hi => heq ▸ pivot_image M U T hm hi (dFrom i) (hFrom i))
    (fun i hi => heq ▸ pivot_image M U T hm hi (dTo i) (hTo i))
  have htop : Module.finrank K U = 6 := by
    rw [← card_pivots U, huniv]; simp
  exact ht (Submodule.eq_top_of_finrank_eq (by simpa [Module.finrank_fin_fun] using htop))

end DominationWitnesses

section Operators

variable (K : Type*) [Field K]

abbrev VA := Fin 6 → K
abbrev VB := Fin 26 → K
abbrev VC := Fin 6 → K
abbrev V := VA K × VB K × VC K

def piA : V K →ₗ[K] VA K := LinearMap.fst K (VA K) (VB K × VC K)
def piB : V K →ₗ[K] VB K :=
  (LinearMap.fst K (VB K) (VC K)).comp (LinearMap.snd K (VA K) (VB K × VC K))
def piC : V K →ₗ[K] VC K :=
  (LinearMap.snd K (VB K) (VC K)).comp (LinearMap.snd K (VA K) (VB K × VC K))

def inA : VA K →ₗ[K] V K := LinearMap.inl K (VA K) (VB K × VC K)
def inB : VB K →ₗ[K] V K :=
  (LinearMap.inr K (VA K) (VB K × VC K)).comp (LinearMap.inl K (VB K) (VC K))
def inC : VC K →ₗ[K] V K :=
  (LinearMap.inr K (VA K) (VB K × VC K)).comp (LinearMap.inr K (VB K) (VC K))

structure ForwardGauge
    (Fup : Fin 8 → Matrix (Fin 26) (Fin 6) K)
    (Fdn : Fin 8 → Matrix (Fin 6) (Fin 26) K) where
  dA : Fin 6 → Kˣ
  dB : Fin 26 → Kˣ
  dC : Fin 6 → Kˣ
  sE : Fin 8 → Kˣ
  up_eq : ∀ e b a, Fup e b a = (sE e * dB b * (dA a)⁻¹ : Kˣ) * (upMult e a b : K)
  dn_eq : ∀ e c b, Fdn e c b = (sE e * dC c * (dB b)⁻¹ : Kˣ) * (dnMult e b c : K)

structure ReverseGauge
    (Gdn : Fin 8 → Matrix (Fin 26) (Fin 6) K)
    (Gup : Fin 8 → Matrix (Fin 6) (Fin 26) K) where
  dA : Fin 6 → Kˣ
  dB : Fin 26 → Kˣ
  dC : Fin 6 → Kˣ
  sE : Fin 8 → Kˣ
  dn_eq : ∀ e b c, Gdn e b c = (sE e * dB b * (dC c)⁻¹ : Kˣ) * (dnMult e b c : K)
  up_eq : ∀ e a b, Gup e a b = (sE e * dA a * (dB b)⁻¹ : Kˣ) * (upMult e a b : K)

end Operators

section ThreeLayers

variable (K : Type*) [Field K]

def forwardBlock (Fup : Matrix (Fin 26) (Fin 6) K)
    (Fdn : Matrix (Fin 6) (Fin 26) K) : V K →ₗ[K] V K :=
  (inB K).comp (Fup.mulVecLin.comp (piA K)) +
    (inC K).comp (Fdn.mulVecLin.comp (piB K))

@[simp] theorem forwardBlock_apply
    (Fup : Matrix (Fin 26) (Fin 6) K) (Fdn : Matrix (Fin 6) (Fin 26) K)
    (x : V K) : forwardBlock K Fup Fdn x = (0, Fup.mulVec x.1, Fdn.mulVec x.2.1) := by
  refine Prod.ext (add_zero _) (Prod.ext (add_zero _) (zero_add _))

def reverseBlock (Gdn : Matrix (Fin 26) (Fin 6) K)
    (Gup : Matrix (Fin 6) (Fin 26) K) : V K →ₗ[K] V K :=
  (inB K).comp (Gdn.mulVecLin.comp (piC K)) +
    (inA K).comp (Gup.mulVecLin.comp (piB K))

def ForwardStable (Fup : Fin 8 → Matrix (Fin 26) (Fin 6) K)
    (Fdn : Fin 8 → Matrix (Fin 6) (Fin 26) K) (W : Submodule K (V K)) : Prop :=
  ∀ e x, x ∈ W → forwardBlock K (Fup e) (Fdn e) x ∈ W

def ReverseStable (Gdn : Fin 8 → Matrix (Fin 26) (Fin 6) K)
    (Gup : Fin 8 → Matrix (Fin 6) (Fin 26) K) (W : Submodule K (V K)) : Prop :=
  ∀ e x, x ∈ W → reverseBlock K (Gdn e) (Gup e) x ∈ W

structure ForwardProperties (Fup : Fin 8 → Matrix (Fin 26) (Fin 6) K)
    (Fdn : Fin 8 → Matrix (Fin 6) (Fin 26) K) : Prop where
  growth : ∀ U T : Submodule K (Fin 6 → K),
    (∀ e f x, x ∈ U → (Fdn f).mulVec ((Fup e).mulVec x) ∈ T) →
    Module.finrank K U ≤ Module.finrank K T ∧
      (U ≠ ⊥ → U ≠ ⊤ → Module.finrank K U < Module.finrank K T)
  spanning : ∀ T : Submodule K (Fin 26 → K),
    (∀ e x, (Fup e).mulVec x ∈ T) → T = ⊤
  separating : ∀ x, (∀ e, (Fdn e).mulVec x = 0) → x = 0

variable {K}
variable {Fup : Fin 8 → Matrix (Fin 26) (Fin 6) K}
  {Fdn : Fin 8 → Matrix (Fin 6) (Fin 26) K}

theorem forward_cap_growth (hF : ForwardProperties K Fup Fdn)
    (W : Submodule K (V K)) (hW : ForwardStable K Fup Fdn W) :
    Module.finrank K (W.map (piA K)) ≤ Module.finrank K (W.comap (inC K)) ∧
      (W.map (piA K) ≠ ⊥ → W.map (piA K) ≠ ⊤ →
        Module.finrank K (W.map (piA K)) < Module.finrank K (W.comap (inC K))) := by
  apply hF.growth
  rintro e f a ⟨x, hx, rfl⟩
  have h := hW f _ (hW e x hx)
  change inC K ((Fdn f).mulVec ((Fup e).mulVec (piA K x))) ∈ W
  simpa only [forwardBlock_apply, Matrix.mulVec_zero, inC, piA, LinearMap.comp_apply,
    LinearMap.inr_apply, LinearMap.fst_apply] using h

theorem forward_bot (hF : ForwardProperties K Fup Fdn)
    (W : Submodule K (V K)) (hW : ForwardStable K Fup Fdn W)
    (hA : W.map (piA K) = ⊥) (hC : W.map (piC K) = ⊥) : W = ⊥ := by
  apply bot_unique
  intro x hx
  have ha : x.1 = 0 := by
    have h : piA K x ∈ W.map (piA K) := ⟨x, hx, rfl⟩
    rwa [hA, Submodule.mem_bot] at h
  have hc : x.2.2 = 0 := by
    have h : piC K x ∈ W.map (piC K) := ⟨x, hx, rfl⟩
    rwa [hC, Submodule.mem_bot] at h
  have hb : x.2.1 = 0 := by
    apply hF.separating
    intro e
    have h : piC K (forwardBlock K (Fup e) (Fdn e) x) ∈ W.map (piC K) :=
      ⟨_, hW e x hx, rfl⟩
    rw [hC, Submodule.mem_bot] at h
    simpa only [piC, LinearMap.comp_apply, LinearMap.snd_apply, forwardBlock_apply] using h
  change x = 0
  exact Prod.ext ha (Prod.ext hb hc)

theorem forward_top (hF : ForwardProperties K Fup Fdn)
    (W : Submodule K (V K)) (hW : ForwardStable K Fup Fdn W)
    (hA : W.map (piA K) = ⊤) : W = ⊤ := by
  have hdim := (forward_cap_growth hF W hW).1
  have hcap : W.comap (inC K) = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    apply le_antisymm (Submodule.finrank_le _)
    rw [hA, finrank_top] at hdim
    exact hdim
  have hcmem : ∀ c, inC K c ∈ W := fun c => by
    change c ∈ W.comap (inC K); rw [hcap]; trivial
  have hB : W.comap (inB K) = ⊤ := by
    apply hF.spanning
    intro e a
    have ha : a ∈ W.map (piA K) := by rw [hA]; trivial
    obtain ⟨x, hx, hxa⟩ := ha
    have hstep := hW e x hx
    have hsub := W.sub_mem hstep (hcmem ((Fdn e).mulVec x.2.1))
    change inB K ((Fup e).mulVec a) ∈ W
    have heq : forwardBlock K (Fup e) (Fdn e) x - inC K ((Fdn e).mulVec x.2.1) =
        inB K ((Fup e).mulVec a) := by
      rw [forwardBlock_apply, ← hxa]
      refine Prod.ext (by simp [inB, inC]) (Prod.ext (by simp [inB, inC, piA]) (by simp [inB, inC]))
    rwa [heq] at hsub
  have hbmem : ∀ b, inB K b ∈ W := fun b => by
    change b ∈ W.comap (inB K); rw [hB]; trivial
  rw [eq_top_iff]
  intro x _
  have ha : x.1 ∈ W.map (piA K) := by rw [hA]; trivial
  obtain ⟨y, hy, hya⟩ := ha
  have hx : x = y + inB K (x.2.1 - y.2.1) + inC K (x.2.2 - y.2.2) := by
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · change x.1 = y.1 + 0 + 0; rw [add_zero, add_zero]; exact hya.symm
    · change x.2.1 = y.2.1 + (x.2.1 - y.2.1) + 0; ring
    · change x.2.2 = y.2.2 + 0 + (x.2.2 - y.2.2); ring
  rw [hx]
  exact W.add_mem (W.add_mem hy (hbmem _)) (hcmem _)

def flipSpace (K : Type*) [Field K] : V K ≃ₗ[K] V K where
  toFun x := (x.2.2, x.2.1, x.1)
  invFun x := (x.2.2, x.2.1, x.1)
  left_inv x := by rcases x with ⟨a, b, c⟩; rfl
  right_inv x := by rcases x with ⟨a, b, c⟩; rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem flip_map_piA (W : Submodule K (V K)) :
    (W.map (flipSpace K).toLinearMap).map (piA K) = W.map (piC K) := by
  ext c; simp [flipSpace, piA, piC]

theorem flip_map_piC (W : Submodule K (V K)) :
    (W.map (flipSpace K).toLinearMap).map (piC K) = W.map (piA K) := by
  ext a; simp only [Submodule.mem_map, flipSpace, piA, piC, LinearEquiv.coe_coe,
    LinearMap.comp_apply, LinearMap.fst_apply, LinearMap.snd_apply]
  exact ⟨fun ⟨_, ⟨x, hx, rfl⟩, h⟩ => ⟨x, hx, h⟩, fun ⟨x, hx, h⟩ => ⟨(x.2.2, x.2.1, x.1), ⟨x, hx, rfl⟩, h⟩⟩

theorem flip_stable {Gdn : Fin 8 → Matrix (Fin 26) (Fin 6) K}
    {Gup : Fin 8 → Matrix (Fin 6) (Fin 26) K} {W : Submodule K (V K)}
    (hW : ReverseStable K Gdn Gup W) :
    ForwardStable K Gdn Gup (W.map (flipSpace K).toLinearMap) := by
  rintro e _ ⟨x, hx, rfl⟩
  refine ⟨reverseBlock K (Gdn e) (Gup e) x, hW e x hx, ?_⟩
  simp [flipSpace, forwardBlock, reverseBlock, inA, inB, inC, piA, piB, piC]

theorem dichotomy_of_properties {L : Type*} [Field L]
    (Gdn : Fin 8 → Matrix (Fin 26) (Fin 6) L)
    (Gup : Fin 8 → Matrix (Fin 6) (Fin 26) L)
    (hF : ForwardProperties K Fup Fdn)
    (hG : ForwardProperties L Gdn Gup)
    (W : Submodule K (V K)) (W' : Submodule L (V L))
    (hW : ForwardStable K Fup Fdn W) (hW' : ReverseStable L Gdn Gup W')
    (hA : Module.finrank K (W.map (piA K)) = Module.finrank L (W'.map (piA L)))
    (hC : Module.finrank K (W.map (piC K)) = Module.finrank L (W'.map (piC L))) :
    (W = ⊥ ∧ W' = ⊥) ∨ (W = ⊤ ∧ W' = ⊤) := by
  let U' := W'.map (flipSpace L).toLinearMap
  have hU' : ForwardStable L Gdn Gup U' := flip_stable hW'
  have hU'A : U'.map (piA L) = W'.map (piC L) := flip_map_piA W'
  have hU'C : U'.map (piC L) = W'.map (piA L) := flip_map_piC W'
  have hcapW : W.comap (inC K) ≤ W.map (piC K) := fun x hx => ⟨inC K x, hx, rfl⟩
  have hcapU' : U'.comap (inC L) ≤ U'.map (piC L) := fun x hx => ⟨inC L x, hx, rfl⟩
  have h1 := forward_cap_growth hF W hW
  have h2 := forward_cap_growth hG U' hU'
  have hAC : Module.finrank K (W.map (piA K)) ≤ Module.finrank K (W.map (piC K)) :=
    le_trans h1.1 (Submodule.finrank_mono hcapW)
  have hCA : Module.finrank K (W.map (piC K)) ≤ Module.finrank K (W.map (piA K)) := by
    rw [hC, hA, ← hU'A, ← hU'C]
    exact le_trans h2.1 (Submodule.finrank_mono hcapU')
  by_cases hAbot : W.map (piA K) = ⊥
  · left
    have hC0 : Module.finrank K (W.map (piC K)) = 0 := by
      have : Module.finrank K (W.map (piA K)) = 0 := by rw [hAbot]; simp
      omega
    have hCbot : W.map (piC K) = ⊥ := Submodule.finrank_eq_zero.mp hC0
    have hA'bot : W'.map (piA L) = ⊥ := Submodule.finrank_eq_zero.mp (by rw [← hA, hAbot]; simp)
    have hC'bot : W'.map (piC L) = ⊥ := Submodule.finrank_eq_zero.mp (by rw [← hC, hCbot]; simp)
    have hU'bot : U' = ⊥ := forward_bot hG U' hU' (hU'A ▸ hC'bot) (hU'C ▸ hA'bot)
    exact ⟨forward_bot hF W hW hAbot hCbot, (Submodule.map_eq_bot_iff.mp hU'bot)⟩
  · by_cases hAtop : W.map (piA K) = ⊤
    · right
      have hCtop : W'.map (piC L) = ⊤ := Submodule.eq_top_of_finrank_eq (by
        have h6 : Module.finrank K (W.map (piA K)) = 6 := by
          rw [hAtop, finrank_top, Module.finrank_fin_fun]
        have : Module.finrank K (W.map (piC K)) = 6 := le_antisymm
          (by simpa [Module.finrank_fin_fun] using Submodule.finrank_le (W.map (piC K))) (by omega)
        simpa [Module.finrank_fin_fun] using hC.symm.trans this)
      have hU'top : U' = ⊤ := forward_top hG U' hU' (hU'A ▸ hCtop)
      exact ⟨forward_top hF W hW hAtop, (Submodule.map_eq_top_iff.mp hU'top)⟩
    · exfalso
      have hlt : Module.finrank K (W.map (piA K)) < Module.finrank K (W.map (piC K)) :=
        lt_of_lt_of_le (h1.2 hAbot hAtop) (Submodule.finrank_mono hcapW)
      omega

end ThreeLayers

section GaugeProperties

private theorem upMult_eq_M1 (e : Fin 8) (a : Fin 6) (b : Fin 26) :
    (upMult e a b : ℤ) = M1 e b a := by
  revert e a b; decide +kernel

private theorem dnMult_eq_M2 (e : Fin 8) (b : Fin 26) (c : Fin 6) :
    (dnMult e b c : ℤ) = M2 e c b := by
  revert e b c; decide +kernel

variable {K : Type*} [Field K] [NeZero (2 : K)]

private theorem cast_dominates {N : Fin 6 → Fin 6 → ℤ} {M : Matrix (Fin 6) (Fin 6) K}
    {i j : Fin 6} (dL dR : Fin 6 → Kˣ) (s : Kˣ)
    (hM : ∀ l k, M l k = (s * dL l * (dR k)⁻¹ : Kˣ) * (N k l : K))
    (hN : DomInt N i j) : Dominates M i j := by
  constructor
  · rw [hM j i]
    have hval : (N i j : K) ≠ 0 := by
      rcases hN.1 with h1 | h2
      · rw [h1]; simp
      · rw [h2]; simpa using NeZero.ne (2 : K)
    exact mul_ne_zero (Units.ne_zero _) hval
  · intro k l hk hl hne
    rw [hM l k, hN.2 k l hk hl hne, Int.cast_zero, mul_zero]

theorem ForwardGauge.properties
    {Fup : Fin 8 → Matrix (Fin 26) (Fin 6) K}
    {Fdn : Fin 8 → Matrix (Fin 6) (Fin 26) K}
    (g : ForwardGauge K Fup Fdn) : ForwardProperties K Fup Fdn where
  growth U T hm := by
    let M : Fin 8 × Fin 8 → Matrix (Fin 6) (Fin 6) K := fun p => Fdn p.2 * Fup p.1
    have hM (p : Fin 8 × Fin 8) (c a : Fin 6) :
        M p c a = ((g.sE p.2 * g.sE p.1) * g.dC c * (g.dA a)⁻¹ : Kˣ) *
          (compFast p.1 p.2 a c : K) := by
      simp only [M, Matrix.mul_apply, g.dn_eq, g.up_eq, compFast, Int.cast_sum, Int.cast_mul,
        ← upMult_eq_M1, ← dnMult_eq_M2, Int.cast_natCast, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro b _
      have hb : (g.dB b : K)⁻¹ * (g.dB b : K) = 1 := inv_mul_cancel₀ (Units.ne_zero _)
      simp only [Units.val_mul, Units.val_inv_eq_inv_val]
      linear_combination (g.sE p.2 : K) * (g.sE p.1 : K) * (g.dC c : K) * (g.dA a : K)⁻¹ *
        (dnMult p.2 b c : K) * (upMult p.1 a b : K) * hb
    exact growth_of_domination M fwdFromParent fwdToParent fwdFrom_root fwdTo_root
      fwdBaseWitness fwdFromWitness fwdToWitness
      (fun i => cast_dominates g.dC g.dA _ (hM _) (fwdBase_verified i))
      (fun i => cast_dominates g.dC g.dA _ (hM _) (fwdFrom_verified i))
      (fun i => cast_dominates g.dC g.dA _ (hM _) (fwdTo_verified i))
      U T (fun p x hx => by simpa [M, Matrix.mulVec_mulVec] using hm p.1 p.2 x hx)
  spanning T hT := by
    rw [eq_top_iff]
    intro v _
    have hv : v = ∑ j : Fin 26,
        (((g.sE (piv1 j).1 * (g.dA (piv1 j).2)⁻¹ : Kˣ)⁻¹ : K) *
          ∑ i : Fin 26, (S1_inv j i : K) * ((g.dB i : K)⁻¹ * v i)) •
          (Fup (piv1 j).1).mulVec (Pi.single (piv1 j).2 1) := by
      funext k
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Matrix.mulVec_single,
        MulOpposite.op_one, one_smul, Matrix.col_apply, g.up_eq, ← upMult_eq_M1, Int.cast_natCast]
      have hS : ∀ i : Fin 26,
          ∑ j : Fin 26, (M1 (piv1 j).1 k (piv1 j).2 : K) * (S1_inv j i : K) =
            if k = i then 1 else 0 := by
        intro i
        have := congrArg (fun M : Matrix (Fin 26) (Fin 26) ℤ => (M k i : K)) S1_unimodular
        simpa [Matrix.mul_apply, S1, Matrix.one_apply, Int.cast_sum, Int.cast_mul] using this
      calc v k = (g.dB k : K) * ((g.dB k : K)⁻¹ * v k) := by
            rw [mul_inv_cancel_left₀ (Units.ne_zero _)]
        _ = (g.dB k : K) * ∑ i : Fin 26, (if k = i then (1 : K) else 0) * ((g.dB i : K)⁻¹ * v i) := by
            simp
        _ = (g.dB k : K) * ∑ i : Fin 26,
              (∑ j : Fin 26, (M1 (piv1 j).1 k (piv1 j).2 : K) * (S1_inv j i : K)) *
                ((g.dB i : K)⁻¹ * v i) := by
            congr 1; exact Finset.sum_congr rfl fun i _ => by rw [hS i]
        _ = _ := by
            simp only [Finset.sum_mul, Finset.mul_sum]
            rw [Finset.sum_comm]
            apply Finset.sum_congr rfl; intro j _
            apply Finset.sum_congr rfl; intro i _
            simp only [Units.val_mul, Units.val_inv_eq_inv_val]
            have h1 : (g.sE (piv1 j).1 : K)⁻¹ * (g.sE (piv1 j).1 : K) = 1 :=
              inv_mul_cancel₀ (Units.ne_zero _)
            have h2 : (g.dA (piv1 j).2 : K) * (g.dA (piv1 j).2 : K)⁻¹ = 1 :=
              mul_inv_cancel₀ (Units.ne_zero _)
            calc (g.dB k : K) * ((M1 (piv1 j).1 k (piv1 j).2 : K) * (S1_inv j i : K) *
                  ((g.dB i : K)⁻¹ * v i))
                = ((g.sE (piv1 j).1 : K)⁻¹ * (g.sE (piv1 j).1 : K)) *
                  ((g.dA (piv1 j).2 : K) * (g.dA (piv1 j).2 : K)⁻¹) *
                  ((g.dB k : K) * ((M1 (piv1 j).1 k (piv1 j).2 : K) * (S1_inv j i : K) *
                  ((g.dB i : K)⁻¹ * v i))) := by rw [h1, h2, one_mul, one_mul]
              _ = _ := by simp only [mul_inv, inv_inv, ← upMult_eq_M1, ← dnMult_eq_M2, Int.cast_natCast]; ring
    rw [hv]
    exact T.sum_mem fun j _ => T.smul_mem _ (hT _ _)
  separating x hx := by
    funext k
    have hrow (i : Fin 26) :
        ∑ j : Fin 26, (M2 (piv2 i).1 (piv2 i).2 j : K) * ((g.dB j : K)⁻¹ * x j) = 0 := by
      have h0 := congrFun (hx (piv2 i).1) (piv2 i).2
      simp only [Matrix.mulVec, dotProduct, g.dn_eq, ← dnMult_eq_M2, Int.cast_natCast,
        Units.val_mul, Units.val_inv_eq_inv_val, Pi.zero_apply] at h0
      have hfac : (g.sE (piv2 i).1 : K) * (g.dC (piv2 i).2 : K) *
          ∑ j : Fin 26, (M2 (piv2 i).1 (piv2 i).2 j : K) * ((g.dB j : K)⁻¹ * x j) = 0 := by
        rw [Finset.mul_sum]
        convert h0 using 2 with j _
        simp only [← dnMult_eq_M2, ← upMult_eq_M1, Int.cast_natCast]
        ring
      exact (mul_eq_zero.mp hfac).resolve_left
        (mul_ne_zero (Units.ne_zero _) (Units.ne_zero _))
    have hS : ∀ j : Fin 26,
        ∑ i : Fin 26, (S2_inv k i : K) * (M2 (piv2 i).1 (piv2 i).2 j : K) =
          if k = j then 1 else 0 := by
      intro j
      have := congrArg (fun M : Matrix (Fin 26) (Fin 26) ℤ => (M k j : K)) S2_unimodular
      simpa [Matrix.mul_apply, S2, Matrix.one_apply, Int.cast_sum, Int.cast_mul] using this
    have hk0 : (g.dB k : K)⁻¹ * x k = 0 := by
      calc (g.dB k : K)⁻¹ * x k
          = ∑ j : Fin 26, (if k = j then (1 : K) else 0) * ((g.dB j : K)⁻¹ * x j) := by simp
        _ = ∑ j : Fin 26, (∑ i : Fin 26, (S2_inv k i : K) * (M2 (piv2 i).1 (piv2 i).2 j : K)) *
              ((g.dB j : K)⁻¹ * x j) := by
            exact Finset.sum_congr rfl fun j _ => by rw [hS j]
        _ = ∑ i : Fin 26, (S2_inv k i : K) *
              ∑ j : Fin 26, (M2 (piv2 i).1 (piv2 i).2 j : K) * ((g.dB j : K)⁻¹ * x j) := by
            simp only [Finset.sum_mul, Finset.mul_sum, mul_assoc]
            exact Finset.sum_comm
        _ = 0 := Finset.sum_eq_zero fun i _ => by rw [hrow i, mul_zero]
    exact (mul_eq_zero.mp hk0).resolve_left (inv_ne_zero (Units.ne_zero _))

theorem ReverseGauge.properties
    {Gdn : Fin 8 → Matrix (Fin 26) (Fin 6) K}
    {Gup : Fin 8 → Matrix (Fin 6) (Fin 26) K}
    (g : ReverseGauge K Gdn Gup) : ForwardProperties K Gdn Gup where
  growth U T hm := by
    let M : Fin 8 × Fin 8 → Matrix (Fin 6) (Fin 6) K := fun p => Gup p.2 * Gdn p.1
    have hM (p : Fin 8 × Fin 8) (a c : Fin 6) :
        M p a c = ((g.sE p.2 * g.sE p.1) * g.dA a * (g.dC c)⁻¹ : Kˣ) *
          (revCompFast p.1 p.2 c a : K) := by
      simp only [M, Matrix.mul_apply, g.up_eq, g.dn_eq, revCompFast, Matrix.transpose_apply,
        Int.cast_sum, Int.cast_mul, ← upMult_eq_M1, ← dnMult_eq_M2, Int.cast_natCast, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro b _
      have hb : (g.dB b : K)⁻¹ * (g.dB b : K) = 1 := inv_mul_cancel₀ (Units.ne_zero _)
      simp only [Units.val_mul, Units.val_inv_eq_inv_val]
      linear_combination (g.sE p.2 : K) * (g.sE p.1 : K) * (g.dA a : K) * (g.dC c : K)⁻¹ *
        (upMult p.2 a b : K) * (dnMult p.1 b c : K) * hb
    exact growth_of_domination M revFromParent revToParent revFrom_root revTo_root
      revBaseWitness revFromWitness revToWitness
      (fun i => cast_dominates g.dA g.dC _ (hM _) (revBase_verified i))
      (fun i => cast_dominates g.dA g.dC _ (hM _) (revFrom_verified i))
      (fun i => cast_dominates g.dA g.dC _ (hM _) (revTo_verified i))
      U T (fun p x hx => by simpa [M, Matrix.mulVec_mulVec] using hm p.1 p.2 x hx)
  spanning T hT := by
    rw [eq_top_iff]
    intro v _
    have hv : v = ∑ j : Fin 26,
        (((g.sE (piv2 j).1 * (g.dC (piv2 j).2)⁻¹ : Kˣ)⁻¹ : K) *
          ∑ i : Fin 26, (S2_inv i j : K) * ((g.dB i : K)⁻¹ * v i)) •
          (Gdn (piv2 j).1).mulVec (Pi.single (piv2 j).2 1) := by
      funext k
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Matrix.mulVec_single,
        MulOpposite.op_one, one_smul, Matrix.col_apply, g.dn_eq, ← dnMult_eq_M2, Int.cast_natCast]
      have hS : ∀ i : Fin 26,
          ∑ j : Fin 26, (M2 (piv2 j).1 (piv2 j).2 k : K) * (S2_inv i j : K) =
            if i = k then 1 else 0 := by
        intro i
        have := congrArg (fun M : Matrix (Fin 26) (Fin 26) ℤ => (M i k : K)) S2_unimodular
        simpa [Matrix.mul_apply, S2, Matrix.one_apply, Int.cast_sum, Int.cast_mul, mul_comm] using this
      calc v k = (g.dB k : K) * ((g.dB k : K)⁻¹ * v k) := by
            rw [mul_inv_cancel_left₀ (Units.ne_zero _)]
        _ = (g.dB k : K) * ∑ i : Fin 26, (if i = k then (1 : K) else 0) * ((g.dB i : K)⁻¹ * v i) := by
            simp
        _ = (g.dB k : K) * ∑ i : Fin 26,
              (∑ j : Fin 26, (M2 (piv2 j).1 (piv2 j).2 k : K) * (S2_inv i j : K)) *
                ((g.dB i : K)⁻¹ * v i) := by
            congr 1; exact Finset.sum_congr rfl fun i _ => by rw [hS i]
        _ = _ := by
            simp only [Finset.sum_mul, Finset.mul_sum]
            rw [Finset.sum_comm]
            apply Finset.sum_congr rfl; intro j _
            apply Finset.sum_congr rfl; intro i _
            simp only [Units.val_mul, Units.val_inv_eq_inv_val]
            have h1 : (g.sE (piv2 j).1 : K)⁻¹ * (g.sE (piv2 j).1 : K) = 1 :=
              inv_mul_cancel₀ (Units.ne_zero _)
            have h2 : (g.dC (piv2 j).2 : K) * (g.dC (piv2 j).2 : K)⁻¹ = 1 :=
              mul_inv_cancel₀ (Units.ne_zero _)
            calc (g.dB k : K) * ((M2 (piv2 j).1 (piv2 j).2 k : K) * (S2_inv i j : K) *
                  ((g.dB i : K)⁻¹ * v i))
                = ((g.sE (piv2 j).1 : K)⁻¹ * (g.sE (piv2 j).1 : K)) *
                  ((g.dC (piv2 j).2 : K) * (g.dC (piv2 j).2 : K)⁻¹) *
                  ((g.dB k : K) * ((M2 (piv2 j).1 (piv2 j).2 k : K) * (S2_inv i j : K) *
                  ((g.dB i : K)⁻¹ * v i))) := by rw [h1, h2, one_mul, one_mul]
              _ = _ := by simp only [mul_inv, inv_inv, ← upMult_eq_M1, ← dnMult_eq_M2, Int.cast_natCast]; ring
    rw [hv]
    exact T.sum_mem fun j _ => T.smul_mem _ (hT _ _)
  separating x hx := by
    funext k
    have hrow (i : Fin 26) :
        ∑ j : Fin 26, (M1 (piv1 i).1 j (piv1 i).2 : K) * ((g.dB j : K)⁻¹ * x j) = 0 := by
      have h0 := congrFun (hx (piv1 i).1) (piv1 i).2
      simp only [Matrix.mulVec, dotProduct, g.up_eq, ← upMult_eq_M1, Int.cast_natCast,
        Units.val_mul, Units.val_inv_eq_inv_val, Pi.zero_apply] at h0
      have hfac : (g.sE (piv1 i).1 : K) * (g.dA (piv1 i).2 : K) *
          ∑ j : Fin 26, (M1 (piv1 i).1 j (piv1 i).2 : K) * ((g.dB j : K)⁻¹ * x j) = 0 := by
        rw [Finset.mul_sum]
        convert h0 using 2 with j _
        simp only [← dnMult_eq_M2, ← upMult_eq_M1, Int.cast_natCast]
        ring
      exact (mul_eq_zero.mp hfac).resolve_left
        (mul_ne_zero (Units.ne_zero _) (Units.ne_zero _))
    have hS : ∀ j : Fin 26,
        ∑ i : Fin 26, (S1_inv i k : K) * (M1 (piv1 i).1 j (piv1 i).2 : K) =
          if j = k then 1 else 0 := by
      intro j
      have := congrArg (fun M : Matrix (Fin 26) (Fin 26) ℤ => (M j k : K)) S1_unimodular
      simpa [Matrix.mul_apply, S1, Matrix.one_apply, Int.cast_sum, Int.cast_mul, mul_comm] using this
    have hk0 : (g.dB k : K)⁻¹ * x k = 0 := by
      calc (g.dB k : K)⁻¹ * x k
          = ∑ j : Fin 26, (if j = k then (1 : K) else 0) * ((g.dB j : K)⁻¹ * x j) := by simp
        _ = ∑ j : Fin 26, (∑ i : Fin 26, (S1_inv i k : K) * (M1 (piv1 i).1 j (piv1 i).2 : K)) *
              ((g.dB j : K)⁻¹ * x j) := by
            exact Finset.sum_congr rfl fun j _ => by rw [hS j]
        _ = ∑ i : Fin 26, (S1_inv i k : K) *
              ∑ j : Fin 26, (M1 (piv1 i).1 j (piv1 i).2 : K) * ((g.dB j : K)⁻¹ * x j) := by
            simp only [Finset.sum_mul, Finset.mul_sum, mul_assoc]
            exact Finset.sum_comm
        _ = 0 := Finset.sum_eq_zero fun i _ => by rw [hrow i, mul_zero]
    exact (mul_eq_zero.mp hk0).resolve_left (inv_ne_zero (Units.ne_zero _))

end GaugeProperties

def ForwardCompatible (K : Type*) [Field K]
    (Fup : Fin 8 → Matrix (Fin 26) (Fin 6) K)
    (Fdn : Fin 8 → Matrix (Fin 6) (Fin 26) K) : Prop := Nonempty (ForwardGauge K Fup Fdn)

def ReverseCompatible (K : Type*) [Field K]
    (Gdn : Fin 8 → Matrix (Fin 26) (Fin 6) K)
    (Gup : Fin 8 → Matrix (Fin 6) (Fin 26) K) : Prop := Nonempty (ReverseGauge K Gdn Gup)

theorem nonsplit_dichotomy_3layer
    {K L : Type*} [Field K] [Field L]
    [NeZero (2 : K)] [NeZero (3 : K)] [NeZero (5 : K)]
    [NeZero (2 : L)] [NeZero (3 : L)] [NeZero (5 : L)]
    (Fup : Fin 8 → Matrix (Fin 26) (Fin 6) K)
    (Fdn : Fin 8 → Matrix (Fin 6) (Fin 26) K)
    (Gdn : Fin 8 → Matrix (Fin 26) (Fin 6) L)
    (Gup : Fin 8 → Matrix (Fin 6) (Fin 26) L)
    (hF : ForwardCompatible K Fup Fdn) (hG : ReverseCompatible L Gdn Gup)
    (W : Submodule K (V K)) (W' : Submodule L (V L))
    (hW : ForwardStable K Fup Fdn W) (hW' : ReverseStable L Gdn Gup W')
    (hA : Module.finrank K (W.map (piA K)) = Module.finrank L (W'.map (piA L)))
    (hC : Module.finrank K (W.map (piC K)) = Module.finrank L (W'.map (piC L))) :
    (W = ⊥ ∧ W' = ⊥) ∨ (W = ⊤ ∧ W' = ⊤) := by
  obtain ⟨f⟩ := hF
  obtain ⟨g⟩ := hG
  exact dichotomy_of_properties Gdn Gup f.properties g.properties W W' hW hW' hA hC

end CycleHesse.StrictGrowth3
