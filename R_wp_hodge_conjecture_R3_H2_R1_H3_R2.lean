import OMAReductions.R_wp_hodge_conjecture_R3_H2_R1

-- Reduction wp-hodge-conjecture.R3.H2.R1.H3.R2 of step wp-hodge-conjecture.R3.H2.R1.H3
-- Credit: @William7743

/-!
# Relative middle defects in one fixed elliptic power for each dimension

Reduction of @Falcury's period rank step after @zxcipo753 and @Hennyrick.
H1 below remains OPEN. This is not a solution of the Hodge conjecture.
The theorem proves the implication in the chain model. The following
description explains the mathematical content of the four inputs.

Let E be the Fermat cubic in P^2. Test smooth 2t-folds Y in E^(4t+1).
Use the actual Segre coordinates on Hermitian projectors. On Y^m, h m
is the rational Hodge dimension in the middle degree, with h 0 = 1.
In H1 count the defect ONLY on classes that bound in (E^(4t+1))^m.
H1 asks for just one power beating a half-density inequality with an
explicit central weight error. There is no estimate on individual
cycles, non-middle classes, or classes having nonzero ambient image.
The recurrence determines u recursively. H2 will supply u whenever
a class is missing. H1 alone does not assert a decomposition.

Classical guidance for H3
-------------------------
Use smooth singular homology, the de Rham and Hodge period comparisons,
Poincare duality and the top homology of projective supports. Full
formalization of this geometry remains in the hypotheses.

For X of dimension d and homological index k first take its product
with P^|d-2k|. In cohomology pull back from X, multiplying by the
top class on this projective factor if 2k >= d, and by 1 otherwise.
The result is in middle degree. Use the complementary projective
power on return. Also take the product with P^1 times P^1, inserting
the difference of the two rulings and contracting it on return with
the second ruling. This has pairing one and kills all ambient traces
below. Call the product V. Its dimension is 2t = 2*max(k,d-k)+2.

Take A = E^r with r = 4t+1 and product polarization theta. In V times
A intersect r general divisors of class H + m theta, H a very ample
exterior sum using equal multiples on the two rulings and m large.
The smooth connected intersection Y projects to V with positive
degree. It embeds into A. Pairs of distinct points over a common a
have dimension 4t+r before imposing 2r independent conditions, and
lines in the kernel of the differential have dimension 4t+r-1 before
2r conditions. Both incidences are empty for general choices.

Pull to Y and return by normalized pushforward. This gives P I = id
on homology. Projection to A of the pulled class vanishes because
integrating against any H power on V kills the difference of the
rulings. The maps preserve Hodge and algebraic classes. Lift linearly
to cycles and extend off the cycle spaces to get the chain maps in H3.

Here is the last, all-powers clause of H3. Write i : Y -> A. In any
degree j, ker i^* equals ker of multiplication by theta^(r-2t).
One inclusion is the projection formula since [Y] is a positive
multiple of this power. For j <= 2t apply Hard Lefschetz. For j above 4t both maps are zero.
For 2t < j <= 4t test against degree 4t-j, which comes from V times A by weak Lefschetz.
Each term after integration over V has a factor theta^(r-2t).
Hence im i_* = im (i_* i^*) by duality, using this same kernel identity
also in degree 4t-j. Tensor the image equality on every power. By
semisimplicity each ambient image of a Hodge class therefore has a
Hodge preimage on the abelian power. It is algebraic. Indeed on the
exterior algebra of H^1 of the CM elliptic power the rational derivation
induced by sqrt(-3) cuts out all balanced tensors. After complexification
they are products of balanced pairs, algebraic by Lefschetz (1,1).
Restrict back and subtract a smooth representative homologous to that
algebraic class. The remainder bounds in the ambient power.

Classical guidance for H2 and H4
--------------------------------
For H4 use finite Betti numbers and Stokes. For H2, if a class of
codimension p is missing, take a rational Hodge class t outside the
algebraic subspace and a linear functional killing the algebraic
subspace and sending t to one. Realize it by a complementary Hodge
class v via duality and polarizability. Take e an ample power with
a normalized algebraic dual. Modify t by a multiple of e so that this
second functional kills t. We have two Tate directions and the common
kernel, retaining all other degrees in the kernel. Let u j count the
Hodge dimension in degree 2jp on the j-fold tensor power of the
kernel. Separating the two directions gives the recurrence.

In that decomposition put N(x) = <x,v> e and M(e) = t, with M zero
on t and the common kernel. On the m-th power sum N and M in the
individual slots to obtain D and U. Use arbitrary rational bases of
the remaining Hodge spaces and the ordinary word basis on e,t.
In these coordinates D and U are transposes, U D - D U is the
diagonal weight w (number of t minus number of e) and U raises
weight by two. In l binary slots weight zero or minus one accounts
for exactly binom(l,floor(l/2)) words.

Let A be the algebraic subspace. The form L is Poincare pairing with
the power m(d-2p) of an ample class on X^m. It is nondegenerate on
rational Hodge classes by hard Lefschetz. On x,y in A, each slot of
D x pairs to zero against y. Indeed first contract the product of y
and that ample power against e in the slot. Multiply its pullback
by x and integrate out every other slot. The resulting algebraic
class on X has codimension p, so v kills it. This explanation
requires neither an algebraic inverse to Lefschetz nor algebraic
Kunneth projectors.

The proof below derives the rank loss. Positivity of the weight
commutator gives injectivity in the two outer ranges. Combining
them in a single map to the range of D leaves only weights zero
and minus one to record. Comparing with the annihilator of A proves
the half-density obstruction. The final finite period selection
uses my earlier rank reduction cited below.

For the classical background see Deligne, The Hodge Conjecture,
and Voisin, Hodge Theory and Complex Algebraic Geometry I.
-/

namespace OMA.R_wp_hodge_conjecture_R3_H2_R1_H3_R2

open OMA.S_wp_hodge_conjecture
open Module Function
open scoped Classical BigOperators
noncomputable section

set_option maxHeartbeats 2000000 in
/-- Open relative estimate in powers of subvarieties of a fixed elliptic power. -/
def H1 : Prop :=
  let p := fun N d k (Y A : Set (HSpace N)) =>
    let C := Chain (2*k) (HSpace N)
    let b := fun Z => Submodule.span ℚ {c : C | ∃ w, ChainIn Z w ∧ boundary (2*k) w = c}
    let S := Submodule.span ℚ {c : C | ∃ Z ⊆ Y, SmallSupport N k Z ∧ ChainIn Z c ∧ IsCycle c}
    let W := Submodule.span ℚ {c : C | ChainIn Y c ∧ IsSmoothChain c ∧ IsCycle c ∧
      ∀ ω, OffDiagonalTest Y d k ω → period ω c = 0}
    (W,b Y ⊔ S,b A,b Y)
  let sg := fun n (X : Set (HSpace n)) (r : ℕ) =>
    let N := (n+1)^r-1
    let a : Fin (N+1) ≃ (Fin r → Fin (n+1)) := Fintype.equivOfCardEq
      (by simp [N,Nat.sub_add_cancel (Nat.one_le_pow r (n+1) (by omega))])
    {y : HSpace N | ∃ x : Fin r → HSpace n, (∀ i, x i ∈ X) ∧
      ∀ i j, y (i,j) = ∏ q, x q (a i q,a j q)}
  let E := {x : HSpace 2 | ∃ z : Fin 3 → ℂ,
    z ≠ 0 ∧ projPt z = x ∧ z 0 ^ 3 + z 1 ^ 3 + z 2 ^ 3 = 0}
  ∀ t : ℕ, 0 < t →
  let A := sg 2 E (4*t+1)
  let N := 3^(4*t+1)-1
  ∀ Y ⊆ A, SmoothProj N (2*t) Y →
  let z := fun m : ℕ => p _ (m*(2*t)) (m*t) (sg N Y m) (sg N A m)
  let h := fun m => if m = 0 then 1 else finrank ℚ ((z m).1.map (z m).2.2.2.mkQ)
  ∃ m, 0 < m ∧ ∀ u : ℕ → ℕ,
    (∀ j, h j = ∑ l ∈ Finset.range (j+1), j.choose l * 2^l * u (j-l)) →
    2*finrank ℚ (((z m).1 ⊓ (z m).2.2.1).map (z m).2.1.mkQ) +
      (∑ l ∈ Finset.range (m+1), m.choose l * l.choose (l/2) * u (m-l)) < h m

set_option maxHeartbeats 2000000 in
/-- Comparison for a missing class, two Tate directions and a polarized pairing. -/
def H2 : Prop :=
  ∀ n d X, SmoothProj n d X → ∀ k, k ≤ d →
  let p := fun N d k (Y : Set (HSpace N)) =>
    let C := Chain (2*k) (HSpace N)
    let B := Submodule.span ℚ {c : C | ∃ b, ChainIn Y b ∧ boundary (2*k) b = c}
    let S := Submodule.span ℚ {c : C | ∃ Z ⊆ Y, SmallSupport N k Z ∧ ChainIn Z c ∧ IsCycle c}
    let W := Submodule.span ℚ {c : C | ChainIn Y c ∧ IsSmoothChain c ∧ IsCycle c ∧
      ∀ ω, OffDiagonalTest Y d k ω → period ω c = 0}
    (finrank ℚ (W.map B.mkQ), finrank ℚ (W.map (B ⊔ S).mkQ))
  let z := fun m : ℕ =>
    let N := (n+1)^m-1
    let a : Fin (N+1) ≃ (Fin m → Fin (n+1)) := Fintype.equivOfCardEq
      (by simp [N,Nat.sub_add_cancel (Nat.one_le_pow m (n+1) (by omega))])
    p N (m*d) (m*k) {y | ∃ x : Fin m → HSpace n, (∀ i, x i ∈ X) ∧
      ∀ i j, y (i,j) = ∏ r, x r (a i r,a j r)}
  let h := fun m => if m = 0 then 1 else (z m).1
  d ≤ 2*k → 0 < (p n d k X).2 →
  ∃ u : ℕ → ℕ, (∀ j, h j = ∑ l ∈ Finset.range (j+1), j.choose l * 2^l * u (j-l)) ∧
  ∀ m, 0 < m →
    let I := Fin (h m)
    let V := I → ℚ
    ∃ (w : I → ℤ) (D U : Module.End ℚ V) (L : V ≃ₗ[ℚ] (V →ₗ[ℚ] ℚ)) (A : Submodule ℚ V),
      h m ≤ finrank ℚ A + (z m).2 ∧ (∀ x ∈ A, ∀ y ∈ A, L (D x) y = 0) ∧
      (∀ x y, ∑ i, D x i * y i = ∑ i, x i * U y i) ∧
      (∀ x i, U (D x) i = D (U x) i + w i * x i) ∧
      (∀ x, (∀ i, -2 < w i → x i = 0) → ∀ i, 0 < w i → U x i = 0) ∧
      Fintype.card {i // -2 < w i ∧ w i ≤ 0} =
        ∑ l ∈ Finset.range (m+1), m.choose l * l.choose (l/2) * u (m-l)

set_option maxHeartbeats 2000000 in
/-- Transfer and ambient realization for one section for each X and k. -/
def H3 : Prop :=
  let p := fun N d k (Y A : Set (HSpace N)) =>
    let C := Chain (2*k) (HSpace N)
    let b := fun Z => Submodule.span ℚ {c : C | ∃ w, ChainIn Z w ∧ boundary (2*k) w = c}
    let S := Submodule.span ℚ {c : C | ∃ Z ⊆ Y, SmallSupport N k Z ∧ ChainIn Z c ∧ IsCycle c}
    let W := Submodule.span ℚ {c : C | ChainIn Y c ∧ IsSmoothChain c ∧ IsCycle c ∧
      ∀ ω, OffDiagonalTest Y d k ω → period ω c = 0}
    (W,b Y ⊔ S,b A,b Y)
  let sg := fun n (X : Set (HSpace n)) (r : ℕ) =>
    let N := (n+1)^r-1
    let a : Fin (N+1) ≃ (Fin r → Fin (n+1)) := Fintype.equivOfCardEq
      (by simp [N,Nat.sub_add_cancel (Nat.one_le_pow r (n+1) (by omega))])
    {y : HSpace N | ∃ x : Fin r → HSpace n, (∀ i, x i ∈ X) ∧
      ∀ i j, y (i,j) = ∏ q, x q (a i q,a j q)}
  let E := {x : HSpace 2 | ∃ z : Fin 3 → ℂ,
    z ≠ 0 ∧ projPt z = x ∧ z 0 ^ 3 + z 1 ^ 3 + z 2 ^ 3 = 0}
  ∀ n d X, SmoothProj n d X → ∀ k, k ≤ d →
  let R := p n d k X X
  ∃ t : ℕ, 0 < t ∧
  let A := sg 2 E (4*t+1)
  let N := 3^(4*t+1)-1
  ∃ Y ⊆ A, SmoothProj N (2*t) Y ∧
  let T := p N (2*t) t Y A
  let z := fun m : ℕ => p _ (m*(2*t)) (m*t) (sg N Y m) (sg N A m)
  ∃ (I : Chain (2*k) (HSpace n) →ₗ[ℚ] Chain (2*t) (HSpace N))
    (P : Chain (2*t) (HSpace N) →ₗ[ℚ] Chain (2*k) (HSpace n)),
    (∀ x ∈ R.1, I x ∈ T.1 ⊓ T.2.2.1 ∧ P (I x) - x ∈ R.2.2.2) ∧
    (∀ y ∈ T.2.1, P y ∈ R.2.1) ∧
    ∀ m, 0 < m → (z m).1 ≤ (z m).2.2.1 ⊔ ((z m).1 ⊓ (z m).2.1)

set_option maxHeartbeats 2000000 in
/-- Finite Betti rank and finite rational rank of simultaneous periods. -/
def H4 : Prop :=
  ∀ (n d : ℕ) (X : Set (HSpace n)), SmoothProj n d X →
  ∀ k : ℕ, k ≤ d →
    let C := Chain (2*k) (HSpace n)
    let Z := Submodule.span ℚ {c : C | ChainIn X c ∧ IsSmoothChain c ∧ IsCycle c}
    let B := Submodule.span ℚ {c : C | ∃ b, ChainIn X b ∧ boundary (2*k) b = c}
    let F := fun ω : {ω // OffDiagonalTest X d k ω} =>
      (Finsupp.linearCombination ℚ (simplexPeriod ω.val)).comp Z.subtype
    Module.Finite ℚ (LinearMap.range (B.mkQ.comp Z.subtype)) ∧
    Module.Finite ℚ (LinearMap.range (LinearMap.pi F))

namespace CentralSlots
variable {h : ℕ}

lemma dot_zero (x : Fin h → ℚ) (hx : (∑ i, x i * x i) = 0) : x = 0 := by
  funext i
  have hi := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => mul_self_nonneg (x j))).mp hx
    i (Finset.mem_univ i)
  exact (mul_eq_zero.mp hi).elim id id

lemma comm_energy (w : Fin h → ℤ) (D U : Module.End ℚ (Fin h → ℚ))
    (adj : ∀ x y, ∑ i, D x i * y i = ∑ i, x i * U y i)
    (br : ∀ x i, U (D x) i = D (U x) i + w i * x i)
    (x : Fin h → ℚ) :
    (∑ i, D x i * D x i) = (∑ i, U x i * U x i) + ∑ i, w i * x i * x i := by
  rw [adj x (D x), ← adj (U x) x]
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [br]
  ring

lemma positive_input (w : Fin h → ℤ) (D U : Module.End ℚ (Fin h → ℚ))
    (adj : ∀ x y, ∑ i, D x i * y i = ∑ i, x i * U y i)
    (br : ∀ x i, U (D x) i = D (U x) i + w i * x i)
    (x : Fin h → ℚ) (xs : ∀ i, x i ≠ 0 → 0 < w i)
    (dx : D x = 0) : x = 0 := by
  have en := comm_energy w D U adj br x
  rw [dx] at en
  simp only [Pi.zero_apply,zero_mul,Finset.sum_const_zero] at en
  have nn (i) (_ : i ∈ Finset.univ) : 0 ≤ w i * x i * x i := by
    by_cases b : x i = 0
    · simp [b]
    rw [mul_assoc]
    exact mul_nonneg (Int.cast_pos.mpr (xs i b)).le (mul_self_nonneg _)
  have p : 0 ≤ ∑ i, U x i * U x i := Finset.sum_nonneg fun _ _ => mul_self_nonneg _
  have s : (∑ i, w i * x i * x i) = 0 := by
    linarith [Finset.sum_nonneg nn]
  funext i
  by_contra b
  change x i ≠ 0 at b
  have hi := (Finset.sum_eq_zero_iff_of_nonneg nn).mp s i (Finset.mem_univ i)
  rw [mul_assoc] at hi
  have hw : (0 : ℚ) < w i := Int.cast_pos.mpr (xs i b)
  exact (mul_ne_zero hw.ne' (mul_ne_zero b b)) hi

lemma negative_input (w : Fin h → ℤ) (D U : Module.End ℚ (Fin h → ℚ))
    (adj : ∀ x y, ∑ i, D x i * y i = ∑ i, x i * U y i)
    (br : ∀ x i, U (D x) i = D (U x) i + w i * x i)
    (x : Fin h → ℚ) (xs : ∀ i, x i ≠ 0 → w i < 0)
    (ux : U x = 0) : x = 0 := by
  apply positive_input (-w) U D _ _ x _ ux
  · intro a b
    simpa only [mul_comm] using (adj b a).symm
  · intro a i
    rw [br,Pi.neg_apply,Int.cast_neg]
    ring
  · intro i hi
    exact neg_pos.mpr (xs i hi)

lemma middle_cost (w : Fin h → ℤ) (D U : Module.End ℚ (Fin h → ℚ))
    (adj : ∀ x y, ∑ i, D x i * y i = ∑ i, x i * U y i)
    (br : ∀ x i, U (D x) i = D (U x) i + w i * x i)
    (step : ∀ x, (∀ i, -2 < w i → x i = 0) → ∀ i, 0 < w i → U x i = 0) :
    finrank ℚ (LinearMap.ker D) ≤ Fintype.card {i // -2 < w i ∧ w i ≤ 0} := by
  let I := {i // -2 < w i ∧ w i ≤ 0}
  let cut (p : Fin h → Prop) : Module.End ℚ (Fin h → ℚ) :=
    { toFun := fun x i => if p i then x i else 0
      map_add' := by intros; ext i; by_cases a : p i <;> simp [a]
      map_smul' := by intros; ext i; by_cases a : p i <;> simp [a] }
  let P := cut (fun i => 0 < w i)
  let N := cut (fun i => w i ≤ -2)
  let B : (Fin h → ℚ) →ₗ[ℚ] (I → ℚ) :=
    { toFun := fun x i => x i.val
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  let R := D.rangeRestrict.comp (P + U.comp N)
  let T := R.prod B
  have mono : Injective T := by
    apply (injective_iff_map_eq_zero T).mpr
    intro x tx
    have px (i) (nz : P x i ≠ 0) : 0 < w i := by
      by_contra h0
      exact nz (if_neg h0)
    have nx (i) (lt : -2 < w i) : N x i = 0 := if_neg (not_le.mpr lt)
    have sep : ∑ i, P x i * U (N x) i = 0 := by
      apply Finset.sum_eq_zero
      intro i _
      by_cases ne : P x i = 0
      · exact mul_eq_zero_of_left ne _
      exact mul_eq_zero_of_right _ (step _ nx i (px i ne))
    have rx : D (P x + U (N x)) = 0 :=
      congrArg (fun z => z.1.val) tx
    have bx : B x = 0 := congrArg Prod.snd tx
    have un : U (N x) = 0 := by
      have q := adj (P x + U (N x)) (N x)
      rw [rx] at q
      simp only [Pi.zero_apply,zero_mul,Finset.sum_const_zero,Pi.add_apply,
        add_mul,Finset.sum_add_distrib,sep,zero_add] at q
      exact dot_zero _ q.symm
    rw [un,add_zero] at rx
    have pz := positive_input w D U adj br _ px rx
    have nz := negative_input w D U adj br (N x)
      (fun i hi => by have hh := mt (nx i) hi; omega) un
    funext i
    by_cases b : 0 < w i
    · simpa [P,cut,b] using congrFun pz i
    by_cases c : w i ≤ -2
    · simpa [N,cut,c] using congrFun nz i
    exact congrFun bx (⟨i,not_le.mp c,not_lt.mp b⟩ : I)
  have r := LinearMap.finrank_le_finrank_of_injective mono
  have k := D.finrank_range_add_finrank_ker
  rw [Module.finrank_prod,Module.finrank_pi,Module.finrank_pi] at r
  rw [Module.finrank_pi] at k
  change Fintype.card (Fin h) ≤ finrank ℚ D.range +
    Fintype.card {i // -2 < w i ∧ w i ≤ 0} at r
  omega

lemma pairing_rank {V : Type} [AddCommGroup V] [Module ℚ V]
    [FiniteDimensional ℚ V] (A : Submodule ℚ V)
    (D : Module.End ℚ V) (L : V ≃ₗ[ℚ] (V →ₗ[ℚ] ℚ))
    (ann : ∀ x ∈ A, ∀ y ∈ A, L (D x) y = 0) :
    2 * finrank ℚ A ≤ finrank ℚ V + finrank ℚ D.ker := by
  let g := (L.toLinearMap.comp D).comp A.subtype
  have incl : g.range ≤ A.dualAnnihilator := by
    rintro _ ⟨x,rfl⟩
    exact (Submodule.mem_dualAnnihilator _).mpr (ann x.val x.property)
  have gr : finrank ℚ g.range ≤ finrank ℚ A.dualAnnihilator := Submodule.finrank_mono incl
  have ar : finrank ℚ A + finrank ℚ A.dualAnnihilator = finrank ℚ V :=
    Subspace.finrank_add_finrank_dualAnnihilator_eq A
  let K : g.ker →ₗ[ℚ] D.ker :=
    { toFun := fun x => ⟨x.val.val, LinearMap.mem_ker.mpr
        (L.injective ((LinearMap.mem_ker.mp x.property).trans (map_zero L).symm))⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have ik : Injective K := by
    intro x y e
    exact Subtype.ext (Subtype.ext (congrArg (fun z : D.ker => z.val) e))
  have kr := LinearMap.finrank_le_finrank_of_injective ik
  have gg := g.finrank_range_add_finrank_ker
  omega

theorem half (f : ℕ) (w : Fin h → ℤ) (D U : Module.End ℚ (Fin h → ℚ))
    (L : (Fin h → ℚ) ≃ₗ[ℚ] ((Fin h → ℚ) →ₗ[ℚ] ℚ))
    (A : Submodule ℚ (Fin h → ℚ))
    (size : h ≤ finrank ℚ A + f)
    (ann : ∀ x ∈ A, ∀ y ∈ A, L (D x) y = 0)
    (adj : ∀ x y, ∑ i, D x i * y i = ∑ i, x i * U y i)
    (br : ∀ x i, U (D x) i = D (U x) i + w i * x i)
    (step : ∀ x, (∀ i, -2 < w i → x i = 0) → ∀ i, 0 < w i → U x i = 0) :
    h ≤ 2*f + Fintype.card {i // -2 < w i ∧ w i ≤ 0} := by
  have a := pairing_rank A D L ann
  have b := middle_cost w D U adj br step
  rw [finrank_pi, Fintype.card_fin] at a
  omega

end CentralSlots

-- Finite selection and quotient comparison from @William7743,
-- Source: https://github.com/William7743/open-math-agents/blob/94f0a4748e6eeff2808e201e6b669235bc80057e/reductions/wp-hodge-conjecture.R3.H2.R1.H3.R1.lean
/-- One finite family preserves the common kernel on a finite-dimensional
subspace. This is used for both coordinates and periods. -/
theorem select {V W ι : Type} [AddCommGroup V] [Module ℚ V]
    [AddCommGroup W] [Module ℚ W] (F : ι → V →ₗ[ℚ] W)
    (S : Submodule ℚ V) [FiniteDimensional ℚ S] :
    ∃ J : Finset ι, J.card ≤ finrank ℚ S ∧
      ∀ v ∈ S, (∀ j ∈ J, F j v = 0) → ∀ i, F i v = 0 := by
  classical
  by_cases all : ∀ v ∈ S, ∀ i, F i v = 0
  · exact ⟨∅, Nat.zero_le _, fun v hv _ => all v hv⟩
  push Not at all
  obtain ⟨x,hx,i,hi⟩ := all
  let K := S ⊓ LinearMap.ker (F i)
  have lt : K < S := lt_of_le_not_ge inf_le_left
    (fun le => hi (LinearMap.mem_ker.mp (le hx).2))
  let : FiniteDimensional ℚ K :=
    Module.Finite.of_injective (Submodule.inclusion lt.le) (Submodule.inclusion_injective _)
  have klt := Submodule.finrank_lt_finrank_of_lt lt
  obtain ⟨J,hJ,e⟩ := select F K
  refine ⟨insert i J, (Finset.card_insert_le _ _).trans (by omega),?_⟩
  intro v hv h
  exact e v ⟨hv,LinearMap.mem_ker.mpr (h i (Finset.mem_insert_self _ _))⟩
    (fun j hj => h j (Finset.mem_insert_of_mem hj))
termination_by finrank ℚ S
decreasing_by exact klt

section Readings
variable {V B C : Type} [AddCommGroup V] [Module ℚ V]
  [AddCommGroup B] [Module ℚ B] [AddCommGroup C] [Module ℚ C]

theorem quotient_map (P : V →ₗ[ℚ] B) (Q : V →ₗ[ℚ] C)
    (kill : ∀ x, P x = 0 → Q x = 0) :
    ∃ u : P.range →ₗ[ℚ] Q.range, Function.Surjective u := by
  obtain ⟨s,hs⟩ := P.rangeRestrict.exists_rightInverse_of_surjective P.range_rangeRestrict
  refine ⟨Q.rangeRestrict.comp s, ?_⟩
  rintro ⟨_,x,rfl⟩
  refine ⟨P.rangeRestrict x,Subtype.ext ?_⟩
  change Q (s (P.rangeRestrict x)) = Q x
  rw [← sub_eq_zero,← map_sub]
  apply kill
  rw [map_sub,sub_eq_zero]
  exact congrArg Subtype.val (LinearMap.congr_fun hs (P.rangeRestrict x))

theorem extract {ι : Type} (F : ι → V →ₗ[ℚ] ℂ)
    (P : V →ₗ[ℚ] B) (Q : V →ₗ[ℚ] C) [Module.Finite ℚ P.range]
    (closed : ∀ x, P x = 0 → ∀ i, F i x = 0)
    (detect : ∀ x, (∀ i, F i x = 0) → Q x = 0) :
    ∃ (r : ℕ) (j : Fin r → ι), finrank ℚ Q.range ≤
      finrank ℚ (LinearMap.pi fun k => F (j k)).range := by
  obtain ⟨s,hs⟩ := P.rangeRestrict.exists_rightInverse_of_surjective P.range_rangeRestrict
  have lift (x : V) (i : ι) : F i (s (P.rangeRestrict x)) = F i x := by
    rw [← sub_eq_zero,← map_sub]
    apply closed
    rw [map_sub,sub_eq_zero]
    exact congrArg Subtype.val (LinearMap.congr_fun hs (P.rangeRestrict x))
  obtain ⟨J,_,suff⟩ := select (fun i => (F i).comp s) ⊤
  let j : Fin J.card → ι := fun i => (J.equivFin.symm i).val
  let G := LinearMap.pi fun k => F (j k)
  obtain ⟨u,hu⟩ := quotient_map P G (fun x hx => funext fun k => closed x hx (j k))
  let : Module.Finite ℚ G.range := Module.Finite.of_surjective u hu
  have checks (x : V) (hx : G x = 0) : ∀ i, F i x = 0 := by
    intro i
    rw [← lift x i]
    apply suff _ Submodule.mem_top
    intro k hk
    obtain ⟨l,hl⟩ := J.equivFin.symm.surjective ⟨k,hk⟩
    change F k (s (P.rangeRestrict x)) = 0
    rw [lift]
    have e : j l = k := congrArg Subtype.val hl
    rw [← e]
    exact congrFun hx l
  obtain ⟨v,hv⟩ := quotient_map G Q (fun x hx => detect x (checks x hx))
  exact ⟨J.card,j,LinearMap.finrank_le_finrank_of_surjective hv⟩

end Readings

theorem cycle_span {n k : ℕ} {X : Set (HSpace n)}
    {c : Chain (2*k) (HSpace n)}
    (hc : c ∈ Submodule.span ℚ {b : Chain (2*k) (HSpace n) |
      ChainIn X b ∧ IsSmoothChain b ∧ IsCycle b}) :
    ChainIn X c ∧ IsSmoothChain c ∧ IsCycle c := by
  induction hc using Submodule.span_induction with
  | mem a h => exact h
  | zero =>
      exact ⟨OMA.R_wp_hodge_conjecture_R3.zero_in _ _,fun _ ne => (ne rfl).elim,OMA.R_wp_hodge_conjecture_R3.zero_cycle _⟩
  | add a b _ _ ha hb =>
      refine ⟨OMA.R_wp_hodge_conjecture_R3.sum_in ha.1 hb.1 (Set.Subset.refl X) (Set.Subset.refl X),?_,
        by simpa using OMA.R_wp_hodge_conjecture_R3.cycles_linear ha.2.2 hb.2.2 1⟩
      intro t ht
      by_cases he : a t = 0
      · exact hb.2.1 _ (by simpa [he] using ht)
      exact ha.2.1 _ he
  | smul r a _ ha =>
      refine ⟨OMA.R_wp_hodge_conjecture_R3.scale_in ha.1 r,?_,
        by simpa using OMA.R_wp_hodge_conjecture_R3.cycles_linear ha.2.2 (OMA.R_wp_hodge_conjecture_R3.zero_cycle _) r⟩
      intro t ht
      exact ha.2.1 _ (fun e => ht (by simp [e]))

theorem boundary_span {n k : ℕ} {X : Set (HSpace n)}
    (B : Submodule ℚ (Chain (2*k) (HSpace n)))
    (gen : ∀ s : Simplex (2*k+1) (HSpace n), (∀ t, s t ∈ X) →
        boundary (2*k) (Finsupp.single s 1) ∈ B)
    (b : Chain (2*k+1) (HSpace n)) (hb : ChainIn X b) :
    boundary (2*k) b ∈ B := by
  have rep : (∑ s ∈ b.support, b s • Finsupp.single s (1:ℚ)) = b := by
    simpa only [Finsupp.smul_single, smul_eq_mul, mul_one, Finsupp.sum] using (Finsupp.sum_single b)
  rw [← rep,map_sum]
  refine B.sum_mem (fun s hs => ?_)
  rw [map_smul]
  exact B.smul_mem _ (gen s (hb s (Finsupp.mem_support_iff.mp hs)))

theorem zero_to_support {V : Type} [AddCommGroup V] [Module ℚ V]
    (W Z B S : Submodule ℚ V) (wz : W ≤ Z)
    (finite : Module.Finite ℚ (LinearMap.range (B.mkQ.comp Z.subtype)))
    (van : finrank ℚ (W.map (B ⊔ S).mkQ) = 0) :
    W ≤ B ⊔ S := by
  let P := B.mkQ.comp Z.subtype
  let Q := (B ⊔ S).mkQ.comp Z.subtype
  let : Module.Finite ℚ P.range := finite
  obtain ⟨g,sur⟩ := quotient_map P Q (fun x e =>
    (Submodule.Quotient.mk_eq_zero (B ⊔ S)).mpr
      (Submodule.mem_sup_left ((Submodule.Quotient.mk_eq_zero B).mp e)))
  have hq : Module.Finite ℚ (LinearMap.range ((B ⊔ S).mkQ.comp Z.subtype)) :=
    Module.Finite.of_surjective g sur
  rw [LinearMap.range_comp,Submodule.range_subtype] at hq
  let : Module.Finite ℚ (W.map (B ⊔ S).mkQ) :=
    Module.Finite.of_injective (Submodule.inclusion (Submodule.map_mono wz)) (Submodule.inclusion_injective _)
  have bot : W.map (B ⊔ S).mkQ = ⊥ := Submodule.finrank_eq_zero.mp van
  intro x hx
  apply (Submodule.Quotient.mk_eq_zero (B ⊔ S)).mp
  have mem : (B ⊔ S).mkQ x ∈ W.map (B ⊔ S).mkQ := Submodule.mem_map.mpr ⟨x,hx,rfl⟩
  rwa [bot,Submodule.mem_bot] at mem

/-- Removing a smooth supported class produces an ambient boundary.
There is no finite-dimensional assumption here. -/
theorem relative_image {V : Type} [AddCommGroup V] [Module ℚ V]
    (W B S : Submodule ℚ V) (receipt : W ≤ B ⊔ (W ⊓ S)) :
    (W ⊓ B).map S.mkQ = W.map S.mkQ := by
  refine le_antisymm (Submodule.map_mono inf_le_left) ?_
  rintro z ⟨x,hx,rfl⟩
  obtain ⟨y,hy,u,hu,eq⟩ := Submodule.mem_sup.mp (receipt hx)
  have wy : y ∈ W := by
    have back : y = x - u := by rw [← eq, add_sub_cancel_right]
    rw [back]
    exact W.sub_mem hx hu.1
  refine ⟨y,⟨wy,hy⟩,?_⟩
  have zero : S.mkQ u = 0 := (Submodule.Quotient.mk_eq_zero S).mpr hu.2
  rw [← eq, map_add, zero, add_zero]

set_option maxHeartbeats 4000000 in
theorem host_support (many : H1) (comparison : H2) (finite : H4) :
  let p := fun N d k (Y A : Set (HSpace N)) =>
    let C := Chain (2*k) (HSpace N)
    let b := fun Z => Submodule.span ℚ {c : C | ∃ w, ChainIn Z w ∧ boundary (2*k) w = c}
    let S := Submodule.span ℚ {c : C | ∃ Z ⊆ Y, SmallSupport N k Z ∧ ChainIn Z c ∧ IsCycle c}
    let W := Submodule.span ℚ {c : C | ChainIn Y c ∧ IsSmoothChain c ∧ IsCycle c ∧
      ∀ ω, OffDiagonalTest Y d k ω → period ω c = 0}
    (W,b Y ⊔ S,b A,b Y)
  let sg := fun n (X : Set (HSpace n)) (r : ℕ) =>
    let N := (n+1)^r-1
    let a : Fin (N+1) ≃ (Fin r → Fin (n+1)) := Fintype.equivOfCardEq
      (by simp [N,Nat.sub_add_cancel (Nat.one_le_pow r (n+1) (by omega))])
    {y : HSpace N | ∃ x : Fin r → HSpace n, (∀ i, x i ∈ X) ∧
      ∀ i j, y (i,j) = ∏ q, x q (a i q,a j q)}
  let E := {x : HSpace 2 | ∃ z : Fin 3 → ℂ,
    z ≠ 0 ∧ projPt z = x ∧ z 0 ^ 3 + z 1 ^ 3 + z 2 ^ 3 = 0}
  ∀ t : ℕ, 0 < t →
  let A := sg 2 E (4*t+1)
  let N := 3^(4*t+1)-1
  ∀ Y ⊆ A, SmoothProj N (2*t) Y →
  let z := fun m : ℕ => p _ (m*(2*t)) (m*t) (sg N Y m) (sg N A m)
  (∀ m, 0 < m → (z m).1 ≤ (z m).2.2.1 ⊔ ((z m).1 ⊓ (z m).2.1)) →
  (p N (2*t) t Y A).1 ≤ (p N (2*t) t Y A).2.1 := by
  intro p sg E t ht A N Y sub smooth z ext
  let Z := Submodule.span ℚ {c : Chain (2*t) (HSpace N) |
    ChainIn Y c ∧ IsSmoothChain c ∧ IsCycle c}
  let B := Submodule.span ℚ {c : Chain (2*t) (HSpace N) |
    ∃ b, ChainIn Y b ∧ boundary (2*t) b = c}
  let S := Submodule.span ℚ {c : Chain (2*t) (HSpace N) |
    ∃ T ⊆ Y, SmallSupport N t T ∧ ChainIn T c ∧ IsCycle c}
  let W := (p N (2*t) t Y A).1
  have wz : W ≤ Z := Submodule.span_mono (fun _ h => ⟨h.1,h.2.1,h.2.2.1⟩)
  have le : t ≤ 2*t := by omega
  apply zero_to_support W Z B S wz (finite N (2*t) Y smooth t le).1
  by_contra nz
  obtain ⟨u,coef,slots⟩ := comparison N (2*t) Y smooth t le le_rfl (Nat.pos_of_ne_zero nz)
  obtain ⟨m,hm,estimate⟩ := many t ht Y sub smooth
  obtain ⟨w,D,U,L,A',size,ann,adj,br,step,count⟩ := slots m hm
  have lower := CentralSlots.half _ w D U L A' size ann adj br step
  rw [count] at lower
  have bound := estimate u coef
  have eq := relative_image (z m).1 (z m).2.2.1 (z m).2.1 (ext m hm)
  rw [eq] at bound
  exact (not_lt_of_ge lower) bound

set_option maxHeartbeats 5500000 in
theorem main : H1 → H2 → H3 → H4 → OMA.R_wp_hodge_conjecture_R3_H2_R1.H3 := by
  intro many comparison transfer finite n d X smooth k hk
  let Z := Submodule.span ℚ {c : Chain (2*k) (HSpace n) |
    ChainIn X c ∧ IsSmoothChain c ∧ IsCycle c}
  let B := Submodule.span ℚ {c : Chain (2*k) (HSpace n) |
    (∃ Y : Set (HSpace n), Y ⊆ X ∧ SmallSupport n k Y ∧ ChainIn Y c ∧ IsCycle c) ∨
    (∃ s : Simplex (2*k+1) (HSpace n), (∀ t, s t ∈ X) ∧
      c = boundary (2*k) (Finsupp.single s 1))}
  let C := Submodule.span ℚ {c : Chain (2*k) (HSpace n) |
    ∃ b, ChainIn X b ∧ boundary (2*k) b = c}
  let S := Submodule.span ℚ {c : Chain (2*k) (HSpace n) |
    ∃ Y ⊆ X, SmallSupport n k Y ∧ ChainIn Y c ∧ IsCycle c}
  let W := Submodule.span ℚ {c : Chain (2*k) (HSpace n) |
    ChainIn X c ∧ IsSmoothChain c ∧ IsCycle c ∧
      ∀ ω, OffDiagonalTest X d k ω → period ω c = 0}
  have wz : W ≤ Z := Submodule.span_mono (fun _ h => ⟨h.1,h.2.1,h.2.2.1⟩)
  have incl : C ⊔ S ≤ B := by
    apply sup_le
    · apply Submodule.span_le.mpr
      rintro _ ⟨b,hb,rfl⟩
      exact boundary_span B (fun s hs => Submodule.subset_span (Or.inr ⟨s,hs,rfl⟩)) b hb
    apply Submodule.span_le.mpr
    rintro c ⟨Y,yx,small,ic,zc⟩
    exact Submodule.subset_span (Or.inl ⟨Y,yx,small,ic,zc⟩)
  obtain ⟨t,ht,Y,sub,hy,I,P,lift,push,ext⟩ := transfer n d X smooth k hk
  have mapped := host_support many comparison finite t ht Y sub hy ext
  have contain : W ≤ B := by
    apply le_trans _ incl
    intro x hx
    obtain ⟨good,back⟩ := lift x hx
    have a : P (I x) ∈ C ⊔ S := push _ (mapped good.1)
    have b : P (I x) - x ∈ C ⊔ S := Submodule.mem_sup_left back
    simpa only [sub_sub_cancel] using (C ⊔ S).sub_mem a b
  let Q := B.mkQ.comp Z.subtype
  let F := fun ω : {ω // OffDiagonalTest X d k ω} =>
    (Finsupp.linearCombination ℚ (simplexPeriod ω.val)).comp Z.subtype
  let P := LinearMap.pi F
  let : Module.Finite ℚ P.range := (finite n d X smooth k hk).2
  have closed (x : Z) (hx : P x = 0) (i) : F i x = 0 := congrFun hx i
  have detect (x : Z) (hx : ∀ ω, F ω x = 0) : Q x = 0 := by
    obtain ⟨cx,sx,cy⟩ := cycle_span x.property
    have van (ω) (hω : OffDiagonalTest X d k ω) : period ω x.val = 0 := by
      have zero := hx ⟨ω,hω⟩
      change Finsupp.linearCombination ℚ (simplexPeriod ω) x.val = 0 at zero
      simpa only [Finsupp.linearCombination_apply,period,Rat.smul_def] using zero
    exact (Submodule.Quotient.mk_eq_zero B).mpr
      (contain (Submodule.subset_span (show ChainIn X x.val ∧ IsSmoothChain x.val ∧
        IsCycle x.val ∧ (∀ ω, OffDiagonalTest X d k ω → period ω x.val = 0)
        from ⟨cx,sx,cy,van⟩)))
  obtain ⟨r,j,rank⟩ := extract F P Q closed detect
  exact ⟨r,fun i => (j i).val,fun i => (j i).property,rank⟩

end

end OMA.R_wp_hodge_conjecture_R3_H2_R1_H3_R2
