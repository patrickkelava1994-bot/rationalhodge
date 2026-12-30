import OMAReductions.R_wp_hodge_conjecture_R2_H1_R1

/-!
# Rational correction on the kernel of a sum of pushforwards

Reduction wp-hodge-conjecture.R2.H1.R1.H2.R2. Credit @William7743.
The parent is the higher-codimension support step of @gdyan2022 in
#172648, over @matthewalbert-tech's R2 and @Hennyrick's statement.

This conditional result treats a classical step in the Hodge conjecture.
It does not supply a support of dimension k+1. H1 lifts arbitrary classes
with no period condition.
H2 and H3 concern individual smooth varieties. Neither assumes a lifting
theorem. The first three inputs imply the simultaneous Hodge lift in
lift_hodge. Only the last step uses H4.

The mathematical background is Deligne's image comparison as presented
in C. Voisin, The Hodge conjecture, Lemma 6, together with the rational
polarization on degree two. Take the degree-two intersection form with
the ample axis reflected and the sign chosen positive on (1,1). Its
positive and negative real coordinates on the Poincare dual of degree
2k give the two blocks of H3. The functionals extend linearly to chains.
The proof only uses their values on smooth cycles. It derives finite
rational rank and the necessary signs. It does not presume that ordinary
lifts are already Hodge or that a pushforward is injective.

Some chain manipulations are adapted from my #326217. The simplex
extension and null-frontier arguments adapt the W863 code by @tharunekam
and my simplex Stokes argument. See also AscentSB, Audit.lean,
commit 1e79be8f4a9373432247a69fae3748a59f9046b6, lines 176-219.
Source: https://github.com/lefttosolve2/open-math-agents/blob/076d4e34604bfb386f38f62706b7ad88852ce350/proofs/wp-hodge-conjecture.R2.H2.lean
Source: https://github.com/William7743/open-math-agents/blob/fd621ee5056debec0f4319722a2a3136b983e86f/reductions/wp-hodge-conjecture.R2.H1.R2.lean
-/

open MeasureTheory Set OMA.S_wp_hodge_conjecture
open OMA.R_wp_hodge_conjecture_R2 (chainIn_add chainIn_mono chainIn_zero' isCycle_zero')
open scoped BigOperators Topology Classical

namespace OMA.R_wp_hodge_conjecture_R2_H1_R1_H2_R2

/-- Deligne's image comparison in the smooth ambient variety. Lift
arbitrary supported cycles, with no period restriction on either side.
The maps give smooth ambient extensions, complex-linear maps on tangent
vectors and the dimension bound on proper images. -/
def H1 : Prop :=
  ∀ (n d k : ℕ) (X : Set (HSpace n)), 1 ≤ k → k+2 ≤ d → SmoothProj n d X →
    ∀ Y, Y ⊆ X → SmallSupport n (k+1) Y →
    ∃ (r m : ℕ) (Z : Fin r → Set (HSpace m)) (F : Fin r → C(HSpace m,HSpace n)),
      (∀ i, SmoothProj m (k+1) (Z i) ∧ MapsTo (F i) (Z i) X ∧
        (∀ l : ℕ, ContDiff ℝ l (F i)) ∧
        ∀ (U : Set (HChartSpace (k+1))) (g : HChartSpace (k+1) → (Fin (m+1) → ℂ)),
        HolLiftInto (Z i) U g → ∀ u ∈ U,
        ∃ (V : Set (HChartSpace d)) (h : HChartSpace d → (Fin (n+1) → ℂ)),
          HolLiftInto X V h ∧ ∃ w ∈ V, projPt (h w) = (F i) (projPt (g u)) ∧
            ∃ L : HChartSpace (k+1) →ₗ[ℂ] HChartSpace d, ∀ v,
              fderiv ℝ (F i) (projPt (g u)) (fderiv ℝ (fun t => projPt (g t)) u v) =
                fderiv ℝ (fun t => projPt (h t)) w (L v)) ∧
      (∀ A : Fin r → Set (HSpace m), (∀ i, A i ⊆ Z i) →
        (∀ i, SmallSupport m k (A i)) → SmallSupport n k (⋃ i, (F i) '' (A i))) ∧
      ∀ a : Chain (2*k) (HSpace n), ChainIn Y a → IsCycle a →
        ∃ u : Fin r → Chain (2*k) (HSpace m),
          (∀ i, ChainIn (Z i) (u i) ∧ IsSmoothChain (u i) ∧ IsCycle (u i)) ∧
          ∃ b, ChainIn X b ∧ boundary (2*k) b = a -
            ∑ i, Finsupp.mapDomain (fun s : Simplex (2*k) (HSpace m) => (F i).comp s) (u i)

/-- Hodge decomposition of a rational homology functional on a smooth
projective variety. Both parts are taken on smooth cycles. The real
off-diagonal part has a representative killing continuous boundaries. -/
def H2 : Prop :=
  ∀ (n d k : ℕ) (X : Set (HSpace n)), 1 ≤ k → k+2 ≤ d → SmoothProj n d X →
    ∀ L : Chain (2*k) (HSpace n) →ₗ[ℚ] ℚ,
      (∀ b, ChainIn X b → L (boundary (2*k) b) = 0) →
    ∃ (P : Chain (2*k) (HSpace n) →ₗ[ℚ] ℝ) (η : AmbientForm (HSpace n) (2*k))
      (l : ℕ) (ω : Fin l → AmbientForm (HSpace n) (2*k)),
      (∀ b, ChainIn X b → P (boundary (2*k) b) = 0) ∧
      ((∀ r : ℕ, ContDiff ℝ r η) ∧
      ∀ (U : Set (HChartSpace d)) (g : HChartSpace d → (Fin (n+1) → ℂ)),
        HolLiftInto X U g → ∀ u ∈ U,
          let f := fun t => projPt (g t)
          let D := fderiv ℝ f u
          (∀ v : Fin (2*k+1) → HChartSpace d,
            extDeriv η (f u) (fun j => D (v j)) = 0) ∧
          ∀ z : ℂ, ‖z‖ = 1 → ∀ v : Fin (2*k) → HChartSpace d,
            η (f u) (fun j => D (z • v j)) =
              (z^k * (star z)^k) * η (f u) (fun j => D (v j))) ∧
      (∀ i, OffDiagonalTest X d k (ω i)) ∧
      ∀ c : Chain (2*k) (HSpace n), ChainIn X c → IsSmoothChain c → IsCycle c →
        (L c : ℝ) = (period η c).re + P c ∧ P c = ∑ i, (period (ω i) c).re

/-- Real coordinates for the two Hodge summands in degree 2k on a
(k+1)-fold. The difference of the two dot products is rational. The
off-diagonal coordinates are independent modulo the diagonal ones.
There is no source-to-target map, lift or support condition here. -/
def H3 : Prop :=
  ∀ (m k : ℕ) (Z : Set (HSpace m)), 1 ≤ k → SmoothProj m (k+1) Z →
    let S := {v : Chain (2*k) (HSpace m) | ChainIn Z v ∧ IsSmoothChain v ∧ IsCycle v}
    ∃ (a b : ℕ) (D : Fin a → Chain (2*k) (HSpace m) →ₗ[ℚ] ℝ)
      (O : Fin b → Chain (2*k) (HSpace m) →ₗ[ℚ] ℝ),
      (∀ u ∈ S, ∀ v ∈ S, ∃ q : ℚ, (q : ℝ) =
        (∑ i, D i u * D i v) - ∑ j, O j u * O j v) ∧
      (∀ (x : Fin a → ℝ) (y : Fin b → ℝ),
        (∀ v ∈ S, (∑ i, x i * D i v) = ∑ j, y j * O j v) → ∀ j, y j = 0) ∧
      (∀ η : AmbientForm (HSpace m) (2*k), ((∀ r : ℕ, ContDiff ℝ r η) ∧
      ∀ (U : Set (HChartSpace (k+1))) (g : HChartSpace (k+1) → (Fin (m+1) → ℂ)),
        HolLiftInto Z U g → ∀ u ∈ U,
          let f := fun t => projPt (g t)
          let D := fderiv ℝ f u
          (∀ v : Fin (2*k+1) → HChartSpace (k+1),
            extDeriv η (f u) (fun j => D (v j)) = 0) ∧
          ∀ z : ℂ, ‖z‖ = 1 → ∀ v : Fin (2*k) → HChartSpace (k+1),
            η (f u) (fun j => D (z • v j)) =
              (z^k * (star z)^k) * η (f u) (fun j => D (v j))) →
        ∃ x : Fin a → ℝ, ∀ v ∈ S, (period η v).re = ∑ i, x i * D i v) ∧
      ∀ ω : AmbientForm (HSpace m) (2*k), OffDiagonalTest Z (k+1) k ω →
        ∃ y z : Fin b → ℝ, ∀ v ∈ S,
          (period ω v).re = ∑ j, y j * O j v ∧ (period ω v).im = ∑ j, z j * O j v

/-- The ordinary smooth Lefschetz (1,1) case with no singular supports. -/
def H4 : Prop :=
  ∀ (m k : ℕ) (Z : Set (HSpace m)), 1 ≤ k → SmoothProj m (k+1) Z →
    ∀ u : Chain (2*k) (HSpace m), ChainIn Z u → IsSmoothChain u → IsCycle u →
    (∀ ω, OffDiagonalTest Z (k+1) k ω → period ω u = 0) →
    ∃ A, A ⊆ Z ∧ SmallSupport m k A ∧
      ∃ a : Chain (2*k) (HSpace m), ChainIn A a ∧ IsCycle a ∧
        ∃ b, ChainIn Z b ∧ boundary (2*k) b = u-a

section Correction
variable {V W : Type} [AddCommGroup V] [Module ℚ V] [AddCommGroup W] [Module ℚ W]

/-- The ambient space and the kernel may be infinite dimensional. All that
matters is the finite space of covectors obtained by pairing with the kernel. -/
lemma normal_correction (K : Submodule ℚ V) (B : V →ₗ[ℚ] V →ₗ[ℚ] ℚ)
    (rank : FiniteDimensional ℚ B.range) (sym : ∀ u v, B u v = B v u)
    (rad : ∀ u ∈ K, (∀ v ∈ K, B u v = 0) → B u = 0)
    (x : V) : ∃ u ∈ K, ∀ v ∈ K, B (x-u) v = 0 := by
  let A := B.comp K.subtype
  let : FiniteDimensional ℚ A.range :=
    Submodule.finiteDimensional_of_le (LinearMap.range_comp_le_range K.subtype B)
  obtain ⟨s,hs⟩ := A.rangeRestrict.exists_rightInverse_of_surjective A.range_rangeRestrict
  let g := K.subtype.comp s
  have lift (a : A.range) : B (g a) = a.val :=
    congrArg Subtype.val (LinearMap.congr_fun hs a)
  have copy (z : V) (v : K) : B z v.val = B z (g (A.rangeRestrict v)) := by
    rw [sym, sym z (g _), lift]
    rfl
  let T : A.range →ₗ[ℚ] Module.Dual ℚ A.range :=
    (g.lcomp ℚ ℚ).comp A.range.subtype
  have inj : Function.Injective T := by
    apply LinearMap.ker_eq_bot.mp
    apply LinearMap.ker_eq_bot'.mpr
    intro a ha
    apply Subtype.ext
    change a.val = 0
    rw [← lift]
    apply rad (g a) (s a).property
    intro v hv
    change B (g a) (⟨v,hv⟩ : K).val = 0
    rw [copy,lift]
    exact LinearMap.congr_fun ha (A.rangeRestrict ⟨v,hv⟩)
  have onto : Function.Surjective T :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      Subspace.dual_finrank_eq.symm).mp inj
  obtain ⟨a,ha⟩ := onto ((B x).comp g)
  refine ⟨g a,(s a).property,?_⟩
  intro v hv
  change B (x-g a) (⟨v,hv⟩ : K).val = 0
  rw [copy, map_sub, LinearMap.sub_apply, lift]
  exact sub_eq_zero.mpr (LinearMap.congr_fun ha (A.rangeRestrict ⟨v,hv⟩)).symm

/-- Extend a functional from cycles to the ambient chain space while
annihilating the entire subspace of ambient boundaries. -/
lemma through_ambient (S : Submodule ℚ V) (D : Submodule ℚ W) (f : V →ₗ[ℚ] W)
    (q : V →ₗ[ℚ] ℚ)
    (hq : ∀ v ∈ S ⊓ D.comap f, q v = 0) :
    ∃ L : W →ₗ[ℚ] ℚ, (∀ w ∈ D, L w = 0) ∧ ∀ v ∈ S, L (f v) = q v := by
  let A := D.mkQ.comp (f.comp S.subtype)
  obtain ⟨s,hs⟩ := A.rangeRestrict.exists_rightInverse_of_surjective A.range_rangeRestrict
  let p := q.comp (S.subtype.comp s)
  obtain ⟨l,hl⟩ := p.exists_extend
  refine ⟨l.comp D.mkQ,?_,?_⟩
  · intro w hw
    exact (congrArg l (Submodule.Quotient.mk_eq_zero D |>.mpr hw)).trans (map_zero l)
  intro v hv
  let a : S := ⟨v,hv⟩
  let b := s (A.rangeRestrict a)
  have eq : A b = A a := congrArg Subtype.val (LinearMap.congr_fun hs (A.rangeRestrict a))
  have ker : A (b-a) = 0 := by rw [map_sub,eq,sub_self]
  have nul := hq (b-a).val ⟨(b-a).property,(Submodule.Quotient.mk_eq_zero D).mp ker⟩
  change q (b.val-a.val) = 0 at nul
  rw [map_sub] at nul
  exact (LinearMap.congr_fun hl (A.rangeRestrict a)).trans (sub_eq_zero.mp nul)

end Correction
section RationalForm
variable {V E : Type} [AddCommGroup V] [Module ℚ V]
  [AddCommGroup E] [Module ℝ E]

/-- A rational array with a real representation in finitely many
coordinates has finite rational rank, even on an infinite chain space. -/
lemma real_rank (B : V →ₗ[ℚ] V →ₗ[ℚ] ℚ)
    [FiniteDimensional ℝ E] (g : V → E) (R : V → E →ₗ[ℝ] ℝ)
    (eq : ∀ u v, (B u v : ℝ) = R u (g v)) :
    FiniteDimensional ℚ B.range := by
  classical
  obtain ⟨b,hb,span,_⟩ := Submodule.exists_fun_fin_finrank_span_eq ℝ (Set.range g)
  choose z hz using hb
  let A : B.range →ₗ[ℚ] (Fin (Module.finrank ℝ (Submodule.span ℝ (Set.range g))) → ℚ) :=
    LinearMap.pi fun i => (LinearMap.applyₗ (z i)).comp B.range.subtype
  refine Module.Finite.of_injective A ?_
  apply LinearMap.ker_eq_bot.mp
  apply LinearMap.ker_eq_bot'.mpr
  rintro ⟨f,u,rfl⟩ zero
  have incl : Submodule.span ℝ (Set.range b) ≤ LinearMap.ker (R u) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    change R u (b i) = 0
    have t : B u (z i) = 0 := congrFun zero i
    rw [← hz,← eq,t,Rat.cast_zero]
  rw [span] at incl
  apply Subtype.ext
  change B u = 0
  ext v
  have t : R u (g v) = 0 := incl (Submodule.subset_span (Set.mem_range_self v))
  rw [←eq] at t
  exact_mod_cast t

variable {a b : ℕ}

/-- Construct a rational pairing from an identity about real-valued periods. -/
lemma from_periods (D : Fin a → V →ₗ[ℚ] ℝ) (O : Fin b → V →ₗ[ℚ] ℝ)
    (rat : ∀ u v, ∃ q : ℚ, (q : ℝ) =
      (∑ i, D i u * D i v) - ∑ j, O j u * O j v) :
    ∃ B : V →ₗ[ℚ] V →ₗ[ℚ] ℚ, FiniteDimensional ℚ B.range ∧
      (∀ u v, B u v = B v u) ∧ ∀ u v, (B u v : ℝ) =
      (∑ i, D i u * D i v) - ∑ j, O j u * O j v := by
  choose Q hQ using rat
  have sym (u v : V) : Q u v = Q v u := by
    apply Rat.cast_injective (α := ℝ)
    rw [hQ,hQ]
    simp only [mul_comm]
  have add (u v w : V) : Q u (v+w) = Q u v + Q u w := by
    apply Rat.cast_injective (α := ℝ)
    simp only [Rat.cast_add,hQ,map_add,mul_add,Finset.sum_add_distrib]
    ring
  have smul (u : V) (q : ℚ) (v : V) : Q u (q • v) = q • Q u v := by
    apply Rat.cast_injective (α := ℝ)
    simp only [smul_eq_mul,Rat.cast_mul,hQ,map_smul,Rat.smul_def,
      mul_sub,Finset.mul_sum,mul_left_comm]
  let B : V →ₗ[ℚ] V →ₗ[ℚ] ℚ :=
    { toFun := fun u => { toFun := Q u
                          map_add' := add u
                          map_smul' := smul u }
      map_add' := fun u v => LinearMap.ext fun w => by
        change Q (u+v) w = Q u w + Q v w
        rw [sym,add,sym w u,sym w v]
      map_smul' := fun q u => LinearMap.ext fun w => by
        change Q (q • u) w = q • Q u w
        rw [sym,smul,sym w u] }
  refine ⟨B,?_,sym,hQ⟩
  let g (v : V) := ((fun i => D i v),(fun j => O j v))
  let R (u : V) : ((Fin a → ℝ) × (Fin b → ℝ)) →ₗ[ℝ] ℝ :=
    { toFun := fun y => (∑ i, D i u * y.1 i) - ∑ j, O j u * y.2 j
      map_add' := by
        intro x y
        simp only [Prod.fst_add,Prod.snd_add,Pi.add_apply,mul_add,Finset.sum_add_distrib]
        ring
      map_smul' := by
        intro q y
        simp only [Prod.smul_fst,Prod.smul_snd,Pi.smul_apply,smul_eq_mul,
          RingHom.id_apply,mul_sub,Finset.mul_sum,mul_left_comm] }
  exact real_rank B g R hQ

end RationalForm
section RestrictForm
variable {V : Type} [AddCommGroup V] [Module ℚ V] {a b : ℕ}

/-- Only the smooth cycles have to satisfy the arithmetic condition.
Extend the form using a common rational projection onto that subspace. -/
lemma restrict_form (S : Submodule ℚ V)
    (D : Fin a → V →ₗ[ℚ] ℝ) (O : Fin b → V →ₗ[ℚ] ℝ)
    (rat : ∀ u ∈ S, ∀ v ∈ S, ∃ q : ℚ, (q : ℝ) =
      (∑ i, D i u * D i v) - ∑ j, O j u * O j v) :
    ∃ B : V →ₗ[ℚ] V →ₗ[ℚ] ℚ, FiniteDimensional ℚ B.range ∧
      (∀ u v, B u v = B v u) ∧
      (∀ u ∈ S, ∀ v ∈ S, (B u v : ℝ) =
        (∑ i, D i u * D i v) - ∑ j, O j u * O j v) ∧
      ∀ u ∈ S, (∀ i, D i u = 0) → (∀ j, O j u = 0) → B u = 0 := by
  let g := S.subtype.leftInverse
  let p := S.subtype.comp g
  have pp (u : V) (hu : u ∈ S) : p u = u := by
    have h := LinearMap.leftInverse_comp_of_inj (LinearMap.ker_eq_bot.mpr S.subtype_injective)
    exact congrArg Subtype.val (LinearMap.congr_fun h ⟨u,hu⟩)
  obtain ⟨B,fd,sym,eq⟩ := from_periods (fun i => (D i).comp p)
    (fun j => (O j).comp p) (fun u v => rat (p u) (g u).property (p v) (g v).property)
  refine ⟨B,fd,sym,?_,?_⟩
  · intro u hu v hv
    simpa only [LinearMap.comp_apply,pp u hu,pp v hv] using eq u v
  · intro u hu hD hO
    ext v
    apply Rat.cast_injective (α := ℝ)
    simp only [eq,LinearMap.comp_apply,pp u hu,hD,hO,zero_mul,Finset.sum_const_zero,
      sub_zero,LinearMap.zero_apply,Rat.cast_zero]

/-- Uniqueness of the off-diagonal component, followed by the
Hodge-Riemann sign on that component. -/
lemma negative_part (S : Submodule ℚ V)
    (D : Fin a → V →ₗ[ℚ] ℝ) (O : Fin b → V →ₗ[ℚ] ℝ)
    (ind : ∀ (x : Fin a → ℝ) (y : Fin b → ℝ),
      (∀ v ∈ S, (∑ i, x i * D i v) = ∑ j, y j * O j v) → ∀ j, y j = 0)
    (B : V →ₗ[ℚ] V →ₗ[ℚ] ℚ)
    (eq : ∀ u ∈ S, ∀ v ∈ S, (B u v : ℝ) =
        (∑ i, D i u * D i v) - ∑ j, O j u * O j v)
    (u : V) (hu : u ∈ S)
    (x : Fin a → ℝ) (y : Fin b → ℝ)
    (rep : ∀ v ∈ S, (B u v : ℝ) =
      (∑ i, x i * D i v) + ∑ j, y j * O j v) :
    (∑ j, y j * O j u) = - ∑ j, (O j u)^2 := by
  have e := ind (fun i => D i u - x i) (fun j => O j u + y j) (by
    intro v hv
    simp only [sub_mul,add_mul,Finset.sum_sub_distrib,Finset.sum_add_distrib]
    linarith only [eq u hu v hv,rep v hv])
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl ?_
  intro i _
  have t : y i = - O i u := by linarith only [e i]
  rw [t,neg_mul,pow_two]

lemma squares_zero {ι : Type} [Fintype ι] (f : ι → ℝ)
    (h : (∑ i, (f i)^2) = 0) : ∀ i, f i = 0 := by
  intro i
  have k := Finset.single_le_sum (f := fun i => (f i)^2)
    (fun i _ => sq_nonneg _) (Finset.mem_univ i)
  nlinarith only [h,k]

end RestrictForm
section Pull
variable {n m k d j : ℕ}

-- The evaluation induction is from William7743's local simplex Stokes proof.
lemma eval_smooth {n : ℕ} {U E : Type} [NormedAddCommGroup U] [NormedSpace ℝ U]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {r : WithTop ℕ∞}
    {η : U → E [⋀^Fin n]→L[ℝ] ℂ} {v : U → Fin n → E}
    (hη : ContDiff ℝ r η) (hv : ∀ i, ContDiff ℝ r (fun x => v x i)) :
    ContDiff ℝ r (fun x => η x (v x)) := by
  induction n with
  | zero =>
    have eq : (fun x => η x (v x)) = fun x => η x 0 := by
      funext x
      rw [Subsingleton.elim (v x) 0]
    rw [eq]
    exact (ContinuousAlternatingMap.apply ℝ E ℂ (0 : Fin 0 → E)).contDiff.comp hη
  | succ n ih =>
    let l := (ContinuousAlternatingMap.curryLeftLI
      (𝕜 := ℝ) (E := E) (F := ℂ) (n := n)).toContinuousLinearMap
    have h := ih (v := fun x => Fin.tail (v x))
      ((l.contDiff.comp hη).clm_apply (hv 0)) (fun i => hv i.succ)
    have eq : (fun x => η x (v x)) =
        fun x => (l (η x) (v x 0)) (Fin.tail (v x)) := by
      funext x
      change η x (v x) = η x (Fin.cons (v x 0) (Fin.tail (v x)))
      rw [Fin.cons_self_tail]
    rw [eq]
    exact h

lemma smooth_by_values {U : Type} [NormedAddCommGroup U] [NormedSpace ℝ U]
    {r : WithTop ℕ∞} {η : U → HSpace m [⋀^Fin j]→L[ℝ] ℂ}
    (h : ∀ v : Fin j → HSpace m, ContDiff ℝ r (fun x => η x v)) :
    ContDiff ℝ r η := by
  let b := Module.finBasis ℝ (HSpace m)
  let A : (HSpace m [⋀^Fin j]→L[ℝ] ℂ) →ₗ[ℝ]
      ((Fin j → Fin (Module.finrank ℝ (HSpace m))) → ℂ) :=
    LinearMap.pi fun v => (ContinuousAlternatingMap.apply ℝ (HSpace m) ℂ
      (fun i => b (v i))).toLinearMap
  have inj : Function.Injective A := by
    intro f g he
    apply ContinuousAlternatingMap.toAlternatingMap_injective
    apply Module.Basis.ext_alternating b
    exact fun v _ => congrFun he v
  have smooth : ContDiff ℝ r (A ∘ η) := contDiff_pi.mpr fun v => h (fun i => b (v i))
  have hleft := LinearMap.leftInverse_comp_of_inj (LinearMap.ker_eq_bot.mpr inj)
  have eq : η = A.leftInverse.toContinuousLinearMap ∘ (A ∘ η) := by
    funext x
    exact (LinearMap.congr_fun hleft (η x)).symm
  rw [eq]
  exact A.leftInverse.toContinuousLinearMap.contDiff.comp smooth

lemma smooth_pull (F : C(HSpace m,HSpace n))
    (hF : ∀ r : ℕ, ContDiff ℝ r F)
    {ω : AmbientForm (HSpace n) j} (hω : ∀ r : ℕ, ContDiff ℝ r ω)
    (r : ℕ) : ContDiff ℝ r (fun x => (ω (F x)).compContinuousLinearMap (fderiv ℝ F x)) := by
  apply smooth_by_values
  intro v
  have dg : ContDiff ℝ r (fderiv ℝ F) := (hF (r+1)).fderiv_right (by simp)
  exact eval_smooth (v := fun x i => fderiv ℝ F x (v i))
    ((hω r).comp (hF r)) fun i => dg.clm_apply contDiff_const

-- The simplex interior argument adapts portions of W863 and the local Stokes proof.
theorem closed_domain (n : ℕ) : IsClosed (OMA.S_wp_hodge_conjecture.stdSimplex n) := by
  have h : OMA.S_wp_hodge_conjecture.stdSimplex n = (⋂ j : Fin n, {u : Param n | 0 ≤ u j}) ∩
      {u : Param n | ∑ j, u j ≤ 1} := by
    ext u
    simp [OMA.S_wp_hodge_conjecture.stdSimplex]
  rw [h]
  exact (isClosed_iInter fun j => isClosed_le continuous_const (continuous_apply j)).inter
    (isClosed_le (continuous_finsetSum Finset.univ fun j _ => continuous_apply j) continuous_const)

lemma convex_domain {n : ℕ} : Convex ℝ (OMA.S_wp_hodge_conjecture.stdSimplex n) := by
  intro x hx y hy a b ha hb hab
  constructor
  · exact fun i => add_nonneg (mul_nonneg ha (hx.1 i)) (mul_nonneg hb (hy.1 i))
  · simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,Finset.sum_add_distrib,← Finset.mul_sum]
    exact (add_le_add (mul_le_mul_of_nonneg_left hx.2 ha)
      (mul_le_mul_of_nonneg_left hy.2 hb)).trans (by simpa using hab.le)

lemma inside_ae {n : ℕ} : ∀ᵐ x ∂volume.restrict (OMA.S_wp_hodge_conjecture.stdSimplex n), x ∈ interior (OMA.S_wp_hodge_conjecture.stdSimplex n) := by
  rw [ae_restrict_iff' (closed_domain _).measurableSet]
  have hf : ∀ᵐ x : Param n, x ∉ frontier (OMA.S_wp_hodge_conjecture.stdSimplex n) := by
    rw [ae_iff]
    simpa using (convex_domain (n := n)).addHaar_frontier volume
  exact hf.mono fun x h hx => by
    by_contra hn
    exact h ⟨subset_closure hx,hn⟩


lemma simplex_compute (ω : AmbientForm (HSpace n) j) (s : Simplex j (HSpace n))
    (g : Param j → HSpace n) (hg : ∀ r : ℕ, ContDiff ℝ r g)
    (he : ∀ t : BarySimplex j, g (fun i => t.val i.succ) = s t) :
    simplexPeriod ω s =
      ∫ x in OMA.S_wp_hodge_conjecture.stdSimplex j,
        ω (g x) (fun i => fderiv ℝ g x (Pi.single i (1:ℝ))) := by
  have hs : IsSmoothSimplex s := ⟨g,hg,he⟩
  have on : EqOn (simplexExtension s) g (OMA.S_wp_hodge_conjecture.stdSimplex j) := by
    intro x hx
    let t : BarySimplex j :=
      ⟨Fin.cons (1 - ∑ i, x i) x, fun i => Fin.cases (sub_nonneg.mpr hx.2)
        (fun i => hx.1 i) i, by
          simp only [Fin.sum_univ_succ,Fin.cons_zero,Fin.cons_succ]
          exact sub_add_cancel _ _⟩
    have e : (fun i : Fin j => t.val i.succ) = x := by
      funext i
      exact Fin.cons_succ (α := fun _ : Fin (j+1) => ℝ) (1 - ∑ i, x i) x i
    rw [simplexExtension,dif_pos hs]
    simpa only [e] using (hs.choose_spec.2 t).trans (he t).symm
  apply integral_congr_ae
  filter_upwards [inside_ae (n := j)] with x hx
  have germ : simplexExtension s =ᶠ[𝓝 x] g :=
    Filter.mem_of_superset (isOpen_interior.mem_nhds hx)
      fun _ h => on (interior_subset h)
  simp only [germ.eq_of_nhds,germ.fderiv_eq]

lemma simplex_pull (F : C(HSpace m,HSpace n))
    (hF : ∀ r : ℕ, ContDiff ℝ r F)
    (ω : AmbientForm (HSpace n) j) (s : Simplex j (HSpace m)) (hs : IsSmoothSimplex s) :
    simplexPeriod ω (F.comp s) =
      simplexPeriod (fun x => (ω (F x)).compContinuousLinearMap (fderiv ℝ F x)) s := by
  obtain ⟨g,hg,he⟩ := hs
  rw [simplex_compute _ s g hg he, simplex_compute ω (F.comp s) (F ∘ g)
    (fun r => (hF r).comp (hg r)) (fun t => congrArg F (he t))]
  apply integral_congr_ae
  filter_upwards with x
  rw [fderiv_comp x ((hF 1).differentiable (by simp) (g x))
    ((hg 1).differentiable (by simp) x)]
  rfl

lemma chain_pull (F : C(HSpace m,HSpace n))
    (hF : ∀ r : ℕ, ContDiff ℝ r F) (ω : AmbientForm (HSpace n) j)
    (a : Chain j (HSpace m)) (hs : IsSmoothChain a) :
    period ω (Finsupp.mapDomain (fun s : Simplex j (HSpace m) => F.comp s) a) =
      period (fun x => (ω (F x)).compContinuousLinearMap (fderiv ℝ F x)) a := by
  let L := Finsupp.linearCombination ℚ (simplexPeriod ω)
  have eq (b : Chain j (HSpace n)) : period ω b = L b := by
    simp only [L,period,Finsupp.linearCombination_apply,Rat.smul_def]
  rw [eq, ← Finsupp.sum_single a]
  -- expand only the pushed sum
  simp only [Finsupp.sum,Finsupp.mapDomain_finsetSum,map_sum,
    Finsupp.mapDomain_single,L,Finsupp.linearCombination_single]
  rw [show (∑ s ∈ a.support, Finsupp.single s (a s)) = a from Finsupp.sum_single a]
  apply Finset.sum_congr rfl
  intro s h
  rw [simplex_pull _ hF _ _ (hs s (Finsupp.mem_support_iff.mp h)),Rat.smul_def]

/-- Closedness and the exact circle character survive pullback along a
globally smooth extension with complex-linear tangent maps on the variety. -/
lemma character_pull {p a b : ℕ} {Z : Set (HSpace m)} {X : Set (HSpace n)}
    (F : C(HSpace m,HSpace n)) (hF : ∀ r : ℕ, ContDiff ℝ r F)
    (tangent : ∀ (U : Set (HChartSpace p)) (g : HChartSpace p → (Fin (m+1) → ℂ)),
      HolLiftInto Z U g → ∀ u ∈ U,
      ∃ (V : Set (HChartSpace d)) (h : HChartSpace d → (Fin (n+1) → ℂ)),
        HolLiftInto X V h ∧ ∃ w ∈ V, projPt (h w) = F (projPt (g u)) ∧
          ∃ L : HChartSpace p →ₗ[ℂ] HChartSpace d, ∀ v,
            fderiv ℝ F (projPt (g u)) (fderiv ℝ (fun t => projPt (g t)) u v) =
              fderiv ℝ (fun t => projPt (h t)) w (L v))
    (ω : AmbientForm (HSpace n) (2*k)) (hω : (∀ r : ℕ, ContDiff ℝ r ω) ∧
      ∀ (U : Set (HChartSpace d)) (g : HChartSpace d → (Fin (n+1) → ℂ)),
        HolLiftInto X U g → ∀ u ∈ U,
          let f := fun t => projPt (g t)
          let D := fderiv ℝ f u
          (∀ v : Fin (2*k+1) → HChartSpace d,
            extDeriv ω (f u) (fun j => D (v j)) = 0) ∧
          ∀ z : ℂ, ‖z‖ = 1 → ∀ v : Fin (2*k) → HChartSpace d,
            ω (f u) (fun j => D (z • v j)) =
              (z^a * (star z)^b) * ω (f u) (fun j => D (v j))) :
    let β : AmbientForm (HSpace m) (2*k) :=
      fun x => (ω (F x)).compContinuousLinearMap (fderiv ℝ F x)
    (∀ r : ℕ, ContDiff ℝ r β) ∧
      ∀ (U : Set (HChartSpace p)) (g : HChartSpace p → (Fin (m+1) → ℂ)),
        HolLiftInto Z U g → ∀ u ∈ U,
          let f := fun t => projPt (g t)
          let D := fderiv ℝ f u
          (∀ v : Fin (2*k+1) → HChartSpace p,
            extDeriv β (f u) (fun j => D (v j)) = 0) ∧
          ∀ z : ℂ, ‖z‖ = 1 → ∀ v : Fin (2*k) → HChartSpace p,
            β (f u) (fun j => D (z • v j)) =
              (z^a * (star z)^b) * β (f u) (fun j => D (v j)) := by
  refine ⟨smooth_pull F hF hω.1,?_⟩
  intro U g hg u hu
  obtain ⟨V,h,hh,w,hw,hwf,L,hL⟩ := tangent U g hg u hu
  obtain ⟨cl,ch⟩ := hω.2 V h hh w hw
  dsimp only
  constructor
  · intro v
    rw [extDeriv_pullback ((hω.1 1).differentiable (by simp) (F (projPt (g u))))
      ((hF 2).contDiffAt) (by simp)]
    simp only [ContinuousAlternatingMap.compContinuousLinearMap_apply,
      Function.comp_def,hL,← hwf]
    exact cl (fun i => L (v i))
  · intro z hz v
    simp only [ContinuousAlternatingMap.compContinuousLinearMap_apply,
      Function.comp_def,hL,← hwf,map_smul]
    exact ch z hz (fun i => L (v i))

lemma off_pull {p : ℕ} {Z : Set (HSpace m)} {X : Set (HSpace n)}
    (F : C(HSpace m,HSpace n)) (hF : ∀ r : ℕ, ContDiff ℝ r F)
    (tangent : ∀ (U : Set (HChartSpace p)) (g : HChartSpace p → (Fin (m+1) → ℂ)),
      HolLiftInto Z U g → ∀ u ∈ U,
      ∃ (V : Set (HChartSpace d)) (h : HChartSpace d → (Fin (n+1) → ℂ)),
        HolLiftInto X V h ∧ ∃ w ∈ V, projPt (h w) = F (projPt (g u)) ∧
          ∃ L : HChartSpace p →ₗ[ℂ] HChartSpace d, ∀ v,
            fderiv ℝ F (projPt (g u)) (fderiv ℝ (fun t => projPt (g t)) u v) =
              fderiv ℝ (fun t => projPt (h t)) w (L v))
    (ω : AmbientForm (HSpace n) (2*k)) (hω : OffDiagonalTest X d k ω) :
    OffDiagonalTest Z p k (fun x => (ω (F x)).compContinuousLinearMap (fderiv ℝ F x)) := by
  obtain ⟨hs,a,b,hab,hn,h⟩ := hω
  have t := character_pull (a := a) (b := b) F hF tangent ω ⟨hs,h⟩
  exact ⟨t.1,a,b,hab,hn,t.2⟩

end Pull

section OrthogonalLift
variable {V W : Type} [AddCommGroup V] [Module ℚ V] [AddCommGroup W] [Module ℚ W]
  {I : Type} [Fintype I]

lemma tuple_form (B : I → V →ₗ[ℚ] V →ₗ[ℚ] ℚ)
    (fd : ∀ i, FiniteDimensional ℚ (B i).range)
    (sym : ∀ i u v, B i u v = B i v u) :
    ∃ Q : (I → V) →ₗ[ℚ] (I → V) →ₗ[ℚ] ℚ,
      FiniteDimensional ℚ Q.range ∧ (∀ x y, Q x y = Q y x) ∧
      ∀ x y, Q x y = ∑ i, B i (x i) (y i) := by
  let f : (I → V) →ₗ[ℚ] (∀ i, (B i).range) :=
    LinearMap.pi fun i => (B i).rangeRestrict.comp (LinearMap.proj i)
  let g : (∀ i, (B i).range) →ₗ[ℚ] (I → V) →ₗ[ℚ] ℚ :=
    ∑ i, ((LinearMap.proj i).lcomp ℚ ℚ).comp
      ((B i).range.subtype.comp (LinearMap.proj i))
  let Q := g.comp f
  have eq (x y) : Q x y = ∑ i, B i (x i) (y i) := by
    simp only [Q,LinearMap.comp_apply,g,LinearMap.sum_apply]
    rfl
  have : ∀ i, FiniteDimensional ℚ (B i).range := fd
  refine ⟨Q,Submodule.finiteDimensional_of_le (LinearMap.range_comp_le_range f g),?_,eq⟩
  intro x y
  rw [eq,eq]
  exact Finset.sum_congr rfl fun i _ => sym i _ _

/-- To make a rational lift satisfy a constraint it suffices to test the
normal covectors. The test is needed both on the zero fiber and on the
given fiber. It must detect the radical only on the zero fiber. -/
lemma orthogonal_lift (S : Submodule ℚ V) (D : Submodule ℚ W) (f : V →ₗ[ℚ] W)
    (B : V →ₗ[ℚ] V →ₗ[ℚ] ℚ) (rank : FiniteDimensional ℚ B.range)
    (sym : ∀ u v, B u v = B v u) (H : V → Prop) (c : W)
    (test : ∀ u ∈ S, f u ∈ D ∨ c - f u ∈ D →
      ∀ L : W →ₗ[ℚ] ℚ, (∀ w ∈ D, L w = 0) → (∀ v ∈ S, L (f v) = B u v) →
      H u ∧ (B u u = 0 → B u = 0))
    (x : V) (hx : x ∈ S) (hc : c - f x ∈ D) :
    ∃ u ∈ S, c - f u ∈ D ∧ H u := by
  let K := S ⊓ D.comap f
  have rad : ∀ u ∈ K, (∀ v ∈ K, B u v = 0) → B u = 0 := by
    intro u hu nul
    obtain ⟨L,bd,eq⟩ := through_ambient S D f (B u) nul
    exact (test u hu.1 (.inl hu.2) L bd eq).2 (nul _ hu)
  obtain ⟨z,hz,normal⟩ := normal_correction K B rank sym rad x
  have sub := S.sub_mem hx hz.1
  have mem : c - f (x-z) ∈ D := by
    rw [map_sub,← sub_add]
    exact D.add_mem hc hz.2
  obtain ⟨L,bd,eq⟩ := through_ambient S D f (B (x-z)) normal
  exact ⟨x-z,sub,mem,(test (x-z) sub (.inr mem) L bd eq).1⟩

end OrthogonalLift

section ManySources
variable {I V W : Type} [Fintype I] [AddCommGroup V] [Module ℚ V]
  [AddCommGroup W] [Module ℚ W]

/-- One real functional P has to work on every source for a given L.
Without the common functional the signs on distinct components would not
control a fiber of the sum of the pushforwards. -/
lemma simultaneous (S : I → Submodule ℚ V) (D : Submodule ℚ W)
    (f : I → V →ₗ[ℚ] W) (B : I → V →ₗ[ℚ] V →ₗ[ℚ] ℚ)
    (fd : ∀ i, FiniteDimensional ℚ (B i).range)
    (sym : ∀ i u v, B i u v = B i v u)
    (H : I → V → Prop) (c : W)
    (test : ∀ L : W →ₗ[ℚ] ℚ, (∀ w ∈ D, L w = 0) →
      ∃ P : W →ₗ[ℚ] ℝ, P c = 0 ∧ (∀ w ∈ D, P w = 0) ∧
        ∀ i, ∀ u ∈ S i, (∀ v ∈ S i, L (f i v) = B i u v) →
          P (f i u) ≤ 0 ∧ (P (f i u) = 0 →
            H i u ∧ 0 ≤ B i u u ∧ (B i u u = 0 → B i u = 0)))
    (x : I → V) (hx : ∀ i, x i ∈ S i) (hc : c - ∑ i, f i (x i) ∈ D) :
    ∃ u : I → V, (∀ i, u i ∈ S i ∧ H i (u i)) ∧ c - ∑ i, f i (u i) ∈ D := by
  classical
  let A : (I → V) →ₗ[ℚ] W := ∑ i, (f i).comp (LinearMap.proj i)
  have sumA (y : I → V) : A y = ∑ i, f i (y i) := by
    simp only [A,LinearMap.sum_apply,LinearMap.comp_apply,LinearMap.proj_apply]
  let M := Submodule.pi (Set.univ : Set I) S
  obtain ⟨Q,rank,comm,eq⟩ := tuple_form B fd sym
  suffices good : ∃ u ∈ M, c - A u ∈ D ∧ ∀ i, H i (u i) by
    obtain ⟨u,hu,hc',h⟩ := good
    rw [sumA] at hc'
    exact ⟨u,fun i => ⟨hu i (Set.mem_univ i),h i⟩,hc'⟩
  apply orthogonal_lift M D A Q rank comm (fun u => ∀ i, H i (u i)) c _
    x (fun i _ => hx i) (by rwa [sumA])
  intro u hu fiber L closed normal
  obtain ⟨P,pc,pd,p⟩ := test L closed
  have signs (i : I) := p i (u i) (hu i (Set.mem_univ i)) (by
    intro v hv
    let y : I → V := Pi.single i v
    have hy : y ∈ M := by
      intro j _
      by_cases h : j = i
      · subst j
        simpa [y] using hv
      · simp [y,Pi.single_eq_of_ne h]
    have one := normal y hy
    rw [sumA,eq,Finset.sum_eq_single i,Finset.sum_eq_single i] at one
    · simpa [y] using one
    · intro j _ h
      simp [y,Pi.single_eq_of_ne h]
    · simp
    · intro j _ h
      simp [y,Pi.single_eq_of_ne h]
    · simp)
  have zero : P (A u) = 0 := by
    rcases fiber with h | h
    · exact pd _ h
    · have t := pd _ h
      rwa [map_sub,pc,zero_sub,neg_eq_zero] at t
  rw [sumA,map_sum] at zero
  have vanish := (Finset.sum_eq_zero_iff_of_nonpos (fun i _ => (signs i).1)).mp zero
  have facts (i : I) := (signs i).2 (vanish i (Finset.mem_univ i))
  refine ⟨fun i => (facts i).1,?_⟩
  intro h
  rw [eq] at h
  have z := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => (facts i).2.1)).mp h
  apply LinearMap.ext
  intro v
  rw [eq]
  exact Finset.sum_eq_zero fun i hi => by rw [(facts i).2.2 (z i hi)]; rfl

end ManySources

section Sign
variable {n m k d : ℕ}

/-- The sign and its equality case follow from the arithmetic coordinates.
The statement tests arbitrary decompositions of the normal covector. -/
lemma source_sign (polar : H3) (hk : 1 ≤ k) {Z : Set (HSpace m)}
    (hZ : SmoothProj m (k+1) Z) (S : Submodule ℚ (Chain (2*k) (HSpace m)))
    (mem : ∀ u, u ∈ S ↔ ChainIn Z u ∧ IsSmoothChain u ∧ IsCycle u) :
    ∃ B : Chain (2*k) (HSpace m) →ₗ[ℚ] Chain (2*k) (HSpace m) →ₗ[ℚ] ℚ,
      FiniteDimensional ℚ B.range ∧ (∀ u v, B u v = B v u) ∧
      ∀ u ∈ S, ∀ η : AmbientForm (HSpace m) (2*k), ((∀ r : ℕ, ContDiff ℝ r η) ∧
      ∀ (U : Set (HChartSpace (k+1))) (g : HChartSpace (k+1) → (Fin (m+1) → ℂ)),
        HolLiftInto Z U g → ∀ u ∈ U,
          let f := fun t => projPt (g t)
          let D := fderiv ℝ f u
          (∀ v : Fin (2*k+1) → HChartSpace (k+1),
            extDeriv η (f u) (fun j => D (v j)) = 0) ∧
          ∀ z : ℂ, ‖z‖ = 1 → ∀ v : Fin (2*k) → HChartSpace (k+1),
            η (f u) (fun j => D (z • v j)) =
              (z^k * (star z)^k) * η (f u) (fun j => D (v j))) →
      ∀ (l : ℕ) (ω : Fin l → AmbientForm (HSpace m) (2*k)),
        (∀ i, OffDiagonalTest Z (k+1) k (ω i)) →
        (∀ v ∈ S, (B u v : ℝ) = (period η v).re + ∑ i, (period (ω i) v).re) →
        (∑ i, (period (ω i) u).re) ≤ 0 ∧
        ((∑ i, (period (ω i) u).re) = 0 →
          (∀ θ, OffDiagonalTest Z (k+1) k θ → period θ u = 0) ∧
          0 ≤ B u u ∧ (B u u = 0 → B u = 0)) := by
  obtain ⟨a,b,D,O,rat,ind,diag,off⟩ := polar m k Z hk hZ
  obtain ⟨B,fd,sym,eq,rad⟩ := restrict_form S D O
    (fun u hu v hv => rat u ((mem u).mp hu) v ((mem v).mp hv))
  refine ⟨B,fd,sym,?_⟩
  intro u hu η hη l ω hω rep
  obtain ⟨x,hx⟩ := diag η hη
  choose y z hz using fun i => off (ω i) (hω i)
  let Y (j : Fin b) := ∑ i, y i j
  have block (v) (hv : v ∈ S) :
      (∑ i, (period (ω i) v).re) = ∑ j, Y j * O j v := by
    calc
      _ = ∑ i, ∑ j, y i j * O j v :=
        Finset.sum_congr rfl fun i _ => (hz i v ((mem v).mp hv)).1
      _ = _ := by
        rw [Finset.sum_comm]
        simp only [Y,Finset.sum_mul]
  have sign := negative_part S D O
    (fun a' b' h => ind a' b' (fun v hv => h v ((mem v).mpr hv)))
    B eq u hu x Y (fun v hv => by
      rw [rep v hv,hx v ((mem v).mp hv),block v hv])
  rw [block u hu,sign]
  have pos : 0 ≤ ∑ j, (O j u)^2 := Finset.sum_nonneg fun j _ => sq_nonneg _
  refine ⟨neg_nonpos.mpr pos,fun zero => ?_⟩
  have vanish := squares_zero (fun j => O j u) (neg_eq_zero.mp zero)
  have hB : (B u u : ℝ) = ∑ i, (D i u)^2 := by
    simp only [eq u hu u hu,vanish,mul_zero,Finset.sum_const_zero,sub_zero,pow_two]
  refine ⟨?_,?_,?_⟩
  · intro θ hθ
    obtain ⟨α,β,read⟩ := off θ hθ
    apply Complex.ext
    · simp only [(read u ((mem u).mp hu)).1,vanish,mul_zero,Finset.sum_const_zero,
        Complex.zero_re]
    · simp only [(read u ((mem u).mp hu)).2,vanish,mul_zero,Finset.sum_const_zero,
        Complex.zero_im]
  · have p : 0 ≤ (B u u : ℝ) := hB.symm ▸
      (show 0 ≤ ∑ i, (D i u)^2 from Finset.sum_nonneg fun i _ => sq_nonneg _)
    exact_mod_cast p
  · intro z
    apply rad u hu _ vanish
    apply squares_zero (fun i => D i u)
    rw [← hB,z,Rat.cast_zero]

end Sign

section Chains
variable {n m k r j : ℕ} {X : Set (HSpace n)}
-- Source: William7743, #326217 and #325942. The lemmas below do not
-- use either unmerged reduction as an import.
lemma coeff_in {E : Type} [TopologicalSpace E] {Y : Set E} {a : Chain j E}
    (q : ℚ) (h : ChainIn Y a) : ChainIn Y (q • a) := by
  intro s hs
  apply h
  intro e
  exact hs (by rw [Finsupp.smul_apply,e,smul_zero])

lemma coeff_cycle {E : Type} [TopologicalSpace E] {a : Chain j E}
    (q : ℚ) (h : IsCycle a) : IsCycle (q • a) := by
  cases j with
  | zero => trivial
  | succ j =>
    change boundary j a = 0 at h
    change boundary j (q • a) = 0
    rw [map_smul,h,smul_zero]


lemma push_boundary {m n r : ℕ} (F : C(HSpace m, HSpace n)) (b : Chain (r+1) (HSpace m)) :
    boundary r (Finsupp.mapDomain (fun s : Simplex (r+1) (HSpace m) => F.comp s) b) =
      Finsupp.mapDomain (fun s : Simplex r (HSpace m) => F.comp s) (boundary r b) := by
  induction b using Finsupp.induction with
  | zero => simp only [Finsupp.mapDomain_zero, map_zero]
  | single_add s q b _ _ ih =>
    rw [Finsupp.mapDomain_add, map_add, ih, map_add, Finsupp.mapDomain_add]
    congr 1
    rw [Finsupp.mapDomain_single, boundary, Finsupp.linearCombination_single,
      boundary, Finsupp.linearCombination_single, Finsupp.mapDomain_smul, Finsupp.mapDomain_finsetSum]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    rw [Finsupp.mapDomain_single]
    rfl

lemma push_in {m n r : ℕ} {Z : Set (HSpace m)} (F : C(HSpace m, HSpace n))
    {a : Chain r (HSpace m)} (ha : ChainIn Z a) :
    ChainIn (F '' Z) (Finsupp.mapDomain (fun s : Simplex r (HSpace m) => F.comp s) a) := by
  classical
  intro s hs t
  obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp
    (Finsupp.mapDomain_support (Finsupp.mem_support_iff.mpr hs))
  exact ⟨u t,ha u (Finsupp.mem_support_iff.mp hu) t,rfl⟩

lemma push_cycle {m n r : ℕ} (F : C(HSpace m, HSpace n))
    {a : Chain r (HSpace m)} (ha : IsCycle a) :
    IsCycle (Finsupp.mapDomain (fun s : Simplex r (HSpace m) => F.comp s) a) := by
  cases r with
  | zero => trivial
  | succ r =>
    change boundary r a = 0 at ha
    change boundary r _ = 0
    rw [push_boundary, ha, Finsupp.mapDomain_zero]


lemma sum_in {ι : Type} [Fintype ι] {u : ι → Chain j (HSpace n)}
    (h : ∀ i, ChainIn X (u i)) : ChainIn X (∑ i, u i) := by
  intro s hs x
  by_contra hn
  apply hs
  rw [Finsupp.finsetSum_apply]
  exact Finset.sum_eq_zero fun i _ => by
    by_contra hi
    exact hn (h i s hi x)

lemma sum_cycle {ι : Type} [Fintype ι] {u : ι → Chain j (HSpace n)}
    (h : ∀ i, IsCycle (u i)) : IsCycle (∑ i, u i) := by
  cases j with
  | zero => trivial
  | succ j =>
    change ∀ i, boundary j (u i) = 0 at h
    change boundary j _ = 0
    rw [map_sum]
    exact Finset.sum_eq_zero fun i _ => h i


lemma smooth_space (m j : ℕ) (Z : Set (HSpace m)) :
    ∃ S : Submodule ℚ (Chain j (HSpace m)),
      ∀ v, v ∈ S ↔ ChainIn Z v ∧ IsSmoothChain v ∧ IsCycle v := by
  let S : Submodule ℚ (Chain j (HSpace m)) :=
    { carrier := {v | ChainIn Z v ∧ IsSmoothChain v ∧ IsCycle v}
      zero_mem' := ⟨chainIn_zero' _, fun _ h => absurd rfl h, isCycle_zero'⟩
      add_mem' := by
        rintro a b ⟨ia,sa,za⟩ ⟨ib,sb,zb⟩
        refine ⟨chainIn_add ia ib,?_,?_⟩
        · intro s h
          by_cases t : a s = 0
          · exact sb _ (by simpa only [Finsupp.add_apply,t,zero_add] using h)
          · exact sa _ t
        · cases j with
          | zero => trivial
          | succ j =>
            change boundary j a = 0 at za
            change boundary j b = 0 at zb
            change boundary j (a+b) = 0
            rw [map_add,za,zb,zero_add]
      smul_mem' := by
        rintro q a ⟨ia,sa,za⟩
        refine ⟨coeff_in _ ia,?_,coeff_cycle _ za⟩
        intro s h
        exact sa _ (fun e => h (by rw [Finsupp.smul_apply,e,smul_zero])) }
  exact ⟨S,fun _ => Iff.rfl⟩

lemma boundary_space (n j : ℕ) (X : Set (HSpace n)) :
    ∃ D : Submodule ℚ (Chain j (HSpace n)),
      ∀ v, v ∈ D ↔ ∃ b, ChainIn X b ∧ boundary j b = v := by
  let D : Submodule ℚ (Chain j (HSpace n)) :=
    { carrier := {v | ∃ b, ChainIn X b ∧ boundary j b = v}
      zero_mem' := ⟨0,chainIn_zero' _,map_zero _⟩
      add_mem' := by
        rintro _ _ ⟨b,hb,rfl⟩ ⟨a,ha,rfl⟩
        exact ⟨b+a,chainIn_add hb ha,map_add _ _ _⟩
      smul_mem' := by
        rintro q _ ⟨b,hb,rfl⟩
        exact ⟨q • b,coeff_in q hb,map_smul _ _ _⟩ }
  exact ⟨D,fun _ => Iff.rfl⟩

lemma smooth_push (F : C(HSpace m,HSpace n))
    (hF : ∀ r : ℕ, ContDiff ℝ r F)
    {a : Chain j (HSpace m)} (ha : IsSmoothChain a) :
    IsSmoothChain (Finsupp.mapDomain (fun s : Simplex j (HSpace m) => F.comp s) a) := by
  classical
  intro s hs
  obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp
    (Finsupp.mapDomain_support (Finsupp.mem_support_iff.mpr hs))
  obtain ⟨g,hg,he⟩ := ha u (Finsupp.mem_support_iff.mp hu)
  exact ⟨F ∘ g,fun r => (hF r).comp (hg r),fun t => congrArg F (he t)⟩

end Chains

/-- For positive k and d at least k+2 this derives the Hodge-lifting
premise of #326217. No divisor theorem is used in this lemma. -/
lemma lift_hodge (resolve : H1) (decompose : H2) (polar : H3) :
  ∀ (n d : ℕ) (X : Set (HSpace n)), SmoothProj n d X →
    ∀ k : ℕ, 1 ≤ k → k+2 ≤ d →
    ∀ c : Chain (2*k) (HSpace n), ChainIn X c → IsSmoothChain c → IsCycle c →
    (∀ ω, OffDiagonalTest X d k ω → period ω c = 0) →
    (∃ Y, Y ⊆ X ∧ SmallSupport n (k+1) Y ∧
      ∃ a : Chain (2*k) (HSpace n), ChainIn Y a ∧ IsCycle a ∧
        ∃ b, ChainIn X b ∧ boundary (2*k) b = c-a) →
    ∃ (r m : ℕ) (Z : Fin r → Set (HSpace m)) (F : Fin r → C(HSpace m,HSpace n))
      (u : Fin r → Chain (2*k) (HSpace m)),
      (∀ i, SmoothProj m (k+1) (Z i) ∧ MapsTo (F i) (Z i) X ∧
        ChainIn (Z i) (u i) ∧ IsSmoothChain (u i) ∧ IsCycle (u i) ∧
        ∀ ω, OffDiagonalTest (Z i) (k+1) k ω → period ω (u i) = 0) ∧
      (∀ A : Fin r → Set (HSpace m), (∀ i, A i ⊆ Z i) →
        (∀ i, SmallSupport m k (A i)) → SmallSupport n k (⋃ i, (F i) '' (A i))) ∧
      ∃ b, ChainIn X b ∧ boundary (2*k) b =
        c - ∑ i, Finsupp.mapDomain (fun s : Simplex (2*k) (HSpace m) => (F i).comp s) (u i) := by
  intro n d X hX k hk kd c hc sc zc pc hs
  obtain ⟨Y,sy,small,a,ia,za,b,ib,eb⟩ := hs
  obtain ⟨r,m,Z,F,maps,image,onto⟩ := resolve n d k X hk kd hX Y sy small
  obtain ⟨x,hx,b',ib',eb'⟩ := onto a ia za
  choose S mem using fun i => smooth_space m (2*k) (Z i)
  choose B fd sym sign using fun i => source_sign polar hk (maps i).1 (S i) (mem i)
  obtain ⟨D,db⟩ := boundary_space n (2*k) X
  let f (i : Fin r) : Chain (2*k) (HSpace m) →ₗ[ℚ] Chain (2*k) (HSpace n) :=
    Finsupp.lmapDomain ℚ ℚ (fun s : Simplex (2*k) (HSpace m) => (F i).comp s)
  let H (i : Fin r) (v : Chain (2*k) (HSpace m)) :=
    ∀ θ, OffDiagonalTest (Z i) (k+1) k θ → period θ v = 0
  have initial : c - ∑ i, f i (x i) ∈ D := by
    refine (db _).mpr ⟨b+b',chainIn_add ib ib',?_⟩
    rw [map_add,eb,eb',sub_add_sub_cancel]
    rfl
  suffices lifted : ∃ u : Fin r → Chain (2*k) (HSpace m),
      (∀ i, u i ∈ S i ∧ H i (u i)) ∧ c - ∑ i, f i (u i) ∈ D by
    obtain ⟨u,hu,bound⟩ := lifted
    refine ⟨r,m,Z,F,u,?_,image,(db _).mp bound⟩
    intro i
    obtain ⟨hi,si,zi⟩ := (mem i _).mp (hu i).1
    exact ⟨(maps i).1,(maps i).2.1,hi,si,zi,(hu i).2⟩
  apply simultaneous S D f B fd sym H c _ x (fun i => (mem i _).mpr (hx i)) initial
  intro L L0
  obtain ⟨P,η,l,ω,P0,hη,hω,dec⟩ := decompose n d k X hk kd hX L
    (fun t ht => L0 _ ((db _).mpr ⟨t,ht,rfl⟩))
  refine ⟨P,?_,?_,?_⟩
  · rw [(dec c hc sc zc).2]
    apply Finset.sum_eq_zero
    intro i _
    rw [pc _ (hω i),Complex.zero_re]
  · intro v hv
    obtain ⟨t,ht,rfl⟩ := (db _).mp hv
    exact P0 t ht
  intro i u hu normal
  obtain ⟨_,into,sm,tan⟩ := maps i
  let pull (form : AmbientForm (HSpace n) (2*k)) : AmbientForm (HSpace m) (2*k) :=
    fun y => (form (F i y)).compContinuousLinearMap (fderiv ℝ (F i) y)
  have id (v) (hv : v ∈ S i) :
      (L (f i v) : ℝ) = (period (pull η) v).re + P (f i v) ∧
      P (f i v) = ∑ j, (period (pull (ω j)) v).re := by
    obtain ⟨iv,sv,zv⟩ := (mem i _).mp hv
    obtain ⟨e1,e2⟩ := dec (f i v) (chainIn_mono into.image_subset (push_in (F i) iv))
      (smooth_push (F i) sm sv) (push_cycle (F i) zv)
    have per (θ : AmbientForm (HSpace n) (2*k)) :
        period θ (f i v) = period (pull θ) v := chain_pull (F i) sm θ v sv
    rw [per] at e1
    exact ⟨e1,e2.trans (Finset.sum_congr rfl fun j _ => congrArg Complex.re (per (ω j)))⟩
  have result := sign i u hu (pull η)
    (character_pull (a := k) (b := k) (F i) sm tan η hη) l (fun j => pull (ω j))
    (fun j => off_pull (F i) sm tan _ (hω j)) (by
      intro v hv
      rw [← normal v hv,(id v hv).1,(id v hv).2])
  rw [(id u hu).2]
  exact result

theorem main : H1 → H2 → H3 → H4 → OMA.R_wp_hodge_conjecture_R2_H1_R1.H2 := by
  intro resolve decompose polar lef n d X hX k hk kd c hc sc zc pc _ _ _ hs
  obtain ⟨r,m,Z,F,u,h,image,b,hb,eb⟩ :=
    lift_hodge resolve decompose polar n d X hX k hk kd c hc sc zc pc hs
  have aux (i : Fin r) : ∃ A, A ⊆ Z i ∧ SmallSupport m k A ∧
      ∃ w : Chain (2*k) (HSpace m), ChainIn A w ∧ IsCycle w ∧
        ∃ f, ChainIn (Z i) f ∧ boundary (2*k) f = u i-w := by
    obtain ⟨hi,_,hu,su,zu,pu⟩ := h i
    exact lef m k (Z i) hk hi (u i) hu su zu pu
  choose A sub sA w hw zw f hf ef using aux
  let v := fun i => Finsupp.mapDomain
    (fun s : Simplex (2*k) (HSpace m) => (F i).comp s) (w i)
  let e := fun i => Finsupp.mapDomain
    (fun s : Simplex (2*k+1) (HSpace m) => (F i).comp s) (f i)
  have hF (i) := (h i).2.1
  refine ⟨⋃ i, (F i) '' (A i),iUnion_subset (fun i => ((hF i).mono_left (sub i)).image_subset),
    image A sub sA,∑ i, v i,sum_in ?_,sum_cycle ?_,
    b+∑ i, e i,chainIn_add hb (sum_in ?_),?_⟩
  · exact fun i => chainIn_mono (subset_iUnion (fun j => (F j) '' A j) i) (push_in _ (hw i))
  · exact fun i => push_cycle _ (zw i)
  · exact fun i => chainIn_mono (hF i).image_subset (push_in _ (hf i))
  · simp only [v,e,map_add,eb,map_sum,push_boundary,ef,Finsupp.mapDomain_sub,
      Finset.sum_sub_distrib]
    abel

end OMA.R_wp_hodge_conjecture_R2_H1_R1_H2_R2
