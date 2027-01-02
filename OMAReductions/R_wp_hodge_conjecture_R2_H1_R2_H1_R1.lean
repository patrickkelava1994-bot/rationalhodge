import OMAReductions.R_wp_hodge_conjecture_R2_H1_R2
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.LinearAlgebra.Isomorphisms

/-!
# Lifting an ordinary representative with the correct periods

Credit: @William7743. Original statement by @Hennyrick, reduction R2
by @matthewalbert-tech, parent R2.H1.R2 by @William7743. I reuse my
factorization argument from R2.H3.R2 for a linear map of chain spaces.

This reduction does not assume that a specified diagonal class lifts
as a diagonal class. H1 concerns ordinary singular cycles on a support.
H2 concerns the simultaneous pullback of a rational cohomology class
and the signed sum of its off-diagonal components. H3 is a numerical
polarization statement for a single smooth projective variety.

The classical motivation for H1 is Deligne, Theorie de Hodge III, 8.2.7
and 8.2.8, applied after resolving each component. Products with
projective spaces allow smaller sources to be padded to dimension k+1.
For H2 and H3 see Voisin, Hodge structures and the topology of algebraic
varieties, sections 1.4 and 2.2, in particular Definition 2.9 and
Theorem 2.11. The Weil sign on a component (a,b) with a+b=2k is
(-1)^(a+k). Normalize the sign of the rational form to make the
diagonal part positive. Then the real part of the signed off-diagonal
pairing is the squared norm of the off-diagonal component.
https://translations.thosgood.net/hodge-theory/hodge-theory-iii/8.2-separated-algebraic-spaces.html
https://cmsa.fas.harvard.edu/media/Voisin_HSTAVharvardrevision.pdf

We prove the rational splitting on the actual chain spaces modulo
boundaries. The sum of the source forms can be indefinite. If a vector
of the kernel annihilates that kernel, its row comes from a cochain on
the target. The signed cochain evaluates to zero there, hence each
nonnegative summand vanishes. Positivity on the diagonal then kills
the vector itself. Thus one can solve the restricted rational system.
Apply the signed test a second time to the corrected lift of the input.
In this second application its vanishing follows by using the identity
map and the given periods. No smoothness of a pushed simplex is presumed.
The three inputs remain hypotheses of this file.
-/

open OMA.S_wp_hodge_conjecture OMA.R_wp_hodge_conjecture_R2
open OMA.R_wp_hodge_conjecture_R2_H1_R2 Set
open scoped BigOperators
noncomputable section
namespace OMA.R_wp_hodge_conjecture_R2_H1_R2_H1_R1

/-- Ordinary classes carried on a possibly singular support come from
smooth projective sources. Neither a period condition on the class
nor smoothness of its representatives is required. -/
def H1 : Prop :=
  ∀ (n d : ℕ) (X : Set (HSpace n)), SmoothProj n d X →
    ∀ k : ℕ, 1 ≤ k → k+1 ≤ d →
    ∀ Y, Y ⊆ X → SmallSupport n (k+1) Y →
    ∃ (r m : ℕ) (Z : Fin r → Set (HSpace m)) (F : Fin r → C(HSpace m,HSpace n)),
      (∀ i, SmoothProj m (k+1) (Z i) ∧ MapsTo (F i) (Z i) Y ∧
        (∀ z : Fin (m+1) → ℂ, z ≠ 0 → projPt z ∈ Z i →
          ∃ (e : ℕ) (T : Fin (n+1) → MvPolynomial (Fin (m+1)) ℂ),
            (∀ i, (T i).IsHomogeneous e) ∧ (fun i => MvPolynomial.eval z (T i)) ≠ 0 ∧
            ∀ w : Fin (m+1) → ℂ, w ≠ 0 → projPt w ∈ Z i →
              (fun i => MvPolynomial.eval w (T i)) ≠ 0 →
              projPt (fun i => MvPolynomial.eval w (T i)) = F i (projPt w))) ∧
      (∀ A : Fin r → Set (HSpace m), (∀ i, A i ⊆ Z i) →
        (∀ i, SmallSupport m k (A i)) → SmallSupport n k (⋃ i, (F i) '' (A i))) ∧
      ∀ a : Chain (2*k) (HSpace n), ChainIn Y a → IsCycle a →
        ∃ u : Fin r → Chain (2*k) (HSpace m),
          (∀ i, ChainIn (Z i) (u i) ∧ IsCycle (u i)) ∧
          ∃ b, ChainIn X b ∧ boundary (2*k) b =
            a - ∑ i, Finsupp.mapDomain (fun s : Simplex (2*k) (HSpace m) => (F i).comp s) (u i)

/-- Project a rational Betti cochain onto all its off-diagonal parts
with the Weil signs. Pullback through any regular map realizes the two
cochains by the same list of pure forms with different coefficients. -/
def H2 : Prop :=
  ∀ (n d : ℕ) (X : Set (HSpace n)), SmoothProj n d X →
    ∀ k : ℕ, 1 ≤ k → k ≤ d →
    ∀ L : Chain (2*k) (HSpace n) →ₗ[ℚ] ℚ,
    (∀ b, ChainIn X b → L (boundary (2*k) b) = 0) →
    ∃ P : Chain (2*k) (HSpace n) →ₗ[ℚ] ℂ,
      (∀ b, ChainIn X b → P (boundary (2*k) b) = 0) ∧
      ∀ (m h : ℕ) (Z : Set (HSpace m)), SmoothProj m h Z → k ≤ h →
      ∀ F : C(HSpace m,HSpace n), MapsTo F Z X →
      (∀ z : Fin (m+1) → ℂ, z ≠ 0 → projPt z ∈ Z →
        ∃ (e : ℕ) (T : Fin (n+1) → MvPolynomial (Fin (m+1)) ℂ),
          (∀ i, (T i).IsHomogeneous e) ∧ (fun i => MvPolynomial.eval z (T i)) ≠ 0 ∧
          ∀ w : Fin (m+1) → ℂ, w ≠ 0 → projPt w ∈ Z →
            (fun i => MvPolynomial.eval w (T i)) ≠ 0 →
            projPt (fun i => MvPolynomial.eval w (T i)) = F (projPt w)) →
      ∃ (t : ℕ) (a b : Fin t → ℕ) (ω : Fin t → AmbientForm (HSpace m) (2*k)),
        (∀ i, (∀ l : ℕ, ContDiff ℝ l (ω i)) ∧ a i + b i = 2*k ∧
          ∀ (V : Set (HChartSpace h)) g, HolLiftInto Z V g → ∀ y ∈ V,
            let f := fun t => projPt (g t)
            let D := fderiv ℝ f y
            (∀ v : Fin (2*k+1) → HChartSpace h,
              extDeriv (ω i) (f y) (fun j => D (v j)) = 0) ∧
            ∀ z : ℂ, ‖z‖ = 1 → ∀ v : Fin (2*k) → HChartSpace h,
              ω i (f y) (fun j => D (z • v j)) =
                (z ^ (a i) * (star z) ^ (b i)) * ω i (f y) (fun j => D (v j))) ∧
        ∀ u : Chain (2*k) (HSpace m), ChainIn Z u → IsSmoothChain u → IsCycle u →
          let w := Finsupp.mapDomain (fun s : Simplex (2*k) (HSpace m) => F.comp s) u
          (L w : ℂ) = ∑ i, period (ω i) u ∧
          P w = ∑ i, if a i = b i then 0 else (-1:ℂ)^(a i + k) * period (ω i) u

/-- Numerical Hodge-Riemann inequalities on a single smooth variety.
The coordinates and the rational form are independent of all test
cochains. No regular map is part of this assertion. -/
def H3 : Prop :=
  ∀ (m h : ℕ) (Z : Set (HSpace m)), SmoothProj m h Z →
    ∀ k : ℕ, 1 ≤ k → k ≤ h →
    ∃ (N : ℕ) (U : (Fin N → ℚ) →ₗ[ℚ] Chain (2*k) (HSpace m))
      (G : (Fin N → ℚ) →ₗ[ℚ] (Fin N → ℚ) →ₗ[ℚ] ℚ),
      (∀ v, ChainIn Z (U v) ∧ IsSmoothChain (U v) ∧ IsCycle (U v)) ∧
      (∀ u : Chain (2*k) (HSpace m), ChainIn Z u → IsCycle u →
        ∃ v b, ChainIn Z b ∧ boundary (2*k) b = u - U v) ∧
      ∀ (x : Fin N → ℚ) (t : ℕ) (a b : Fin t → ℕ) (ω : Fin t → AmbientForm (HSpace m) (2*k)),
      (∀ i, (∀ l : ℕ, ContDiff ℝ l (ω i)) ∧ a i + b i = 2*k ∧
        ∀ (V : Set (HChartSpace h)) g, HolLiftInto Z V g → ∀ y ∈ V,
          let f := fun t => projPt (g t)
          let D := fderiv ℝ f y
          (∀ v : Fin (2*k+1) → HChartSpace h,
            extDeriv (ω i) (f y) (fun j => D (v j)) = 0) ∧
          ∀ z : ℂ, ‖z‖ = 1 → ∀ v : Fin (2*k) → HChartSpace h,
            ω i (f y) (fun j => D (z • v j)) =
              (z ^ (a i) * (star z) ^ (b i)) * ω i (f y) (fun j => D (v j))) →
      (∀ y, (G x y : ℂ) = ∑ i, period (ω i) (U y)) →
      let D := (∑ i, if a i = b i then 0 else (-1:ℂ)^(a i + k) * period (ω i) (U x)).re
      0 ≤ D ∧ (D = 0 →
        (∀ η, OffDiagonalTest Z h k η → period η (U x) = 0) ∧
        0 ≤ G x x ∧ (G x x = 0 → x = 0))


/-- Extend the functional on the image by choosing a vector space complement.
No finite-dimensionality assertion about the chain groups is used. -/
lemma factor_row {V W : Type} [AddCommGroup V] [Module ℚ V] [AddCommGroup W] [Module ℚ W]
    (D : V →ₗ[ℚ] W) (l : V →ₗ[ℚ] ℚ)
    (h : ∀ a, D a = 0 → l a = 0) :
    ∃ P : W →ₗ[ℚ] ℚ, ∀ a, l a = P (D a) := by
  have hk : LinearMap.ker D ≤ LinearMap.ker l := fun a ha => h a ha
  let T := ((LinearMap.ker D).liftQ l hk).comp D.quotKerEquivRange.symm.toLinearMap
  obtain ⟨P,hP⟩ := T.exists_extend
  refine ⟨P,fun a => ?_⟩
  have H := DFunLike.congr_fun hP ⟨D a,LinearMap.mem_range_self D a⟩
  change P (D a) = ((LinearMap.ker D).liftQ l hk)
    (D.quotKerEquivRange.symm ⟨D a,LinearMap.mem_range_self D a⟩) at H
  rw [LinearMap.quotKerEquivRange_symm_apply_image] at H
  exact H.symm


/-- Rational constrained orthogonality. It is enough to exclude a
nonzero vector of the kernel whose row factors through A. -/
lemma fit {V W : Type} [AddCommGroup V] [Module ℚ V] [AddCommGroup W] [Module ℚ W]
    [FiniteDimensional ℚ V]
    (A : V →ₗ[ℚ] W) (G : V →ₗ[ℚ] V →ₗ[ℚ] ℚ)
    (rad : ∀ x, A x = 0 → ∀ L : W →ₗ[ℚ] ℚ, (∀ y, G x y = L (A y)) → x = 0)
    (a : V) :
    ∃ (x : V) (L : W →ₗ[ℚ] ℚ), A x = A a ∧ ∀ y, G x y = L (A y) := by
  let K := LinearMap.ker A
  let R : V →ₗ[ℚ] Module.Dual ℚ K :=
    { toFun := fun x => (G x).comp K.subtype
      map_add' := by intros; ext; simp
      map_smul' := by intros; ext; simp }
  let B := R.comp K.subtype
  have inj : Function.Injective B := by
    apply (injective_iff_map_eq_zero B).mpr
    intro x hx
    have g : ∀ y, A y = 0 → G x.val y = 0 := by
      intro y hy
      exact DFunLike.congr_fun hx (⟨y,hy⟩ : K)
    obtain ⟨L,hL⟩ := factor_row A (G x.val) g
    exact Subtype.ext (rad x.val x.property L hL)
  have sur : Function.Surjective B := by
    apply (LinearMap.injective_iff_surjective_of_finrank_eq_finrank _).mp inj
    simp
  obtain ⟨u,hu⟩ := sur (R a)
  have g : ∀ y, A y = 0 → G (a-u.val) y = 0 := by
    intro y hy
    have h : G u.val y = G a y := DFunLike.congr_fun hu (⟨y,hy⟩ : K)
    rw [map_sub,LinearMap.sub_apply,h,sub_self]
  obtain ⟨L,hL⟩ := factor_row A _ g
  exact ⟨_,L,by rw [map_sub,show A u.val = 0 from u.property,sub_zero],hL⟩

/-- Perform the fit before testing the candidate. A factored row on a
vector of the kernel passes the same zero test as the desired lift. -/
lemma recover {V C : Type} [AddCommGroup V] [Module ℚ V] [AddCommGroup C] [Module ℚ C]
    [FiniteDimensional ℚ V] (B : Submodule ℚ C) (T : V →ₗ[ℚ] C)
    (G : V →ₗ[ℚ] V →ₗ[ℚ] ℚ) (c : C) (pass : V → Prop)
    (test : ∀ L : C →ₗ[ℚ] ℚ, (∀ b ∈ B, L b = 0) →
      ∃ P : C →ₗ[ℚ] ℂ, (∀ b ∈ B, P b = 0) ∧ P c = 0 ∧
        ∀ x, (∀ y, G x y = L (T y)) → P (T x) = 0 → pass x ∧ (G x x = 0 → x = 0))
    (a : V) (old : c-T a ∈ B) :
    ∃ x, c-T x ∈ B ∧ pass x := by
  let A := B.mkQ.comp T
  have kill (M : (C ⧸ B) →ₗ[ℚ] ℚ) : ∀ b ∈ B, (M.comp B.mkQ) b = 0 := by
    intro b hb
    rw [LinearMap.comp_apply,show B.mkQ b = 0 from
      (Submodule.Quotient.mk_eq_zero B).mpr hb,map_zero]
  have test_zero (x : V) : A x = 0 ↔ T x ∈ B := Submodule.Quotient.mk_eq_zero B
  have rad (x) (hx : A x = 0) (M : (C ⧸ B) →ₗ[ℚ] ℚ)
      (e : ∀ y, G x y = M (A y)) : x = 0 := by
    obtain ⟨P,hP,_,g⟩ := test _ (kill M)
    exact (g x e (hP _ ((test_zero x).mp hx))).2 (by rw [e,hx,map_zero])
  obtain ⟨x,M,eq,e⟩ := fit A G rad a
  have b : c-T x ∈ B := by
    have h : T a-T x ∈ B := by
      apply (Submodule.Quotient.mk_eq_zero B).mp
      change B.mkQ (T a - T x) = 0
      rw [map_sub]
      exact sub_eq_zero.mpr eq.symm
    simpa only [sub_add_sub_cancel] using B.add_mem old h
  obtain ⟨P,hP,z,g⟩ := test _ (kill M)
  have d := hP _ b
  rw [map_sub,sub_eq_zero] at d
  exact ⟨x,b,(g x e (d.symm.trans z)).1⟩

/-- Nonnegative summands have to vanish individually. -/
lemma each_zero {r : ℕ} {u : Fin r → ℂ} (z : ∑ i, u i = 0)
    (p : ∀ i, 0 ≤ (u i).re) : ∀ i, (u i).re = 0 := by
  have e := congrArg Complex.re z
  rw [Complex.re_sum,Complex.zero_re] at e
  exact fun i => (Finset.sum_eq_zero_iff_of_nonneg (s:=Finset.univ)
    (fun j _ => p j)).mp e i (Finset.mem_univ _)

lemma blocks {r : ℕ} (N : Fin r → ℕ) {C : Type} [AddCommGroup C] [Module ℚ C]
    (B : Submodule ℚ C) (T : ∀ i, (Fin (N i) → ℚ) →ₗ[ℚ] C)
    (G : ∀ i, (Fin (N i) → ℚ) →ₗ[ℚ] (Fin (N i) → ℚ) →ₗ[ℚ] ℚ)
    (c : C) (pass : ∀ i, (Fin (N i) → ℚ) → Prop)
    (test : ∀ L : C →ₗ[ℚ] ℚ, (∀ b ∈ B, L b = 0) →
      ∃ P : C →ₗ[ℚ] ℂ, (∀ b ∈ B, P b = 0) ∧ P c = 0 ∧
        ∀ i x, (∀ y, G i x y = L (T i y)) →
          0 ≤ (P (T i x)).re ∧ ((P (T i x)).re = 0 →
            pass i x ∧ 0 ≤ G i x x ∧ (G i x x = 0 → x = 0)))
    (a : ∀ i, Fin (N i) → ℚ) (old : c - ∑ i, T i (a i) ∈ B) :
    ∃ x : ∀ i, Fin (N i) → ℚ, c - ∑ i, T i (x i) ∈ B ∧ ∀ i, pass i (x i) := by
  classical
  let V := ∀ i, Fin (N i) → ℚ
  let A : V →ₗ[ℚ] C := {
    toFun := fun x => ∑ i, T i (x i)
    map_add' := by intros; simp [V,Finset.sum_add_distrib]
    map_smul' := by intros; simp [V,Finset.smul_sum] }
  let Q : V →ₗ[ℚ] V →ₗ[ℚ] ℚ := LinearMap.mk₂ ℚ
    (fun x y => ∑ i, G i (x i) (y i))
    (by intros; simp [V,Finset.sum_add_distrib])
    (by intros; simp [V,Finset.mul_sum])
    (by intros; simp [V,Finset.sum_add_distrib])
    (by intros; simp [V,Finset.mul_sum])
  change ∃ x : V, c-A x ∈ B ∧ ∀ i, pass i (x i)
  refine recover B A Q c (fun x => ∀ i, pass i (x i)) ?_ a old
  intro L hl
  obtain ⟨P,hp,hc,each⟩ := test L hl
  refine ⟨P,hp,hc,?_⟩
  intro x eq zero
  have row (i : Fin r) (y : Fin (N i) → ℚ) : G i (x i) y = L (T i y) := by
    have e := eq (Pi.single (M:=fun j => Fin (N j) → ℚ) i y)
    change (∑ j, G j (x j) (Pi.single (M:=fun j => Fin (N j) → ℚ) i y j)) = L (∑ j, T j (Pi.single (M:=fun j => Fin (N j) → ℚ) i y j)) at e
    rw [Finset.sum_eq_single i,Finset.sum_eq_single i] at e
    · simpa using e
    · intro j _ ne
      rw [Pi.single_eq_of_ne ne,map_zero]
    · simp
    · intro j _ ne
      rw [Pi.single_eq_of_ne ne,map_zero]
    · simp
  have p (i : Fin r) := each i (x i) (row i)
  change P (∑ i, T i (x i)) = 0 at zero
  rw [map_sum] at zero
  have z := each_zero zero (fun i => (p i).1)
  have f (i : Fin r) := (p i).2 (z i)
  refine ⟨fun i => (f i).1,?_⟩
  intro h
  change ∑ i, G i (x i) (x i) = 0 at h
  funext i
  exact (f i).2.2 ((Finset.sum_eq_zero_iff_of_nonneg (s:=Finset.univ)
    (fun j _ => (f j).2.1)).mp h i (Finset.mem_univ _))

variable {n d k m r h : ℕ} {X : Set (HSpace n)}

/-- Keep the number of sources fixed. The total space of coefficients
is a product of rational coordinate spaces with possibly different ranks. -/
lemma calibrate (split : H2) (positive : H3)
    (hX : SmoothProj n d X) (lo : 1 ≤ k) (kd : k ≤ d)
    (c : Chain (2*k) (HSpace n)) (hc : ChainIn X c) (sc : IsSmoothChain c)
    (zc : IsCycle c) (pc : ∀ ω, OffDiagonalTest X d k ω → period ω c = 0)
    (Z : Fin r → Set (HSpace m)) (F : Fin r → C(HSpace m,HSpace n))
    (kh : k ≤ h)
    (hz : ∀ i, SmoothProj m h (Z i) ∧ MapsTo (F i) (Z i) X ∧
      (∀ z : Fin (m+1) → ℂ, z ≠ 0 → projPt z ∈ Z i →
        ∃ (e : ℕ) (T : Fin (n+1) → MvPolynomial (Fin (m+1)) ℂ),
          (∀ i, (T i).IsHomogeneous e) ∧ (fun i => MvPolynomial.eval z (T i)) ≠ 0 ∧
          ∀ w : Fin (m+1) → ℂ, w ≠ 0 → projPt w ∈ Z i →
            (fun i => MvPolynomial.eval w (T i)) ≠ 0 →
            projPt (fun i => MvPolynomial.eval w (T i)) = F i (projPt w)))
    (u : Fin r → Chain (2*k) (HSpace m)) (hu : ∀ i, ChainIn (Z i) (u i) ∧ IsCycle (u i))
    (b : Chain (2*k+1) (HSpace n)) (hb : ChainIn X b)
    (eb : boundary (2*k) b =
      c - ∑ i, Finsupp.mapDomain (fun s : Simplex (2*k) (HSpace m) => (F i).comp s) (u i)) :
    ∃ w : Fin r → Chain (2*k) (HSpace m),
      (∀ i, ChainIn (Z i) (w i) ∧ IsSmoothChain (w i) ∧ IsCycle (w i) ∧
        ∀ ω, OffDiagonalTest (Z i) h k ω → period ω (w i) = 0) ∧
      ∃ d, ChainIn X d ∧ boundary (2*k) d =
        c - ∑ i, Finsupp.mapDomain (fun s : Simplex (2*k) (HSpace m) => (F i).comp s) (w i) := by
  classical
  choose N U G smooth represent block using
    fun i => positive m h (Z i) (hz i).1 k lo kh
  let B : Submodule ℚ (Chain (2*k) (HSpace n)) :=
    { carrier := {v | ∃ d, ChainIn X d ∧ boundary (2*k) d = v}
      zero_mem' := ⟨0,chainIn_zero' _,map_zero _⟩
      add_mem' := by
        rintro _ _ ⟨d,hd,rfl⟩ ⟨a,ha,rfl⟩
        exact ⟨d+a,chainIn_add hd ha,map_add _ _ _⟩
      smul_mem' := by
        rintro q _ ⟨d,hd,rfl⟩
        exact ⟨q • d,coeff_in q hd,map_smul _ _ _⟩ }
  let T := fun i => (Finsupp.lmapDomain ℚ ℚ
    (fun s : Simplex (2*k) (HSpace m) => (F i).comp s)).comp (U i)
  let pass := fun i (x : Fin (N i) → ℚ) =>
    ∀ ω, OffDiagonalTest (Z i) h k ω → period ω (U i x) = 0
  choose a f hf ef using fun i => represent i (u i) (hu i).1 (hu i).2
  have old : c - ∑ i, T i (a i) ∈ B := by
    let e := fun i => Finsupp.mapDomain
      (fun s : Simplex (2*k+1) (HSpace m) => (F i).comp s) (f i)
    have he (i) : ChainIn X (e i) :=
      chainIn_mono (hz i).2.1.image_subset (push_in _ (hf i))
    refine ⟨b+∑ i, e i,chainIn_add hb (sum_in he),?_⟩
    change boundary (2*k) _ = c - ∑ i, Finsupp.mapDomain
      (fun s : Simplex (2*k) (HSpace m) => (F i).comp s) (U i (a i))
    simp only [e,map_add,eb,map_sum,push_boundary,ef,Finsupp.mapDomain_sub,Finset.sum_sub_distrib]
    abel
  have take : ∃ x : ∀ i, Fin (N i) → ℚ, c - ∑ i, T i (x i) ∈ B ∧ ∀ i, pass i (x i) := by
    refine blocks N B T G c pass ?_ a old
    intro L kill
    obtain ⟨P,closed,project⟩ := split n d X hX k lo kd L (fun d hd => kill _ ⟨d,hd,rfl⟩)
    refine ⟨P,?_,?_,?_⟩
    · rintro _ ⟨d,hd,rfl⟩
      exact closed d hd
    · have ident := project n d X hX kd (ContinuousMap.id _) (fun _ g => g) (by
        intro z nz _
        exact ⟨1,MvPolynomial.X,MvPolynomial.isHomogeneous_X ℂ,by simpa using nz,
          fun w _ _ _ => by simp⟩)
      obtain ⟨t,α,β,ω,type,values⟩ := ident
      have eq := (values c hc sc zc).2
      simp only [ContinuousMap.id_comp,show (fun s : Simplex (2*k) (HSpace n) => s) = id from rfl,
        Finsupp.mapDomain_id] at eq
      rw [eq]
      refine Finset.sum_eq_zero fun i _ => ?_
      split_ifs with ne
      · rfl
      · have h : OffDiagonalTest X d k (ω i) :=
          ⟨(type i).1,α i,β i,(type i).2.1,ne,(type i).2.2⟩
        rw [pc _ h,mul_zero]
    · intro i x eq
      obtain ⟨t,α,β,ω,type,values⟩ :=
        project m h (Z i) (hz i).1 kh (F i) (hz i).2.1 (hz i).2.2
      have test (y) := values (U i y) (smooth i y).1 (smooth i y).2.1 (smooth i y).2.2
      have row (y) : (G i x y : ℂ) = ∑ j, period (ω j) (U i y) := by
        rw [eq]
        exact (test y).1
      have px : P (T i x) = _ := (test x).2
      rw [px]
      exact block i x t α β ω type row
  obtain ⟨x,cert,diag⟩ := take
  exact ⟨fun i => U i (x i),fun i =>
    ⟨(smooth i _).1,(smooth i _).2.1,(smooth i _).2.2,diag i⟩,cert⟩

theorem main : H1 → H2 → H3 → OMA.R_wp_hodge_conjecture_R2_H1_R2.H1 := by
  rintro ordinary split positive n d X hX k hk kd c hc sc zc pc ⟨Y,sY,dim,a,ha,za,b,hb,eb⟩
  obtain ⟨r,m,Z,F,hz,image,lift⟩ := ordinary n d X hX k hk kd Y sY dim
  obtain ⟨u,hu,f,hf,ef⟩ := lift a ha za
  have maps (i) := (hz i).2.1.mono_right sY
  obtain ⟨w,hw,p,hp,ep⟩ := calibrate split positive hX hk (by omega) c hc sc zc pc Z F
    (h:=k+1) (by omega) (fun i => ⟨(hz i).1,maps i,(hz i).2.2⟩) u hu
      (b+f) (chainIn_add hb hf) (by rw [map_add,eb,ef,sub_add_sub_cancel])
  exact ⟨r,m,Z,F,w,fun i => ⟨(hz i).1,maps i,hw i⟩,image,p,hp,ep⟩

end OMA.R_wp_hodge_conjecture_R2_H1_R2_H1_R1
