import Mathlib

/-!
# One-Way Inward Collision Semiflows & Programmable Gated Intersection Bridge
(`InwardGatedRayBlowupBridge.lean`)

Formalizes five zero-`sorry` theorems (standard axioms `[propext, Classical.choice, Quot.sound]`
only, zero `native_decide`, zero warnings):

1. `inward_radial_rays_one_way_collision`: In `ℂⁿ` (`∀ n : ℕ`), inward radial rays
   `inwardRay u R k s = (R k - s) • u k` along pairwise distinct unit directions:
   - are globally pairwise disjoint for all `s₁ < R k₁`, `s₂ < R k₂` (including all reverse/outward
     times `s ≤ 0`),
   - collide simultaneously at the focal sink `0` at forward time `s = R k > 0`, and
   - lift via the blowup/incidence graph `(inwardRay u R k s, u k)` to globally disjoint curves
     across all `s₁, s₂ : ℝ` whenever `k₁ ≠ k₂`.
2. `burgers_characteristics_one_way_shock`: For any strictly decreasing 1D velocity profile
   `u₀ : ℝ → ℝ`, the characteristic family `X(x₀, t) = x₀ + u₀(x₀) * t` is strictly injective
   at all reverse times `t ≤ 0`, while every pair `x₁ < x₂` collides at a unique strictly positive
   shock time `t* = (x₂ - x₁) / (u₀ x₁ - u₀ x₂) > 0`.
3. `scalar_envelope_gate_selective_collision`: Over any field `K` and `K`-vector space `V`,
   `p t + g t • v k₁ = p t + g t • v k₂ ↔ g t = 0` for `k₁ ≠ k₂` — collisions occur exclusively on
   the zero locus `g⁻¹(0)`.
4. `programmable_lagrange_polynomial_gatter`: Using explicit Lagrange basis gates and the guard
   polynomial `guardPoly a t = ∏ j, (t - a j)`, routes arbitrary families of curves so that they
   are strictly non-intersecting off the gate stations (`∀ m, t ≠ a m`) while matching any
   prescribed collision partition `c k₁ m = c k₂ m` at every gate station `t = a m`.
5. `double_gate_pinch_generates_closed_cycles`: Pinning `N + 1` linearly independent 1-chains at
   both an entry gate `p_in` and an exit gate `p_out` (`∂ (γ k) = p_out - p_in`) generates `N`
   linearly independent closed homology cycles `ζ i = γ i.succ - γ 0 ∈ ker ∂`.

Honest mathematical scope: This models blowup/blowdown projection resolution, one-way shock/sink
semiflows, programmable gated intersections, and double-pinch homology cycle rank generation. It
does **not** solve the general Millennium Hodge Conjecture (`R2.H3.R3.H1.R2.H2` on arbitrary
`Aut(X) = {1}` varieties with `k ≥ 2`).
-/

namespace InwardGatedRayBlowupBridge

open Complex Real Set Finset

/-! ## Theorem 1: One-Way Inward Radial Rays & Blowup Incidence Lift (`∀ n : ℕ`) -/

/-- Inward radial ray launched from radius `R k` along direction `u k`. -/
def inwardRay {n : ℕ} (u : ℤ → Fin n → ℂ) (R : ℤ → ℝ) (k : ℤ) (s : ℝ) : Fin n → ℂ :=
  fun j => ((R k - s : ℝ) : ℂ) * u k j

/-- **Theorem 1 — One-Way Inward Collision & Blowup Lift:**
Inward rays never intersect in the reverse/outward direction (`s < R k`, in particular `s ≤ 0`),
all collide at `0` at forward time `s = R k > 0`, and become globally disjoint for all `s : ℝ`
when lifted to the blowup incidence graph `(x, u k)`. -/
theorem inward_radial_rays_one_way_collision {n : ℕ}
    (u : ℤ → Fin n → ℂ) (R : ℤ → ℝ)
    (hu_unit : ∀ k, ∑ j : Fin n, ‖u k j‖ ^ 2 = 1)
    (hu_inj : Function.Injective u)
    (hR_pos : ∀ k, 0 < R k) :
    (∀ {k₁ k₂ : ℤ} {s₁ s₂ : ℝ}, s₁ < R k₁ → s₂ < R k₂ →
      inwardRay u R k₁ s₁ = inwardRay u R k₂ s₂ → k₁ = k₂ ∧ s₁ = s₂) ∧
    (∀ k : ℤ, 0 < R k ∧ inwardRay u R k (R k) = 0) ∧
    (∀ {k₁ k₂ : ℤ} {s₁ s₂ : ℝ},
      (inwardRay u R k₁ s₁, u k₁) = (inwardRay u R k₂ s₂, u k₂) → k₁ = k₂ ∧ s₁ = s₂) := by
  refine ⟨?_, ?_, ?_⟩
  · intro k₁ k₂ s₁ s₂ hs₁ hs₂ heq
    have hr₁_pos : 0 < R k₁ - s₁ := by linarith
    have hr₂_pos : 0 < R k₂ - s₂ := by linarith
    have hlhs : ∀ (k : ℤ) (s : ℝ), 0 ≤ R k - s →
        ∑ j : Fin n, ‖inwardRay u R k s j‖ ^ 2 = (R k - s) ^ 2 := by
      intro k s hnn
      calc ∑ j : Fin n, ‖inwardRay u R k s j‖ ^ 2
          = ∑ j : Fin n, (R k - s) ^ 2 * ‖u k j‖ ^ 2 := by
            refine Finset.sum_congr rfl fun j _ => ?_
            simp only [inwardRay, norm_mul, Complex.norm_real, Real.norm_of_nonneg hnn, mul_pow]
        _ = (R k - s) ^ 2 * ∑ j : Fin n, ‖u k j‖ ^ 2 := (Finset.mul_sum _ _ _).symm
        _ = (R k - s) ^ 2 := by rw [hu_unit k, mul_one]
    have hsum : ∑ j : Fin n, ‖inwardRay u R k₁ s₁ j‖ ^ 2 =
                ∑ j : Fin n, ‖inwardRay u R k₂ s₂ j‖ ^ 2 := by
      congr 1; funext j; rw [congrFun heq j]
    rw [hlhs k₁ s₁ hr₁_pos.le, hlhs k₂ s₂ hr₂_pos.le] at hsum
    have hr_eq : R k₁ - s₁ = R k₂ - s₂ := by nlinarith
    have hrC_ne : ((R k₁ - s₁ : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hr₁_pos.ne'
    have hu_eq : u k₁ = u k₂ := by
      funext j
      have hj := congrFun heq j
      dsimp only [inwardRay] at hj
      rw [← hr_eq] at hj
      exact mul_left_cancel₀ hrC_ne hj
    have hk_eq : k₁ = k₂ := hu_inj hu_eq
    subst hk_eq
    exact ⟨rfl, by linarith⟩
  · intro k
    refine ⟨hR_pos k, ?_⟩
    funext j
    simp [inwardRay]
  · intro k₁ k₂ s₁ s₂ hpair
    have hpos := congrArg Prod.fst hpair
    have hdir := congrArg Prod.snd hpair
    have hk_eq : k₁ = k₂ := hu_inj hdir
    subst hk_eq
    have hdiff : ((s₂ - s₁ : ℝ) : ℂ) • (u k₁) = 0 := by
      funext j
      have hj := congrFun hpos j
      dsimp only [inwardRay] at hj
      simp only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
      push_cast at hj ⊢
      linear_combination hj
    have hunit_ne : u k₁ ≠ 0 := by
      intro h0
      have hu := hu_unit k₁
      rw [h0] at hu
      simp at hu
    have hs_eq : s₁ = s₂ := by
      by_contra hne
      have hc_ne : ((s₂ - s₁ : ℝ) : ℂ) ≠ 0 := by
        exact_mod_cast sub_ne_zero.mpr (Ne.symm hne)
      exact hunit_ne ((smul_eq_zero.mp hdiff).resolve_left hc_ne)
    exact ⟨rfl, hs_eq⟩

/-! ## Theorem 2: One-Way Burgers Characteristic Semiflow -/

/-- Characteristic line `x₀ + u₀(x₀) * t` of the inviscid Burgers equation `u_t + u u_x = 0`. -/
def charLine (u₀ : ℝ → ℝ) (x₀ t : ℝ) : ℝ := x₀ + u₀ x₀ * t

/-- **Theorem 2 — One-Way Shock Characteristics:**
For any strictly decreasing velocity profile `u₀`, characteristics never cross for `t ≤ 0`,
while every pair `x₁ < x₂` crosses at a unique strictly positive time `t* > 0`. -/
theorem burgers_characteristics_one_way_shock {u₀ : ℝ → ℝ} (hanti : StrictAnti u₀) :
    (∀ t : ℝ, t ≤ 0 → Function.Injective (fun x₀ => charLine u₀ x₀ t)) ∧
    (∀ x₁ x₂ : ℝ, x₁ < x₂ →
      ∃! t : ℝ, charLine u₀ x₁ t = charLine u₀ x₂ t ∧ 0 < t) := by
  constructor
  · intro t ht x₁ x₂ heq
    rcases lt_trichotomy x₁ x₂ with hlt | rfl | hgt
    · have hu : u₀ x₂ < u₀ x₁ := hanti hlt
      have hterm : (u₀ x₂ - u₀ x₁) * t ≥ 0 := mul_nonneg_of_nonpos_of_nonpos (by linarith) ht
      dsimp [charLine] at heq
      nlinarith
    · rfl
    · have hu : u₀ x₁ < u₀ x₂ := hanti hgt
      have hterm : (u₀ x₁ - u₀ x₂) * t ≥ 0 := mul_nonneg_of_nonpos_of_nonpos (by linarith) ht
      dsimp [charLine] at heq
      nlinarith
  · intro x₁ x₂ hlt
    have hu_pos : 0 < u₀ x₁ - u₀ x₂ := sub_pos.mpr (hanti hlt)
    let tstar : ℝ := (x₂ - x₁) / (u₀ x₁ - u₀ x₂)
    refine ⟨tstar, ?_, ?_⟩
    · refine ⟨?_, div_pos (sub_pos.mpr hlt) hu_pos⟩
      dsimp [charLine, tstar]
      have hne : u₀ x₁ - u₀ x₂ ≠ 0 := hu_pos.ne'
      field_simp [hne]
      ring
    · intro t ⟨heq, _⟩
      dsimp [charLine] at heq
      dsimp [tstar]
      have hmul : (u₀ x₁ - u₀ x₂) * t = x₂ - x₁ := by linarith
      rw [eq_div_iff hu_pos.ne']
      linarith

/-! ## Theorem 3: Scalar Envelope Gate (Selective Zero-Locus Collision) -/

/-- **Theorem 3 — Scalar Envelope Gate:**
Along `p t + g t • v k`, distinct rays intersect **if and only if** `g t = 0`. -/
theorem scalar_envelope_gate_selective_collision {K V ι : Type*}
    [Field K] [AddCommGroup V] [Module K V]
    (p : K → V) (g : K → K) (v : ι → V) (hv : Function.Injective v)
    {k₁ k₂ : ι} (hne : k₁ ≠ k₂) (t : K) :
    p t + g t • v k₁ = p t + g t • v k₂ ↔ g t = 0 := by
  constructor
  · intro heq
    have hsmul : g t • (v k₁ - v k₂) = 0 := by
      rw [smul_sub, sub_eq_zero]
      exact add_left_cancel heq
    have hv_ne : v k₁ - v k₂ ≠ 0 := sub_ne_zero.mpr (fun h => hne (hv h))
    exact (smul_eq_zero.mp hsmul).resolve_right hv_ne
  · intro hg
    simp [hg]

/-! ## Theorem 4: Programmable Multi-Station Lagrange Polynomial Gatter -/

/-- Lagrange cardinal basis polynomial vanishing at every station `a j` (`j ≠ m`) and equal
to `1` at `a m`. -/
noncomputable def lagrangeGate {K : Type*} [Field K] {M : ℕ}
    (a : Fin M → K) (m : Fin M) (t : K) : K :=
  ∏ j ∈ Finset.univ.erase m, ((t - a j) / (a m - a j))

/-- Guard polynomial vanishing precisely at the gate stations `{a m | m : Fin M}`. -/
def guardPoly {K : Type*} [Field K] {M : ℕ} (a : Fin M → K) (t : K) : K :=
  ∏ j : Fin M, (t - a j)

/-- Programmable gated ray in `W × V`: matches routing table `c k m` at station `t = a m`
while the guard coordinate `guardPoly a t • u k` prevents every off-gate collision. -/
noncomputable def gatedRay {K W V ι : Type*} [Field K] [AddCommGroup W] [Module K W]
    [AddCommGroup V] [Module K V] {M : ℕ}
    (a : Fin M → K) (c : ι → Fin M → W) (u : ι → V) (k : ι) (t : K) : W × V :=
  (∑ m : Fin M, lagrangeGate a m t • c k m, guardPoly a t • u k)

/-- **Theorem 4 — Programmable Multi-Station Collision Table:**
Off the gate stations (`∀ m, t ≠ a m`), all rays are strictly pairwise disjoint. At each gate
station `t = a m`, two rays collide **if and only if** the routing table assigns them the same
value `c k₁ m = c k₂ m`. -/
theorem programmable_lagrange_polynomial_gatter {K W V ι : Type*}
    [Field K] [AddCommGroup W] [Module K W] [AddCommGroup V] [Module K V] {M : ℕ}
    (a : Fin M → K) (ha : Function.Injective a)
    (c : ι → Fin M → W) (u : ι → V) (hu : Function.Injective u) :
    (∀ t : K, (∀ m : Fin M, t ≠ a m) → Function.Injective (fun k => gatedRay a c u k t)) ∧
    (∀ (m : Fin M) (k₁ k₂ : ι),
      gatedRay a c u k₁ (a m) = gatedRay a c u k₂ (a m) ↔ c k₁ m = c k₂ m) := by
  constructor
  · intro t ht k₁ k₂ heq
    have hguard_ne : guardPoly a t ≠ 0 := by
      dsimp [guardPoly]
      exact Finset.prod_ne_zero_iff.mpr fun j _ => sub_ne_zero.mpr (ht j)
    have h2 : guardPoly a t • u k₁ = guardPoly a t • u k₂ := congrArg Prod.snd heq
    have hu_eq : u k₁ = u k₂ := by
      have hsub : guardPoly a t • (u k₁ - u k₂) = 0 := by
        rw [smul_sub, sub_eq_zero]; exact h2
      exact sub_eq_zero.mp ((smul_eq_zero.mp hsub).resolve_left hguard_ne)
    exact hu hu_eq
  · intro m k₁ k₂
    have hguard_zero : guardPoly a (a m) = 0 := by
      dsimp [guardPoly]
      exact Finset.prod_eq_zero (Finset.mem_univ m) (sub_self (a m))
    have hlag_self : lagrangeGate a m (a m) = 1 := by
      dsimp [lagrangeGate]
      refine Finset.prod_eq_one fun j hj => ?_
      have hne : a m - a j ≠ 0 :=
        sub_ne_zero.mpr (fun h => (Finset.ne_of_mem_erase hj) (ha h.symm))
      exact div_self hne
    have hlag_other : ∀ m' : Fin M, m' ≠ m → lagrangeGate a m' (a m) = 0 := by
      intro m' hne
      dsimp [lagrangeGate]
      exact Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ m⟩) (by simp)
    have heval : ∀ k : ι, gatedRay a c u k (a m) = (c k m, 0) := by
      intro k
      apply Prod.ext
      · dsimp [gatedRay]
        rw [Finset.sum_eq_single m]
        · rw [hlag_self, one_smul]
        · intro m' _ hne
          rw [hlag_other m' hne, zero_smul]
        · intro h; exact absurd (Finset.mem_univ m) h
      · dsimp [gatedRay]
        rw [hguard_zero, zero_smul]
    rw [heval k₁, heval k₂, Prod.mk.injEq]
    simp

/-! ## Theorem 5: Double-Gate Pinch Generates Linearly Independent Closed Cycles -/

/-- **Theorem 5 — Double-Gate Arch Homology Rank:**
Pinching `N + 1` linearly independent 1-chains at both an entry gate `p_in` and an exit gate
`p_out` yields `N` linearly independent closed cycles `ζ i = γ i.succ - γ 0 ∈ ker ∂`. -/
theorem double_gate_pinch_generates_closed_cycles {R C₁ C₀ : Type*} {N : ℕ}
    [CommRing R] [AddCommGroup C₁] [Module R C₁] [AddCommGroup C₀] [Module R C₀]
    (bdry : C₁ →ₗ[R] C₀) (γ : Fin (N + 1) → C₁)
    (hli : LinearIndependent R γ)
    (p_in p_out : C₀) (hpin : ∀ k : Fin (N + 1), bdry (γ k) = p_out - p_in) :
    let ζ : Fin N → C₁ := fun i => γ i.succ - γ 0
    (∀ i : Fin N, ζ i ∈ LinearMap.ker bdry) ∧ LinearIndependent R ζ := by
  intro ζ
  constructor
  · intro i
    rw [LinearMap.mem_ker]
    dsimp [ζ]
    rw [map_sub, hpin i.succ, hpin 0, sub_self]
  · rw [Fintype.linearIndependent_iff]
    intro w hw
    let c : Fin (N + 1) → R := Fin.cons (-(∑ i : Fin N, w i)) w
    have hsum_zero : ∑ k : Fin (N + 1), c k • γ k = 0 := by
      rw [Fin.sum_univ_succ]
      simp only [c, Fin.cons_zero, Fin.cons_succ]
      have hrewrite :
          ∑ i : Fin N, w i • γ i.succ + (-(∑ i : Fin N, w i)) • γ 0 =
          ∑ i : Fin N, w i • (γ i.succ - γ 0) := by
        simp_rw [smul_sub]
        rw [Finset.sum_sub_distrib, ← Finset.sum_smul, neg_smul]
        abel
      rw [add_comm, hrewrite]
      exact hw
    have hc0 : ∀ k : Fin (N + 1), c k = 0 :=
      (Fintype.linearIndependent_iff.mp hli) c hsum_zero
    intro i
    simpa [c] using hc0 i.succ

#print axioms inward_radial_rays_one_way_collision
#print axioms burgers_characteristics_one_way_shock
#print axioms scalar_envelope_gate_selective_collision
#print axioms programmable_lagrange_polynomial_gatter
#print axioms double_gate_pinch_generates_closed_cycles

end InwardGatedRayBlowupBridge
