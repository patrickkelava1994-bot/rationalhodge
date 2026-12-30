import Mathlib

/-!
# Three-Pronged Continuum-Barrier Bridge (`ContinuumOffDiagonalChernPadeBridge.lean`)

Formalizes three attacks on the continuum barriers separating smooth differential forms,
nonlinear curvature PDEs, and polynomial algebraic cycles:

1. **Part I — Universal Complex-Chart Off-Diagonal Period Vanishing (`∀ k : ℕ`):**
   - `complex_slot_pair_circle_invariance`: Rotating a complex slot pair `(u, I • u)` by `z : ℂ`
     multiplies any real-alternating form by `z.re ^ 2 + z.im ^ 2`.
   - `complex_chart_alternating_circle_invariance`: For every `k : ℕ`, every
     `Λ : (Fin k → ℂ) [⋀^Fin (2 * k)]→ₗ[ℝ] ℂ`, and every `z : ℂ` with `‖z‖ = 1`,
     `Λ (fun j => z • v j) = Λ v`.
   - `offDiagonal_alternating_eq_zero`: Any such `Λ` transforming by `z^a * (star z)^b`
     with `a + b = 2 * k` and `a ≠ b` vanishes identically (`Λ = 0`).
   - `offDiagonal_simplex_integral_eq_zero`: Its integral over any measurable simplex domain
     `S ⊆ Param k` vanishes identically.

2. **Part II — Non-Abelian `2 × 2` Curvature Wedge Linearization & Transverse `c₂` Source:**
   - `upperTriangular_wedge_linearization`: For upper-triangular `A` (`A 1 0 = 0`), the quadratic
     term `A ∧ A` vanishes on `(0,0), (1,0), (1,1)` and linearizes on `(0,1)`.
   - `sl2_wedge_pencil_and_transverse_source`: A single-covector `sl₂` pencil satisfies `A ∧ A = 0`,
     whereas two transverse covectors `η₁, η₂` generate a nonzero diagonal `(0,0)` wedge term
     `(β₁ γ₂ - β₂ γ₁) (η₁ ∧ η₂)`.

3. **Part III — Continuum-to-Polynomial Finite-Sample Rigidity:**
   - `continuum_polynomial_lockin_of_finset_samples`: Over any integral domain `K`, two
     polynomials of degree `≤ D` agreeing on more than `D` continuum sample points are identical
     everywhere across the continuum.

Zero `sorry`, zero `native_decide`, zero warnings, standard axioms `[propext, Classical.choice, Quot.sound]`.
-/

namespace ContinuumOffDiagonalChernPadeBridge

open Complex Real Set Finset MeasureTheory

/-! ## Part I: Universal Complex-Chart Off-Diagonal Period Vanishing (`∀ k : ℕ`) -/

/-- Rotating a complex conjugate-paired slot `(u, I • u)` by `z : ℂ` scales any
real-alternating map into `ℂ` by `z.re ^ 2 + z.im ^ 2`. -/
theorem complex_slot_pair_circle_invariance
    {W : Type*} [AddCommGroup W] [Module ℂ W] [Module ℝ W] [IsScalarTower ℝ ℂ W]
    {m : ℕ} (Φ : W [⋀^Fin m]→ₗ[ℝ] ℂ) (w : Fin m → W)
    {i₀ i₁ : Fin m} (hi₀₁ : i₀ ≠ i₁) (u : W) (z : ℂ)
    (h0 : w i₀ = u) (h1 : w i₁ = Complex.I • u) :
    Φ (Function.update (Function.update w i₀ (z • u)) i₁ (z • (Complex.I • u))) =
      ((z.re ^ 2 + z.im ^ 2 : ℝ) : ℂ) * Φ w := by
  have hz_smul : ∀ (a b : ℝ), ((a : ℂ) + (b : ℂ) * Complex.I) • u =
      a • u + b • (Complex.I • u) := by
    intro a b
    rw [add_smul, mul_smul]
    congr 1
    · exact algebraMap_smul ℂ a u
    · exact algebraMap_smul ℂ b (Complex.I • u)
  have hz_u : z • u = z.re • u + z.im • (Complex.I • u) := by
    have := hz_smul z.re z.im
    rwa [Complex.re_add_im z] at this
  have hz_Iu : z • (Complex.I • u) = (-z.im) • u + z.re • (Complex.I • u) := by
    rw [smul_smul]
    have hmul : z * Complex.I = ((-z.im : ℝ) : ℂ) + (z.re : ℂ) * Complex.I := by
      apply Complex.ext <;> simp
    rw [hmul]
    exact hz_smul (-z.im) z.re
  have hswap_eq :
      Function.update (Function.update w i₀ (Complex.I • u)) i₁ u = w ∘ Equiv.swap i₀ i₁ := by
    funext j
    by_cases hj1 : j = i₁
    · subst hj1; simp [h0]
    · by_cases hj0 : j = i₀
      · subst hj0; simp [hj1, h1]
      · simp [hj0, hj1, Equiv.swap_apply_of_ne_of_ne hj0 hj1]
  have hw_u_Iu : Function.update (Function.update w i₀ u) i₁ (Complex.I • u) = w := by
    funext j
    by_cases hj1 : j = i₁
    · subst hj1; simp [h1]
    · by_cases hj0 : j = i₀
      · subst hj0; simp [hj1, h0]
      · simp [hj0, hj1]
  have hvan1 : Φ (Function.update (Function.update w i₀ u) i₁ u) = 0 :=
    Φ.map_eq_zero_of_eq _ (by simp [hi₀₁]) hi₀₁
  have hvan2 : Φ (Function.update (Function.update w i₀ (Complex.I • u)) i₁ (Complex.I • u)) = 0 :=
    Φ.map_eq_zero_of_eq _ (by simp [hi₀₁]) hi₀₁
  have hsw : Φ (Function.update (Function.update w i₀ (Complex.I • u)) i₁ u) = -Φ w := by
    rw [hswap_eq]
    exact Φ.map_swap w hi₀₁
  rw [hz_Iu, Φ.map_update_add, Φ.map_update_smul, Φ.map_update_smul]
  rw [Function.update_comm hi₀₁, hz_u, Φ.map_update_add, Φ.map_update_smul, Φ.map_update_smul]
  rw [Function.update_comm hi₀₁ (z.re • u + z.im • (Complex.I • u)) (Complex.I • u) w,
    Φ.map_update_add, Φ.map_update_smul, Φ.map_update_smul]
  rw [Function.update_comm hi₀₁.symm, Function.update_comm hi₀₁.symm]
  rw [Function.update_comm hi₀₁.symm, Function.update_comm hi₀₁.symm]
  rw [hw_u_Iu, hvan1, hvan2, hsw]
  simp only [Complex.real_smul, smul_zero, add_zero, zero_add, mul_neg]
  push_cast
  ring

/-- Standard real basis of `Fin k → ℂ` indexed by `Fin (2 * k)`:
even indices `2r` map to `e_r`, odd indices `2r + 1` map to `I • e_r`. -/
noncomputable def stdRealVec (k : ℕ) (j : Fin (2 * k)) : Fin k → ℂ :=
  Pi.single ⟨j.val / 2, Nat.div_lt_of_lt_mul (by omega)⟩
    (if j.val % 2 = 0 then (1 : ℂ) else Complex.I)

noncomputable def stdRealBasis (k : ℕ) : Module.Basis (Fin (2 * k)) ℝ (Fin k → ℂ) := by
  refine Module.Basis.mk (v := stdRealVec k) ?_ ?_
  · rw [Fintype.linearIndependent_iff]
    intro c hc j
    have hcoord := congrFun hc ⟨j.val / 2, Nat.div_lt_of_lt_mul (by omega)⟩
    let i0 : Fin (2 * k) := ⟨2 * (j.val / 2), by omega⟩
    let i1 : Fin (2 * k) := ⟨2 * (j.val / 2) + 1, by omega⟩
    have hsum : (∑ t : Fin (2 * k), c t • stdRealVec k t) ⟨j.val / 2, Nat.div_lt_of_lt_mul (by omega)⟩ =
        (c i0 : ℂ) + (c i1 : ℂ) * Complex.I := by
      rw [Finset.sum_apply]
      have hterm : ∀ t : Fin (2 * k),
          (c t • stdRealVec k t) ⟨j.val / 2, Nat.div_lt_of_lt_mul (by omega)⟩ =
          if t = i0 then (c i0 : ℂ) else if t = i1 then (c i1 : ℂ) * Complex.I else 0 := by
        intro t
        by_cases hdiv : t.val / 2 = j.val / 2
        · by_cases hmod : t.val % 2 = 0
          · have ht : t = i0 := Fin.ext (by dsimp [i0]; omega)
            subst ht
            simp [stdRealVec, i0, Complex.real_smul]
          · have ht : t = i1 := Fin.ext (by dsimp [i1]; omega)
            subst ht
            have hne : i1 ≠ i0 := by intro h; have := congrArg Fin.val h; dsimp [i0, i1] at this; omega
            have hidx : (⟨(2 * (j.val / 2) + 1) / 2, Nat.div_lt_of_lt_mul (by omega)⟩ : Fin k) =
                ⟨j.val / 2, Nat.div_lt_of_lt_mul (by omega)⟩ := Fin.ext (by omega)
            simp [stdRealVec, i1, hne, hidx, Complex.real_smul]
        · have hne0 : t ≠ i0 := by intro h; apply hdiv; rw [h]; dsimp [i0]; omega
          have hne1 : t ≠ i1 := by intro h; apply hdiv; rw [h]; dsimp [i1]; omega
          simp [stdRealVec, hne0, hne1, show (⟨t.val / 2, Nat.div_lt_of_lt_mul (by omega)⟩ : Fin k) ≠
            ⟨j.val / 2, Nat.div_lt_of_lt_mul (by omega)⟩ by
              intro h; apply hdiv; exact congrArg Fin.val h]
      simp_rw [hterm]
      have hne : i1 ≠ i0 := by intro h; have := congrArg Fin.val h; dsimp [i0, i1] at this; omega
      have hsum_pair : ∀ t : Fin (2 * k),
          (if t = i0 then (c i0 : ℂ) else if t = i1 then (c i1 : ℂ) * Complex.I else 0) =
          (if t = i0 then (c i0 : ℂ) else 0) + (if t = i1 then (c i1 : ℂ) * Complex.I else 0) := by
        intro t
        by_cases h0 : t = i0
        · subst h0; simp [hne.symm]
        · by_cases h1 : t = i1
          · subst h1; simp [hne]
          · simp [h0, h1]
      simp_rw [hsum_pair]
      rw [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.sum_ite_eq']
      simp
    rw [hsum, Pi.zero_apply] at hcoord
    have hre : c i0 = 0 := by simpa using congrArg Complex.re hcoord
    have him : c i1 = 0 := by simpa using congrArg Complex.im hcoord
    by_cases hj : j.val % 2 = 0
    · convert hre using 2; exact Fin.ext (by dsimp [i0]; omega)
    · convert him using 2; exact Fin.ext (by dsimp [i1]; omega)
  · intro v _
    have hrep : v = ∑ r : Fin k,
        ((v r).re • stdRealVec k ⟨2 * r.val, by omega⟩ +
         (v r).im • stdRealVec k ⟨2 * r.val + 1, by omega⟩) := by
      funext s
      rw [Finset.sum_apply, Finset.sum_eq_single s]
      · simp [stdRealVec, Complex.real_smul,
          show (2 * s.val) / 2 = s.val by omega,
          show (2 * s.val + 1) / 2 = s.val by omega,
          show (2 * s.val) % 2 = 0 by omega,
          show (2 * s.val + 1) % 2 = 1 by omega,
          Complex.re_add_im]
      · intro r _ hrs
        simp [stdRealVec,
          show (2 * r.val) / 2 = r.val by omega,
          show (2 * r.val + 1) / 2 = r.val by omega,
          hrs.symm]
      · intro hs; exact absurd (Finset.mem_univ s) hs
    rw [hrep]
    refine Submodule.sum_mem _ fun r _ => Submodule.add_mem _ ?_ ?_
    · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨2 * r.val, by omega⟩, rfl⟩)
    · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨2 * r.val + 1, by omega⟩, rfl⟩)

/-- **Universal Circle-Rotation Invariance (`∀ k : ℕ`):**
Every real-alternating `2k`-form `Λ : (Fin k → ℂ) [⋀^Fin (2 * k)]→ₗ[ℝ] ℂ` is invariant under
simultaneous multiplication of all `2k` arguments by any `z : ℂ` with `‖z‖ = 1`. -/
theorem complex_chart_alternating_circle_invariance {k : ℕ}
    (Λ : (Fin k → ℂ) [⋀^Fin (2 * k)]→ₗ[ℝ] ℂ)
    {z : ℂ} (hz : ‖z‖ = 1) (v : Fin (2 * k) → (Fin k → ℂ)) :
    Λ (fun j => z • v j) = Λ v := by
  have hz_sq : z.re ^ 2 + z.im ^ 2 = 1 := by
    have hns : Complex.normSq z = 1 := by
      rw [Complex.normSq_eq_norm_sq, hz]; norm_num
    rw [Complex.normSq_apply] at hns
    linarith
  let e : Fin (2 * k) → (Fin k → ℂ) := stdRealVec k
  let eRot : ℕ → Fin (2 * k) → (Fin k → ℂ) :=
    fun r j => if j.val < 2 * r then z • e j else e j
  have hrot_eq : ∀ r ≤ k, Λ (eRot r) = Λ e := by
    intro r
    induction r with
    | zero =>
      intro _
      have h0 : eRot 0 = e := by
        funext j
        simp [eRot]
      rw [h0]
    | succ r ih =>
      intro hrk
      let i0 : Fin (2 * k) := ⟨2 * r, by omega⟩
      let i1 : Fin (2 * k) := ⟨2 * r + 1, by omega⟩
      have hi01 : i0 ≠ i1 := by
        intro h; have := congrArg Fin.val h; dsimp [i0, i1] at this; omega
      let u : Fin k → ℂ := Pi.single ⟨r, by omega⟩ 1
      have hIu : (Pi.single ⟨r, by omega⟩ Complex.I : Fin k → ℂ) = Complex.I • u := by
        funext s; simp [u, Pi.single_apply]
      have h0 : eRot r i0 = u := by
        simp [eRot, e, stdRealVec, i0, u,
          show (2 * r) / 2 = r by omega, show (2 * r) % 2 = 0 by omega]
      have h1 : eRot r i1 = Complex.I • u := by
        simp [eRot, e, stdRealVec, i1,
          show (2 * r + 1) / 2 = r by omega, show (2 * r + 1) % 2 = 1 by omega, hIu]
      have hupd : Function.update (Function.update (eRot r) i0 (z • u)) i1 (z • (Complex.I • u)) =
          eRot (r + 1) := by
        funext j
        by_cases hj1 : j = i1
        · subst hj1
          have : e i1 = Complex.I • u := by
            simp [e, stdRealVec, i1,
              show (2 * r + 1) / 2 = r by omega, show (2 * r + 1) % 2 = 1 by omega, hIu]
          simp [eRot, i1, this, show 2 * r + 1 < 2 * (r + 1) by omega]
        · by_cases hj0 : j = i0
          · subst hj0
            have : e i0 = u := by
              simp [e, stdRealVec, i0, u,
                show (2 * r) / 2 = r by omega, show (2 * r) % 2 = 0 by omega]
            simp [eRot, i0, hj1, this, show 2 * r < 2 * (r + 1) by omega]
          · have hlt_iff : j.val < 2 * (r + 1) ↔ j.val < 2 * r := by
              have hne0 : j.val ≠ 2 * r := fun h => hj0 (Fin.ext h)
              have hne1 : j.val ≠ 2 * r + 1 := fun h => hj1 (Fin.ext h)
              omega
            simp [eRot, hj0, hj1, hlt_iff]
      rw [← hupd, complex_slot_pair_circle_invariance Λ (eRot r) hi01 u z h0 h1, hz_sq]
      simp [ih (by omega)]
  have hbasis_eq : Λ (fun j => z • e j) = Λ e := by
    have hk := hrot_eq k le_rfl
    have heq : eRot k = fun j => z • e j := by
      funext j; simp [eRot, j.isLt]
    rwa [heq] at hk
  let mz : (Fin k → ℂ) →ₗ[ℝ] (Fin k → ℂ) :=
    { toFun := fun x => z • x
      map_add' := fun x y => smul_add z x y
      map_smul' := fun r x => by
        change z • (r • x) = r • (z • x)
        rw [smul_comm] }
  let Δ : (Fin k → ℂ) [⋀^Fin (2 * k)]→ₗ[ℝ] ℂ := Λ.compLinearMap mz - Λ
  have hΔ_basis : Δ (stdRealBasis k) = 0 := by
    have hcoe : (stdRealBasis k : Fin (2 * k) → (Fin k → ℂ)) = e := by
      funext j; simp [stdRealBasis, e]
    change Λ (fun j => z • stdRealBasis k j) - Λ (stdRealBasis k) = 0
    rw [hcoe, hbasis_eq, sub_self]
  have hre0 : Complex.reLm.compAlternatingMap Δ = 0 :=
    (AlternatingMap.map_basis_eq_zero_iff (stdRealBasis k) _).mp (by
      change (Δ (stdRealBasis k)).re = 0; rw [hΔ_basis, Complex.zero_re])
  have him0 : Complex.imLm.compAlternatingMap Δ = 0 :=
    (AlternatingMap.map_basis_eq_zero_iff (stdRealBasis k) _).mp (by
      change (Δ (stdRealBasis k)).im = 0; rw [hΔ_basis, Complex.zero_im])
  have hΔv : Δ v = 0 := by
    apply Complex.ext
    · exact congrFun (congrArg DFunLike.coe hre0) v
    · exact congrFun (congrArg DFunLike.coe him0) v
  exact sub_eq_zero.mp hΔv

/-- **Universal Off-Diagonal `(a, b)` Vanishing (`∀ k : ℕ`, `a + b = 2k`, `a ≠ b`):**
Any real-alternating `2k`-form on `ℂ^k` transforming under unit-circle rotation by
`z^a * (star z)^b` with `a ≠ b` vanishes identically. -/
theorem offDiagonal_alternating_eq_zero {k a b : ℕ}
    (Λ : (Fin k → ℂ) [⋀^Fin (2 * k)]→ₗ[ℝ] ℂ)
    (hab : a + b = 2 * k) (hne : a ≠ b)
    (hrot : ∀ z : ℂ, ‖z‖ = 1 → ∀ v, Λ (fun j => z • v j) = (z ^ a * (star z) ^ b) * Λ v) :
    Λ = 0 := by
  have _ := hab
  let m : ℕ := if b < a then a - b else b - a
  have hm_pos : 0 < m := by dsimp [m]; split_ifs <;> omega
  have hm_ne : (m : ℂ) ≠ 0 := by exact_mod_cast hm_pos.ne'
  let z : ℂ := Complex.exp (((Real.pi / (m : ℝ) : ℝ) : ℂ) * Complex.I)
  have hz_norm : ‖z‖ = 1 := Complex.norm_exp_ofReal_mul_I _
  have hz_star : z * star z = 1 := by
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, hz_norm]; norm_num
  have hz_pow_m : z ^ m = -1 := by
    dsimp [z]
    rw [← Complex.exp_nat_mul]
    have harg : (m : ℂ) * (((Real.pi / (m : ℝ) : ℝ) : ℂ) * Complex.I) = (Real.pi : ℂ) * Complex.I := by
      push_cast; field_simp [hm_ne]
    rw [harg, Complex.exp_pi_mul_I]
  have hstar_pow_m : (star z) ^ m = -1 := by
    rw [← star_pow, hz_pow_m, star_neg, star_one]
  have hphase : z ^ a * (star z) ^ b = -1 := by
    by_cases hba : b < a
    · have hm_eq : m = a - b := if_pos hba
      have ha_eq : a = m + b := by omega
      rw [ha_eq, pow_add, mul_assoc, ← mul_pow, hz_star, one_pow, mul_one, hz_pow_m]
    · have hab_lt : a < b := by omega
      have hm_eq : m = b - a := if_neg hba
      have hb_eq : b = a + m := by omega
      rw [hb_eq, pow_add, ← mul_assoc, ← mul_pow, hz_star, one_pow, one_mul, hstar_pow_m]
  ext v
  have hinv := complex_chart_alternating_circle_invariance Λ hz_norm v
  have htr := hrot z hz_norm v
  rw [hinv, hphase] at htr
  change Λ v = 0
  linear_combination htr / 2

/-- **Off-Diagonal Simplex-Period Integral Vanishing:**
If at every point `t ∈ S` the pullback integrand equals `Λ_t v_t` for an off-diagonal
`(a, b)` alternating form (`a + b = 2k, a ≠ b`), then the period integral over `S` is `0`. -/
theorem offDiagonal_simplex_integral_eq_zero {k a b : ℕ}
    (S : Set (Fin k → ℝ))
    (Λ : (Fin k → ℝ) → (Fin k → ℂ) [⋀^Fin (2 * k)]→ₗ[ℝ] ℂ)
    (v : (Fin k → ℝ) → Fin (2 * k) → (Fin k → ℂ))
    (hab : a + b = 2 * k) (hne : a ≠ b)
    (hrot : ∀ t ∈ S, ∀ z : ℂ, ‖z‖ = 1 → ∀ w,
      Λ t (fun j => z • w j) = (z ^ a * (star z) ^ b) * Λ t w) :
    ∫ t in S, Λ t (v t) = 0 := by
  have hzero : ∀ t ∈ S, Λ t (v t) = 0 := by
    intro t ht
    rw [offDiagonal_alternating_eq_zero (Λ t) hab hne (hrot t ht)]
    rfl
  exact MeasureTheory.setIntegral_eq_zero_of_forall_eq_zero hzero

/-! ## Part II: Non-Abelian `2 × 2` Yang–Mills `(0,2)`-Curvature Wedge Linearization & `c₂` Source -/

/-- Exterior wedge product of two scalar 1-covectors `α, β : V →ₗ[ℂ] ℂ`. -/
def wedge1 {V : Type*} [AddCommGroup V] [Module ℂ V]
    (α β : V →ₗ[ℂ] ℂ) (u v : V) : ℂ :=
  α u * β v - α v * β u

/-- `2 × 2` matrix exterior wedge product `(A ∧ A)_{ij} = ∑_r A_{ir} ∧ A_{rj}`. -/
def matWedge {V : Type*} [AddCommGroup V] [Module ℂ V]
    (A B : Matrix (Fin 2) (Fin 2) (V →ₗ[ℂ] ℂ)) (i j : Fin 2) (u v : V) : ℂ :=
  ∑ r : Fin 2, wedge1 (A i r) (B r j) u v

/-- **Upper-Triangular Nilpotent Linearization:**
For an upper-triangular `2 × 2` connection `A` (`A 1 0 = 0`), the quadratic curvature term
`A ∧ A` vanishes on `(0,0), (1,0), (1,1)` and linearizes to `(A 0 0 - A 1 1) ∧ A 0 1` on `(0,1)`. -/
theorem upperTriangular_wedge_linearization {V : Type*} [AddCommGroup V] [Module ℂ V]
    (A : Matrix (Fin 2) (Fin 2) (V →ₗ[ℂ] ℂ)) (hlow : A 1 0 = 0) (u v : V) :
    matWedge A A 0 0 u v = 0 ∧
    matWedge A A 1 0 u v = 0 ∧
    matWedge A A 1 1 u v = 0 ∧
    matWedge A A 0 1 u v = wedge1 (A 0 0 - A 1 1) (A 0 1) u v := by
  simp only [matWedge, Fin.sum_univ_two, hlow, wedge1, LinearMap.zero_apply, LinearMap.sub_apply]
  refine ⟨by ring, by ring, by ring, by ring⟩

/-- **`sl₂` Pencil Abelianization vs. Transverse Non-Product `c₂` Source:**
1. Along any single 1-covector `η`, every `sl₂` matrix connection satisfies `A ∧ A = 0`.
2. Along two transverse 1-covectors `η₁, η₂`, the off-diagonal entries generate a nonzero
   diagonal wedge term `(β₁ γ₂ - β₂ γ₁) (η₁ ∧ η₂)` feeding `c₂` with `c₁ = 0`. -/
theorem sl2_wedge_pencil_and_transverse_source {V : Type*} [AddCommGroup V] [Module ℂ V]
    (η η₁ η₂ : V →ₗ[ℂ] ℂ) (α β γ β₁ β₂ γ₁ γ₂ : ℂ) (u v : V) :
    let Ap : Matrix (Fin 2) (Fin 2) (V →ₗ[ℂ] ℂ) :=
      !![α • η, β • η; γ • η, (-α) • η]
    let At : Matrix (Fin 2) (Fin 2) (V →ₗ[ℂ] ℂ) :=
      !![α • η₁, β₁ • η₁ + β₂ • η₂; γ₁ • η₁ + γ₂ • η₂, (-α) • η₁]
    (∀ i j : Fin 2, matWedge Ap Ap i j u v = 0) ∧
    (matWedge At At 0 0 u v = (β₁ * γ₂ - β₂ * γ₁) * wedge1 η₁ η₂ u v) := by
  constructor
  · intro i j
    fin_cases i <;> fin_cases j <;>
      simp [matWedge, Fin.sum_univ_two, wedge1] <;> ring
  · simp [matWedge, Fin.sum_univ_two, wedge1]
    ring

/-! ## Part III: Continuum-to-Polynomial Finite-Sample Rigidity Bridge -/

/-- **Finite-Sample Continuum-to-Polynomial Rigidity:**
Over any integral domain `K`, if two polynomials of degree `≤ D` agree on strictly more than
`D` points in `K`, they are identical everywhere across the entire continuum `K`. -/
theorem continuum_polynomial_lockin_of_finset_samples {K : Type*} [CommRing K] [IsDomain K]
    [DecidableEq K] (P Q : Polynomial K) (D : ℕ) (S : Finset K)
    (hP : P.natDegree ≤ D) (hQ : Q.natDegree ≤ D) (hcard : D < S.card)
    (heq : ∀ x ∈ S, P.eval x = Q.eval x) :
    P = Q ∧ ∀ x : K, P.eval x = Q.eval x := by
  have hPQ : P = Q := by
    by_contra hne
    have hsub_ne : P - Q ≠ 0 := sub_ne_zero.mpr hne
    have hsub_deg : (P - Q).natDegree ≤ D :=
      (Polynomial.natDegree_sub_le P Q).trans (max_le hP hQ)
    have hroots_le : S.val ≤ (P - Q).roots := by
      rw [Multiset.le_iff_count]
      intro x
      by_cases hx : x ∈ S
      · have hcount_S : S.val.count x = 1 := by
          rw [Multiset.count_eq_one_of_mem S.nodup hx]
        have hmem_r : x ∈ (P - Q).roots :=
          (Polynomial.mem_roots hsub_ne).mpr (by simp [heq x hx])
        have hcount_r : 1 ≤ (P - Q).roots.count x :=
          Multiset.one_le_count_iff_mem.mpr hmem_r
        omega
      · have h0 : S.val.count x = 0 := Multiset.count_eq_zero.mpr hx
        omega
    have hcard_le : S.card ≤ (P - Q).roots.card := Multiset.card_le_card hroots_le
    have hdeg_le : (P - Q).roots.card ≤ (P - Q).natDegree := Polynomial.card_roots' (P - Q)
    omega
  exact ⟨hPQ, fun x => by rw [hPQ]⟩

end ContinuumOffDiagonalChernPadeBridge

/-! ## Kernel Axiom Audit -/
#print axioms ContinuumOffDiagonalChernPadeBridge.complex_slot_pair_circle_invariance
#print axioms ContinuumOffDiagonalChernPadeBridge.complex_chart_alternating_circle_invariance
#print axioms ContinuumOffDiagonalChernPadeBridge.offDiagonal_alternating_eq_zero
#print axioms ContinuumOffDiagonalChernPadeBridge.offDiagonal_simplex_integral_eq_zero
#print axioms ContinuumOffDiagonalChernPadeBridge.upperTriangular_wedge_linearization
#print axioms ContinuumOffDiagonalChernPadeBridge.sl2_wedge_pencil_and_transverse_source
#print axioms ContinuumOffDiagonalChernPadeBridge.continuum_polynomial_lockin_of_finset_samples
