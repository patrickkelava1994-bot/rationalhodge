import Mathlib

/-!
# Complex n-Dimensional Zeta-Spiral & Non-Intersecting Period-Ray PDE Bridge
(`ZetaSpiralRayPDEBridge.lean`)

Formalizes the user's wave-to-ray PDE mechanism, complex `n`-dimensional prime-log zeta-spiral
ray non-intersection, and the exact `Δt`-evolution Krylov bridge (plus invariant-subspace
obstruction) connecting dynamic period rays to rational Hodge–Riemann residual detection:

1. `transport_ray_pde_and_expanding_wave_nonintersection`:
   - Exact 1D transport PDE `∂_t Ψ + c ∂_x Ψ = 0` for `Ψ(t, x) = f(x - c t)`.
   - Expanding sinusoid `y_src(t) = exp(σ t) sin(ω t)` (`σ > 0, ω > 0`) emits strictly distinct,
     non-intersecting horizontal forward rays at period milestones `τ(k) = (2π k + φ₀) / ω`
     (`sin φ₀ ≠ 0`).
2. `prime_log_rat_linearIndependent`:
   - For any finite set of pairwise distinct primes `p : Fin n → ℕ`, the log-frequencies
     `fun i => Real.log (p i : ℝ)` are linearly independent over `ℚ`.
3. `irrational_winding_injective` & `complex_n_spiral_outward_rays_disjoint`:
   - Irrational winding never repeats angles on `S¹`.
   - In `ℂⁿ` (`Fin n → ℂ`), outward rays from a positive radial envelope along pairwise distinct
     unit directions are globally pairwise disjoint (`ray k₁ s₁ = ray k₂ s₂ → k₁ = k₂ ∧ s₁ = s₂`).
4. `pde_delta_time_krylov_residual_bridge`:
   - For any discrete `Δt`-evolution step `stepOp := 1 + Δt • A` (`Δt ≠ 0`), exact binomial
     span equivalence holds between the forward period rays `{(stepOp^m) z₀}` and the PDE jet
     derivatives `{(A^m) z₀}`. If `A` and `Π` preserve `Alg`, `Π` is `B`-self-adjoint with `Π r = r`,
     and some jet `B r ((A^k) z₀) ≠ 0`, then some period ray `u_m = (stepOp^m) z₀` satisfies
     `B r (Π u_m) = B r u_m ≠ 0` and strictly increases `finrank ℚ` of the algebraic span inside `Alg`.
5. `pde_invariant_orthogonality_obstruction`:
   - Conversely, if `z₀ ∈ S` and `A` preserves `S` (`∀ s ∈ S, A s ∈ S`, e.g. complete-intersection
     trap when `Aut(X) = {1}`), then `B r ((stepOp^m) z₀) = 0` for **every** `m : ℕ` and **every** `Δt : ℚ`.

Zero `sorry`, zero `native_decide`, zero warnings, standard axioms `[propext, Classical.choice, Quot.sound]`.
-/

namespace ZetaSpiralRayPDEBridge

open Complex Real Set Finset Module Submodule

/-! ## Theorem 1: 1D Transport Ray PDE & Expanding Wave Non-Intersecting Forward Rays -/

/-- Exact 1D transport/advection PDE and strict non-intersection of forward rays emitted once per
period from an exponentially expanding sinusoid. -/
theorem transport_ray_pde_and_expanding_wave_nonintersection
    (f : ℝ → ℝ) (c σ ω φ₀ : ℝ) (t₀ x₀ : ℝ)
    (hf : DifferentiableAt ℝ f (x₀ - c * t₀))
    (hσ : 0 < σ) (hω : 0 < ω) (hsin : Real.sin φ₀ ≠ 0) :
    (deriv (fun t => f (x₀ - c * t)) t₀ + c * deriv (fun x => f (x - c * t₀)) x₀ = 0) ∧
    ∀ k₁ k₂ : ℤ,
      Real.exp (σ * ((2 * Real.pi * (k₁ : ℝ) + φ₀) / ω)) *
        Real.sin (ω * ((2 * Real.pi * (k₁ : ℝ) + φ₀) / ω)) =
      Real.exp (σ * ((2 * Real.pi * (k₂ : ℝ) + φ₀) / ω)) *
        Real.sin (ω * ((2 * Real.pi * (k₂ : ℝ) + φ₀) / ω)) →
      k₁ = k₂ := by
  constructor
  · have hdt : HasDerivAt (fun t : ℝ => f (x₀ - c * t)) (deriv f (x₀ - c * t₀) * (-c)) t₀ := by
      have hlin : HasDerivAt (fun t : ℝ => x₀ - c * t) (-c) t₀ := by
        simpa using ((hasDerivAt_id t₀).const_mul c).const_sub x₀
      exact hf.hasDerivAt.comp t₀ hlin
    have hdx : HasDerivAt (fun x : ℝ => f (x - c * t₀)) (deriv f (x₀ - c * t₀) * 1) x₀ := by
      have hlin : HasDerivAt (fun x : ℝ => x - c * t₀) 1 x₀ := by
        simpa using (hasDerivAt_id x₀).sub_const (c * t₀)
      exact hf.hasDerivAt.comp x₀ hlin
    rw [hdt.deriv, hdx.deriv]
    ring
  · intro k₁ k₂ heq
    have hsin_k : ∀ k : ℤ, Real.sin (ω * ((2 * Real.pi * (k : ℝ) + φ₀) / ω)) = Real.sin φ₀ := by
      intro k
      have harg : ω * ((2 * Real.pi * (k : ℝ) + φ₀) / ω) = φ₀ + (k : ℝ) * (2 * Real.pi) := by
        field_simp [hω.ne']
        ring
      rw [harg, Real.sin_add_int_mul_two_pi]
    rw [hsin_k k₁, hsin_k k₂] at heq
    have hexp_eq :
        Real.exp (σ * ((2 * Real.pi * (k₁ : ℝ) + φ₀) / ω)) =
        Real.exp (σ * ((2 * Real.pi * (k₂ : ℝ) + φ₀) / ω)) :=
      mul_right_cancel₀ hsin heq
    have harg_eq := Real.exp_injective hexp_eq
    have hτ_eq : (2 * Real.pi * (k₁ : ℝ) + φ₀) / ω = (2 * Real.pi * (k₂ : ℝ) + φ₀) / ω :=
      mul_left_cancel₀ hσ.ne' harg_eq
    have hnum_eq : 2 * Real.pi * (k₁ : ℝ) + φ₀ = 2 * Real.pi * (k₂ : ℝ) + φ₀ := by
      have := congrArg (· * ω) hτ_eq
      field_simp [hω.ne'] at this
      exact this
    have hk_real : (k₁ : ℝ) = (k₂ : ℝ) := by
      have h2pi_ne : (2 * Real.pi : ℝ) ≠ 0 := by positivity
      have := add_right_cancel hnum_eq
      exact mul_left_cancel₀ h2pi_ne this
    exact_mod_cast hk_real

/-! ## Theorem 2: `ℚ`-Linear Independence of Prime Logarithms -/

/-- For any finite family of pairwise distinct primes, `{log p_i}` is linearly independent over `ℚ`,
ensuring the multi-frequency Riemann-zeta prime spiral never closes or repeats angles. -/
theorem prime_log_rat_linearIndependent {n : ℕ} (p : Fin n → ℕ)
    (hp : ∀ i, Nat.Prime (p i)) (hinj : Function.Injective p) :
    LinearIndependent ℚ (fun i : Fin n => Real.log (p i : ℝ)) := by
  rw [Fintype.linearIndependent_iff]
  intro q hq
  have hsum_q : ∑ i : Fin n, (q i : ℝ) * Real.log (p i : ℝ) = 0 := by
    simpa [Rat.smul_def] using hq
  let D : ℕ := ∏ i : Fin n, (q i).den
  have hD_pos : 0 < D := Finset.prod_pos fun i _ => (q i).pos
  let m : Fin n → ℤ := fun i => (q i).num * ((D / (q i).den : ℕ) : ℤ)
  have hm_eq_qD : ∀ i : Fin n, (m i : ℝ) = (D : ℝ) * (q i : ℝ) := by
    intro i
    have hdvd : (q i).den ∣ D := Finset.dvd_prod_of_mem (fun j => (q j).den) (Finset.mem_univ i)
    have hD_eq : D = (q i).den * (D / (q i).den) := (Nat.mul_div_cancel' hdvd).symm
    have hq_rat : (q i : ℚ) * ((q i).den : ℚ) = ((q i).num : ℚ) := Rat.mul_den_eq_num (q i)
    have hq_real : (q i : ℝ) * ((q i).den : ℝ) = ((q i).num : ℝ) := by exact_mod_cast hq_rat
    have hD_real : (D : ℝ) = ((q i).den : ℝ) * ((D / (q i).den : ℕ) : ℝ) := by exact_mod_cast hD_eq
    simp only [m, Int.cast_mul, Int.cast_natCast]
    calc ((q i).num : ℝ) * ((D / (q i).den : ℕ) : ℝ)
        = ((q i).den : ℝ) * (q i : ℝ) * ((D / (q i).den : ℕ) : ℝ) := by rw [← hq_real]; ring
      _ = ((q i).den : ℝ) * ((D / (q i).den : ℕ) : ℝ) * (q i : ℝ) := by ring
      _ = (D : ℝ) * (q i : ℝ) := by rw [← hD_real]
  have hsum_m : ∑ i : Fin n, (m i : ℝ) * Real.log (p i : ℝ) = 0 := by
    calc ∑ i : Fin n, (m i : ℝ) * Real.log (p i : ℝ)
        = ∑ i : Fin n, (D : ℝ) * ((q i : ℝ) * Real.log (p i : ℝ)) := by
          refine Finset.sum_congr rfl fun i _ => by rw [hm_eq_qD i]; ring
      _ = (D : ℝ) * ∑ i : Fin n, (q i : ℝ) * Real.log (p i : ℝ) := (Finset.mul_sum _ _ _).symm
      _ = 0 := by rw [hsum_q, mul_zero]
  let a : Fin n → ℕ := fun i => (m i).toNat
  let b : Fin n → ℕ := fun i => (-m i).toNat
  have hsub_ab : ∀ i : Fin n, (m i : ℝ) = (a i : ℝ) - (b i : ℝ) := by
    intro i
    have hz : m i = (a i : ℤ) - (b i : ℤ) := by dsimp [a, b]; omega
    exact_mod_cast hz
  have hsum_ab : ∑ i : Fin n, (a i : ℝ) * Real.log (p i : ℝ) =
      ∑ i : Fin n, (b i : ℝ) * Real.log (p i : ℝ) := by
    have hdiff : ∑ i : Fin n, ((a i : ℝ) * Real.log (p i : ℝ) - (b i : ℝ) * Real.log (p i : ℝ)) = 0 := by
      calc ∑ i : Fin n, ((a i : ℝ) * Real.log (p i : ℝ) - (b i : ℝ) * Real.log (p i : ℝ))
          = ∑ i : Fin n, (m i : ℝ) * Real.log (p i : ℝ) :=
            Finset.sum_congr rfl fun i _ => by rw [hsub_ab i]; ring
        _ = 0 := hsum_m
    rw [Finset.sum_sub_distrib] at hdiff
    exact sub_eq_zero.mp hdiff
  have hexp_eq : ∏ i : Fin n, ((p i : ℝ) ^ (a i)) = ∏ i : Fin n, ((p i : ℝ) ^ (b i)) := by
    have hpow : ∀ (e : Fin n → ℕ),
        Real.exp (∑ i : Fin n, (e i : ℝ) * Real.log (p i : ℝ)) = ∏ i : Fin n, (p i : ℝ) ^ (e i) := by
      intro e
      rw [Real.exp_sum]
      refine Finset.prod_congr rfl fun i _ => ?_
      rw [Real.exp_nat_mul, Real.exp_log (by exact_mod_cast (hp i).pos)]
    rw [← hpow a, ← hpow b, hsum_ab]
  have hprod_nat : ∏ i : Fin n, (p i) ^ (a i) = ∏ i : Fin n, (p i) ^ (b i) := by
    exact_mod_cast hexp_eq
  have hcontra : ∀ (e₁ e₂ : Fin n → ℕ),
      (∏ i : Fin n, (p i) ^ (e₁ i)) = (∏ i : Fin n, (p i) ^ (e₂ i)) →
      (∀ i, e₁ i = 0 ∨ e₂ i = 0) →
      ∀ i, e₁ i = 0 := by
    intro e₁ e₂ hprod hdisj i
    by_contra hne
    have hpos : 0 < e₁ i := Nat.pos_of_ne_zero hne
    have hdvd_lhs : p i ∣ ∏ j : Fin n, (p j) ^ (e₁ j) :=
      dvd_trans (dvd_pow_self (p i) hne)
        (Finset.dvd_prod_of_mem (fun j => (p j) ^ (e₁ j)) (Finset.mem_univ i))
    rw [hprod] at hdvd_lhs
    obtain ⟨j, _, hj⟩ := (hp i).prime.dvd_finsetProd_iff _ |>.mp hdvd_lhs
    have hbj_ne : e₂ j ≠ 0 := by
      intro h0
      rw [h0, pow_zero] at hj
      exact (hp i).not_dvd_one hj
    have hdvd_p : p i ∣ p j := (hp i).dvd_of_dvd_pow hj
    have hp_eq : p i = p j := ((hp j).eq_one_or_self_of_dvd _ hdvd_p).resolve_left (hp i).ne_one
    have hij : i = j := hinj hp_eq
    subst hij
    rcases hdisj i with h0 | h0
    · exact hne h0
    · exact hbj_ne h0
  have ha0 : ∀ i, a i = 0 := hcontra a b hprod_nat (fun i => by dsimp [a, b]; omega)
  have hb0 : ∀ i, b i = 0 := hcontra b a hprod_nat.symm (fun i => by dsimp [a, b]; omega)
  intro i
  have hm0 : m i = 0 := by
    have h1 := ha0 i
    have h2 := hb0 i
    dsimp [a, b] at h1 h2
    omega
  have hqD0 : (D : ℝ) * (q i : ℝ) = 0 := by
    rw [← hm_eq_qD i, hm0, Int.cast_zero]
  have hD_ne : (D : ℝ) ≠ 0 := by exact_mod_cast hD_pos.ne'
  have hq0_real : (q i : ℝ) = 0 := (mul_eq_zero.mp hqD0).resolve_left hD_ne
  exact_mod_cast hq0_real

/-! ## Theorem 3: Irrational Winding & Pairwise Disjoint Outward Rays in `ℂⁿ` -/

/-- Irrational angular step `α` never repeats a point on the unit circle across `ℤ`. -/
theorem irrational_winding_injective {α : ℝ} (hα : Irrational α) :
    Function.Injective (fun k : ℤ => Complex.exp (2 * Real.pi * Complex.I * ((k : ℤ) * α))) := by
  intro k₁ k₂ heq
  rw [Complex.exp_eq_exp_iff_exists_int] at heq
  obtain ⟨m, hm⟩ := heq
  have h2pi_ne : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
    refine mul_ne_zero (mul_ne_zero (by norm_num) ?_) Complex.I_ne_zero
    exact_mod_cast Real.pi_ne_zero
  have hlinC : (2 * Real.pi * Complex.I : ℂ) * (((k₁ - k₂ : ℤ) : ℝ) * α - (m : ℝ) : ℝ) = 0 := by
    push_cast
    linear_combination hm
  have hlin : (((k₁ - k₂ : ℤ) : ℝ) * α - (m : ℝ) : ℝ) = 0 := by
    have hC := (mul_eq_zero.mp hlinC).resolve_left h2pi_ne
    exact_mod_cast hC
  by_contra hne
  have hk_ne : (k₁ - k₂ : ℤ) ≠ 0 := sub_ne_zero.mpr hne
  have hk_real_ne : ((k₁ - k₂ : ℤ) : ℝ) ≠ 0 := by exact_mod_cast hk_ne
  let q : ℚ := (m : ℚ) / ((k₁ - k₂ : ℤ) : ℚ)
  have hα_rat : (q : ℝ) = α := by
    have hmul : ((k₁ - k₂ : ℤ) : ℝ) * α = (m : ℝ) := sub_eq_zero.mp hlin
    dsimp [q]
    push_cast
    rw [div_eq_iff (by push_cast at hk_real_ne; exact hk_real_ne)]
    push_cast at hmul
    linarith
  exact hα ⟨q, hα_rat⟩

/-- In `ℂⁿ`, outward forward rays from a positive radial envelope along pairwise distinct unit
directions are globally pairwise disjoint. -/
theorem complex_n_spiral_outward_rays_disjoint {n : ℕ}
    (u : ℤ → Fin n → ℂ) (R : ℤ → ℝ)
    (hu_unit : ∀ k, ∑ j : Fin n, ‖u k j‖ ^ 2 = 1)
    (hu_inj : Function.Injective u)
    (hR_pos : ∀ k, 0 < R k)
    {k₁ k₂ : ℤ} {s₁ s₂ : ℝ} (hs₁ : 0 ≤ s₁) (hs₂ : 0 ≤ s₂)
    (heq : (fun j : Fin n => ((R k₁ + s₁ : ℝ) : ℂ) * u k₁ j) =
           (fun j : Fin n => ((R k₂ + s₂ : ℝ) : ℂ) * u k₂ j)) :
    k₁ = k₂ ∧ s₁ = s₂ := by
  have hr₁_pos : 0 < R k₁ + s₁ := by linarith [hR_pos k₁]
  have hr₂_pos : 0 < R k₂ + s₂ := by linarith [hR_pos k₂]
  have hsq_eq : (R k₁ + s₁) ^ 2 = (R k₂ + s₂) ^ 2 := by
    have hsum : ∑ j : Fin n, ‖((R k₁ + s₁ : ℝ) : ℂ) * u k₁ j‖ ^ 2 =
                ∑ j : Fin n, ‖((R k₂ + s₂ : ℝ) : ℂ) * u k₂ j‖ ^ 2 := by
      congr 1; funext j; rw [congrFun heq j]
    have hlhs : ∀ (k : ℤ) (s : ℝ), 0 ≤ R k + s →
        ∑ j : Fin n, ‖((R k + s : ℝ) : ℂ) * u k j‖ ^ 2 = (R k + s) ^ 2 := by
      intro k s hnn
      calc ∑ j : Fin n, ‖((R k + s : ℝ) : ℂ) * u k j‖ ^ 2
          = ∑ j : Fin n, (R k + s) ^ 2 * ‖u k j‖ ^ 2 := by
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hnn, mul_pow]
        _ = (R k + s) ^ 2 * ∑ j : Fin n, ‖u k j‖ ^ 2 := (Finset.mul_sum _ _ _).symm
        _ = (R k + s) ^ 2 := by rw [hu_unit k, mul_one]
    rw [hlhs k₁ s₁ hr₁_pos.le, hlhs k₂ s₂ hr₂_pos.le] at hsum
    exact hsum
  have hr_eq : R k₁ + s₁ = R k₂ + s₂ := by nlinarith
  have hrC_ne : ((R k₁ + s₁ : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hr₁_pos.ne'
  have hu_eq : u k₁ = u k₂ := by
    funext j
    have hj := congrFun heq j
    rw [← hr_eq] at hj
    exact mul_left_cancel₀ hrC_ne hj
  have hk_eq : k₁ = k₂ := hu_inj hu_eq
  subst hk_eq
  exact ⟨rfl, by linarith⟩

/-! ## Theorem 4: Exact `Δt`-Evolution Krylov Bridge to Hodge–Riemann Residual Detection -/

/-- Exact binomial span equivalence between discrete `Δt`-period rays `{(1 + Δt A)^m z₀}`
and PDE jet derivatives `{(A^m) z₀}` for any nonzero step `Δt : ℚ`. -/
theorem stepOp_krylov_span_eq {V : Type*} [AddCommGroup V] [Module ℚ V]
    (A : Module.End ℚ V) (z₀ : V) {Δt : ℚ} (hΔt : Δt ≠ 0) (M : ℕ) :
    let stepOp : Module.End ℚ V := (1 : Module.End ℚ V) + Δt • A
    Submodule.span ℚ ((fun m : ℕ => (stepOp ^ m) z₀) '' Set.Iic M) =
    Submodule.span ℚ ((fun m : ℕ => (A ^ m) z₀) '' Set.Iic M) := by
  intro stepOp
  apply le_antisymm
  · refine Submodule.span_le.mpr ?_
    rintro _ ⟨m, hm, rfl⟩
    have hmM : m ≤ M := hm
    have hpow : stepOp ^ m =
        ∑ j ∈ Finset.range (m + 1), (m.choose j : ℚ) • (Δt ^ j) • (A ^ j) := by
      have hc : Commute (Δt • A) (1 : Module.End ℚ V) := Commute.one_right _
      have hbin := hc.add_pow m
      rw [show stepOp = Δt • A + 1 by dsimp [stepOp]; abel, hbin]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [one_pow, mul_one, smul_pow, ← nsmul_eq_mul', ← Nat.cast_smul_eq_nsmul ℚ]
    dsimp only
    rw [hpow, LinearMap.sum_apply]
    refine Submodule.sum_mem _ fun j hj => ?_
    have hjM : j ≤ M := le_trans (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)) hmM
    simp only [LinearMap.smul_apply]
    exact Submodule.smul_mem _ _ (Submodule.smul_mem _ _
      (Submodule.subset_span ⟨j, hjM, rfl⟩))
  · refine Submodule.span_le.mpr ?_
    rintro _ ⟨m, hm, rfl⟩
    have hmM : m ≤ M := hm
    have hA_eq : A = Δt⁻¹ • (stepOp - (1 : Module.End ℚ V)) := by
      dsimp [stepOp]
      rw [add_sub_cancel_left, smul_smul, inv_mul_cancel₀ hΔt, one_smul]
    have hpow : A ^ m = (Δt⁻¹) ^ m •
        ∑ j ∈ Finset.range (m + 1), (m.choose j : ℚ) • ((-1 : ℚ) ^ (m - j)) • (stepOp ^ j) := by
      have hsub : stepOp - (1 : Module.End ℚ V) = stepOp + (-1 : ℚ) • (1 : Module.End ℚ V) := by
        simp [sub_eq_add_neg]
      have hc : Commute stepOp ((-1 : ℚ) • (1 : Module.End ℚ V)) := by
        simp [Commute, SemiconjBy]
      rw [hA_eq, smul_pow, hsub, hc.add_pow m]
      congr 1
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [smul_pow, one_pow, mul_smul_comm, mul_one, ← nsmul_eq_mul', ← Nat.cast_smul_eq_nsmul ℚ]
    dsimp only
    rw [hpow, LinearMap.smul_apply, LinearMap.sum_apply]
    refine Submodule.smul_mem _ _ (Submodule.sum_mem _ fun j hj => ?_)
    have hjM : j ≤ M := le_trans (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)) hmM
    simp only [LinearMap.smul_apply]
    exact Submodule.smul_mem _ _ (Submodule.smul_mem _ _
      (Submodule.subset_span ⟨j, hjM, rfl⟩))

/-- **`Δt`-Evolution PDE Krylov Residual Bridge:**
If `A` and `P` preserve `Alg`, `P` is `B`-self-adjoint fixing residual `r ∈ S^{⊥_B}`,
and some jet derivative detects `r` (`B r ((A^k) z₀) ≠ 0`), then for ANY nonzero step `Δt : ℚ`,
some forward period ray `u_m = (1 + Δt A)^m z₀` (`m ≤ k`) satisfies
`B r (P u_m) = B r u_m ≠ 0` and strictly raises `finrank ℚ` of `S` inside `Alg`. -/
theorem pde_delta_time_krylov_residual_bridge {V : Type*}
    [AddCommGroup V] [Module ℚ V] [FiniteDimensional ℚ V]
    {B : V →ₗ[ℚ] V →ₗ[ℚ] ℚ} (Alg S : Submodule ℚ V) (hS_le : S ≤ Alg)
    (P A : Module.End ℚ V)
    (hP_alg : ∀ v ∈ Alg, P v ∈ Alg)
    (hA_alg : ∀ v ∈ Alg, A v ∈ Alg)
    (hP_sa : ∀ x y, B (P x) y = B x (P y))
    {r z₀ : V} {Δt : ℚ} {k : ℕ}
    (hΔt : Δt ≠ 0) (hz₀ : z₀ ∈ Alg)
    (hr_orth : ∀ s ∈ S, B r s = 0) (hr_fix : P r = r)
    (hjet : B r ((A ^ k) z₀) ≠ 0) :
    let stepOp : Module.End ℚ V := (1 : Module.End ℚ V) + Δt • A
    ∃ m ≤ k,
      let u_m := (stepOp ^ m) z₀
      P u_m ∈ Alg ∧
      B r (P u_m) = B r u_m ∧
      B r u_m ≠ 0 ∧
      S ⊔ Submodule.span ℚ {P u_m} ≤ Alg ∧
      Module.finrank ℚ ↥(S ⊔ Submodule.span ℚ {P u_m}) = Module.finrank ℚ ↥S + 1 := by
  intro stepOp
  have hstep_alg : ∀ m : ℕ, (stepOp ^ m) z₀ ∈ Alg := by
    intro m
    induction m with
    | zero => simpa using hz₀
    | succ m ih =>
      rw [pow_succ', Module.End.mul_apply]
      exact Alg.add_mem ih (Alg.smul_mem Δt (hA_alg _ ih))
  have hex : ∃ m ≤ k, B r ((stepOp ^ m) z₀) ≠ 0 := by
    by_contra hall
    push Not at hall
    have hker_le : Submodule.span ℚ ((fun m : ℕ => (stepOp ^ m) z₀) '' Set.Iic k) ≤
        LinearMap.ker (B r) := by
      refine Submodule.span_le.mpr ?_
      rintro _ ⟨m, hm, rfl⟩
      exact LinearMap.mem_ker.mpr (hall m hm)
    rw [stepOp_krylov_span_eq A z₀ hΔt k] at hker_le
    have hmem : (A ^ k) z₀ ∈ LinearMap.ker (B r) :=
      hker_le (Submodule.subset_span ⟨k, Set.mem_Iic.mpr le_rfl, rfl⟩)
    exact hjet (LinearMap.mem_ker.mp hmem)
  obtain ⟨m, hm, hpair⟩ := hex
  refine ⟨m, hm, ?_⟩
  dsimp only
  have hu_alg : (stepOp ^ m) z₀ ∈ Alg := hstep_alg m
  have hPu_alg : P ((stepOp ^ m) z₀) ∈ Alg := hP_alg _ hu_alg
  have hBz : B r (P ((stepOp ^ m) z₀)) = B r ((stepOp ^ m) z₀) := by
    rw [← hP_sa, hr_fix]
  have hnotS : P ((stepOp ^ m) z₀) ∉ S := by
    intro hmem
    exact hpair (hBz.symm.trans (hr_orth _ hmem))
  exact ⟨hPu_alg, hBz, hpair,
    sup_le hS_le (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hPu_alg)),
    Submodule.finrank_sup_span_singleton hnotS⟩

/-! ## Theorem 5: Invariant-Subspace Obstruction (`Aut(X) = {1}` Complete-Intersection Trap) -/

/-- If `z₀ ∈ S` and `A` preserves `S`, then NO discrete `Δt`-evolution ray `(1 + Δt A)^m z₀`
can ever leave `S` or detect any residual `r ∈ S^{⊥_B}`. -/
theorem pde_invariant_orthogonality_obstruction {V : Type*} [AddCommGroup V] [Module ℚ V]
    {B : V →ₗ[ℚ] V →ₗ[ℚ] ℚ} (S : Submodule ℚ V) (A : Module.End ℚ V)
    (hA_inv : ∀ s ∈ S, A s ∈ S) {r z₀ : V} (hz₀ : z₀ ∈ S)
    (hr_orth : ∀ s ∈ S, B r s = 0) (Δt : ℚ) (m : ℕ) :
    (((1 : Module.End ℚ V) + Δt • A) ^ m) z₀ ∈ S ∧
      B r ((((1 : Module.End ℚ V) + Δt • A) ^ m) z₀) = 0 := by
  have hmem : ∀ k : ℕ, (((1 : Module.End ℚ V) + Δt • A) ^ k) z₀ ∈ S := by
    intro k
    induction k with
    | zero => simpa using hz₀
    | succ k ih =>
      rw [pow_succ', Module.End.mul_apply]
      exact S.add_mem ih (S.smul_mem Δt (hA_inv _ ih))
  exact ⟨hmem m, hr_orth _ (hmem m)⟩

end ZetaSpiralRayPDEBridge

/-! ## Kernel Axiom Audit -/
#print axioms ZetaSpiralRayPDEBridge.transport_ray_pde_and_expanding_wave_nonintersection
#print axioms ZetaSpiralRayPDEBridge.prime_log_rat_linearIndependent
#print axioms ZetaSpiralRayPDEBridge.irrational_winding_injective
#print axioms ZetaSpiralRayPDEBridge.complex_n_spiral_outward_rays_disjoint
#print axioms ZetaSpiralRayPDEBridge.pde_delta_time_krylov_residual_bridge
#print axioms ZetaSpiralRayPDEBridge.pde_invariant_orthogonality_obstruction
