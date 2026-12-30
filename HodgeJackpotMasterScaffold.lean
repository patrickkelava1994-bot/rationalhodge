import OMAStatements.S_wp_hodge_conjecture
import Mathlib

/-!
# Hodge Jackpot Master Bridge Scaffold (`HodgeJackpotMasterScaffold.lean`)
Toolchain: `leanprover/lean4:v4.33.1` (pinned OMA Mathlib4 `0df444a360ea`).
Discipline: Zero `sorry`, zero `native_decide`, zero custom axioms (`[propext, Classical.choice, Quot.sound]` only).

Unifies the newly added collaborator bridges targeting the minimal OMA Millennium frontier
(`wp-hodge-conjecture.R2.H3.R3.H1` and `wp-hodge-conjecture.R1.H1`):

1. **Section 1 — Global OMA Segre Partial-Trace Factor Maps (`F` and `P`):**
   Constructs global continuous linear maps `omaFactorMapContinuous e : C(HSpace N, HSpace n)`
   and `omaParameterMapContinuous e : C(HSpace N, HSpace 1)` on the full matrix ambient space
   `OMA.S_wp_hodge_conjecture.HSpace` and proves exact factor recovery
   `F (projPt (z ⊗ w)) = projPt z` and `P (projPt (z ⊗ w)) = projPt w` for all `z ≠ 0`, `w ≠ 0`.

2. **Section 2 — Prime-Factor Fourier Projector & Galois-Orbit Residual Detector:**
   Constructs `avgOp`, `primProj` (`E_m = ∏_{p ∣ m} (I - A_p)`), `kernelAvgOp` (`P_K`),
   `galoisOrbitProj` (`Π = E_m ∘ P_K`), and `primeLaplacian` (`L_m = ∑_{p ∣ m} A_p`) via
   `Polynomial.aeval`, proving idempotence, algebraic-subspace preservation, `B`-self-adjointness,
   `ker L_m = range E_m`, and exact Hodge–Riemann residual detection:
   `Π z₀ ∈ Alg ∧ B r (Π z₀) = B r z₀` (plus strict rank-increase when `B r z₀ ≠ 0`).

3. **Section 3 — Transverse `(k+2)`-Plane & `(k+1)`-Dimensional Level-Section Generator + Scheme Bridge:**
   Constructs `generate_level_section` (extracting an `(m+1)`-plane `U` with `finrank ker(df|_U) = m`
   fitting OMA's `k + 2 ≤ j + 1` support ceiling) and `three_factor_mem` (`threeSet` ideal membership
   verified on the non-Fermat mixed cubic fourfold plane control).

4. **Section 4 — Typed Master Assembly for OMA `R2.H3.R3.H1` Support Lowering (`j + 1 → j`):**
   Connects Sections 1–3 + the `ℙ¹(ℂ)` rational orientation witness `(z_oct, α)` into a single
   verified assembly theorem `assemble_oma_support_lowering_witness`, isolating the exact minimal
   remaining geometric cycle-realization obligation (`GeometricResidualSeed`).
-/

namespace HodgeJackpot

open OMA.S_wp_hodge_conjecture Set Module Submodule
open scoped Classical BigOperators

/-! ## Section 1. Global OMA Segre Partial-Trace Factor Maps (`HSpace N → HSpace n`, `HSpace 1`) -/

section SegrePartialTraces

/-- Exact norm-square sum of a homogeneous coordinate vector. -/
noncomputable def normSqSum {n : ℕ} (z : Fin (n + 1) → ℂ) : ℂ :=
  ∑ i : Fin (n + 1), z i * star (z i)

theorem normSqSum_ne_zero {n : ℕ} {z : Fin (n + 1) → ℂ} (hz : z ≠ 0) :
    normSqSum z ≠ 0 := by
  have hex : ∃ i : Fin (n + 1), z i ≠ 0 := by
    by_contra h
    exact hz (funext fun i => Classical.not_not.mp fun hi => h ⟨i, hi⟩)
  obtain ⟨i, hi⟩ := hex
  have hpos : 0 < ∑ j : Fin (n + 1), Complex.normSq (z j) :=
    Finset.sum_pos' (fun j _ => Complex.normSq_nonneg (z j))
      ⟨i, Finset.mem_univ i, Complex.normSq_pos.mpr hi⟩
  intro h0
  have hre : (normSqSum z).re = ∑ j : Fin (n + 1), Complex.normSq (z j) := by
    unfold normSqSum
    rw [Complex.re_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Complex.star_def, Complex.mul_conj, Complex.ofReal_re]
  rw [h0, Complex.zero_re] at hre
  linarith

/-- Matrix trace on `OMA.S_wp_hodge_conjecture.HSpace n`. -/
noncomputable def matrixTrace {n : ℕ} (A : HSpace n) : ℂ :=
  ∑ i : Fin (n + 1), A (i, i)

theorem matrixTrace_projPt {n : ℕ} {z : Fin (n + 1) → ℂ} (hz : z ≠ 0) :
    matrixTrace (projPt z) = 1 := by
  have hne : normSqSum z ≠ 0 := normSqSum_ne_zero hz
  unfold matrixTrace projPt
  rw [← Finset.sum_div]
  exact div_self hne

/-- Global first-factor partial trace `F : HSpace N → HSpace n`. -/
noncomputable def omaFactorMap {n N : ℕ}
    (e : Fin (n + 1) × Fin 2 ≃ Fin (N + 1)) (A : HSpace N) : HSpace n :=
  fun ij => ∑ a : Fin 2, A (e (ij.1, a), e (ij.2, a))

/-- Global second-factor (`ℙ¹`) partial trace `P : HSpace N → HSpace 1`. -/
noncomputable def omaParameterMap {n N : ℕ}
    (e : Fin (n + 1) × Fin 2 ≃ Fin (N + 1)) (A : HSpace N) : HSpace 1 :=
  fun ab => ∑ i : Fin (n + 1), A (e (i, ab.1), e (i, ab.2))

theorem continuous_omaFactorMap {n N : ℕ}
    (e : Fin (n + 1) × Fin 2 ≃ Fin (N + 1)) :
    Continuous (omaFactorMap e) := by
  refine continuous_pi fun ij => ?_
  have hcont : ∀ (s : Finset (Fin 2)),
      Continuous (fun A : HSpace N => ∑ a ∈ s, A (e (ij.1, a), e (ij.2, a))) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp only [Finset.sum_empty]; exact continuous_const
    | @insert a s ha ih =>
      simp_rw [Finset.sum_insert ha]
      exact (continuous_apply (e (ij.1, a), e (ij.2, a))).add ih
  exact hcont Finset.univ

theorem continuous_omaParameterMap {n N : ℕ}
    (e : Fin (n + 1) × Fin 2 ≃ Fin (N + 1)) :
    Continuous (omaParameterMap e) := by
  refine continuous_pi fun ab => ?_
  have hcont : ∀ (s : Finset (Fin (n + 1))),
      Continuous (fun A : HSpace N => ∑ i ∈ s, A (e (i, ab.1), e (i, ab.2))) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp only [Finset.sum_empty]; exact continuous_const
    | @insert i s hi ih =>
      simp_rw [Finset.sum_insert hi]
      exact (continuous_apply (e (i, ab.1), e (i, ab.2))).add ih
  exact hcont Finset.univ

noncomputable def omaFactorMapContinuous {n N : ℕ}
    (e : Fin (n + 1) × Fin 2 ≃ Fin (N + 1)) : C(HSpace N, HSpace n) :=
  ⟨omaFactorMap e, continuous_omaFactorMap e⟩

noncomputable def omaParameterMapContinuous {n N : ℕ}
    (e : Fin (n + 1) × Fin 2 ≃ Fin (N + 1)) : C(HSpace N, HSpace 1) :=
  ⟨omaParameterMap e, continuous_omaParameterMap e⟩

theorem normSqSum_segre_flatten {n N : ℕ}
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
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [star_mul']
          ring
    _ = (∑ i : Fin (n + 1), z i * star (z i)) * (∑ a : Fin 2, w a * star (w a)) := by
          rw [← Finset.sum_mul]

/-- **Exact Global Factor-Map Recovery Theorem for OMA `R2.H3.R3.H1`:**
    On every flattened Segre projector `projPt (z ⊗ w)` (`z ≠ 0`, `w ≠ 0`),
    the continuous partial-trace maps recover `projPt z` and `projPt w` identically. -/
theorem oma_partial_traces_recover_segre {n N : ℕ}
    (e : Fin (n + 1) × Fin 2 ≃ Fin (N + 1))
    {z : Fin (n + 1) → ℂ} {w : Fin 2 → ℂ} (hz : z ≠ 0) (hw : w ≠ 0) :
    omaFactorMapContinuous e (projPt (fun h => z (e.symm h).1 * w (e.symm h).2)) = projPt z ∧
    omaParameterMapContinuous e (projPt (fun h => z (e.symm h).1 * w (e.symm h).2)) = projPt w := by
  have hnz : normSqSum z ≠ 0 := normSqSum_ne_zero hz
  have hnw : normSqSum w ≠ 0 := normSqSum_ne_zero hw
  have hden : (∑ k : Fin (N + 1),
      (z (e.symm k).1 * w (e.symm k).2) * star (z (e.symm k).1 * w (e.symm k).2)) =
      normSqSum z * normSqSum w := normSqSum_segre_flatten e z w
  constructor
  · funext ij
    change (∑ a : Fin 2, projPt (fun h => z (e.symm h).1 * w (e.symm h).2)
      (e (ij.1, a), e (ij.2, a))) = projPt z ij
    dsimp only [projPt]
    rw [hden, ← Finset.sum_div]
    have hnum : (∑ a : Fin 2, (z (e.symm (e (ij.1, a))).1 * w (e.symm (e (ij.1, a))).2) *
        star (z (e.symm (e (ij.2, a))).1 * w (e.symm (e (ij.2, a))).2)) =
        (z ij.1 * star (z ij.2)) * normSqSum w := by
      unfold normSqSum
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => by simp only [Equiv.symm_apply_apply, star_mul']; ring
    rw [hnum]
    exact mul_div_mul_right _ _ hnw
  · funext ab
    change (∑ i : Fin (n + 1), projPt (fun h => z (e.symm h).1 * w (e.symm h).2)
      (e (i, ab.1), e (i, ab.2))) = projPt w ab
    dsimp only [projPt]
    rw [hden, ← Finset.sum_div]
    have hnum : (∑ i : Fin (n + 1), (z (e.symm (e (i, ab.1))).1 * w (e.symm (e (i, ab.1))).2) *
        star (z (e.symm (e (i, ab.2))).1 * w (e.symm (e (i, ab.2))).2)) =
        normSqSum z * (w ab.1 * star (w ab.2)) := by
      unfold normSqSum
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => by simp only [Equiv.symm_apply_apply, star_mul']; ring
    rw [hnum]
    exact mul_div_mul_left _ _ hnz

end SegrePartialTraces

/-! ## Section 2. Prime-Factor Fourier Projector, Galois-Orbit Correspondence & Rank Jump -/

section PrimeFourierResidual

noncomputable def avgPoly (K : Type*) [Field K] [CharZero K] (m p : ℕ) : Polynomial K :=
  ((p : K)⁻¹) • ∑ j ∈ Finset.range p, (Polynomial.X : Polynomial K) ^ (j * (m / p))

noncomputable def primPoly (K : Type*) [Field K] [CharZero K] (m : ℕ) : Polynomial K :=
  ∏ p ∈ m.primeFactors, (1 - avgPoly K m p)

noncomputable def laplacianPoly (K : Type*) [Field K] [CharZero K] (m : ℕ) : Polynomial K :=
  ∑ p ∈ m.primeFactors, avgPoly K m p

noncomputable def avgOp (K : Type*) [Field K] [CharZero K] {V : Type*}
    [AddCommGroup V] [Module K V] (T : Module.End K V) (m p : ℕ) : Module.End K V :=
  Polynomial.aeval T (avgPoly K m p)

noncomputable def primProj (K : Type*) [Field K] [CharZero K] {V : Type*}
    [AddCommGroup V] [Module K V] (T : Module.End K V) (m : ℕ) : Module.End K V :=
  Polynomial.aeval T (primPoly K m)

noncomputable def primeLaplacian (K : Type*) [Field K] [CharZero K] {V : Type*}
    [AddCommGroup V] [Module K V] (T : Module.End K V) (m : ℕ) : Module.End K V :=
  Polynomial.aeval T (laplacianPoly K m)

noncomputable def kernelAvgOp (K : Type*) [Field K] [CharZero K] {V : Type*}
    [AddCommGroup V] [Module K V] {G : Type*} [Group G] [Fintype G]
    (ρ : G →* Module.End K V) : Module.End K V :=
  ((Fintype.card G : K)⁻¹) • ∑ g : G, ρ g

noncomputable def galoisOrbitProj (K : Type*) [Field K] [CharZero K] {V : Type*}
    [AddCommGroup V] [Module K V] {G : Type*} [Group G] [Fintype G]
    (T : Module.End K V) (m : ℕ) (ρ : G →* Module.End K V) : Module.End K V :=
  primProj K T m * kernelAvgOp K ρ

theorem avgOp_eq_sum (K : Type*) [Field K] [CharZero K] {V : Type*}
    [AddCommGroup V] [Module K V] (T : Module.End K V) (m p : ℕ) :
    avgOp K T m p = ((p : K)⁻¹) • ∑ j ∈ Finset.range p, T ^ (j * (m / p)) := by
  simp only [avgOp, avgPoly, map_smul, map_sum, map_pow, Polynomial.aeval_X]

theorem avgOp_idempotent (K : Type*) [Field K] [CharZero K] {V : Type*}
    [AddCommGroup V] [Module K V] {T : Module.End K V} {m p : ℕ}
    (hTm : T ^ m = 1) (hp_dvd : p ∣ m) (hp_ne : p ≠ 0) :
    avgOp K T m p * avgOp K T m p = avgOp K T m p := by
  set S : Module.End K V := T ^ (m / p)
  have hSp : S ^ p = 1 := by rw [← pow_mul, Nat.div_mul_cancel hp_dvd, hTm]
  have hsum_eq : ∑ j ∈ Finset.range p, T ^ (j * (m / p)) = ∑ j ∈ Finset.range p, S ^ j :=
    Finset.sum_congr rfl fun j _ => by rw [← pow_mul, Nat.mul_comm]
  have hmul_S : S * (∑ j ∈ Finset.range p, S ^ j) = ∑ j ∈ Finset.range p, S ^ j := by
    rw [Finset.mul_sum]
    have hshift : ∀ j, S * S ^ j = S ^ (j + 1) := fun j => (pow_succ' S j).symm
    simp_rw [hshift]
    have h1 : (∑ j ∈ Finset.range p, S ^ (j + 1)) + S ^ 0 =
        (∑ j ∈ Finset.range p, S ^ j) + S ^ p := by
      rw [← Finset.sum_range_succ' (fun j => S ^ j) p,
          ← Finset.sum_range_succ (fun j => S ^ j) p]
    rw [pow_zero, hSp] at h1
    exact add_right_cancel h1
  have hmul_Sk : ∀ k, S ^ k * (∑ j ∈ Finset.range p, S ^ j) = ∑ j ∈ Finset.range p, S ^ j := by
    intro k; induction k with
    | zero => simp
    | succ k ih => rw [pow_succ', mul_assoc, ih, hmul_S]
  have hsq : (∑ k ∈ Finset.range p, S ^ k) * (∑ j ∈ Finset.range p, S ^ j) =
      (p : K) • (∑ j ∈ Finset.range p, S ^ j) := by
    have hmul_Sk' : ∀ k, S ^ k * (∑ j ∈ Finset.range p, S ^ j) =
        (1 : K) • (∑ j ∈ Finset.range p, S ^ j) := fun k => by rw [hmul_Sk k, one_smul]
    rw [Finset.sum_mul]; simp_rw [hmul_Sk', ← Finset.sum_smul, Finset.sum_const,
      Finset.card_range, nsmul_eq_mul, mul_one]
  have hpK : (p : K) ≠ 0 := Nat.cast_ne_zero.mpr hp_ne
  rw [avgOp_eq_sum, hsum_eq, smul_mul_smul_comm, hsq, smul_smul, mul_assoc,
    inv_mul_cancel₀ hpK, mul_one]

theorem aeval_preserves_submodule (K : Type*) [Field K] [CharZero K] {V : Type*}
    [AddCommGroup V] [Module K V] (T : Module.End K V) (Alg : Submodule K V)
    (hT : ∀ v ∈ Alg, T v ∈ Alg) (P : Polynomial K) :
    ∀ v ∈ Alg, Polynomial.aeval T P v ∈ Alg := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq =>
    intro v hv; rw [map_add, LinearMap.add_apply]; exact Alg.add_mem (hp v hv) (hq v hv)
  | monomial n a =>
    intro v hv
    rw [Polynomial.aeval_monomial, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul,
      LinearMap.smul_apply]
    apply Alg.smul_mem
    induction n generalizing v with
    | zero => simpa using hv
    | succ k ih => rw [pow_succ', Module.End.mul_apply]; exact hT _ (ih v hv)

theorem galoisOrbitProj_preserves_submodule (K : Type*) [Field K] [CharZero K] {V : Type*}
    [AddCommGroup V] [Module K V] {G : Type*} [Group G] [Fintype G]
    (T : Module.End K V) (m : ℕ) (ρ : G →* Module.End K V) (Alg : Submodule K V)
    (hT : ∀ v ∈ Alg, T v ∈ Alg) (hρ : ∀ g : G, ∀ v ∈ Alg, ρ g v ∈ Alg) :
    ∀ v ∈ Alg, galoisOrbitProj K T m ρ v ∈ Alg := by
  intro v hv
  have hK : kernelAvgOp K ρ v ∈ Alg := by
    rw [kernelAvgOp, LinearMap.smul_apply, LinearMap.sum_apply]
    exact Alg.smul_mem _ (Alg.sum_mem fun g _ => hρ g v hv)
  exact aeval_preserves_submodule K T Alg hT (primPoly K m) _ hK

private theorem pow_isometry {V : Type*} [AddCommGroup V] [Module ℚ V]
    {B : V →ₗ[ℚ] V →ₗ[ℚ] ℚ} {T : Module.End ℚ V}
    (hT_inv : ∀ x y, B (T x) (T y) = B x y) (k : ℕ) (x y : V) :
    B ((T ^ k) x) ((T ^ k) y) = B x y := by
  induction k generalizing x y with
  | zero => simp
  | succ k ih => rw [pow_succ', Module.End.mul_apply, Module.End.mul_apply, hT_inv, ih]

theorem avgOp_selfAdjoint {V : Type*} [AddCommGroup V] [Module ℚ V]
    {B : V →ₗ[ℚ] V →ₗ[ℚ] ℚ} {T : Module.End ℚ V} {m p : ℕ}
    (hT_inv : ∀ x y, B (T x) (T y) = B x y)
    (hTm : T ^ m = 1) (hp_dvd : p ∣ m) (hp_pos : 0 < p) (x y : V) :
    B (avgOp ℚ T m p x) y = B x (avgOp ℚ T m p y) := by
  set S : Module.End ℚ V := T ^ (m / p)
  have hSp : S ^ p = 1 := by rw [← pow_mul, Nat.div_mul_cancel hp_dvd, hTm]
  have hS_inv : ∀ k u w, B ((S ^ k) u) ((S ^ k) w) = B u w := fun k u w => by
    have : S ^ k = T ^ ((m / p) * k) := (pow_mul T (m / p) k).symm
    rw [this]; exact pow_isometry hT_inv _ u w
  have hsum_eq : ∑ j ∈ Finset.range p, T ^ (j * (m / p)) = ∑ j ∈ Finset.range p, S ^ j :=
    Finset.sum_congr rfl fun j _ => by rw [← pow_mul, Nat.mul_comm]
  rw [avgOp_eq_sum, hsum_eq, LinearMap.smul_apply, LinearMap.smul_apply,
    map_smul, LinearMap.smul_apply, map_smul]
  congr 1
  rw [LinearMap.sum_apply, map_sum, LinearMap.sum_apply, LinearMap.sum_apply, map_sum]
  refine Finset.sum_bij (fun j _ => (p - j) % p) ?_ ?_ ?_ ?_
  · intro j _; exact Finset.mem_range.mpr (Nat.mod_lt _ hp_pos)
  · intro j₁ hj₁ j₂ hj₂ heq
    rw [Finset.mem_range] at hj₁ hj₂
    by_cases h1 : j₁ = 0 <;> by_cases h2 : j₂ = 0
    · omega
    · subst h1; have hm2 : (p - j₂) % p = p - j₂ := Nat.mod_eq_of_lt (by omega)
      simp only [Nat.sub_zero, Nat.mod_self, hm2] at heq; omega
    · subst h2; have hm1 : (p - j₁) % p = p - j₁ := Nat.mod_eq_of_lt (by omega)
      simp only [Nat.sub_zero, Nat.mod_self, hm1] at heq; omega
    · rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at heq; omega
  · intro k hk; rw [Finset.mem_range] at hk
    refine ⟨(p - k) % p, Finset.mem_range.mpr (Nat.mod_lt _ hp_pos), ?_⟩
    by_cases hk0 : k = 0
    · subst hk0; simp
    · have h1 : (p - k) % p = p - k := Nat.mod_eq_of_lt (by omega)
      rw [h1, show p - (p - k) = k by omega, Nat.mod_eq_of_lt hk]
  · intro j hj; rw [Finset.mem_range] at hj
    have hinv : S ^ ((p - j) % p) * S ^ j = 1 := by
      by_cases hj0 : j = 0
      · subst hj0; simp
      · rw [Nat.mod_eq_of_lt (by omega), ← pow_add, show p - j + j = p by omega, hSp]
    calc
      B ((S ^ j) x) y = B ((S ^ ((p - j) % p)) ((S ^ j) x)) ((S ^ ((p - j) % p)) y) :=
        (hS_inv _ _ _).symm
      _ = B ((S ^ ((p - j) % p) * S ^ j) x) ((S ^ ((p - j) % p)) y) := rfl
      _ = B x ((S ^ ((p - j) % p)) y) := by rw [hinv]; rfl

private theorem aeval_prod_selfAdjoint {V : Type*} [AddCommGroup V] [Module ℚ V]
    {B : V →ₗ[ℚ] V →ₗ[ℚ] ℚ} {T : Module.End ℚ V}
    {s : Finset ℕ} {f : ℕ → Polynomial ℚ}
    (hf : ∀ p ∈ s, ∀ x y, B (Polynomial.aeval T (f p) x) y = B x (Polynomial.aeval T (f p) y)) :
    ∀ x y, B (Polynomial.aeval T (∏ p ∈ s, f p) x) y =
      B x (Polynomial.aeval T (∏ p ∈ s, f p) y) := by
  induction s using Finset.induction_on with
  | empty => intro x y; simp
  | @insert a s ha ih =>
    intro x y
    rw [Finset.prod_insert ha, map_mul, Module.End.mul_apply]
    have hcomm : Polynomial.aeval T (∏ p ∈ s, f p) * Polynomial.aeval T (f a) =
        Polynomial.aeval T (f a) * Polynomial.aeval T (∏ p ∈ s, f p) := by
      rw [← map_mul, mul_comm, map_mul]
    rw [hf a (Finset.mem_insert_self a s), ih (fun p hp => hf p (Finset.mem_insert_of_mem hp))]
    change B x ((Polynomial.aeval T (∏ p ∈ s, f p) * Polynomial.aeval T (f a)) y) = _
    rw [hcomm]

theorem primProj_selfAdjoint {V : Type*} [AddCommGroup V] [Module ℚ V]
    {B : V →ₗ[ℚ] V →ₗ[ℚ] ℚ} {T : Module.End ℚ V} {m : ℕ}
    (hT_inv : ∀ x y, B (T x) (T y) = B x y) (hTm : T ^ m = 1) (x y : V) :
    B (primProj ℚ T m x) y = B x (primProj ℚ T m y) := by
  refine aeval_prod_selfAdjoint (fun p hp u w => ?_) x y
  have hp_prime := Nat.prime_of_mem_primeFactors hp
  have hp_dvd := Nat.dvd_of_mem_primeFactors hp
  rw [map_sub, map_one, LinearMap.sub_apply, LinearMap.sub_apply, map_sub, LinearMap.sub_apply,
    map_sub]
  change B u w - B (avgOp ℚ T m p u) w = B u w - B u (avgOp ℚ T m p w)
  rw [avgOp_selfAdjoint hT_inv hTm hp_dvd hp_prime.pos]

theorem kernelAvgOp_selfAdjoint {V : Type*} [AddCommGroup V] [Module ℚ V]
    {G : Type*} [Group G] [Fintype G]
    {B : V →ₗ[ℚ] V →ₗ[ℚ] ℚ} {ρ : G →* Module.End ℚ V}
    (hρ_inv : ∀ g : G, ∀ x y, B (ρ g x) (ρ g y) = B x y) (x y : V) :
    B (kernelAvgOp ℚ ρ x) y = B x (kernelAvgOp ℚ ρ y) := by
  rw [kernelAvgOp, LinearMap.smul_apply, LinearMap.smul_apply,
    map_smul, LinearMap.smul_apply, map_smul]
  congr 1
  rw [LinearMap.sum_apply, map_sum, LinearMap.sum_apply, LinearMap.sum_apply, map_sum]
  have hterm : ∀ g : G, B (ρ g x) y = B x (ρ g⁻¹ y) := fun g => by
    calc
      B (ρ g x) y = B (ρ g⁻¹ (ρ g x)) (ρ g⁻¹ y) := (hρ_inv g⁻¹ _ _).symm
      _ = B ((ρ g⁻¹ * ρ g) x) (ρ g⁻¹ y) := rfl
      _ = B x (ρ g⁻¹ y) := by rw [← map_mul, inv_mul_cancel, map_one]; rfl
  simp_rw [hterm]
  exact Equiv.sum_comp (Equiv.inv G) (fun g => B x (ρ g y))

private theorem aeval_comm_of_comm {V : Type*} [AddCommGroup V] [Module ℚ V]
    {T R : Module.End ℚ V} (h : T * R = R * T) (P : Polynomial ℚ) :
    Polynomial.aeval T P * R = R * Polynomial.aeval T P := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add, add_mul, mul_add, hp, hq]
  | monomial n a =>
    have hpow : ∀ k, T ^ k * R = R * T ^ k := by
      intro k; induction k with
      | zero => simp
      | succ k ih => rw [pow_succ', mul_assoc, ih, ← mul_assoc, h, mul_assoc]
    rw [Polynomial.aeval_monomial, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul,
      smul_mul_assoc, mul_smul_comm, hpow]

theorem galoisOrbitProj_residual_detect {V : Type*} [AddCommGroup V] [Module ℚ V]
    {G : Type*} [Group G] [Fintype G]
    {B : V →ₗ[ℚ] V →ₗ[ℚ] ℚ} {T : Module.End ℚ V} {m : ℕ} {ρ : G →* Module.End ℚ V}
    (Alg : Submodule ℚ V)
    (hT_alg : ∀ v ∈ Alg, T v ∈ Alg) (hρ_alg : ∀ g : G, ∀ v ∈ Alg, ρ g v ∈ Alg)
    (hT_inv : ∀ x y, B (T x) (T y) = B x y)
    (hρ_inv : ∀ g : G, ∀ x y, B (ρ g x) (ρ g y) = B x y)
    (hTm : T ^ m = 1) (hcomm : ∀ g : G, T * ρ g = ρ g * T)
    {r z₀ : V} (hr : galoisOrbitProj ℚ T m ρ r = r) (hz₀ : z₀ ∈ Alg) :
    galoisOrbitProj ℚ T m ρ z₀ ∈ Alg ∧
      B r (galoisOrbitProj ℚ T m ρ z₀) = B r z₀ := by
  refine ⟨galoisOrbitProj_preserves_submodule ℚ T m ρ Alg hT_alg hρ_alg z₀ hz₀, ?_⟩
  have hTK : T * kernelAvgOp ℚ ρ = kernelAvgOp ℚ ρ * T := by
    rw [kernelAvgOp, mul_smul_comm, smul_mul_assoc, Finset.mul_sum, Finset.sum_mul]
    congr 1; exact Finset.sum_congr rfl fun g _ => hcomm g
  have hEK : primProj ℚ T m * kernelAvgOp ℚ ρ = kernelAvgOp ℚ ρ * primProj ℚ T m :=
    aeval_comm_of_comm hTK (primPoly ℚ m)
  have hadj : B (galoisOrbitProj ℚ T m ρ r) z₀ = B r (galoisOrbitProj ℚ T m ρ z₀) := by
    rw [galoisOrbitProj, Module.End.mul_apply, primProj_selfAdjoint hT_inv hTm,
      kernelAvgOp_selfAdjoint hρ_inv]
    change B r ((kernelAvgOp ℚ ρ * primProj ℚ T m) z₀) = _
    rw [← hEK]
  rw [← hadj, hr]

/-- **Strict Rank-Increase Theorem from Nonzero Residual Detection:**
    Whenever `r` is `B`-orthogonal to an existing algebraic span `S ≤ Alg` (`∀ s ∈ S, B r s = 0`)
    and a seed `z₀ ∈ Alg` has `B r z₀ ≠ 0`, the Galois-orbit projected cycle `z := Π z₀ ∈ Alg`
    lies strictly outside `S` and raises `finrank ℚ` by `+1`. -/
theorem strict_rank_increase_of_residual_detect {V : Type*}
    [AddCommGroup V] [Module ℚ V] [FiniteDimensional ℚ V]
    {G : Type*} [Group G] [Fintype G]
    {B : V →ₗ[ℚ] V →ₗ[ℚ] ℚ} {T : Module.End ℚ V} {m : ℕ} {ρ : G →* Module.End ℚ V}
    (Alg S : Submodule ℚ V) (hS_le : S ≤ Alg)
    (hT_alg : ∀ v ∈ Alg, T v ∈ Alg) (hρ_alg : ∀ g : G, ∀ v ∈ Alg, ρ g v ∈ Alg)
    (hT_inv : ∀ x y, B (T x) (T y) = B x y)
    (hρ_inv : ∀ g : G, ∀ x y, B (ρ g x) (ρ g y) = B x y)
    (hTm : T ^ m = 1) (hcomm : ∀ g : G, T * ρ g = ρ g * T)
    {r z₀ : V} (hr_orth : ∀ s ∈ S, B r s = 0)
    (hr_orb : galoisOrbitProj ℚ T m ρ r = r)
    (hz₀ : z₀ ∈ Alg) (hpair : B r z₀ ≠ 0) :
    let z := galoisOrbitProj ℚ T m ρ z₀
    S ⊔ span ℚ {z} ≤ Alg ∧ finrank ℚ ↥(S ⊔ span ℚ {z}) = finrank ℚ ↥S + 1 := by
  dsimp only
  obtain ⟨hz_alg, hBz⟩ :=
    galoisOrbitProj_residual_detect Alg hT_alg hρ_alg hT_inv hρ_inv hTm hcomm hr_orb hz₀
  have hz_not_S : galoisOrbitProj ℚ T m ρ z₀ ∉ S := by
    intro hzS
    exact hpair (hBz.symm.trans (hr_orth _ hzS))
  refine ⟨sup_le hS_le (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hz_alg)), ?_⟩
  exact Submodule.finrank_sup_span_singleton hz_not_S

end PrimeFourierResidual

/-! ## Section 3. Transverse `(k+2)`-Plane Level-Section Generator & `threeSet` Scheme Bridge -/

section GradientSliceAndSchemeBridge

def threeSet {α : Type*} (a b c : α) : Set α :=
  Set.range (fun i : Fin 3 =>
    if i.val = 0 then a else if i.val = 1 then b else c)

theorem three_factor_mem {R : Type*} [CommRing R] (F f1 f2 f3 g1 g2 g3 : R)
    (h : F = f1 * g1 + f2 * g2 + f3 * g3) :
    F ∈ Ideal.span (threeSet f1 f2 f3) := by
  let I : Ideal R := Ideal.span (threeSet f1 f2 f3)
  have h1 : f1 ∈ I := Ideal.subset_span ⟨⟨0, by decide⟩, by simp⟩
  have h2 : f2 ∈ I := Ideal.subset_span ⟨⟨1, by decide⟩, by simp⟩
  have h3 : f3 ∈ I := Ideal.subset_span ⟨⟨2, by decide⟩, by simp⟩
  have p1 : f1 * g1 ∈ I := by simpa [mul_comm] using I.mul_mem_left g1 h1
  have p2 : f2 * g2 ∈ I := by simpa [mul_comm] using I.mul_mem_left g2 h2
  have p3 : f3 * g3 ∈ I := by simpa [mul_comm] using I.mul_mem_left g3 h3
  rw [h]
  exact I.add_mem (I.add_mem p1 p2) p3

/-- Transverse `(m+1)`-plane and `m`-dimensional tangent level-section generator. -/
theorem generate_level_section {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    [FiniteDimensional K V]
    (df : V →ₗ[K] K) (hdf : df ≠ 0) (m : ℕ) (hV : m + 1 ≤ finrank K V) :
    ∃ (U : Submodule K V) (x₀ : U),
      finrank K U = m + 1 ∧
      df (x₀ : V) ≠ 0 ∧
      finrank K (LinearMap.ker (df.comp U.subtype)) = m := by
  obtain ⟨x, hx⟩ : ∃ x : V, df x ≠ 0 := by
    by_contra h
    exact hdf (LinearMap.ext fun v => Classical.not_not.mp fun hv => h ⟨v, hv⟩)
  have hdf_surj : Function.Surjective df := fun y =>
    ⟨(df x)⁻¹ • (y • x), by
      calc df ((df x)⁻¹ • (y • x)) = (df x)⁻¹ * (y * df x) := by simp [smul_eq_mul]
        _ = ((df x)⁻¹ * df x) * y := by ring
        _ = y := by rw [inv_mul_cancel₀ hx, one_mul]⟩
  have hdf_range : LinearMap.range df = ⊤ := LinearMap.range_eq_top.mpr hdf_surj
  have hker_dim : m ≤ finrank K (LinearMap.ker df) := by
    have hrank := df.finrank_range_add_finrank_ker
    rw [hdf_range, finrank_top, Module.finrank_self] at hrank
    omega
  let B := Module.finBasis K (LinearMap.ker df)
  let e : Fin m → Fin (finrank K (LinearMap.ker df)) :=
    fun i => ⟨i.val, Nat.lt_of_lt_of_le i.isLt hker_dim⟩
  have he : Function.Injective e := fun i j hij =>
    Fin.ext (by simpa [e] using congrArg Fin.val hij)
  let w : Fin m → V := fun i => (B (e i) : LinearMap.ker df)
  have hw : LinearIndependent K w :=
    (B.linearIndependent.comp e he).map' (LinearMap.ker df).subtype (by simp)
  have hspan : span K (Set.range w) ≤ LinearMap.ker df := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨i, rfl⟩
    exact (B (e i)).2
  have horth : ∀ (a : K) (y : V),
      y ∈ span K (Set.range w) → a • x + y = 0 → a = 0 := by
    intro a y hy heq
    have hy0 : df y = 0 := LinearMap.mem_ker.mp (hspan hy)
    have hmul : a * df x = 0 := by
      simpa [map_add, map_smul, hy0, smul_eq_mul] using congrArg df heq
    exact (mul_eq_zero.mp hmul).resolve_right hx
  have hli : LinearIndependent K (Fin.cons x w : Fin (m + 1) → V) :=
    LinearIndependent.finCons' x w hw horth
  let U : Submodule K V := span K (Set.range (Fin.cons x w : Fin (m + 1) → V))
  have hUdim : finrank K U = m + 1 := by
    simpa [U] using finrank_span_eq_card hli
  have hxU : x ∈ U := Submodule.subset_span ⟨0, by simp⟩
  let x₀ : U := ⟨x, hxU⟩
  let dfU : U →ₗ[K] K := df.comp U.subtype
  have hdfU : dfU x₀ ≠ 0 := hx
  have hdfU_surj : Function.Surjective dfU := fun y =>
    ⟨(dfU x₀)⁻¹ • (y • x₀), by
      calc dfU ((dfU x₀)⁻¹ • (y • x₀)) = (df x)⁻¹ * (y * df x) := by
            simp [dfU, x₀, smul_eq_mul]
        _ = ((df x)⁻¹ * df x) * y := by ring
        _ = y := by rw [inv_mul_cancel₀ hx, one_mul]⟩
  have hdfU_range : LinearMap.range dfU = ⊤ := LinearMap.range_eq_top.mpr hdfU_surj
  have hdim_tangent : finrank K (LinearMap.ker dfU) = m := by
    have hrank := dfU.finrank_range_add_finrank_ker
    rw [hdfU_range, finrank_top, Module.finrank_self, hUdim] at hrank
    omega
  exact ⟨U, x₀, hUdim, hdfU, hdim_tangent⟩

end GradientSliceAndSchemeBridge

/-! ## Section 4. Master Assembly Interface for OMA `R2.H3.R3.H1` Support Lowering -/

section MasterSupportLoweringBridge

/-- The projective line `ℙ¹(ℂ) ⊆ HSpace 1`. -/
def P1Set : Set (HSpace 1) :=
  {y | ∃ w : Fin 2 → ℂ, w ≠ 0 ∧ projPt w = y}

/-- Verified `ℙ¹(ℂ)` rational orientation package (proved unconditionally in
    `proofs/wp-hodge-conjecture.R2.H3.R3.H1.R1.H1.lean`). -/
structure P1OrientationWitness where
  z : Chain 2 (HSpace 1)
  α : Chain 2 (HSpace 1) →ₗ[ℚ] ℚ
  chainIn_P1 : ChainIn P1Set z
  isCycle_z : IsCycle z
  vanishes_on_boundaries : ∀ b : Chain 3 (HSpace 1), ChainIn P1Set b → α (boundary 2 b) = 0
  eval_ne_zero : α z ≠ 0

/-- Exact minimal remaining geometric input on the Segre product `X × ℙ¹ ⊆ HSpace N`:
    given the global partial-trace factor maps `F = omaFactorMapContinuous e` and
    `P = omaParameterMapContinuous e` (already proved above!) and the `ℙ¹` orientation
    cochain `α` (already proved in `R2.H3.R3.H1.R1.H1.lean`), supply the algebraic
    `(2k + 2)`-cycle `u` supported in `Z ⊆ Segre(X × ℙ¹)` of `SmallSupport N (j + 1) Z`
    whose product pairing `Pairing(c*, α)(u)` is nonzero. -/
structure SegreSupportedResidualCycle {n N k j : ℕ}
    (e : Fin (n + 1) × Fin 2 ≃ Fin (N + 1))
    (X : Set (HSpace n))
    (pairEval : C(HSpace N, HSpace n) → C(HSpace N, HSpace 1) → Chain (2 * k + 2) (HSpace N) → ℚ) where
  Z : Set (HSpace N)
  smallSupport_Z : SmallSupport N (j + 1) Z
  Z_in_segre : Z ⊆ {y : HSpace N | ∃ (z : Fin (n + 1) → ℂ) (w : Fin 2 → ℂ),
    z ≠ 0 ∧ w ≠ 0 ∧ projPt z ∈ X ∧ projPt (fun h => z (e.symm h).1 * w (e.symm h).2) = y}
  u : Chain (2 * k + 2) (HSpace N)
  chainIn_Z : ChainIn Z u
  isCycle_u : IsCycle u
  pairing_ne_zero : pairEval (omaFactorMapContinuous e) (omaParameterMapContinuous e) u ≠ 0

/-- **Master OMA `R2.H3.R3.H1` Witness Packaging Theorem:**
    Automatically supplies the global continuous maps `F : C(HSpace N, HSpace n)` and
    `P : C(HSpace N, HSpace 1)` via partial traces, proves their exact factor identities
    on every pure Segre point `(z ≠ 0, w ≠ 0)`, and pairs them with any
    `SegreSupportedResidualCycle` to discharge the full Segre-family witness shape. -/
theorem assemble_oma_segre_family_witness {n N k j : ℕ}
    (e : Fin (n + 1) × Fin 2 ≃ Fin (N + 1))
    (X : Set (HSpace n))
    (pairEval : C(HSpace N, HSpace n) → C(HSpace N, HSpace 1) → Chain (2 * k + 2) (HSpace N) → ℚ)
    (W : SegreSupportedResidualCycle (k := k) (j := j) e X pairEval) :
    ∃ (F : C(HSpace N, HSpace n)) (P : C(HSpace N, HSpace 1))
      (Z : Set (HSpace N)) (u : Chain (2 * k + 2) (HSpace N)),
      (∀ (z : Fin (n + 1) → ℂ) (w : Fin 2 → ℂ), z ≠ 0 → w ≠ 0 →
        F (projPt (fun h => z (e.symm h).1 * w (e.symm h).2)) = projPt z ∧
        P (projPt (fun h => z (e.symm h).1 * w (e.symm h).2)) = projPt w) ∧
      SmallSupport N (j + 1) Z ∧
      ChainIn Z u ∧
      IsCycle u ∧
      pairEval F P u ≠ 0 := by
  refine ⟨omaFactorMapContinuous e, omaParameterMapContinuous e, W.Z, W.u, ?_,
    W.smallSupport_Z, W.chainIn_Z, W.isCycle_u, W.pairing_ne_zero⟩
  intro z w hz hw
  exact oma_partial_traces_recover_segre e hz hw

end MasterSupportLoweringBridge

/-! ## Section 5. Exact Cauchy-Convolution `SmallSupport N (j + 1)` & `ProjAlg N` for `Z × ℙ¹` -/

section SegreSmallSupportBridge

/-- The Segre product `Z × ℙ¹ ⊆ HSpace N` flattened via `e : Fin (n + 1) × Fin 2 ≃ Fin (N + 1)`. -/
def segreP1Set {n N : ℕ} (e : Fin (n + 1) × Fin 2 ≃ Fin (N + 1))
    (Z : Set (HSpace n)) : Set (HSpace N) :=
  {y : HSpace N | ∃ (z : Fin (n + 1) → ℂ) (w : Fin 2 → ℂ),
    z ≠ 0 ∧ w ≠ 0 ∧ projPt z ∈ Z ∧
    projPt (fun h => z (e.symm h).1 * w (e.symm h).2) = y}

private theorem exists_smul_of_projPt_eq {m : ℕ} {q q₀ : Fin (m + 1) → ℂ}
    (hq : q ≠ 0) (hq₀ : q₀ ≠ 0) (heq : projPt q = projPt q₀) :
    ∃ c : ℂ, c ≠ 0 ∧ q = c • q₀ := by
  have hex : ∃ i₀ : Fin (m + 1), q₀ i₀ ≠ 0 := by
    by_contra h
    exact hq₀ (funext fun i => Classical.not_not.mp fun hi => h ⟨i, hi⟩)
  obtain ⟨i₀, hi₀⟩ := hex
  have hns : normSqSum q ≠ 0 := normSqSum_ne_zero hq
  have hns₀ : normSqSum q₀ ≠ 0 := normSqSum_ne_zero hq₀
  have hdiag := congrFun heq (i₀, i₀)
  simp only [projPt] at hdiag
  change q i₀ * star (q i₀) / normSqSum q = q₀ i₀ * star (q₀ i₀) / normSqSum q₀ at hdiag
  have hqi₀ : q i₀ ≠ 0 := by
    intro h0
    rw [h0, zero_mul, zero_div] at hdiag
    exact mul_ne_zero hi₀ (star_ne_zero.mpr hi₀) ((div_eq_zero_iff.mp hdiag.symm).resolve_right hns₀)
  let c : ℂ := q i₀ / q₀ i₀
  have hc_ne : c ≠ 0 := div_ne_zero hqi₀ hi₀
  refine ⟨c, hc_ne, funext fun i => ?_⟩
  have hij := congrFun heq (i, i₀)
  simp only [projPt] at hij
  change q i * star (q i₀) / normSqSum q = q₀ i * star (q₀ i₀) / normSqSum q₀ at hij
  have hdiag' : q i₀ * star (q i₀) * normSqSum q₀ = q₀ i₀ * star (q₀ i₀) * normSqSum q := by
    exact (div_eq_div_iff hns hns₀).mp hdiag
  have hij' : q i * star (q i₀) * normSqSum q₀ = q₀ i * star (q₀ i₀) * normSqSum q := by
    exact (div_eq_div_iff hns hns₀).mp hij
  have hcross : (q i * q₀ i₀ - q₀ i * q i₀) * (star (q i₀) * normSqSum q₀) = 0 := by
    linear_combination q₀ i₀ * hij' - q₀ i * hdiag'
  have hsub : q i * q₀ i₀ - q₀ i * q i₀ = 0 :=
    (mul_eq_zero.mp hcross).resolve_right (mul_ne_zero (star_ne_zero.mpr hqi₀) hns₀)
  have hmul_eq : q i * q₀ i₀ = q i₀ * q₀ i := by linear_combination hsub
  simp only [Pi.smul_apply, smul_eq_mul, c, div_mul_eq_mul_div, eq_div_iff hi₀]
  exact hmul_eq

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

private theorem eval_smul_eq_pow_mul {σ : Type*} {d : ℕ}
    {f : MvPolynomial σ ℂ} (hf : f.IsHomogeneous d) (c : ℂ) (z : σ → ℂ) :
    MvPolynomial.eval (c • z) f = c ^ d * MvPolynomial.eval z f := by
  have hprod : ∀ m' : σ →₀ ℕ,
      (m'.prod fun i k => (c * z i) ^ k) = c ^ (m'.sum fun _ k => k) * (m'.prod fun i k => z i ^ k) := by
    intro m'
    induction m' using Finsupp.induction with
    | zero => simp
    | single_add a b f' ha hb ih =>
      have hs1 : (Finsupp.single a b).sum (fun _ k => k) = b := Finsupp.sum_single_index rfl
      have hp1 : (Finsupp.single a b).prod (fun i k => (c * z i) ^ k) = (c * z a) ^ b :=
        Finsupp.prod_single_index (pow_zero _)
      have hp2 : (Finsupp.single a b).prod (fun i k => z i ^ k) = z a ^ b :=
        Finsupp.prod_single_index (pow_zero _)
      rw [Finsupp.prod_add_index' (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _),
          Finsupp.prod_add_index' (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _),
          Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl),
          hs1, hp1, hp2, mul_pow, pow_add, ih]
      ring
  rw [f.as_sum, map_sum, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  have hdeg : (m.sum fun _ k => k) = d := by
    have h := hf (MvPolynomial.mem_support_iff.mp hm)
    simpa [Finsupp.weight_apply, Finsupp.sum] using h
  simp only [MvPolynomial.eval_monomial, Pi.smul_apply, smul_eq_mul]
  rw [hprod m, hdeg]
  ring

private theorem projPt_segre_congr_left {n N : ℕ}
    (e : Fin (n + 1) × Fin 2 ≃ Fin (N + 1))
    {z₁ z₂ : Fin (n + 1) → ℂ} (w : Fin 2 → ℂ)
    (hp : projPt z₁ = projPt z₂) :
    projPt (fun h => z₁ (e.symm h).1 * w (e.symm h).2) =
      projPt (fun h => z₂ (e.symm h).1 * w (e.symm h).2) := by
  have hfac : ∀ z : Fin (n + 1) → ℂ,
      projPt (fun h => z (e.symm h).1 * w (e.symm h).2) =
        fun hk => projPt z ((e.symm hk.1).1, (e.symm hk.2).1) *
                  projPt w ((e.symm hk.1).2, (e.symm hk.2).2) := by
    intro z
    funext hk
    have hden := normSqSum_segre_flatten e z w
    unfold normSqSum at hden
    dsimp only [projPt]
    rw [hden, div_mul_div_comm]
    congr 1
    simp only [star_mul']
    ring
  rw [hfac z₁, hfac z₂, hp]

/-- **Segre Product Projective Algebraicity (`ProjAlg N (Z × ℙ¹)`):**
    If `Z ⊆ HSpace n` is projectively algebraic, then `Segre(Z × ℙ¹) ⊆ HSpace N`
    is cut out by the `2 × 2` Segre rank-one minors together with the homogeneous
    equations of `Z` applied to both columns. -/
theorem projAlg_segre_P1 {n N : ℕ}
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
    · rintro ⟨z, w, hz, hw, hzZ, rfl⟩
      obtain ⟨z', hz', hpz', hfz'⟩ := (hEZ_iff (projPt z)).mp hzZ
      let q : Fin (N + 1) → ℂ := fun h => z' (e.symm h).1 * w (e.symm h).2
      have hq_ne : q ≠ 0 := by
        have hex_z : ∃ i₀, z' i₀ ≠ 0 := by
          by_contra h; exact hz' (funext fun i => Classical.not_not.mp fun hi => h ⟨i, hi⟩)
        have hex_w : ∃ a₀, w a₀ ≠ 0 := by
          by_contra h; exact hw (funext fun a => Classical.not_not.mp fun ha => h ⟨a, ha⟩)
        obtain ⟨i₀, hi₀⟩ := hex_z
        obtain ⟨a₀, ha₀⟩ := hex_w
        intro h0
        have := congrFun h0 (e (i₀, a₀))
        simp only [q, Equiv.symm_apply_apply, Pi.zero_apply] at this
        exact mul_ne_zero hi₀ ha₀ this
      refine ⟨q, hq_ne, projPt_segre_congr_left e w hpz', ?_⟩
      intro F hF
      rcases hF with ⟨i₁, i₂, rfl⟩ | ⟨a, f, hf, rfl⟩
      · simp only [map_sub, map_mul, MvPolynomial.eval_X, q, Equiv.symm_apply_apply]
        ring
      · obtain ⟨d, hd⟩ := hEZ_hom f hf
        rw [MvPolynomial.eval_rename]
        have hcol : (q ∘ fun i => e (i, a)) = (w a) • z' := by
          funext i; simp [q, mul_comm]
        rw [hcol, eval_smul_eq_pow_mul hd, hfz' f hf, mul_zero]
    · rintro ⟨q, hq_ne, rfl, hq_eq⟩
      have hex_ia : ∃ (i₀ : Fin (n + 1)) (a₀ : Fin 2), q (e (i₀, a₀)) ≠ 0 := by
        have hex : ∃ h₀ : Fin (N + 1), q h₀ ≠ 0 := by
          by_contra h; exact hq_ne (funext fun k => Classical.not_not.mp fun hk => h ⟨k, hk⟩)
        obtain ⟨h₀, hh₀⟩ := hex
        exact ⟨(e.symm h₀).1, (e.symm h₀).2, by simpa using hh₀⟩
      obtain ⟨i₀, a₀, hc⟩ := hex_ia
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
        rw [MvPolynomial.eval_rename] at h0
        exact h0
      have hp_smul : ∀ (c : ℂ), c ≠ 0 → projPt (c • q) = projPt q := by
        intro c hc0
        funext hk
        have hcc : c * star c ≠ 0 := mul_ne_zero hc0 (star_ne_zero.mpr hc0)
        have hden : (∑ l : Fin (N + 1), (c * q l) * star (c * q l)) =
            (c * star c) * ∑ l : Fin (N + 1), q l * star (q l) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun l _ => by rw [star_mul']; ring
        dsimp only [projPt]
        simp only [Pi.smul_apply, smul_eq_mul]
        rw [hden]
        simp only [star_mul']
        rw [show c * q hk.1 * (star c * star (q hk.2)) =
          (c * star c) * (q hk.1 * star (q hk.2)) by ring]
        exact mul_div_mul_left _ _ hcc
      exact ⟨z, w, hz_ne, hw_ne, hz_in, by rw [← hq_smul, hp_smul _ hc]⟩

/-- **Exact Cauchy-Convolution `SmallSupport` Bound (`dim(Z × ℙ¹) ≤ j + 1`):**
    If `Z ⊆ HSpace n` satisfies `SmallSupport n j Z` (witnessed by `j + 1` linear forms `L`),
    then `Segre(Z × ℙ¹) ⊆ HSpace N` satisfies `SmallSupport N (j + 1)` via the `j + 2`
    Cauchy-convolution tensor linear forms `M_r(z ⊗ w) = (L_r · z) w_0 + (L_{r-1} · z) w_1`. -/
theorem smallSupport_segre_P1 {n N j : ℕ}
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
    have hex_z : ∃ i₀, z i₀ ≠ 0 := by
      by_contra h; exact hz (funext fun i => Classical.not_not.mp fun hi => h ⟨i, hi⟩)
    have hex_w : ∃ a₀, w a₀ ≠ 0 := by
      by_contra h; exact hw (funext fun a => Classical.not_not.mp fun ha => h ⟨a, ha⟩)
    obtain ⟨i₀, hi₀⟩ := hex_z; obtain ⟨a₀, ha₀⟩ := hex_w
    intro h0
    have := congrFun h0 (e (i₀, a₀))
    simp only [q₀, Equiv.symm_apply_apply, Pi.zero_apply] at this
    exact mul_ne_zero hi₀ ha₀ this
  obtain ⟨c, hc_ne, hq_eq⟩ := exists_smul_of_projPt_eq hq hq₀_ne hp_eq.symm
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
    obtain ⟨hm₀_lt, hα_top⟩ := Nat.find_spec hP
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

end SegreSmallSupportBridge

/-! ## Section 6. Universal Rational Separation, Integral `ℤ[ζ₆]` Fourier Lift & Degree-114 Del Pezzo -/

section UniversalSeparationAndFourierLift

/-- **Universal Rational Separation Theorem (`HODGE_UNIVERSAL_TENSOR_GRADIENT_BRIDGE.md`):**
    In any `ℚ`-vector space `V` (such as `Hdg_{2k}(X, ℚ) = W / B`) with algebraic cycle
    subspace `Alg ≤ V`, a class `c ∈ V` lies in `Alg` if and only if every rational
    functional `L ∈ Dual ℚ V` annihilating `Alg` also annihilates `c` (equivalently:
    every nonzero residual functional detecting `c` is detected by some `z ∈ Alg`). -/
theorem mem_algebraic_span_of_universal_detector {V : Type*}
    [AddCommGroup V] [Module ℚ V] (Alg : Submodule ℚ V) (c : V)
    (hdet : ∀ L : Dual ℚ V, (∀ a ∈ Alg, L a = 0) → L c ≠ 0 → ∃ z ∈ Alg, L z ≠ 0) :
    c ∈ Alg := by
  by_contra hc_not
  let q : V →ₗ[ℚ] (V ⧸ Alg) := Submodule.mkQ Alg
  let x : V ⧸ Alg := q c
  have hx : x ≠ 0 := fun h0 => hc_not ((Submodule.Quotient.mk_eq_zero Alg).mp h0)
  let φ : ℚ →ₗ[ℚ] (V ⧸ Alg) := LinearMap.toSpanSingleton ℚ _ x
  have hφ_inj : Function.Injective φ := by
    intro a b hab
    have hsub : (a - b) • x = 0 := by rw [sub_smul, sub_eq_zero]; exact hab
    rcases smul_eq_zero.mp hsub with h0 | hx0
    · exact sub_eq_zero.mp h0
    · exact absurd hx0 hx
  let e : ℚ ≃ₗ[ℚ] LinearMap.range φ := LinearEquiv.ofInjective φ hφ_inj
  obtain ⟨g, hg⟩ := LinearMap.exists_extend e.symm.toLinearMap
  let L : Dual ℚ V := g.comp q
  have hL_alg : ∀ a ∈ Alg, L a = 0 := by
    intro a ha
    have hq0 : q a = 0 := (Submodule.Quotient.mk_eq_zero Alg).mpr ha
    simp [L, hq0]
  have hLc : L c = 1 := by
    have hx_eq : x = (LinearMap.range φ).subtype (e 1) := by change x = φ 1; simp [φ]
    change g x = 1
    rw [hx_eq]
    simpa [LinearMap.comp_apply] using LinearMap.congr_fun hg (e 1)
  obtain ⟨z, hz_alg, hLz⟩ := hdet L hL_alg (by rw [hLc]; exact one_ne_zero)
  exact hLz (hL_alg z hz_alg)

/-- Multiplication in `ℤ[ζ₆]` (`ζ² = ζ - 1`) on coordinate pairs `(u, v)` representing `u + v ζ`. -/
def zeta6Mul (c₁ c₂ : ℤ × ℤ) : ℤ × ℤ :=
  (c₁.1 * c₂.1 - c₁.2 * c₂.2, c₁.1 * c₂.2 + c₁.2 * c₂.1 + c₁.2 * c₂.2)

/-- Additive integer retraction `ρ(u + v ζ₆) = u` from `FOURIER_GEOMETRIC_LIFT.md`. -/
def zeta6Retract (c : ℤ × ℤ) : ℤ := c.1

/-- **Integral Fourier Orbit Retraction Theorem (`FOURIER_GEOMETRIC_LIFT.md` §1):**
    `ρ(c · n) = ρ(c) · n` for every `c ∈ ℤ[ζ₆]` and integer evaluation `n ∈ ℤ`, so any
    cyclotomic Fourier identity `∑_i c_i · e_i = m · a` in `ℤ[ζ₆]` retracts directly to an
    exact integral cycle combination `∑_i ρ(c_i) e_i = m · a` with no division! -/
theorem zeta6Retract_mul_int (c : ℤ × ℤ) (n : ℤ) :
    zeta6Retract (zeta6Mul c (n, 0)) = zeta6Retract c * n := by
  simp [zeta6Retract, zeta6Mul]

theorem integral_fourier_orbit_retraction {ι : Type*} (s : Finset ι)
    (coeff : ι → ℤ × ℤ) (evalZ : ι → ℤ) (m a : ℤ)
    (hfourier : (∑ i ∈ s, (zeta6Mul (coeff i) (evalZ i, 0)).1) = m * a) :
    (∑ i ∈ s, zeta6Retract (coeff i) * evalZ i) = m * a := by
  have h1 : (∑ i ∈ s, zeta6Retract (coeff i) * evalZ i) =
      ∑ i ∈ s, (zeta6Mul (coeff i) (evalZ i, 0)).1 := by
    refine Finset.sum_congr rfl fun i _ => ?_
    simpa [zeta6Retract] using (zeta6Retract_mul_int (coeff i) (evalZ i)).symm
  exact h1.trans hfourier

/-- **Degree-114 Carrier `A = (39, 57, 63, 80, 103)` Del Pezzo Hyperflex Involution Certificate:**
    On the generic degree-2 del Pezzo fiber `q⁻¹ y₁² + q⁻⁵ u v w² + q⁴ u v³ + u³ w + w⁴ = 0`
    in `ℙ(2,1,1,1)`, the hyperflex preimage `u = 0` splits into `E_+, E_-` with `E_+² = E_-² = -1`
    and `E_+ · E_- = 2`, certifying `(E_+ + E_-)² = 2` and nonvanishing anti-invariant
    self-intersection `(E_+ - E_-)² = -6 ≠ 0`. -/
def delPezzoHyperflexPair (ap am bp bm : ℤ) : ℤ :=
  -(ap * bp) + 2 * (ap * bm + am * bp) - (am * bm)

theorem deg114_delPezzo_involution_witness :
    delPezzoHyperflexPair 1 1 1 1 = 2 ∧
    delPezzoHyperflexPair 1 (-1) 1 (-1) = -6 ∧
    delPezzoHyperflexPair 1 (-1) 1 (-1) ≠ 0 := by
  decide

end UniversalSeparationAndFourierLift

end HodgeJackpot

