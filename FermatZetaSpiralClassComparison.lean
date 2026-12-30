import Mathlib
import FermatAllPrimeBernoulliRamanujan

/-!
# Fermat vs. All Mapped Classes on the Zeta Spiral & Arbitrary-d Polynomial/Sinusoid Overlap

This module formalizes eight zero-`sorry` theorems (standard axioms
`[propext, Classical.choice, Quot.sound]` only, zero `native_decide`, zero warnings):

## Part I — Fermat vs. Non-Fermat Zeta-Spiral Structural Laws
1. `prime_fermat_odd_zetaSpiral_zero`: For every prime `p ≥ 3`, every Fermat Hodge character
   `γ` (`IsHodgeChar p γ`, in any even dimension), every odd `χ : DirichletCharacter ℂ p`, and
   every `s : ℂ`, `zetaSpiralCharAmp p γ χ = 0`, `zetaSpiralBranch p γ χ s = 0`, and
   `χ.LFunction 0 ≠ 0`.
2. `euler_pinch_periodic_imaginary_zeros`: For every prime `q` and every `k : ℤ`, the Euler
   factor `1 - (q : ℂ)^(-s_k)` vanishes at `s_k = 2π i k / log q` (purely imaginary, injective
   in `k`), producing infinitely many periodic origin pinches on imprimitive Zeta spirals.
3. `primeSqInnovChar_isHodge_and_not_pairJoin`: For every prime `p ≥ 3`, the universal `p`-coset
   innovation character `primeSqInnovChar p = (p² - p) :: [1 + j p | j < p]` (dimension
   `n = p - 1`, codimension `k = (p - 1)/2`) is a valid Fermat Hodge character of `X_{p²}^{p-1}`
   that is never a `pairJoin`.
4. `primeSqInnovChar_primitive_iff_and_dichotomy`: For every prime `p ≥ 3` and every
   `χ : DirichletCharacter ℂ (p ^ 2)`:
   - `χ.IsPrimitive ↔ χ ((1 + p : ℕ) : ZMod (p ^ 2)) ≠ 1`,
   - if `χ.IsPrimitive`, `zetaSpiralCharAmp (p ^ 2) (primeSqInnovChar p) χ = 0` (100% stealth),
   - if `¬ χ.IsPrimitive`, `zetaSpiralCharAmp (p ^ 2) (primeSqInnovChar p) χ = (p : ℂ)` (exact
     constant spike on the conductor-`p`/trivial Kalmár stratum).
5. `cyclotomic_cm_phase_lock_vs_non_cm_infinite_winding`: Rational/cyclotomic phases lock to
   periodic finite orbits on `S¹`, while irrational phases (`Irrational θ`) wind injectively
   across all `k : ℤ` without ever repeating.

## Part II — Polynomial Probes & Arbitrary-d-Dimensional Sinusoid Overlap
6. `polynomial_probe_escapes_bounded_sinusoid_band`: Every degree-`D ≥ 1` real polynomial probe
   escapes every bounded multi-sinusoid band `|S t| ≤ M` outside an explicit finite radius `R`.
7. `polynomial_deriv_annihilator_isolates_wave`: Applying `deriv^[D + 1]` annihilates any
   complex polynomial of degree `≤ D` while preserving every nonzero exponential wave
   `A * exp(lam * z)`.
8. `arbitrary_dim_overlap_diff_annihilator_and_wave_eigenvalue`: For every dimension `d : ℕ`,
   the `d`-fold commuting finite-difference operator `fullOverlapDiff h` annihilates every finite
   sum of `< d`-dimensional sub-overlaps (each independent of at least one coordinate) and acts
   on every `d`-dimensional plane wave `E_ω` by the exact eigenvalue
   `∏ r : Fin d, (exp(I * ω r * h r) - 1)`.

Honest scope: This settles the Zeta-spiral signatures of prime Fermat, prime-square innovation
cosets, Euler-pinch factors, phase locking vs. irrational winding, polynomial escape, and
arbitrary-`d` Čech difference isolation. It does **not** prove the general Millennium Hodge
Conjecture (`R2.H3.R3.H1.R2.H2` on arbitrary `Aut(X) = {1}` varieties with `k ≥ 2`).
-/

namespace FermatZetaSpiralClassComparison

open Complex Real Set Finset
open FermatStickelbergerAllDim FermatAllPrimeBernoulliRamanujan

/-! ## Part I: Fermat vs. Non-Fermat Zeta-Spiral Structural Laws -/

/-- Character-weighted amplitude of a Fermat Hodge character `γ` on the Dirichlet Zeta spiral. -/
noncomputable def zetaSpiralCharAmp (m : ℕ) (γ : List ℕ) (χ : DirichletCharacter ℂ m) : ℂ :=
  (γ.map fun a : ℕ => χ (Nat.cast a)).sum

/-- Character-weighted branch of the Dirichlet `L`-spiral associated to `γ` and `χ`. -/
noncomputable def zetaSpiralBranch (m : ℕ) [NeZero m] (γ : List ℕ) (χ : DirichletCharacter ℂ m) (s : ℂ) : ℂ :=
  zetaSpiralCharAmp m γ χ * χ.LFunction s

/-- Universal prime-square innovation-gate coset character of modulus `p²`
(length `p + 1`, dimension `n = p - 1`, codimension `k = (p - 1)/2`). -/
def primeSqInnovChar (p : ℕ) : List ℕ :=
  (p ^ 2 - p) :: (List.range p).map (fun j => 1 + j * p)

lemma pairJoin_odd_zetaSpiral_zero {m : ℕ} [NeZero m] {χ : DirichletCharacter ℂ m}
    (hodd : χ.Odd) (ps : List ℕ) (hps : ∀ a ∈ ps, 0 < a ∧ a ≤ m) :
    zetaSpiralCharAmp m (pairJoin m ps) χ = 0 := by
  induction ps with
  | nil => simp [zetaSpiralCharAmp, pairJoin]
  | cons a rest ih =>
    have ha : 0 < a ∧ a ≤ m := hps a (List.mem_cons_self ..)
    have hrest : ∀ b ∈ rest, 0 < b ∧ b ≤ m := fun b hb => hps b (List.mem_cons_of_mem a hb)
    have hcast : ((m - a : ℕ) : ZMod m) = -(a : ZMod m) := by
      have h1 : ((m - a : ℕ) : ZMod m) + (a : ZMod m) = ((m : ℕ) : ZMod m) := by
        rw [← Nat.cast_add, Nat.sub_add_cancel ha.2]
      rw [ZMod.natCast_self] at h1
      exact eq_neg_of_add_eq_zero_left h1
    have hneg : χ (-(a : ZMod m)) = -χ (a : ZMod m) := by
      rw [show -(a : ZMod m) = (-1 : ZMod m) * (a : ZMod m) by ring, map_mul,
        odd_char_apply_neg_one hodd, neg_one_mul]
    simp only [zetaSpiralCharAmp, pairJoin, List.map_cons, List.sum_cons] at ih ⊢
    rw [hcast, hneg, ih hrest]
    ring

/-- **Theorem 1 — Prime Fermat Odd Zeta-Spiral Annihilation (`∀ p ≥ 3` prime, all even `n`):**
Every Fermat Hodge character of prime degree `p ≥ 3` vanishes on every odd Dirichlet branch
of the Zeta spiral, even though `L(0, χ) ≠ 0` for every such odd branch. -/
theorem prime_fermat_odd_zetaSpiral_zero {p : ℕ} [NeZero p] (hp : Nat.Prime p) (hp3 : 3 ≤ p)
    {γ : List ℕ} (hγ : IsHodgeChar p γ) {χ : DirichletCharacter ℂ p} (hodd : χ.Odd) (s : ℂ) :
    zetaSpiralCharAmp p γ χ = 0 ∧ zetaSpiralBranch p γ χ s = 0 ∧ χ.LFunction 0 ≠ 0 := by
  obtain ⟨ps, hps, hperm⟩ := (fermat_allPrime_allDim hp hp3 γ).mp hγ
  have hps' : ∀ a ∈ ps, 0 < a ∧ a ≤ p := fun a ha => by
    have := hps a ha; omega
  have hperm_sum : zetaSpiralCharAmp p γ χ = zetaSpiralCharAmp p (pairJoin p ps) χ :=
    (hperm.map fun a : ℕ => χ (Nat.cast a)).sum_eq
  have hzero : zetaSpiralCharAmp p γ χ = 0 := by
    rw [hperm_sum]
    exact pairJoin_odd_zetaSpiral_zero hodd ps hps'
  have hL0 : χ.LFunction 0 ≠ 0 :=
    odd_primitive_LFunction_zero_ne_zero hp3 (odd_char_isPrimitive_of_prime hp hodd) hodd
  exact ⟨hzero, by simp [zetaSpiralBranch, hzero], hL0⟩

/-- **Theorem 2 — Euler-Pinch Periodic Imaginary-Axis Zeros (`∀ q` prime, `∀ k : ℤ`):**
The imprimitive Euler factor `1 - q^{-s}` vanishes at the infinitely many purely imaginary
points `s_k = 2π i k / log q`, pinching the imprimitive Zeta spiral through `0` periodically. -/
theorem euler_pinch_periodic_imaginary_zeros {q : ℕ} (hq : Nat.Prime q) :
    let s : ℤ → ℂ := fun k => (2 * (Real.pi : ℂ) * Complex.I * (k : ℂ)) / (Real.log q : ℂ)
    (∀ k : ℤ, 1 - (q : ℂ) ^ (-s k) = 0 ∧ (s k).re = 0) ∧ Function.Injective s := by
  intro s
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq.pos
  have hq_gt1 : (1 : ℝ) < (q : ℝ) := by exact_mod_cast hq.one_lt
  have hlog_pos : 0 < Real.log (q : ℝ) := Real.log_pos hq_gt1
  have hlog_ne : (Real.log (q : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hlog_pos.ne'
  have hq_ne : (q : ℂ) ≠ 0 := by exact_mod_cast hq.ne_zero
  constructor
  · intro k
    have hpow : (q : ℂ) ^ (-s k) = 1 := by
      rw [Complex.cpow_def_of_ne_zero hq_ne, ← Complex.ofReal_natCast,
        ← Complex.ofReal_log hq_pos.le]
      have hexp_arg : (Real.log (q : ℝ) : ℂ) * (-s k) =
          ((-k : ℤ) : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by
        dsimp [s]
        field_simp [hlog_ne]
        push_cast
        ring
      rw [hexp_arg]
      exact Complex.exp_int_mul_two_pi_mul_I (-k)
    have hre : (s k).re = 0 := by
      have hrewrite : s k = (((2 * Real.pi * (k : ℝ)) / Real.log (q : ℝ) : ℝ) : ℂ) * Complex.I := by
        dsimp [s]
        rw [Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_mul, Complex.ofReal_ofNat,
          Complex.ofReal_intCast]
        ring
      rw [hrewrite, Complex.mul_I_re, Complex.ofReal_im, neg_zero]
    exact ⟨by rw [hpow, sub_self], hre⟩
  · intro k₁ k₂ h
    have h1 : (2 * (Real.pi : ℂ) * Complex.I) * (k₁ : ℂ) =
        (2 * (Real.pi : ℂ) * Complex.I) * (k₂ : ℂ) := by
      dsimp [s] at h
      have hmul := congrArg (fun z : ℂ => z * (Real.log (q : ℝ) : ℂ)) h
      simp only [div_mul_cancel₀ _ hlog_ne] at hmul
      linear_combination hmul
    have hfac_ne : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 :=
      mul_ne_zero (mul_ne_zero (by norm_num) (by exact_mod_cast Real.pi_ne_zero)) Complex.I_ne_zero
    have hk : (k₁ : ℂ) = (k₂ : ℂ) := mul_left_cancel₀ hfac_ne h1
    exact_mod_cast hk

/-- **Theorem 3 — Prime-Square Innovation-Gate Coset (`∀ p ≥ 3` prime):**
`primeSqInnovChar p` is a genuine Fermat Hodge character of `X_{p²}^{p-1}` (codimension
`k = (p - 1)/2`) that is never a `pairJoin`. -/
theorem primeSqInnovChar_isHodge_and_not_pairJoin {p : ℕ} (hp : Nat.Prime p) (hp3 : 3 ≤ p) :
    IsHodgeChar (p ^ 2) (primeSqInnovChar p) ∧
      ¬ ∃ ps : List ℕ, (∀ a ∈ ps, 0 < a ∧ 2 * a ≤ p ^ 2) ∧
        (primeSqInnovChar p).Perm (pairJoin (p ^ 2) ps) := by
  have hp_odd : p % 2 = 1 := by
    rcases hp.eq_two_or_odd with h2 | hodd
    · omega
    · exact hodd
  let m := p * p
  have hm_eq : p ^ 2 = m := by dsimp [m]; ring
  let tail : List ℕ := (List.range p).map (fun j => 1 + j * p)
  let γ : List ℕ := (m - p) :: tail
  have hγ_eq : primeSqInnovChar p = γ := by simp [primeSqInnovChar, γ, tail, hm_eq]
  rw [hm_eq, hγ_eq]
  have hm_pos : 0 < m := Nat.mul_pos (by omega) (by omega)
  have hlen_tail : tail.length = p := by simp [tail]
  have hlen : γ.length = p + 1 := by simp [γ, hlen_tail]
  have hH : IsHodgeChar m γ := by
    refine ⟨?_, by rw [hlen]; omega, ?_⟩
    · intro a ha
      simp only [γ, tail, List.mem_cons, List.mem_map, List.mem_range] at ha
      rcases ha with rfl | ⟨j, hj, rfl⟩
      · constructor
        · have : p < m := by dsimp [m]; nlinarith
          omega
        · omega
      · constructor
        · omega
        · have h1 : j * p ≤ (p - 1) * p := Nat.mul_le_mul_right p (by omega)
          have h2 : (p - 1) * p + p = p * p := by
            rw [← Nat.add_one_mul, Nat.sub_add_cancel (by omega)]
          dsimp [m]; omega
    · intro t _ _ hg
      have hgcd_p : Nat.gcd t p = 1 :=
        Nat.coprime_of_dvd' fun r hr hrt hrp => by
          have : r ∣ Nat.gcd t m := Nat.dvd_gcd hrt (dvd_mul_of_dvd_left hrp p)
          rw [hg] at this; exact this
      have hsum_tail :
          (tail.map fun a => (t * a) % m).sum =
          ∑ j ∈ Finset.range p, (t * (1 + j * p)) % m := by
        have hlist_eq : ∀ n : ℕ, ((List.range n).map (fun j => (t * (1 + j * p)) % m)).sum =
            ∑ j ∈ Finset.range n, (t * (1 + j * p)) % m := by
          intro n
          induction n with
          | zero => simp
          | succ n ih =>
            rw [List.range_succ, List.map_append, List.sum_append, ih, Finset.sum_range_succ]
            simp
        simpa [tail, List.map_map, Function.comp_def] using hlist_eq p
      have hmod_p : ∀ j : ℕ, ((t * (1 + j * p)) % m) % p = t % p := by
        intro j
        have hpm : p ∣ m := ⟨p, rfl⟩
        rw [Nat.mod_mod_of_dvd _ hpm]
        have : t * (1 + j * p) = t + p * (t * j) := by ring
        rw [this, Nat.add_mul_mod_self_left]
      have hdiv_bij :
          ∑ j ∈ Finset.range p, ((t * (1 + j * p)) % m) / p =
          ∑ k ∈ Finset.range p, k := by
        refine Finset.sum_nbij (fun j => ((t * (1 + j * p)) % m) / p) ?_ ?_ ?_ ?_
        · intro j _
          exact Finset.mem_range.mpr (Nat.div_lt_of_lt_mul (Nat.mod_lt _ hm_pos))
        · intro j₁ hj₁ j₂ hj₂ heq
          dsimp only at heq
          have hm_eq' : (t * (1 + j₁ * p)) % m = (t * (1 + j₂ * p)) % m := by
            have h1 := (Nat.div_add_mod ((t * (1 + j₁ * p)) % m) p).symm
            have h2 := (Nat.div_add_mod ((t * (1 + j₂ * p)) % m) p).symm
            rw [h1, h2, heq, hmod_p j₁, hmod_p j₂]
          have hdvd_sub : (m : ℤ) ∣ (t * (1 + j₁ * p) : ℤ) - (t * (1 + j₂ * p) : ℤ) := by
            have hz : ((t * (1 + j₁ * p) : ℤ) % m) = ((t * (1 + j₂ * p) : ℤ) % m) := by
              exact_mod_cast hm_eq'
            exact Int.dvd_of_emod_eq_zero (Int.emod_eq_emod_iff_emod_sub_eq_zero.mp hz)
          have hfac : (t * (1 + j₁ * p) : ℤ) - (t * (1 + j₂ * p) : ℤ) =
              (p : ℤ) * ((t : ℤ) * ((j₁ : ℤ) - (j₂ : ℤ))) := by ring
          rw [hfac, show (m : ℤ) = (p : ℤ) * (p : ℤ) by push_cast [m]; ring] at hdvd_sub
          have hdvd_p : (p : ℤ) ∣ (t : ℤ) * ((j₁ : ℤ) - (j₂ : ℤ)) :=
            (mul_dvd_mul_iff_left (by exact_mod_cast (show p ≠ 0 by omega))).mp hdvd_sub
          have hcop : IsCoprime (p : ℤ) (t : ℤ) :=
            Int.isCoprime_iff_nat_coprime.mpr (Nat.coprime_comm.mp hgcd_p)
          have hdvd_j : (p : ℤ) ∣ (j₁ : ℤ) - (j₂ : ℤ) := hcop.dvd_of_dvd_mul_left hdvd_p
          have h1p : j₁ < p := Finset.mem_range.mp hj₁
          have h2p : j₂ < p := Finset.mem_range.mp hj₂
          obtain ⟨z, hz⟩ := hdvd_j
          have : z = 0 := by nlinarith
          subst this; omega
        · intro k hk
          have hkp : k < p := Finset.mem_range.mp hk
          have : NeZero p := ⟨by omega⟩
          let tu : (ZMod p)ˣ := ZMod.unitOfCoprime t hgcd_p
          let s : ℤ := ((k : ℤ) - ((t / p : ℕ) : ℤ))
          let jz : ZMod p := (tu⁻¹ : (ZMod p)ˣ).val * (s : ZMod p)
          refine ⟨jz.val, Finset.mem_range.mpr jz.val_lt, ?_⟩
          have htp : (t : ℤ) = (p : ℤ) * (t / p : ℕ) + (t % p : ℕ) := by
            have := (Nat.div_add_mod t p).symm; exact_mod_cast this
          have hsub_eq : (t * (1 + jz.val * p) : ℤ) - (t % p + k * p : ℤ) =
              (p : ℤ) * (((t / p : ℕ) : ℤ) + (t : ℤ) * jz.val - k) := by
            have ht_mod : (t : ℤ) % (p : ℤ) = ((t % p : ℕ) : ℤ) := by exact_mod_cast rfl
            linear_combination htp - ht_mod
          have hp_div : (p : ℤ) ∣ ((t / p : ℕ) : ℤ) + (t : ℤ) * jz.val - k := by
            have hz : ((((t / p : ℕ) : ℤ) + (t : ℤ) * jz.val - k : ℤ) : ZMod p) = 0 := by
              push_cast
              rw [ZMod.natCast_zmod_val]
              have hmul : (t : ZMod p) * jz = (s : ZMod p) := by
                change tu.val * (tu⁻¹.val * (s : ZMod p)) = (s : ZMod p)
                rw [← mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one, one_mul]
              rw [hmul]
              push_cast [s]
              ring
            exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp hz
          have hmod_p' : ((t * (1 + jz.val * p) : ℤ) - (t % p + k * p : ℤ)) % (m : ℤ) = 0 := by
            rw [hsub_eq]
            have hdvd_m : (m : ℤ) ∣ (p : ℤ) * (((t / p : ℕ) : ℤ) + (t : ℤ) * jz.val - k) := by
              rw [show (m : ℤ) = (p : ℤ) * (p : ℤ) by push_cast [m]; ring]
              exact mul_dvd_mul_left _ hp_div
            exact Int.emod_eq_zero_of_dvd hdvd_m
          have hr_lt : t % p + k * p < m := by
            have h1 := Nat.mod_lt t (by omega : 0 < p)
            have h2 : k * p ≤ (p - 1) * p := Nat.mul_le_mul_right p (by omega)
            have h3 : (p - 1) * p + p = m := by
              dsimp [m]; rw [← Nat.add_one_mul, Nat.sub_add_cancel (by omega)]
            omega
          have hrem_eq : (t * (1 + jz.val * p)) % m = t % p + k * p := by
            have heq_z : ((t * (1 + jz.val * p) : ℤ) % m) = ((t % p + k * p : ℤ) % m) :=
              Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr hmod_p'
            have hnat : (t * (1 + jz.val * p)) % m = (t % p + k * p) % m := by
              exact_mod_cast heq_z
            rwa [Nat.mod_eq_of_lt hr_lt] at hnat
          dsimp only
          rw [hrem_eq, Nat.add_mul_div_right _ _ (by omega : 0 < p),
            Nat.div_eq_of_lt (Nat.mod_lt t (by omega : 0 < p)), zero_add]
        · intro _ _; rfl
      have hsum_val :
          ∑ j ∈ Finset.range p, (t * (1 + j * p)) % m =
          p * (t % p) + p * (p * (p - 1) / 2) := by
        have hdecomp : ∀ j ∈ Finset.range p,
            (t * (1 + j * p)) % m = t % p + p * (((t * (1 + j * p)) % m) / p) := by
          intro j _
          have h1 := (Nat.div_add_mod ((t * (1 + j * p)) % m) p).symm
          rw [hmod_p j] at h1
          linarith
        rw [Finset.sum_congr rfl hdecomp, Finset.sum_add_distrib, Finset.sum_const,
          Finset.card_range, smul_eq_mul, ← Finset.mul_sum, hdiv_bij, Finset.sum_range_id]
      have hhead : (t * (m - p)) % m = m - (t * p) % m := by
        have hpm : p ≤ m := by dsimp [m]; nlinarith
        have hsum : ((t * (m - p)) % m + (t * p) % m) % m = 0 := by
          rw [← Nat.add_mod, ← Nat.mul_add, Nat.sub_add_cancel hpm, Nat.mul_mod_left]
        have hpos : (t * p) % m ≠ 0 := by
          intro hz
          have hdvd : p * p ∣ t * p := Nat.dvd_of_mod_eq_zero hz
          have hpd : p ∣ t := (Nat.mul_dvd_mul_iff_right (by omega : 0 < p)).mp hdvd
          have hcg : p ∣ Nat.gcd t p := Nat.dvd_gcd hpd dvd_rfl
          rw [hgcd_p] at hcg; have := Nat.le_of_dvd (by omega) hcg; omega
        have hl1 := Nat.mod_lt (t * (m - p)) hm_pos
        have hl2 := Nat.mod_lt (t * p) hm_pos
        obtain ⟨j, hj⟩ := Nat.dvd_of_mod_eq_zero hsum
        rcases j with _ | _ | j
        · simp only [mul_zero] at hj; omega
        · rw [Nat.zero_add, mul_one] at hj; omega
        · have hge : m * 2 ≤ m * (j + 2) := Nat.mul_le_mul_left m (by omega)
          have h2m : m * 2 = 2 * m := mul_comm m 2
          rw [h2m, ← hj] at hge
          omega
      have hdt_mod : (t * p) % m = p * (t % p) := by
        have h1 : t * p = p * (t % p) + m * (t / p) := by
          have htp := (Nat.div_add_mod t p).symm
          calc t * p = (p * (t / p) + t % p) * p := by rw [← htp]
            _ = p * (t % p) + (p * p) * (t / p) := by ring
            _ = p * (t % p) + m * (t / p) := rfl
        have hlt : p * (t % p) < m :=
          Nat.mul_lt_mul_of_pos_left (Nat.mod_lt t (by omega : 0 < p)) (by omega : 0 < p)
        rw [h1, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt]
      have hsum_gauss : 2 * (p * (p - 1) / 2) = p * (p - 1) := by
        have h1 : p - 1 = 2 * ((p - 1) / 2) := by omega
        rw [h1, mul_left_comm p 2 ((p - 1) / 2), Nat.mul_div_cancel_left _ (by norm_num)]
      rw [weightSum_cons, hlen, show weightSum m t tail = (tail.map fun a => (t * a) % m).sum from rfl,
        hsum_tail, hsum_val, hhead, hdt_mod]
      have hle : p * (t % p) ≤ m :=
        Nat.le_of_lt (Nat.mul_lt_mul_of_pos_left (Nat.mod_lt t (by omega : 0 < p)) (by omega : 0 < p))
      have hmul_eq : 2 * (m - p * (t % p) + (p * (t % p) + p * (p * (p - 1) / 2))) =
          2 * m + p * (2 * (p * (p - 1) / 2)) := by
        have : m - p * (t % p) + p * (t % p) = m := Nat.sub_add_cancel hle
        linarith
      rw [hmul_eq, hsum_gauss]
      calc 2 * m + p * (p * (p - 1))
          = 2 * (p * p) + (p * p) * (p - 1) := by dsimp [m]; ring
        _ = (p - 1 + 2) * (p * p) := by ring
        _ = (p + 1) * (p * p) := by rw [show p - 1 + 2 = p + 1 by omega]
        _ = (p + 1) * m := rfl
  refine ⟨hH, ?_⟩
  rintro ⟨ps, hps, hperm⟩
  have hps' : ∀ a ∈ ps, 0 < a ∧ a < m := fun a ha => by have := hps a ha; omega
  have hsym := pairJoin_count_symm hps' (y := 1) (by omega) (by dsimp [m]; nlinarith)
  rw [← hperm.count_eq, ← hperm.count_eq] at hsym
  have hc_head_1 : m - p ≠ 1 := by
    have : 2 * p < m := by dsimp [m]; nlinarith
    omega
  have hc_tail_1 : tail.count 1 = 1 := by
    have hsplit : tail = 1 :: (List.range (p - 1)).map (fun j => 1 + (j + 1) * p) := by
      have hp1 : p = (p - 1) + 1 := by omega
      dsimp [tail]
      conv_lhs => rw [hp1, List.range_succ_eq_map, List.map_cons, List.map_map]
      simp only [zero_mul, add_zero, ← hp1]
      rfl
    rw [hsplit, List.count_cons_self]
    have hnot : (1 : ℕ) ∉ (List.range (p - 1)).map (fun j => 1 + (j + 1) * p) := by
      simp only [List.mem_map, List.mem_range, not_exists, not_and]
      intro j _; nlinarith
    rw [List.count_eq_zero.mpr hnot]
  have hc_head_m1 : m - p ≠ m - 1 := by
    have : p < m := by dsimp [m]; nlinarith
    omega
  have hc_tail_m1 : tail.count (m - 1) = 0 := by
    rw [List.count_eq_zero]
    simp only [tail, List.mem_map, List.mem_range, not_exists, not_and]
    intro j hj
    have h1 : j * p ≤ (p - 1) * p := Nat.mul_le_mul_right p (by omega)
    have h2 : (p - 1) * p + p = m := by
      dsimp [m]; rw [← Nat.add_one_mul, Nat.sub_add_cancel (by omega)]
    omega
  have hc1 : γ.count 1 = 1 := by
    have hne : (m - p == 1) = false := beq_false_of_ne hc_head_1
    rw [show γ = (m - p) :: tail from rfl, List.count_cons, hne, hc_tail_1]
    simp
  have hc2 : γ.count (m - 1) = 0 := by
    have hne : (m - p == m - 1) = false := beq_false_of_ne hc_head_m1
    rw [show γ = (m - p) :: tail from rfl, List.count_cons, hne, hc_tail_m1]
    simp
  rw [hc1, hc2] at hsym
  omega

private lemma one_add_prime_pow_zmod (p j : ℕ) :
    ((1 + p : ℕ) : ZMod (p ^ 2)) ^ j = ((1 + j * p : ℕ) : ZMod (p ^ 2)) := by
  let z : ZMod (p ^ 2) := (p : ZMod (p ^ 2))
  have hsq : z * z = 0 := by
    dsimp [z]
    rw [← sq, ← Nat.cast_pow, ZMod.natCast_self]
  have hstep : ∀ k : ℕ, (1 + z) ^ k = 1 + (k : ZMod (p ^ 2)) * z := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ (1 + z) k, ih]
      push_cast
      linear_combination (k : ZMod (p ^ 2)) * hsq
  simpa [z, Nat.cast_add, Nat.cast_mul, Nat.cast_one] using hstep j

/-- A Dirichlet character modulo `p²` (`p` prime) is primitive if and only if it is nontrivial
on the generator `1 + p` of the kernel `1 + p ℤ/p²ℤ`. -/
lemma isPrimitive_iff_apply_one_add_prime_ne_one {p : ℕ} (hp : Nat.Prime p)
    [NeZero (p ^ 2)] (χ : DirichletCharacter ℂ (p ^ 2)) :
    χ.IsPrimitive ↔ χ ((1 + p : ℕ) : ZMod (p ^ 2)) ≠ 1 := by
  have hd : p ∣ p ^ 2 := dvd_pow_self p two_ne_zero
  have hcop1 : Nat.Coprime (1 + p) (p ^ 2) := by
    refine Nat.Coprime.pow_right 2 ?_
    rw [Nat.Coprime, Nat.gcd_comm, Nat.gcd_add_self_right, Nat.gcd_one_right]
  let u1 : (ZMod (p ^ 2))ˣ := ZMod.unitOfCoprime (1 + p) hcop1
  have hu1_ker : u1 ∈ (ZMod.unitsMap hd).ker := by
    rw [MonoidHom.mem_ker, Units.ext_iff, ZMod.unitsMap_val, Units.val_one,
      show (u1 : ZMod (p ^ 2)) = ((1 + p : ℕ) : ZMod (p ^ 2)) from rfl, ZMod.cast_natCast hd]
    rw [Nat.cast_add, ZMod.natCast_self, add_zero, Nat.cast_one]
  constructor
  · intro hprim h1
    have hker : (ZMod.unitsMap hd).ker ≤ χ.toUnitHom.ker := by
      intro x hx
      rw [MonoidHom.mem_ker, Units.ext_iff, MulChar.coe_toUnitHom, Units.val_one]
      have hx_mod : x.val.val % p = 1 := by
        rw [MonoidHom.mem_ker, Units.ext_iff, ZMod.unitsMap_val, Units.val_one] at hx
        have hcast : ((x.val.val : ℕ) : ZMod p) = ((1 : ℕ) : ZMod p) := by
          simpa [ZMod.natCast_zmod_val] using hx
        have hmod := (ZMod.natCast_eq_natCast_iff x.val.val 1 p).mp hcast
        simpa [Nat.ModEq, Nat.mod_eq_of_lt hp.one_lt] using hmod
      have hx_eq : x.val = ((1 + (x.val.val / p) * p : ℕ) : ZMod (p ^ 2)) := by
        have hdiv : x.val.val = 1 + (x.val.val / p) * p := by
          have := (Nat.div_add_mod x.val.val p).symm
          rw [hx_mod] at this
          linarith
        calc x.val = (x.val.val : ZMod (p ^ 2)) := (ZMod.natCast_zmod_val x.val).symm
          _ = ((1 + (x.val.val / p) * p : ℕ) : ZMod (p ^ 2)) := by rw [← hdiv]
      rw [hx_eq, ← one_add_prime_pow_zmod p (x.val.val / p), map_pow, h1, one_pow]
    have hfact : χ.FactorsThrough p := (DirichletCharacter.factorsThrough_iff_ker_unitsMap hd).mpr hker
    have hle : χ.conductor ≤ p := Nat.sInf_le ((DirichletCharacter.mem_conductorSet_iff χ).mpr hfact)
    rw [DirichletCharacter.isPrimitive_def] at hprim
    have hp_lt : p < p ^ 2 := by nlinarith [hp.two_le]
    omega
  · intro hne
    by_contra hnp
    rw [DirichletCharacter.isPrimitive_def] at hnp
    have hcdvd : χ.conductor ∣ p ^ 2 := χ.conductor_dvd_level
    obtain ⟨i, hi_le, hi_eq⟩ := (Nat.dvd_prime_pow hp).mp hcdvd
    have hi_lt : i < 2 := by
      rcases eq_or_lt_of_le hi_le with rfl | hlt
      · exact absurd hi_eq hnp
      · exact hlt
    have hcdvd_p : χ.conductor ∣ p := by
      rw [hi_eq]
      rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl <;> simp
    have hfact_p : χ.FactorsThrough p :=
      DirichletCharacter.FactorsThrough.mono (χ := χ) χ.factorsThrough_conductor hcdvd_p hd
    have hker := (DirichletCharacter.factorsThrough_iff_ker_unitsMap hd).mp hfact_p
    have hu1_triv := hker hu1_ker
    rw [MonoidHom.mem_ker, Units.ext_iff, MulChar.coe_toUnitHom, Units.val_one] at hu1_triv
    exact hne (by simpa [u1, ZMod.coe_unitOfCoprime] using hu1_triv)

/-- **Theorem 4 — Exact Prime-Square Zeta-Spiral Stealth/Spike Dichotomy (`∀ p ≥ 3` prime):**
On the prime-square innovation-gate character `primeSqInnovChar p` (dimension `n = p - 1`),
every primitive character `mod p²` gives **exact amplitude `0`** (100% stealth on primitive
Zeta-spiral branches), while every imprimitive character (lifted from `mod p` or trivial) gives
**exact constant amplitude `p ≠ 0`**. -/
theorem primeSqInnovChar_primitive_iff_and_dichotomy {p : ℕ} (hp : Nat.Prime p) (hp3 : 3 ≤ p)
    [NeZero (p ^ 2)] (χ : DirichletCharacter ℂ (p ^ 2)) :
    (χ.IsPrimitive → zetaSpiralCharAmp (p ^ 2) (primeSqInnovChar p) χ = 0) ∧
    (¬ χ.IsPrimitive → zetaSpiralCharAmp (p ^ 2) (primeSqInnovChar p) χ = (p : ℂ)) := by
  let ζ : ℂ := χ ((1 + p : ℕ) : ZMod (p ^ 2))
  have hhead_zero : χ ((p ^ 2 - p : ℕ) : ZMod (p ^ 2)) = 0 := by
    refine MulChar.map_nonunit χ ?_
    rw [ZMod.isUnit_iff_coprime]
    intro hcop
    have hd1 : p ∣ p ^ 2 - p := by
      rw [show p ^ 2 - p = p * (p - 1) by
        rw [Nat.mul_sub_left_distrib, mul_one, sq]]
      exact dvd_mul_right p (p - 1)
    have hd2 : p ∣ p ^ 2 := dvd_pow_self p two_ne_zero
    have hdp : p ∣ Nat.gcd (p ^ 2 - p) (p ^ 2) := Nat.dvd_gcd hd1 hd2
    rw [hcop.gcd_eq_one] at hdp
    have := Nat.le_of_dvd (by norm_num) hdp
    omega
  have hsum_eq : zetaSpiralCharAmp (p ^ 2) (primeSqInnovChar p) χ =
      ∑ j ∈ Finset.range p, ζ ^ j := by
    have hlist : ∀ n : ℕ,
        ((List.range n).map (fun j : ℕ => χ (Nat.cast (1 + j * p)))).sum =
          ∑ j ∈ Finset.range n, ζ ^ j := by
      intro n
      induction n with
      | zero => simp
      | succ n ih =>
        rw [List.range_succ, List.map_append, List.sum_append, ih, Finset.sum_range_succ,
          List.map_singleton, List.sum_singleton]
        congr 1
        dsimp [ζ]
        rw [← one_add_prime_pow_zmod p n, map_pow]
    simp only [zetaSpiralCharAmp, primeSqInnovChar, List.map_cons, List.sum_cons, hhead_zero,
      zero_add, List.map_map, Function.comp_def]
    exact hlist p
  have hζ_pow : ζ ^ p = 1 := by
    dsimp [ζ]
    rw [← map_pow, one_add_prime_pow_zmod p p,
      show 1 + p * p = 1 + p ^ 2 by ring,
      Nat.cast_add, ZMod.natCast_self, add_zero, Nat.cast_one, map_one]
  constructor
  · intro hprim
    have hne : ζ ≠ 1 := (isPrimitive_iff_apply_one_add_prime_ne_one hp χ).mp hprim
    rw [hsum_eq]
    have hgeom : (∑ j ∈ Finset.range p, ζ ^ j) * (ζ - 1) = ζ ^ p - 1 := geom_sum_mul ζ p
    rw [hζ_pow, sub_self] at hgeom
    exact (mul_eq_zero.mp hgeom).resolve_right (sub_ne_zero.mpr hne)
  · intro hnp
    have heq : ζ = 1 := by
      by_contra hne
      exact hnp ((isPrimitive_iff_apply_one_add_prime_ne_one hp χ).mpr hne)
    rw [hsum_eq, heq]
    simp

/-- **Theorem 5 — Cyclotomic/CM Phase Locking vs. Non-CM/RM Irrational Winding:**
Every rational phase angle `r / m` generates a periodic finite orbit (`α ^ m = 1`), whereas every
irrational angle `θ` generates a strictly injective infinite orbit on `S¹`. -/
theorem cyclotomic_cm_phase_lock_vs_non_cm_infinite_winding :
    (∀ (r : ℤ) (m : ℕ), 0 < m →
      let α := Complex.exp (2 * (Real.pi : ℂ) * Complex.I * ((r : ℂ) / (m : ℂ)))
      α ^ m = 1 ∧ ∀ k : ℕ, α ^ (k + m) = α ^ k) ∧
    (∀ θ : ℝ, Irrational θ →
      let α := Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (θ : ℂ))
      Function.Injective (fun k : ℤ => α ^ k)) := by
  constructor
  · intro r m hm α
    have hm_ne : (m : ℂ) ≠ 0 := by exact_mod_cast hm.ne'
    have hpow : α ^ m = 1 := by
      dsimp [α]
      rw [← Complex.exp_nat_mul]
      have : (m : ℂ) * (2 * (Real.pi : ℂ) * Complex.I * ((r : ℂ) / (m : ℂ))) =
          (r : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by
        field_simp [hm_ne]
      rw [this]
      exact Complex.exp_int_mul_two_pi_mul_I r
    exact ⟨hpow, fun k => by rw [pow_add, hpow, mul_one]⟩
  · intro θ hθ α k₁ k₂ h
    have heq : Complex.exp ((k₁ : ℂ) * (2 * (Real.pi : ℂ) * Complex.I * (θ : ℂ))) =
        Complex.exp ((k₂ : ℂ) * (2 * (Real.pi : ℂ) * Complex.I * (θ : ℂ))) := by
      simpa [α, ← Complex.exp_int_mul] using h
    obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.mp heq
    have hfac_ne : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 :=
      mul_ne_zero (mul_ne_zero (by norm_num) (by exact_mod_cast Real.pi_ne_zero)) Complex.I_ne_zero
    have hlin : ((k₁ - k₂ : ℤ) : ℂ) * (θ : ℂ) = (n : ℂ) := by
      apply mul_left_cancel₀ hfac_ne
      push_cast
      linear_combination hn
    have hreal : ((k₁ - k₂ : ℤ) : ℝ) * θ = (n : ℝ) := by exact_mod_cast hlin
    by_cases hk : k₁ = k₂
    · exact hk
    · have hne : ((k₁ : ℝ) - (k₂ : ℝ)) ≠ 0 := by exact_mod_cast sub_ne_zero.mpr hk
      have hreal' : ((k₁ : ℝ) - (k₂ : ℝ)) * θ = (n : ℝ) := by
        simpa [Int.cast_sub] using hreal
      have hrat : θ = ((n : ℚ) / ((k₁ - k₂ : ℤ) : ℚ) : ℚ) := by
        push_cast
        field_simp [hne]
        linarith
      exact absurd ⟨(n : ℚ) / ((k₁ - k₂ : ℤ) : ℚ), hrat.symm⟩ hθ

/-! ## Part II: Polynomial Probes & Arbitrary-d-Dimensional Sinusoid Overlap -/

/-- **Theorem 6 — Polynomial Probes Escape Every Bounded Sinusoid Band:**
Unlike a horizontal straight line (`D = 0`), every real polynomial `P` of degree `D ≥ 1`
strictly escapes `[-M, M]` for all `|t| ≥ R`, hence can intersect any bounded multi-sinusoid
`S` only inside the finite window `[-R, R]`. -/
theorem polynomial_probe_escapes_bounded_sinusoid_band
    (P : Polynomial ℝ) (hdeg : 1 ≤ P.natDegree)
    (S : ℝ → ℝ) (M : ℝ) (hM : 0 ≤ M) (hS : ∀ t, |S t| ≤ M) :
    let R := max 1 ((M + 1 + ∑ j ∈ Finset.range P.natDegree, |P.coeff j|) / |P.leadingCoeff|)
    0 < R ∧ ∀ t : ℝ, R ≤ |t| → M < |P.eval t| ∧ P.eval t ≠ S t := by
  intro R
  have hlc_ne : P.leadingCoeff ≠ 0 := by
    intro h0
    have hP0 : P = 0 := Polynomial.leadingCoeff_eq_zero.mp h0
    rw [hP0, Polynomial.natDegree_zero] at hdeg
    omega
  have hlc_pos : 0 < |P.leadingCoeff| := abs_pos.mpr hlc_ne
  have hR_pos : 0 < R := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  refine ⟨hR_pos, fun t ht => ?_⟩
  have ht1 : 1 ≤ |t| := le_trans (le_max_left _ _) ht
  have ht_pos : 0 < |t| := lt_of_lt_of_le zero_lt_one ht1
  have hR_bound : M + 1 + ∑ j ∈ Finset.range P.natDegree, |P.coeff j| ≤ |P.leadingCoeff| * |t| := by
    have h1 : (M + 1 + ∑ j ∈ Finset.range P.natDegree, |P.coeff j|) / |P.leadingCoeff| ≤ |t| :=
      le_trans (le_max_right _ _) ht
    have h2 := mul_le_mul_of_nonneg_left h1 hlc_pos.le
    rwa [mul_div_cancel₀ _ hlc_pos.ne'] at h2
  have hsum_split : P.eval t =
      (∑ j ∈ Finset.range P.natDegree, P.coeff j * t ^ j) + P.leadingCoeff * t ^ P.natDegree := by
    rw [Polynomial.eval_eq_sum_range, Finset.sum_range_succ, Polynomial.coeff_natDegree]
  have hlower_bound :
      |∑ j ∈ Finset.range P.natDegree, P.coeff j * t ^ j| ≤
        (∑ j ∈ Finset.range P.natDegree, |P.coeff j|) * |t| ^ (P.natDegree - 1) := by
    calc |∑ j ∈ Finset.range P.natDegree, P.coeff j * t ^ j|
        ≤ ∑ j ∈ Finset.range P.natDegree, |P.coeff j * t ^ j| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ j ∈ Finset.range P.natDegree, |P.coeff j| * |t| ^ j := by
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [abs_mul, abs_pow]
      _ ≤ ∑ j ∈ Finset.range P.natDegree, |P.coeff j| * |t| ^ (P.natDegree - 1) := by
          refine Finset.sum_le_sum fun j hj => ?_
          have hle_exp : j ≤ P.natDegree - 1 := by
            have := Finset.mem_range.mp hj; omega
          exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ ht1 hle_exp) (abs_nonneg _)
      _ = (∑ j ∈ Finset.range P.natDegree, |P.coeff j|) * |t| ^ (P.natDegree - 1) := by
          rw [Finset.sum_mul]
  have hpow_ge1 : 1 ≤ |t| ^ (P.natDegree - 1) := one_le_pow₀ ht1
  have hpow_split : |t| ^ P.natDegree = |t| * |t| ^ (P.natDegree - 1) := by
    conv_lhs => rw [show P.natDegree = 1 + (P.natDegree - 1) by omega, pow_add, pow_one]
  have hrev_tri :
      |P.leadingCoeff * t ^ P.natDegree| - |∑ j ∈ Finset.range P.natDegree, P.coeff j * t ^ j| ≤
        |P.eval t| := by
    rw [hsum_split, add_comm]
    have htri := abs_sub_abs_le_abs_sub (P.leadingCoeff * t ^ P.natDegree)
      (-(∑ j ∈ Finset.range P.natDegree, P.coeff j * t ^ j))
    simpa [abs_neg, sub_neg_eq_add] using htri
  have hgt : M < |P.eval t| := by
    have hlead : |P.leadingCoeff * t ^ P.natDegree| =
        (|P.leadingCoeff| * |t|) * |t| ^ (P.natDegree - 1) := by
      rw [abs_mul, abs_pow, hpow_split]; ring
    have hM_nonneg : 0 ≤ M + 1 := by linarith
    have hdiff : (M + 1) * |t| ^ (P.natDegree - 1) ≤
        |P.leadingCoeff * t ^ P.natDegree| - |∑ j ∈ Finset.range P.natDegree, P.coeff j * t ^ j| := by
      rw [hlead]
      nlinarith [hlower_bound, hR_bound, pow_nonneg ht_pos.le (P.natDegree - 1)]
    nlinarith [hrev_tri, hdiff, hpow_ge1]
  have hne : P.eval t ≠ S t := fun heq => by
    have := hS t
    rw [← heq] at this
    linarith
  exact ⟨hgt, hne⟩

private lemma deriv_poly_add_exp (P : Polynomial ℂ) (A lam : ℂ) :
    deriv (fun z : ℂ => P.eval z + A * Complex.exp (lam * z)) =
      fun z : ℂ => (Polynomial.derivative P).eval z + (A * lam) * Complex.exp (lam * z) := by
  funext z
  have hd1 : HasDerivAt (fun w : ℂ => P.eval w) ((Polynomial.derivative P).eval z) z :=
    Polynomial.hasDerivAt P z
  have hd2 : HasDerivAt (fun w : ℂ => A * Complex.exp (lam * w))
      ((A * lam) * Complex.exp (lam * z)) z := by
    have hlin : HasDerivAt (fun w : ℂ => lam * w) lam z := by
      simpa using (hasDerivAt_id z).const_mul lam
    simpa [mul_assoc, mul_left_comm, mul_comm] using (hlin.cexp).const_mul A
  exact (hd1.add hd2).deriv

/-- **Theorem 7 — `(D + 1)`-th Derivative Annihilates Polynomial Probes and Isolates Waves:**
Iterated differentiation `deriv^[D + 1]` kills every complex polynomial `P` with
`P.natDegree ≤ D` while preserving every nonzero exponential wave `A * exp(lam * z)`. -/
theorem polynomial_deriv_annihilator_isolates_wave
    (D : ℕ) (P : Polynomial ℂ) (hP : P.natDegree ≤ D)
    (A lam z₀ : ℂ) (hA : A ≠ 0) (hlam : lam ≠ 0) :
    deriv^[D + 1] (fun z : ℂ => P.eval z + A * Complex.exp (lam * z)) z₀ =
      A * lam ^ (D + 1) * Complex.exp (lam * z₀) ∧
    A * lam ^ (D + 1) * Complex.exp (lam * z₀) ≠ 0 := by
  have hiter : ∀ (k : ℕ) (Q : Polynomial ℂ) (B : ℂ),
      deriv^[k] (fun z : ℂ => Q.eval z + B * Complex.exp (lam * z)) =
        fun z : ℂ => (Polynomial.derivative^[k] Q).eval z + (B * lam ^ k) * Complex.exp (lam * z) := by
    intro k
    induction k with
    | zero =>
      intro Q B
      funext z; simp
    | succ k ih =>
      intro Q B
      rw [Function.iterate_succ_apply, deriv_poly_add_exp, ih]
      funext z
      rw [Function.iterate_succ_apply]
      ring
  have hkill : ∀ (k : ℕ) (Q : Polynomial ℂ), Q.natDegree < k → Polynomial.derivative^[k] Q = 0 := by
    intro k
    induction k with
    | zero => intro _ h; omega
    | succ k ih =>
      intro Q hQ
      rw [Function.iterate_succ_apply]
      by_cases hQ0 : Q.natDegree = 0
      · have hder0 : Polynomial.derivative Q = 0 := by
          rw [Polynomial.eq_C_of_natDegree_eq_zero hQ0, Polynomial.derivative_C]
        rw [hder0]
        cases k with
        | zero => rfl
        | succ k' => exact ih 0 (by simp)
      · exact ih (Polynomial.derivative Q)
          (lt_of_lt_of_le (Polynomial.natDegree_derivative_lt hQ0) (by omega))
  have hres := congrFun (hiter (D + 1) P A) z₀
  rw [hkill (D + 1) P (by omega), Polynomial.eval_zero, zero_add] at hres
  have hne : A * lam ^ (D + 1) * Complex.exp (lam * z₀) ≠ 0 :=
    mul_ne_zero (mul_ne_zero hA (pow_ne_zero _ hlam)) (Complex.exp_ne_zero _)
  exact ⟨hres, hne⟩

/-- Single-axis finite difference operator `Δ_r^{(h)} F(x) = F(x + h e_r) - F(x)`. -/
def coordDiff {d : ℕ} (r : Fin d) (h : ℝ) (F : (Fin d → ℝ) → ℂ) (x : Fin d → ℝ) : ℂ :=
  F (Function.update x r (x r + h)) - F x

/-- Full `d`-fold commuting Čech overlap difference operator `∏_{r : Fin d} Δ_r^{(h r)}`. -/
def fullOverlapDiff {d : ℕ} (h : Fin d → ℝ) (F : (Fin d → ℝ) → ℂ) : (Fin d → ℝ) → ℂ :=
  (List.finRange d).foldr (fun r acc => coordDiff r (h r) acc) F

lemma coordDiff_zero {d : ℕ} (r : Fin d) (h : ℝ) :
    coordDiff r h (fun _ => (0 : ℂ)) = fun _ => 0 := by
  funext x; simp [coordDiff]

lemma coordDiff_add {d : ℕ} (r : Fin d) (h : ℝ) (F G : (Fin d → ℝ) → ℂ) :
    coordDiff r h (fun x => F x + G x) = fun x => coordDiff r h F x + coordDiff r h G x := by
  funext x; simp [coordDiff]; ring

lemma coordDiff_const_mul {d : ℕ} (r : Fin d) (h : ℝ) (c : ℂ) (F : (Fin d → ℝ) → ℂ) :
    coordDiff r h (fun x => c * F x) = fun x => c * coordDiff r h F x := by
  funext x; simp [coordDiff]; ring

lemma coordDiff_eq_zero_of_indep {d : ℕ} (r : Fin d) (h : ℝ) {g : (Fin d → ℝ) → ℂ}
    (hg : ∀ x v, g (Function.update x r v) = g x) :
    coordDiff r h g = fun _ => 0 := by
  funext x; simp [coordDiff, hg]

lemma coordDiff_preserves_indep {d : ℕ} (r r₀ : Fin d) (h : ℝ) {g : (Fin d → ℝ) → ℂ}
    (hg : ∀ x v, g (Function.update x r₀ v) = g x) :
    ∀ x v, coordDiff r h g (Function.update x r₀ v) = coordDiff r h g x := by
  intro x v
  by_cases hrr : r = r₀
  · subst hrr
    simp [coordDiff, hg]
  · simp only [coordDiff, hg]
    have hupd : Function.update (Function.update x r₀ v) r ((Function.update x r₀ v) r + h) =
        Function.update (Function.update x r (x r + h)) r₀ v := by
      rw [Function.update_of_ne hrr, Function.update_comm (Ne.symm hrr)]
    rw [hupd, hg]

private lemma foldr_coordDiff_zero {d : ℕ} (h : Fin d → ℝ) (rs : List (Fin d)) :
    rs.foldr (fun r acc => coordDiff r (h r) acc) (fun _ => (0 : ℂ)) = fun _ => 0 := by
  induction rs with
  | nil => rfl
  | cons r rest ih => simp [ih, coordDiff_zero]

private lemma foldr_coordDiff_add {d : ℕ} (h : Fin d → ℝ) (rs : List (Fin d))
    (F G : (Fin d → ℝ) → ℂ) :
    rs.foldr (fun r acc => coordDiff r (h r) acc) (fun x => F x + G x) =
      fun x => rs.foldr (fun r acc => coordDiff r (h r) acc) F x +
        rs.foldr (fun r acc => coordDiff r (h r) acc) G x := by
  induction rs with
  | nil => rfl
  | cons r rest ih => simp [ih, coordDiff_add]

private lemma foldr_coordDiff_eq_zero_of_mem {d : ℕ} (h : Fin d → ℝ)
    (rs : List (Fin d)) {r₀ : Fin d} (hmem : r₀ ∈ rs) {g : (Fin d → ℝ) → ℂ}
    (hg : ∀ x v, g (Function.update x r₀ v) = g x) :
    rs.foldr (fun r acc => coordDiff r (h r) acc) g = fun _ => 0 := by
  induction rs with
  | nil => cases hmem
  | cons r rest ih =>
    simp only [List.foldr_cons]
    rcases List.mem_cons.mp hmem with rfl | hrest
    · have hindep : ∀ (ls : List (Fin d)) {f : (Fin d → ℝ) → ℂ},
          (∀ x v, f (Function.update x r₀ v) = f x) →
          ∀ x v, (ls.foldr (fun s acc => coordDiff s (h s) acc) f) (Function.update x r₀ v) =
            (ls.foldr (fun s acc => coordDiff s (h s) acc) f) x := by
        intro ls
        induction ls with
        | nil => intro f hf; exact hf
        | cons s srest ihs =>
          intro f hf
          exact coordDiff_preserves_indep s r₀ (h s) (ihs hf)
      exact coordDiff_eq_zero_of_indep r₀ (h r₀) (hindep rest hg)
    · rw [ih hrest, coordDiff_zero]

private lemma foldr_coordDiff_sum {d : ℕ} {ι : Type*} (h : Fin d → ℝ) (rs : List (Fin d))
    (s : Finset ι) (g : ι → (Fin d → ℝ) → ℂ) :
    rs.foldr (fun r acc => coordDiff r (h r) acc) (fun x => ∑ i ∈ s, g i x) =
      fun x => ∑ i ∈ s, rs.foldr (fun r acc => coordDiff r (h r) acc) (g i) x := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simpa using foldr_coordDiff_zero h rs
  | @insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    rw [foldr_coordDiff_add h rs, ih]

private lemma coordDiff_planeWave {d : ℕ} (ω h : Fin d → ℝ) (r : Fin d) (x : Fin d → ℝ) :
    let E : (Fin d → ℝ) → ℂ := fun y => Complex.exp (Complex.I * ∑ j : Fin d, (ω j : ℂ) * (y j : ℂ))
    coordDiff r (h r) E x = (Complex.exp (Complex.I * (ω r : ℂ) * (h r : ℂ)) - 1) * E x := by
  intro E
  have hsum : ∑ j : Fin d, (ω j : ℂ) * ((Function.update x r (x r + h r) j : ℝ) : ℂ) =
      (∑ j : Fin d, (ω j : ℂ) * (x j : ℂ)) + (ω r : ℂ) * (h r : ℂ) := by
    have hdiff : ∀ j : Fin d,
        (ω j : ℂ) * ((Function.update x r (x r + h r) j : ℝ) : ℂ) =
          (ω j : ℂ) * (x j : ℂ) + if j = r then (ω r : ℂ) * (h r : ℂ) else 0 := by
      intro j
      by_cases hj : j = r
      · subst hj; simp; ring
      · simp [hj]
    simp_rw [hdiff]
    rw [Finset.sum_add_distrib, Finset.sum_ite_eq']
    simp
  have hexp : E (Function.update x r (x r + h r)) =
      Complex.exp (Complex.I * (ω r : ℂ) * (h r : ℂ)) * E x := by
    dsimp [E]
    rw [hsum, mul_add, Complex.exp_add, mul_comm]
    congr 2
    ring
  dsimp [coordDiff]
  rw [hexp]
  ring

/-- **Theorem 8 — Arbitrary-`d` Čech Sinusoid Overlap Annihilator & Exact Wave Eigenvalue (`∀ d : ℕ`):**
For every dimension `d : ℕ`, the `d`-fold commuting difference operator `fullOverlapDiff h`:
1. identically annihilates every finite sum of lower-dimensional overlaps (each missing at least
   one coordinate axis `r_i : Fin d`), isolating the pure `d`-way overlap core `Λ_d`;
2. acts on every `d`-dimensional overlapping wave `E_ω(x) = exp(I * ∑ r, ω r * x r)` as exact
   scalar multiplication by `∏ r : Fin d, (exp(I * ω r * h r) - 1)`. -/
theorem arbitrary_dim_overlap_diff_annihilator_and_wave_eigenvalue {d : ℕ} {ι : Type*}
    (h ω : Fin d → ℝ) (s : Finset ι) (g : ι → (Fin d → ℝ) → ℂ)
    (hsub : ∀ i ∈ s, ∃ r₀ : Fin d, ∀ x v, g i (Function.update x r₀ v) = g i x)
    (Λ_d : (Fin d → ℝ) → ℂ) :
    let E : (Fin d → ℝ) → ℂ := fun y => Complex.exp (Complex.I * ∑ j : Fin d, (ω j : ℂ) * (y j : ℂ))
    fullOverlapDiff h (fun x => (∑ i ∈ s, g i x) + Λ_d x) = fullOverlapDiff h Λ_d ∧
    ∀ x : Fin d → ℝ,
      fullOverlapDiff h E x =
        (∏ r : Fin d, (Complex.exp (Complex.I * (ω r : ℂ) * (h r : ℂ)) - 1)) * E x := by
  intro E
  constructor
  · dsimp [fullOverlapDiff]
    rw [foldr_coordDiff_add, foldr_coordDiff_sum]
    funext x
    have hzero_sum : ∑ i ∈ s,
        (List.finRange d).foldr (fun r acc => coordDiff r (h r) acc) (g i) x = 0 := by
      refine Finset.sum_eq_zero fun i hi => ?_
      obtain ⟨r₀, hr₀⟩ := hsub i hi
      have hkill := foldr_coordDiff_eq_zero_of_mem h (List.finRange d) (List.mem_finRange r₀) hr₀
      exact congrFun hkill x
    dsimp only
    rw [hzero_sum, zero_add]
  · have hfold_wave : ∀ rs : List (Fin d),
        rs.foldr (fun r acc => coordDiff r (h r) acc) E =
          fun x => (rs.map fun r => Complex.exp (Complex.I * (ω r : ℂ) * (h r : ℂ)) - 1).prod * E x := by
      intro rs
      induction rs with
      | nil => funext x; simp
      | cons r rest ih =>
        simp only [List.foldr_cons, ih, coordDiff_const_mul, List.map_cons, List.prod_cons]
        funext x
        rw [coordDiff_planeWave]
        ring
    intro x
    have hx := congrFun (hfold_wave (List.finRange d)) x
    have hprod_eq :
        ((List.finRange d).map fun r => Complex.exp (Complex.I * (ω r : ℂ) * (h r : ℂ)) - 1).prod =
          ∏ r : Fin d, (Complex.exp (Complex.I * (ω r : ℂ) * (h r : ℂ)) - 1) := by
      rw [← Fin.prod_univ_def]
    simpa [fullOverlapDiff, hprod_eq] using hx

#print axioms prime_fermat_odd_zetaSpiral_zero
#print axioms euler_pinch_periodic_imaginary_zeros
#print axioms primeSqInnovChar_isHodge_and_not_pairJoin
#print axioms isPrimitive_iff_apply_one_add_prime_ne_one
#print axioms primeSqInnovChar_primitive_iff_and_dichotomy
#print axioms cyclotomic_cm_phase_lock_vs_non_cm_infinite_winding
#print axioms polynomial_probe_escapes_bounded_sinusoid_band
#print axioms polynomial_deriv_annihilator_isolates_wave
#print axioms arbitrary_dim_overlap_diff_annihilator_and_wave_eigenvalue

end FermatZetaSpiralClassComparison
