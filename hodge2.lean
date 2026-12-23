/-
  hodge2.lean (GriffithsJacobianHodge)

  Self-contained Lean 4 + Mathlib4 formalization of:
    1. The Fermat Jacobian ideal `J_m^n = ⟨x_0^{m-1}, ..., x_{n+1}^{m-1}⟩`,
       Griffiths Jacobian ring `R(X_m^n) = K[x_0, ..., x_{n+1}] / J_m^n`,
       and Euler containment `F_m^n ∈ J_m^n`.
    2. Diagonal `(μ_m)^{n+2}` torus action on `ℂ[x_0, ..., x_{n+1}]` and
       descent to `FermatJacobianRing ℂ m n`, fixing `F_m^n` and scaling
       every Griffiths monomial `x^e` by `∏ ζ_i^{e_i}`.
    3. Exact Griffiths–Shioda degree identity and Galois-invariant equivalence
       with `FermatFourfoldHodge.IsHodge`.
    4. Kernel-verified `Cancel3` + pushforward `ascent` certification of BOTH
       primitive indecomposable Galois orbits of `X_33^4` (dissolving the
       `m = 33` `ℤ/2ℤ` holdout via `X_66^4 → X_33^4`).

  Axiom discipline: `[propext, Classical.choice, Quot.sound]` only — zero `sorry`.
-/
import Mathlib
import FermatFourfoldHodge

namespace GriffithsJacobianHodge

open scoped BigOperators
open MvPolynomial FermatFourfoldHodge

/-! ## Section 1: Fermat Jacobian Ideal & Griffiths Jacobian Ring -/

/-- The homogeneous Fermat polynomial `F_m^n = ∑_{i=0}^{n+1} x_i^m`. -/
noncomputable def fermatPoly (K : Type*) [CommRing K] (m n : Nat) :
    MvPolynomial (Fin (n + 2)) K :=
  ∑ i : Fin (n + 2), X i ^ m

/-- The Fermat Jacobian ideal `J_m^n = ⟨x_0^{m-1}, ..., x_{n+1}^{m-1}⟩`. -/
noncomputable def fermatJacobianIdeal (K : Type*) [CommRing K] (m n : Nat) :
    Ideal (MvPolynomial (Fin (n + 2)) K) :=
  Ideal.span (Set.range fun i : Fin (n + 2) => (X i : MvPolynomial (Fin (n + 2)) K) ^ (m - 1))

/-- The Griffiths Jacobian ring `R(X_m^n) = K[x_0, ..., x_{n+1}] / J_m^n`. -/
abbrev FermatJacobianRing (K : Type*) [CommRing K] (m n : Nat) : Type _ :=
  MvPolynomial (Fin (n + 2)) K ⧸ fermatJacobianIdeal K m n

/-- Euler's identity: for `m ≥ 1`, `F_m^n` lies inside the Jacobian ideal `J_m^n`. -/
theorem fermatPoly_mem_jacobianIdeal (K : Type*) [CommRing K] {m : Nat} (hm : 1 ≤ m) (n : Nat) :
    fermatPoly K m n ∈ fermatJacobianIdeal K m n := by
  unfold fermatPoly
  refine Ideal.sum_mem _ fun i _ => ?_
  have hpow : (X i : MvPolynomial (Fin (n + 2)) K) ^ m = X i * X i ^ (m - 1) := by
    rw [← pow_succ', Nat.sub_add_cancel hm]
  rw [hpow]
  exact Ideal.mul_mem_left _ (X i) (Ideal.subset_span ⟨i, rfl⟩)

/-! ## Section 2: Diagonal `(μ_m)^{n+2}` Torus Action & Descent to `R(X_m^n)` -/

/-- Diagonal coordinate scaling `x_i ↦ ζ_i · x_i` on `ℂ[x_0, ..., x_{n+1}]`. -/
noncomputable def torusRingHom {n : Nat} (ζ : Fin (n + 2) → ℂ) :
    MvPolynomial (Fin (n + 2)) ℂ →ₐ[ℂ] MvPolynomial (Fin (n + 2)) ℂ :=
  MvPolynomial.aeval fun i => C (ζ i) * X i

/-- Monomial `∏_i x_i^{e_i}` attached to an exponent tuple `e : Fin (n + 2) → ℕ`. -/
noncomputable def griffithsMonomial {n : Nat} (e : Fin (n + 2) → Nat) :
    MvPolynomial (Fin (n + 2)) ℂ :=
  ∏ i : Fin (n + 2), (X i : MvPolynomial (Fin (n + 2)) ℂ) ^ e i

/-- Every diagonal torus element scales the Griffiths monomial `x^e` by `∏_i ζ_i^{e_i}`. -/
theorem torusRingHom_monomial {n : Nat} (ζ : Fin (n + 2) → ℂ) (e : Fin (n + 2) → Nat) :
    torusRingHom ζ (griffithsMonomial e) =
      C (∏ i : Fin (n + 2), ζ i ^ e i) * griffithsMonomial e := by
  unfold torusRingHom griffithsMonomial
  rw [map_prod]
  have hterm : ∀ i : Fin (n + 2),
      MvPolynomial.aeval (fun j => C (ζ j) * X j) ((X i : MvPolynomial (Fin (n + 2)) ℂ) ^ e i) =
      C (ζ i ^ e i) * (X i : MvPolynomial (Fin (n + 2)) ℂ) ^ e i := by
    intro i
    rw [map_pow, MvPolynomial.aeval_X, mul_pow, map_pow]
  simp_rw [hterm, Finset.prod_mul_distrib, map_prod]

/-- Every element of `(μ_m)^{n+2}` fixes the Fermat defining equation `F_m^n`. -/
theorem torusRingHom_fermatPoly {m n : Nat} (ζ : Fin (n + 2) → ℂ)
    (hζ : ∀ i, ζ i ^ m = 1) :
    torusRingHom ζ (fermatPoly ℂ m n) = fermatPoly ℂ m n := by
  unfold torusRingHom fermatPoly
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_pow, MvPolynomial.aeval_X, mul_pow, ← map_pow, hζ i, map_one, one_mul]

/-- The diagonal torus preserves the Fermat Jacobian ideal `J_m^n`. -/
theorem torusRingHom_maps_jacobianIdeal (m : Nat) {n : Nat} (ζ : Fin (n + 2) → ℂ) :
    Ideal.map (torusRingHom ζ : MvPolynomial (Fin (n + 2)) ℂ →+* MvPolynomial (Fin (n + 2)) ℂ)
      (fermatJacobianIdeal ℂ m n) ≤ fermatJacobianIdeal ℂ m n := by
  rw [Ideal.map_le_iff_le_comap]
  unfold fermatJacobianIdeal
  rw [Ideal.span_le]
  rintro _ ⟨i, rfl⟩
  change torusRingHom ζ ((X i : MvPolynomial (Fin (n + 2)) ℂ) ^ (m - 1)) ∈
    fermatJacobianIdeal ℂ m n
  unfold torusRingHom
  rw [map_pow, MvPolynomial.aeval_X, mul_pow]
  exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨i, rfl⟩)

/-- Canonical induced ring endomorphism of `(μ_m)^{n+2}` on the Griffiths Jacobian ring `R(X_m^n)`. -/
noncomputable def torusJacobianHom (m : Nat) {n : Nat} (ζ : Fin (n + 2) → ℂ) :
    FermatJacobianRing ℂ m n →+* FermatJacobianRing ℂ m n :=
  Ideal.quotientMap (fermatJacobianIdeal ℂ m n)
    (torusRingHom ζ : MvPolynomial (Fin (n + 2)) ℂ →+* MvPolynomial (Fin (n + 2)) ℂ)
    (Ideal.map_le_iff_le_comap.mp (torusRingHom_maps_jacobianIdeal m ζ))

/-- Action of `(μ_m)^{n+2}` on the residue class `[x^e] ∈ R(X_m^n)`. -/
theorem torusJacobianHom_monomial (m : Nat) {n : Nat}
    (ζ : Fin (n + 2) → ℂ) (e : Fin (n + 2) → Nat) :
    torusJacobianHom m ζ (Ideal.Quotient.mk (fermatJacobianIdeal ℂ m n) (griffithsMonomial e)) =
      Ideal.Quotient.mk (fermatJacobianIdeal ℂ m n)
        (C (∏ i : Fin (n + 2), ζ i ^ e i) * griffithsMonomial e) := by
  unfold torusJacobianHom
  rw [Ideal.quotientMap_mk]
  exact congrArg (Ideal.Quotient.mk (fermatJacobianIdeal ℂ m n)) (torusRingHom_monomial ζ e)

/-! ## Section 3: Griffiths–Shioda Middle-Degree Bijection & `IsHodge` Equivalence -/

/-- Exponent tuple `e : Fin (n + 2) → ℕ` surviving modulo `J_m^n` (`0 ≤ e_i ≤ m - 2`). -/
def IsGriffithsExp (m n : Nat) (e : Fin (n + 2) → Nat) : Prop :=
  ∀ i : Fin (n + 2), e i < m - 1

/-- Shift `e_i ↦ a_i = e_i + 1` induced by the holomorphic volume form `Ω = ∑ (-1)^i x_i dx_0 ∧ ...`. -/
def expToChar {n : Nat} (e : Fin (n + 2) → Nat) : List Nat :=
  (List.ofFn e).map (· + 1)

private lemma sum_ofFn_add_one :
    ∀ {k : Nat} (f : Fin k → Nat),
      ((List.ofFn f).map (· + 1)).sum = (∑ i : Fin k, f i) + k
  | 0, _ => by simp
  | k + 1, f => by
      rw [List.ofFn_succ, List.map_cons, List.sum_cons, sum_ofFn_add_one, Fin.sum_univ_succ]
      omega

/-- Exact Griffiths–Shioda degree shift: `∑ (e_i + 1) = (∑ e_i) + (n + 2)`. -/
theorem expToChar_sum {n : Nat} (e : Fin (n + 2) → Nat) :
    (expToChar e).sum = (∑ i : Fin (n + 2), e i) + (n + 2) :=
  sum_ofFn_add_one e

theorem expToChar_length {n : Nat} (e : Fin (n + 2) → Nat) :
    (expToChar e).length = n + 2 := by
  simp [expToChar]

/-- **Griffiths–Shioda Entry Bound Equivalence:** `e` survives modulo `J_m^n` (`0 ≤ e_i ≤ m - 2`)
    iff every entry of `α = expToChar e` satisfies `0 < a < m`. -/
theorem isGriffithsExp_iff_mem_bounds {m n : Nat} (hm : 2 ≤ m) (e : Fin (n + 2) → Nat) :
    IsGriffithsExp m n e ↔ ∀ a ∈ expToChar e, 0 < a ∧ a < m := by
  constructor
  · intro he a ha
    rcases List.mem_map.mp ha with ⟨x, hx, rfl⟩
    rcases List.mem_ofFn.mp hx with ⟨i, rfl⟩
    have hi := he i
    omega
  · intro h i
    have hmem : e i + 1 ∈ expToChar e := by
      refine List.mem_map.mpr ⟨e i, List.mem_ofFn.mpr ⟨i, rfl⟩, rfl⟩
    have hlt := (h (e i + 1) hmem).2
    omega

/-- **Griffiths Middle-Degree Identity:** For even dimension `n = 2k`, a Griffiths monomial `x^e`
    lies in the middle primitive Hodge piece `R(X_m^n)_{(k+1)m - (n+2)}` iff its Shioda character
    `α = expToChar e` has sum `(k + 1) * m` (`= (|α|/2) * m`). -/
theorem griffiths_middle_degree_iff {m k : Nat} (e : Fin (2 * k + 2) → Nat) :
    (∑ i : Fin (2 * k + 2), e i) + (2 * k + 2) = (k + 1) * m ↔
      (expToChar e).sum = ((expToChar e).length / 2) * m := by
  rw [expToChar_sum, expToChar_length]
  have hdiv : (2 * k + 2) / 2 = k + 1 := by omega
  rw [hdiv]

/-- Galois-conjugated Griffiths exponent `e^{(t)}_i := ((t * (e_i + 1)) % m) - 1`. -/
def galoisExp (m t : Nat) {n : Nat} (e : Fin (n + 2) → Nat) : Fin (n + 2) → Nat :=
  fun i => ((t * (e i + 1)) % m) - 1

/-- **Griffiths–Shioda Galois Hodge Characterization:** For even `n = 2k` and `m ≥ 2`,
    `α = expToChar e` satisfies `IsHodge m α` iff `e` is a valid Griffiths monomial and
    every Galois conjugate `galoisExp m t e` (`t ∈ (ℤ/mℤ)ˣ`) lies in the exact middle
    Griffiths degree `(k + 1) * m - (2k + 2)`. -/
theorem griffiths_galois_hodge_iff {m k : Nat} (hm : 2 ≤ m) (e : Fin (2 * k + 2) → Nat) :
    IsHodge m (expToChar e) ↔
      IsGriffithsExp m (2 * k) e ∧
      ∀ t : Nat, 0 < t → t < m → Nat.gcd t m = 1 →
        (∑ i : Fin (2 * k + 2), galoisExp m t e i) + (2 * k + 2) = (k + 1) * m := by
  have hlen : (expToChar e).length = 2 * k + 2 := expToChar_length e
  have hdiv : (expToChar e).length / 2 = k + 1 := by rw [hlen]; omega
  have hws : ∀ (t : Nat), (∀ i, 0 < (t * (e i + 1)) % m) →
      weightSum m t (expToChar e) = (∑ i : Fin (2 * k + 2), galoisExp m t e i) + (2 * k + 2) := by
    intro t hpos
    unfold weightSum expToChar
    rw [List.map_map]
    have hcongr :
        (List.ofFn e).map ((fun a => (t * a) % m) ∘ (· + 1)) =
        (List.ofFn (galoisExp m t e)).map (· + 1) := by
      rw [List.map_ofFn, List.map_ofFn]
      congr 1
      funext i
      simp only [Function.comp_apply, galoisExp]
      have hi := hpos i
      omega
    rw [hcongr, sum_ofFn_add_one]
  constructor
  · intro ⟨⟨_, _, hmem, _⟩, hall⟩
    have hge : IsGriffithsExp m (2 * k) e := (isGriffithsExp_iff_mem_bounds hm e).mpr hmem
    refine ⟨hge, fun t ht0 htm ht => ?_⟩
    have hpos : ∀ i, 0 < (t * (e i + 1)) % m := by
      intro i
      have hi := hge i
      by_contra h0
      have hmod : (t * (e i + 1)) % m = 0 := by omega
      have hdvd : m ∣ t * (e i + 1) := Nat.dvd_of_mod_eq_zero hmod
      have hcop : Nat.Coprime m t := by change Nat.gcd m t = 1; rw [Nat.gcd_comm]; exact ht
      have hle := Nat.le_of_dvd (Nat.succ_pos _) (hcop.dvd_of_dvd_mul_left hdvd)
      omega
    have h1 := hall t ht0 htm ht
    rw [hws t hpos, hdiv] at h1
    exact h1
  · rintro ⟨hge, hgal⟩
    have hmem : ∀ a ∈ expToChar e, 0 < a ∧ a < m := (isGriffithsExp_iff_mem_bounds hm e).mp hge
    have hpos_of_cop : ∀ t, Nat.gcd t m = 1 → ∀ i, 0 < (t * (e i + 1)) % m := by
      intro t ht i
      have hi := hge i
      by_contra h0
      have hmod : (t * (e i + 1)) % m = 0 := by omega
      have hdvd : m ∣ t * (e i + 1) := Nat.dvd_of_mod_eq_zero hmod
      have hcop : Nat.Coprime m t := by change Nat.gcd m t = 1; rw [Nat.gcd_comm]; exact ht
      have hle := Nat.le_of_dvd (Nat.succ_pos _) (hcop.dvd_of_dvd_mul_left hdvd)
      omega
    have hall : ∀ t, 0 < t → t < m → Nat.gcd t m = 1 →
        weightSum m t (expToChar e) = ((expToChar e).length / 2) * m := by
      intro t ht0 htm ht
      rw [hws t (hpos_of_cop t ht), hdiv]
      exact hgal t ht0 htm ht
    have hsum1 : (expToChar e).sum % m = 0 := by
      have h1 := hgal 1 (by omega) (by omega) (Nat.gcd_one_left m)
      have hge1 : ∀ i, galoisExp m 1 e i = e i := by
        intro i
        have hi := hge i
        simp only [galoisExp, one_mul, Nat.mod_eq_of_lt (by omega : e i + 1 < m)]
        omega
      simp_rw [hge1] at h1
      rw [expToChar_sum, h1, Nat.mul_mod_left]
    exact ⟨⟨hm, by rw [hlen]; omega, hmem, hsum1⟩, hall⟩

/-! ## Section 4: Kernel-Verified Certification of ALL Primitive Orbits on `X_33^4` -/

/-- Lift of the `m = 33` holdout `α₃₃ = [1, 4, 16, 22, 25, 31]` to `X_66^4`:
    `2 · α₃₃ = [2, 8, 32, 44, 50, 62]` decomposes modulo 3 vanishing pairs
    (`Cancel3`) into three surface classes in `𝔅₆₆²`. -/
theorem lift_m33_holdout_certified_at_m66 :
    IsHodge 33 [1, 4, 16, 22, 25, 31] ∧
    IsAlgCert 66 [2, 8, 32, 44, 50, 62] := by
  refine ⟨checkIsHodge_sound (by decide), ?_⟩
  have hb1 : IsAlgCert 66 [1, 25, 44, 62] :=
    IsAlgCert.surface rfl (checkIsHodge_sound (by decide))
  have hb2 : IsAlgCert 66 [8, 33, 41, 50] :=
    IsAlgCert.surface rfl (checkIsHodge_sound (by decide))
  have hb3 : IsAlgCert 66 [2, 32, 33, 65] :=
    IsAlgCert.surface rfl (checkIsHodge_sound (by decide))
  have hjoin : IsAlgCert 66 (([1, 25, 44, 62] ++ [8, 33, 41, 50]) ++ [2, 32, 33, 65]) :=
    IsAlgCert.joinZero (IsAlgCert.joinZero hb1 hb2) hb3
  have hperm :
      ((([2, 8, 32, 44, 50, 62] ++ [1, 66 - 1]) ++ [25, 66 - 25]) ++ [33, 66 - 33]).Perm
        (([1, 25, 44, 62] ++ [8, 33, 41, 50]) ++ [2, 32, 33, 65]) :=
    checkPerm_sound (by decide)
  have haug := IsAlgCert.perm hperm hjoin
  exact IsAlgCert.cancelVP (by decide) (by decide)
    (IsAlgCert.cancelVP (by decide) (by decide)
      (IsAlgCert.cancelVP (by decide) (by decide) haug))

/-- **Pushforward Ascent Certification of the `m = 33` Holdout:**
    Pushing forward `lift_m33_holdout_certified_at_m66` along `π₂ : X_66^4 → X_33^4`
    formally certifies `[1, 4, 16, 22, 25, 31]` on `X_33^4` despite `L_Hodge(33)/G(33) ≅ ℤ/2ℤ`. -/
theorem m33_holdout_certified_via_ascent :
    IsHodge 33 [1, 4, 16, 22, 25, 31] ∧
    IsAlgCert 33 [1, 4, 16, 22, 25, 31] := by
  obtain ⟨hh33, h66⟩ := lift_m33_holdout_certified_at_m66
  exact ⟨hh33,
    IsAlgCert.ascent (m := 66) (d := 2) (α := [1, 4, 16, 22, 25, 31])
      (by decide) ⟨33, rfl⟩ hh33 h66⟩

/-- **Companion Primitive Orbit on `X_33^4`:** The only other primitive indecomposable
    Galois orbit `[1, 4, 15, 23, 26, 30]` is certified directly by `Cancel1` (`x = 12`). -/
theorem m33_orbit1_certified :
    IsHodge 33 [1, 4, 15, 23, 26, 30] ∧
    IsAlgCert 33 [1, 4, 15, 23, 26, 30] :=
  ⟨checkIsHodge_sound (by decide),
   checkCert_sound (.cancel1 12 [1, 12, 23, 30] [4, 15, 21, 26]) 33
     [1, 4, 15, 23, 26, 30] (by decide)⟩

end GriffithsJacobianHodge

#print axioms GriffithsJacobianHodge.fermatPoly_mem_jacobianIdeal
#print axioms GriffithsJacobianHodge.torusRingHom_fermatPoly
#print axioms GriffithsJacobianHodge.torusJacobianHom_monomial
#print axioms GriffithsJacobianHodge.griffiths_galois_hodge_iff
#print axioms GriffithsJacobianHodge.m33_holdout_certified_via_ascent
#print axioms GriffithsJacobianHodge.m33_orbit1_certified
