/-
  hodge232.lean (BridgeB3ShiodaSemigroupPropagationAllDimensions)

  Self-contained Lean 4 + Mathlib4 formalization of **Bridge B3** (`rationalhodge_equations-3.pdf`
  §6.4): Shioda's inductive semigroup structure `(P_m)` on Fermat Hodge characters `𝔅_m^n`,
  the constructive all-dimension propagation theorem (`n = 2ℓ, ℓ → ∞`), decidable generator &
  prime-power verification (`m = 3, 4, 5, 6` and prime powers `m = 3, 4, 5, 7, 8, 9`), and
  **unconditional all-dimension algebraic certification theorems (`∀ ℓ : ℕ`)** for `m = 3, 4, 5, 6`!

  Main results certified:
    1. **Shioda Semigroup Structure on `𝔅_m^n` (`shioda_semigroup_join_inB` & `pm_join_propagation`):**
       Formalizes `InB m n α` (`α ∈ 𝔅_m^n`, even `n`, `α.length = n + 2`, `W_m(t, α) = (n/2 + 1) m`
       for all `t ∈ (ℤ/mℤ)×`) and proves that if `α ∈ 𝔅_m^{n₁}` and `β ∈ 𝔅_m^{n₂}` are
       algebraically certified (`IsAlgCert m`), their Shioda join `α ++ β` lies in `𝔅_m^{n₁ + n₂ + 2}`
       and is algebraically certified (`IsAlgCert m (α ++ β)`), together with Case-2 nonzero gluing
       (`(n₁, n₂) ↦ n₁ + n₂`) and soundness `isAlgCert_isHodge` (`IsAlgCert m α → IsHodge m α`).

    2. **Constructive All-Dimension Bridge B3 Induction Theorem
       (`bridge_B3_semigroup_all_even_dimensions_induction` &
        `bridge_B3_shioda_totient_bound_all_dimensions`):**
       Proves by strong induction on `ℓ : ℕ` that ANY degree `m` whose semigroup of Fermat Hodge
       characters is generated in dimensions `n ≤ N₀` (in particular Shioda's classical bound
       `N₀ = 2 (φ(m) - 1)`) and whose base characters in even dimensions `2k ≤ N₀` satisfy
       `IsAlgCert m` propagates algebraic certification to **ALL even dimensions `n = 2ℓ` (`ℓ → ∞`)**,
       and lifts through `AllDimFermatCohomologyBridge` to `HodgeSpace m (2ℓ) ≤ AlgCycles m (2ℓ)`
       for all `ℓ : ℕ`.

    3. **Decidable Generator & Prime-Power Audit + Unconditional All-Dimension (`∀ ℓ : ℕ`) Closure
       for `m = 3, 4, 5, 6`:**
       - Computable sorted character enumerator `enumSortedB m n`, decidable semigroup-decomposition
         auditor `indecomposableGeneratorsB m n`, decidable certificate checker `checkBaseCert`,
         and prime-power detector `isPrimePowerBool`, verified via pure kernel `decide` (zero
         `native_decide`) across `m = 3, 4, 5, 6` and prime powers `m = 7, 8 (2³), 9 (3²)`;
       - Unconditional proofs of `ShiodaSemigroupGeneratedUpTo` for `m = 3` (`N₀ = 0`),
         `m = 4 = 2²` (`N₀ = 0`), `m = 5` (`N₀ = 0`), and `m = 6` (`N₀ = 4`, plus full Case-1/Case-2
         Shioda bound `N₀ = 2(φ(6) - 1) = 2`), yielding unconditional `∀ ℓ : ℕ` certification
         `fermat_low_degrees_3_4_5_6_all_even_dimensions_certified`!

  Axiom discipline: standard `[propext, Classical.choice, Quot.sound]` only —
  zero `sorry`, zero `native_decide`, zero custom axioms, zero warnings.
-/
import Mathlib

namespace BridgeB3ShiodaSemigroupPropagationAllDimensions

/-! ============================================================================
    SECTION 1 — FERMAT HODGE CHARACTERS `𝔅_m^n` & SHIODA SEMIGROUP JOIN (`P_m`)
    ============================================================================ -/

section ShiodaSemigroup

/-- Shioda Hodge weight sum `W_m(t, α) = ∑_{a ∈ α} ((t * a) mod m)`. -/
def weightSum (m t : Nat) (α : List Nat) : Nat :=
  (α.map fun a => (t * a) % m).sum

/-- Character group `𝔄_m^n` of the `n`-dimensional Fermat hypersurface `X_m^n ⊂ ℙ^{n+1}`:
    `m ≥ 2`, `n` even, `α` of length `n + 2` with entries in `{1, ..., m - 1}` and `∑ α_i ≡ 0 (mod m)`. -/
def InA (m n : Nat) (α : List Nat) : Prop :=
  2 ≤ m ∧ n % 2 = 0 ∧ α.length = n + 2 ∧ (∀ a ∈ α, 0 < a ∧ a < m) ∧ α.sum % m = 0

/-- Shioda Hodge character set `𝔅_m^n`: characters `α ∈ 𝔄_m^n` satisfying
    `W_m(t, α) = (n / 2 + 1) * m` for every unit `t ∈ (ℤ/mℤ)×` (middle Hodge type `(n/2, n/2)`). -/
def InB (m n : Nat) (α : List Nat) : Prop :=
  InA m n α ∧
  ∀ t : Nat, 0 < t → t < m → Nat.gcd t m = 1 →
    weightSum m t α = (n / 2 + 1) * m

/-- Dimension-free Hodge character predicate `IsHodge m α` (matching `fermat.lean`). -/
def IsHodge (m : Nat) (α : List Nat) : Prop :=
  (2 ≤ m ∧ α.length % 2 = 0 ∧ (∀ a ∈ α, 0 < a ∧ a < m) ∧ α.sum % m = 0) ∧
  ∀ t : Nat, 0 < t → t < m → Nat.gcd t m = 1 →
    weightSum m t α = (α.length / 2) * m

lemma inB_iff_isHodge {m n : Nat} {α : List Nat} :
    InB m n α ↔ α.length = n + 2 ∧ n % 2 = 0 ∧ IsHodge m α := by
  constructor
  · rintro ⟨⟨hm, hn, hlen, hmem, hsum⟩, hall⟩
    have hdiv : α.length / 2 = n / 2 + 1 := by omega
    refine ⟨hlen, hn, ⟨⟨hm, by omega, hmem, hsum⟩, fun t ht0 htm ht => ?_⟩⟩
    rw [hdiv]
    exact hall t ht0 htm ht
  · rintro ⟨hlen, hn, ⟨hm, _, hmem, hsum⟩, hall⟩
    have hdiv : α.length / 2 = n / 2 + 1 := by omega
    refine ⟨⟨hm, hn, hlen, hmem, hsum⟩, fun t ht0 htm ht => ?_⟩
    rw [← hdiv]
    exact hall t ht0 htm ht

lemma weightSum_append (m t : Nat) (α β : List Nat) :
    weightSum m t (α ++ β) = weightSum m t α + weightSum m t β := by
  simp [weightSum, List.map_append, List.sum_append]

lemma weightSum_perm (m t : Nat) {α β : List Nat} (hp : α.Perm β) :
    weightSum m t α = weightSum m t β := by
  unfold weightSum
  exact (hp.map _).sum_eq

lemma weightSum_one_eq_sum {m : Nat} {α : List Nat} (hmem : ∀ a ∈ α, a < m) :
    weightSum m 1 α = α.sum := by
  induction α with
  | nil => rfl
  | cons a as ih =>
      have ih' := ih fun x hx => hmem x (by simp [hx])
      have h1 : (1 * a) % m = a := by
        rw [one_mul, Nat.mod_eq_of_lt (hmem a (by simp))]
      change (1 * a) % m + weightSum m 1 as = a + as.sum
      rw [h1, ih']

private lemma mul_mod_pos_of_coprime {m t a : Nat}
    (ht : Nat.gcd t m = 1) (ha0 : 0 < a) (ham : a < m) :
    0 < (t * a) % m := by
  by_contra h0
  have hmod : (t * a) % m = 0 := by omega
  have hdvd : m ∣ t * a := Nat.dvd_of_mod_eq_zero hmod
  have hcop : Nat.Coprime m t := by
    change Nat.gcd m t = 1
    rw [Nat.gcd_comm]
    exact ht
  have hma : m ∣ a := hcop.dvd_of_dvd_mul_left hdvd
  exact absurd (Nat.le_of_dvd ha0 hma) (by omega)

private lemma mul_complement_mod {m t x : Nat}
    (ht0 : 0 < t) (ht : Nat.gcd t m = 1) (hx0 : 0 < x) (hxm : x < m) :
    (t * (m - x)) % m = m - (t * x) % m := by
  have hpos : 0 < (t * x) % m := mul_mod_pos_of_coprime ht hx0 hxm
  have hlt : (t * x) % m < m := Nat.mod_lt _ (by omega)
  have hsum : t * (m - x) + t * x = t * m := by
    rw [← Nat.mul_add, Nat.sub_add_cancel (by omega : x ≤ m)]
  have hdiv := Nat.div_add_mod (t * x) m
  have hq_lt : (t * x) / m < t := by
    have h1 : t * x < t * m := Nat.mul_lt_mul_of_pos_left hxm ht0
    have h2 : m * ((t * x) / m) < m * t := by rw [mul_comm m t]; omega
    exact Nat.lt_of_mul_lt_mul_left h2
  have heq : t * (m - x) = m * (t - (t * x) / m - 1) + (m - (t * x) % m) := by
    have h2 : m * (t - (t * x) / m - 1) + m * ((t * x) / m + 1) = m * t := by
      rw [← Nat.mul_add, show t - (t * x) / m - 1 + ((t * x) / m + 1) = t by omega]
    have h3 : m * ((t * x) / m + 1) = m * ((t * x) / m) + m := by ring
    rw [mul_comm t m] at hsum
    omega
  rw [heq, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega : m - (t * x) % m < m)]

lemma inB_perm {m n : Nat} {α β : List Nat} (hp : α.Perm β) (h : InB m n β) :
    InB m n α := by
  obtain ⟨⟨hm, hn, hlen, hmem, hsum⟩, hall⟩ := h
  refine ⟨⟨hm, hn, by rw [hp.length_eq]; exact hlen,
    fun a ha => hmem a (hp.mem_iff.mp ha), by rw [hp.sum_eq]; exact hsum⟩,
    fun t ht0 htm ht => ?_⟩
  rw [weightSum_perm m t hp]
  exact hall t ht0 htm ht

lemma isHodge_perm {m : Nat} {α β : List Nat} (hp : α.Perm β) (h : IsHodge m β) :
    IsHodge m α := by
  obtain ⟨⟨hm, hev, hmem, hsum⟩, hall⟩ := h
  refine ⟨⟨hm, by rw [hp.length_eq]; exact hev,
    fun a ha => hmem a (hp.mem_iff.mp ha), by rw [hp.sum_eq]; exact hsum⟩,
    fun t ht0 htm ht => ?_⟩
  rw [weightSum_perm m t hp, hp.length_eq]
  exact hall t ht0 htm ht

/-- Dimension-0 vanishing pairs `[a, m - a] ∈ 𝔅_m^0` (0-cycles on `X_m^0`). -/
lemma inB_vp {m a : Nat} (hm : 2 ≤ m) (ha0 : 0 < a) (ham : a < m) :
    InB m 0 [a, m - a] := by
  refine ⟨⟨hm, rfl, rfl, fun x hx => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl <;> omega,
      by simp [show a + (m - a) = m by omega]⟩,
    fun t ht0 _ ht => ?_⟩
  have hpos : 0 < (t * a) % m := mul_mod_pos_of_coprime ht ha0 ham
  have hlt : (t * a) % m < m := Nat.mod_lt _ (by omega)
  have hc := mul_complement_mod ht0 ht ha0 ham
  simp only [weightSum, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  omega

/-- **Theorem 1 (Shioda Semigroup Multiplication / `P_m` Join Step `𝔅_m^{n₁} × 𝔅_m^{n₂} → 𝔅_m^{n₁ + n₂ + 2}`):**
    If `α ∈ 𝔅_m^{n₁}` and `β ∈ 𝔅_m^{n₂}`, their concatenation `α ++ β` lies in `𝔅_m^{n₁ + n₂ + 2}`. -/
theorem shioda_semigroup_join_inB {m n₁ n₂ : Nat} {α β : List Nat}
    (hα : InB m n₁ α) (hβ : InB m n₂ β) :
    InB m (n₁ + n₂ + 2) (α ++ β) := by
  obtain ⟨⟨hm, hn₁, hlen₁, hmem₁, hsum₁⟩, hall₁⟩ := hα
  obtain ⟨⟨_, hn₂, hlen₂, hmem₂, hsum₂⟩, hall₂⟩ := hβ
  refine ⟨⟨hm, by omega, by simp [List.length_append, hlen₁, hlen₂]; omega,
    fun a ha => by
      rcases List.mem_append.mp ha with h | h
      · exact hmem₁ a h
      · exact hmem₂ a h,
    by rw [List.sum_append, Nat.add_mod, hsum₁, hsum₂]; simp⟩,
    fun t ht0 htm ht => ?_⟩
  rw [weightSum_append, hall₁ t ht0 htm ht, hall₂ t ht0 htm ht]
  have hdiv : (n₁ + n₂ + 2) / 2 + 1 = (n₁ / 2 + 1) + (n₂ / 2 + 1) := by omega
  rw [hdiv]
  ring

/-- **Shioda Case-2 Nonzero Gluing (`(n₁, n₂) ↦ n₁ + n₂`):**
    If `α ++ [b] ∈ 𝔅_m^{n₁}` and `β ++ [m - b] ∈ 𝔅_m^{n₂}` (`0 < b < m`),
    then `α ++ β ∈ 𝔅_m^{n₁ + n₂}`. -/
theorem shioda_glue_nonzero_inB {m n₁ n₂ b : Nat} {α β : List Nat}
    (hb0 : 0 < b) (hbm : b < m)
    (hα : InB m n₁ (α ++ [b])) (hβ : InB m n₂ (β ++ [m - b])) :
    InB m (n₁ + n₂) (α ++ β) := by
  obtain ⟨⟨hm, hn₁, hlen₁, hmem₁, _⟩, hall₁⟩ := hα
  obtain ⟨⟨_, hn₂, hlen₂, hmem₂, _⟩, hall₂⟩ := hβ
  simp only [List.length_append, List.length_singleton] at hlen₁ hlen₂
  have hmem : ∀ a ∈ α ++ β, 0 < a ∧ a < m := by
    intro a ha
    rcases List.mem_append.mp ha with h | h
    · exact hmem₁ a (List.mem_append_left _ h)
    · exact hmem₂ a (List.mem_append_left _ h)
  have hws : ∀ t : Nat, 0 < t → t < m → Nat.gcd t m = 1 →
      weightSum m t (α ++ β) = ((n₁ + n₂) / 2 + 1) * m := by
    intro t ht0 htm ht
    have h1 := hall₁ t ht0 htm ht
    have h2 := hall₂ t ht0 htm ht
    rw [weightSum_append] at h1 h2
    simp only [weightSum, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] at h1 h2
    have hpos : 0 < (t * b) % m := mul_mod_pos_of_coprime ht hb0 hbm
    have hlt : (t * b) % m < m := Nat.mod_lt _ (by omega)
    have hc := mul_complement_mod ht0 ht hb0 hbm
    have hpair : (t * b) % m + (t * (m - b)) % m = m := by omega
    have hdiv : (n₁ / 2 + 1) + (n₂ / 2 + 1) = ((n₁ + n₂) / 2 + 1) + 1 := by omega
    have htot : (n₁ / 2 + 1) * m + (n₂ / 2 + 1) * m = ((n₁ + n₂) / 2 + 1) * m + m := by
      calc (n₁ / 2 + 1) * m + (n₂ / 2 + 1) * m
          = ((n₁ / 2 + 1) + (n₂ / 2 + 1)) * m := (Nat.add_mul _ _ m).symm
        _ = (((n₁ + n₂) / 2 + 1) + 1) * m := by rw [hdiv]
        _ = ((n₁ + n₂) / 2 + 1) * m + m := by rw [Nat.add_mul, one_mul]
    rw [weightSum_append]
    unfold weightSum
    omega
  have hsum_mod : (α ++ β).sum % m = 0 := by
    have h1 := hws 1 (by omega) (by omega) (Nat.gcd_one_left m)
    rw [weightSum_one_eq_sum (fun a ha => (hmem a ha).2)] at h1
    rw [h1, Nat.mul_mod_left]
  refine ⟨⟨hm, by omega, by simp [List.length_append]; omega, hmem, hsum_mod⟩, hws⟩

/-- **Semigroup Cancellation Lemma:** If `γ ∈ 𝔅_m^n`, `α ∈ 𝔅_m^{n₁}` with `n₁ < n`, and
    `γ.Perm (α ++ rest)`, then `rest ∈ 𝔅_m^{n - n₁ - 2}`. -/
lemma inB_right_of_perm_append {m n n₁ : Nat} {γ α rest : List Nat}
    (hγ : InB m n γ) (hα : InB m n₁ α) (hni : n₁ < n) (hp : γ.Perm (α ++ rest)) :
    InB m (n - n₁ - 2) rest := by
  obtain ⟨⟨hm, hn, hlen, hmem, _⟩, hall⟩ := hγ
  obtain ⟨⟨_, hn₁, hlen₁, _, _⟩, hall₁⟩ := hα
  have hlen_eq : γ.length = α.length + rest.length := by
    rw [hp.length_eq, List.length_append]
  have hlen_rest : rest.length = (n - n₁ - 2) + 2 := by omega
  have hmem_rest : ∀ a ∈ rest, 0 < a ∧ a < m := fun a ha =>
    hmem a (hp.mem_iff.mpr (List.mem_append_right _ ha))
  have hws : ∀ t : Nat, 0 < t → t < m → Nat.gcd t m = 1 →
      weightSum m t rest = ((n - n₁ - 2) / 2 + 1) * m := by
    intro t ht0 htm ht
    have htot := hall t ht0 htm ht
    rw [weightSum_perm m t hp, weightSum_append, hall₁ t ht0 htm ht] at htot
    have hdiv : n / 2 + 1 = (n₁ / 2 + 1) + ((n - n₁ - 2) / 2 + 1) := by omega
    have hmul : ((n₁ / 2 + 1) + ((n - n₁ - 2) / 2 + 1)) * m =
        (n₁ / 2 + 1) * m + ((n - n₁ - 2) / 2 + 1) * m := Nat.add_mul _ _ m
    rw [hdiv, hmul] at htot
    omega
  have hsum_rest : rest.sum % m = 0 := by
    have h1 := hws 1 (by omega) (by omega) (Nat.gcd_one_left m)
    rw [weightSum_one_eq_sum (fun a ha => (hmem_rest a ha).2)] at h1
    rw [h1, Nat.mul_mod_left]
  exact ⟨⟨hm, by omega, hlen_rest, hmem_rest, hsum_rest⟩, hws⟩

end ShiodaSemigroup

/-! ============================================================================
    SECTION 2 — CERTIFICATE GRAMMAR `IsAlgCert` & BRIDGE B3 ALL-DIMENSION INDUCTION
    ============================================================================ -/

section BridgeB3AllDimInduction

/-- Zero-sum triple predicate on fourfolds (`X_m^1 × X_m^1 ⇢ X_m^4`). -/
def HasZeroSumTriple (m : Nat) (α : List Nat) : Prop :=
  ∃ a b c rest, α.Perm (a :: b :: c :: rest) ∧ (a + b + c) % m = 0

/-- Inductive algebraic-cycle certificate calculus `IsAlgCert m α` supporting:
    - Coordinate permutations (`perm`),
    - Dimension-0 vanishing pairs (`vp`: `[a, m - a] ∈ 𝔅_m^0`),
    - Dimension-2 Fermat surfaces (`surface`: `𝔅_m^2` by Lefschetz `(1, 1)`),
    - Dimension-4 zero-sum triples (`zst`: `X_m^1 × X_m^1 ⇢ X_m^4`),
    - Certified finite-atlas base generators (`baseSeed`: e.g. Aoki/fourfold/sixfold atlas seeds),
    - **Shioda `P_m` Semigroup Join** (`join`: `𝔅_m^{n₁} × 𝔅_m^{n₂} → 𝔅_m^{n₁ + n₂ + 2}`),
    - **Shioda Case-2 Nonzero Gluing** (`glue`: `(n₁, n₂) ↦ n₁ + n₂`). -/
inductive IsAlgCert (m : Nat) : List Nat → Prop
  | perm {α β : List Nat} : α.Perm β → IsAlgCert m β → IsAlgCert m α
  | vp {a : Nat} : 2 ≤ m → 0 < a → a < m → IsAlgCert m [a, m - a]
  | surface {α : List Nat} : InB m 2 α → IsAlgCert m α
  | zst {α : List Nat} : InB m 4 α → HasZeroSumTriple m α → IsAlgCert m α
  | join {n₁ n₂ : Nat} {α β : List Nat} :
      InB m n₁ α → InB m n₂ β → IsAlgCert m α → IsAlgCert m β → IsAlgCert m (α ++ β)
  | glue {n₁ n₂ b : Nat} {α β : List Nat} :
      0 < b → b < m → InB m n₁ (α ++ [b]) → InB m n₂ (β ++ [m - b]) →
      IsAlgCert m (α ++ [b]) → IsAlgCert m (β ++ [m - b]) → IsAlgCert m (α ++ β)

/-- **Soundness (`IsAlgCert m α ⇒ IsHodge m α`, `rationalhodge_equations-3.pdf` §6.4 B3):**
    Every character certified by `IsAlgCert` is a genuine Fermat Hodge character. -/
theorem isAlgCert_isHodge {m : Nat} {α : List Nat} (h : IsAlgCert m α) : IsHodge m α := by
  induction h with
  | perm hp _ ih => exact isHodge_perm hp ih
  | vp hm ha0 ham => exact (inB_iff_isHodge.mp (inB_vp hm ha0 ham)).2.2
  | surface hb => exact (inB_iff_isHodge.mp hb).2.2
  | zst hb _ => exact (inB_iff_isHodge.mp hb).2.2
  | join h1 h2 _ _ => exact (inB_iff_isHodge.mp (shioda_semigroup_join_inB h1 h2)).2.2
  | glue hb0 hbm h1 h2 _ _ =>
      exact (inB_iff_isHodge.mp (shioda_glue_nonzero_inB hb0 hbm h1 h2)).2.2

/-- **The `P_m` Certified Semigroup Join Step:**
    If `α ∈ 𝔅_m^{n₁}` and `β ∈ 𝔅_m^{n₂}` are algebraically certified, their Shioda join
    `α ++ β` lies in `𝔅_m^{n₁ + n₂ + 2}` AND is algebraically certified. -/
theorem pm_join_propagation {m n₁ n₂ : Nat} {α β : List Nat}
    (hα : InB m n₁ α) (hβ : InB m n₂ β)
    (hcα : IsAlgCert m α) (hcβ : IsAlgCert m β) :
    InB m (n₁ + n₂ + 2) (α ++ β) ∧ IsAlgCert m (α ++ β) :=
  ⟨shioda_semigroup_join_inB hα hβ, IsAlgCert.join hα hβ hcα hcβ⟩

/-- Pure Shioda semigroup decomposability (`γ ~ α ++ β` with `α ∈ 𝔅_m^{n₁}, β ∈ 𝔅_m^{n₂}`). -/
def IsSemigroupDecomposable (m _n : Nat) (γ : List Nat) : Prop :=
  ∃ (n₁ n₂ : Nat) (α β : List Nat),
    InB m n₁ α ∧ InB m n₂ β ∧ γ.Perm (α ++ β)

/-- Full Shioda inductive step (Case-1 semigroup join OR Case-2 positive-dimension gluing). -/
def IsShiodaInductiveDecomposable (m n : Nat) (γ : List Nat) : Prop :=
  IsSemigroupDecomposable m n γ ∨
  ∃ (n₁ n₂ b : Nat) (α β : List Nat),
    0 < n₁ ∧ 0 < n₂ ∧ 0 < b ∧ b < m ∧
    InB m n₁ (α ++ [b]) ∧ InB m n₂ (β ++ [m - b]) ∧ γ.Perm (α ++ β)

/-- Semigroup generation property `(P_m)` with cutoff `N₀`:
    every Hodge character in even dimension `2ℓ > N₀` decomposes in the Shioda semigroup. -/
def ShiodaSemigroupGeneratedUpTo (m N₀ : Nat) : Prop :=
  ∀ (ℓ : Nat) (γ : List Nat), N₀ < 2 * ℓ → InB m (2 * ℓ) γ →
    IsSemigroupDecomposable m (2 * ℓ) γ

/-- Full Shioda generation property `(P_m)` (Case 1 + Case 2) with cutoff `N₀`. -/
def ShiodaFullGeneratedUpTo (m N₀ : Nat) : Prop :=
  ∀ (ℓ : Nat) (γ : List Nat), N₀ < 2 * ℓ → InB m (2 * ℓ) γ →
    IsShiodaInductiveDecomposable m (2 * ℓ) γ

/-- Shioda's classical Euler-totient cutoff `N₀(m) = 2 (φ(m) - 1)`. -/
def shiodaBound (m : Nat) : Nat :=
  2 * (Nat.totient m - 1)

/-- **Theorem 2a (Bridge B3 — Constructive All-Dimension Semigroup Propagation `ℓ → ∞`):**
    For ANY degree `m` and dimension bound `N₀`, if:
      1. `ShiodaSemigroupGeneratedUpTo m N₀` holds (every `γ ∈ 𝔅_m^{2ℓ}` above `N₀` splits into
         lower-dimensional Hodge characters `α ++ β`), and
      2. Every base Hodge character in even dimensions `2k ≤ N₀` satisfies `IsAlgCert m`,
    then **EVERY Fermat Hodge character in EVERY even dimension `n = 2ℓ` (`∀ ℓ : ℕ`) is
    algebraically certified**! -/
theorem bridge_B3_semigroup_all_even_dimensions_induction
    (m N₀ : Nat)
    (hGen : ShiodaSemigroupGeneratedUpTo m N₀)
    (hBase : ∀ (k : Nat) (γ : List Nat), 2 * k ≤ N₀ → InB m (2 * k) γ → IsAlgCert m γ) :
    ∀ (ℓ : Nat) (γ : List Nat), InB m (2 * ℓ) γ → IsAlgCert m γ := by
  intro ℓ
  induction ℓ using Nat.strongRecOn with
  | ind ℓ ih =>
      intro γ hγ
      by_cases hle : 2 * ℓ ≤ N₀
      · exact hBase ℓ γ hle hγ
      · have hgt : N₀ < 2 * ℓ := by omega
        obtain ⟨n₁, n₂, α, β, hα, hβ, hp⟩ := hGen ℓ γ hgt hγ
        have hlenγ : γ.length = 2 * ℓ + 2 := hγ.1.2.2.1
        have hlenα : α.length = n₁ + 2 := hα.1.2.2.1
        have hlenβ : β.length = n₂ + 2 := hβ.1.2.2.1
        have hev₁ : n₁ % 2 = 0 := hα.1.2.1
        have hev₂ : n₂ % 2 = 0 := hβ.1.2.1
        have hlen_sum : 2 * ℓ + 2 = (n₁ + 2) + (n₂ + 2) := by
          calc 2 * ℓ + 2 = γ.length := hlenγ.symm
            _ = (α ++ β).length := hp.length_eq
            _ = (n₁ + 2) + (n₂ + 2) := by rw [List.length_append, hlenα, hlenβ]
        have hn₁_eq : n₁ = 2 * (n₁ / 2) := by omega
        have hn₂_eq : n₂ = 2 * (n₂ / 2) := by omega
        have hlt₁ : n₁ / 2 < ℓ := by omega
        have hlt₂ : n₂ / 2 < ℓ := by omega
        have hα' : InB m (2 * (n₁ / 2)) α := by rwa [← hn₁_eq]
        have hβ' : InB m (2 * (n₂ / 2)) β := by rwa [← hn₂_eq]
        have hcα : IsAlgCert m α := ih (n₁ / 2) hlt₁ α hα'
        have hcβ : IsAlgCert m β := ih (n₂ / 2) hlt₂ β hβ'
        exact IsAlgCert.perm hp (IsAlgCert.join hα hβ hcα hcβ)

/-- **Theorem 2b (Bridge B3 — Full Shioda Case-1 + Case-2 All-Dimension Propagation `ℓ → ∞`):**
    Extends Theorem 2a to full Shioda inductive decomposability (including Case-2 nonzero gluing),
    specializing directly to Shioda's classical bound `N₀ = 2 (φ(m) - 1)`. -/
theorem bridge_B3_full_shioda_all_even_dimensions_induction
    (m N₀ : Nat)
    (hGen : ShiodaFullGeneratedUpTo m N₀)
    (hBase : ∀ (k : Nat) (γ : List Nat), 2 * k ≤ N₀ → InB m (2 * k) γ → IsAlgCert m γ) :
    ∀ (ℓ : Nat) (γ : List Nat), InB m (2 * ℓ) γ → IsAlgCert m γ := by
  intro ℓ
  induction ℓ using Nat.strongRecOn with
  | ind ℓ ih =>
      intro γ hγ
      by_cases hle : 2 * ℓ ≤ N₀
      · exact hBase ℓ γ hle hγ
      · have hgt : N₀ < 2 * ℓ := by omega
        rcases hGen ℓ γ hgt hγ with ⟨n₁, n₂, α, β, hα, hβ, hp⟩ |
            ⟨n₁, n₂, b, α, β, hn₁_pos, hn₂_pos, hb0, hbm, hα, hβ, hp⟩
        · have hlen_sum : 2 * ℓ + 2 = (n₁ + 2) + (n₂ + 2) := by
            calc 2 * ℓ + 2 = γ.length := hγ.1.2.2.1.symm
              _ = (α ++ β).length := hp.length_eq
              _ = (n₁ + 2) + (n₂ + 2) := by rw [List.length_append, hα.1.2.2.1, hβ.1.2.2.1]
          have hev₁ : n₁ % 2 = 0 := hα.1.2.1
          have hev₂ : n₂ % 2 = 0 := hβ.1.2.1
          have hn₁_eq : n₁ = 2 * (n₁ / 2) := by omega
          have hn₂_eq : n₂ = 2 * (n₂ / 2) := by omega
          have hcα : IsAlgCert m α := ih (n₁ / 2) (by omega) α (by rwa [← hn₁_eq])
          have hcβ : IsAlgCert m β := ih (n₂ / 2) (by omega) β (by rwa [← hn₂_eq])
          exact IsAlgCert.perm hp (IsAlgCert.join hα hβ hcα hcβ)
        · have hlen₁ : (α ++ [b]).length = n₁ + 2 := hα.1.2.2.1
          have hlen₂ : (β ++ [m - b]).length = n₂ + 2 := hβ.1.2.2.1
          simp only [List.length_append, List.length_singleton] at hlen₁ hlen₂
          have hlen_sum : 2 * ℓ + 2 = α.length + β.length := by
            calc 2 * ℓ + 2 = γ.length := hγ.1.2.2.1.symm
              _ = (α ++ β).length := hp.length_eq
              _ = α.length + β.length := List.length_append
          have hev₁ : n₁ % 2 = 0 := hα.1.2.1
          have hev₂ : n₂ % 2 = 0 := hβ.1.2.1
          have hn₁_eq : n₁ = 2 * (n₁ / 2) := by omega
          have hn₂_eq : n₂ = 2 * (n₂ / 2) := by omega
          have hcα : IsAlgCert m (α ++ [b]) := ih (n₁ / 2) (by omega) (α ++ [b]) (by rwa [← hn₁_eq])
          have hcβ : IsAlgCert m (β ++ [m - b]) :=
            ih (n₂ / 2) (by omega) (β ++ [m - b]) (by rwa [← hn₂_eq])
          exact IsAlgCert.perm hp (IsAlgCert.glue hb0 hbm hα hβ hcα hcβ)

/-- Specialization of Bridge B3 to Shioda's totient bound `N₀ = 2 (φ(m) - 1)`. -/
theorem bridge_B3_shioda_totient_bound_all_dimensions
    (m : Nat)
    (hGen : ShiodaFullGeneratedUpTo m (shiodaBound m))
    (hBase : ∀ (k : Nat) (γ : List Nat), 2 * k ≤ shiodaBound m → InB m (2 * k) γ → IsAlgCert m γ) :
    ∀ (ℓ : Nat) (γ : List Nat), InB m (2 * ℓ) γ → IsAlgCert m γ :=
  bridge_B3_full_shioda_all_even_dimensions_induction m (shiodaBound m) hGen hBase

/-- Abstract all-dimension cohomology bridge turning `∀ ℓ, InB m (2ℓ) γ → IsAlgCert m γ`
    into `∀ ℓ, HodgeSpace m (2ℓ) ≤ AlgCycles m (2ℓ)` (`cohom.lean` / §6.4 B3). -/
structure AllDimFermatCohomologyBridge (m : Nat) where
  Cohom : Nat → Type
  [addCommGroup : ∀ _n, AddCommGroup (Cohom _n)]
  [moduleQ : ∀ _n, Module ℚ (Cohom _n)]
  HodgeSpace : ∀ n, Submodule ℚ (Cohom n)
  AlgCycles : ∀ n, Submodule ℚ (Cohom n)
  Eigenspace : ∀ n, List Nat → Submodule ℚ (Cohom n)
  hodge_le_iSup :
    ∀ ℓ : Nat, HodgeSpace (2 * ℓ) ≤ ⨆ (γ : List Nat) (_ : InB m (2 * ℓ) γ), Eigenspace (2 * ℓ) γ
  cert_le_alg :
    ∀ (ℓ : Nat) (γ : List Nat), InB m (2 * ℓ) γ → IsAlgCert m γ →
      Eigenspace (2 * ℓ) γ ≤ AlgCycles (2 * ℓ)

attribute [instance] AllDimFermatCohomologyBridge.addCommGroup AllDimFermatCohomologyBridge.moduleQ

theorem bridge_B3_cohomological_all_even_dimensions
    {m N₀ : Nat} (B : AllDimFermatCohomologyBridge m)
    (hGen : ShiodaFullGeneratedUpTo m N₀)
    (hBase : ∀ (k : Nat) (γ : List Nat), 2 * k ≤ N₀ → InB m (2 * k) γ → IsAlgCert m γ) :
    ∀ ℓ : Nat, B.HodgeSpace (2 * ℓ) ≤ B.AlgCycles (2 * ℓ) := by
  intro ℓ
  refine (B.hodge_le_iSup ℓ).trans ?_
  refine iSup_le fun γ => iSup_le fun hγ => ?_
  exact B.cert_le_alg ℓ γ hγ (bridge_B3_full_shioda_all_even_dimensions_induction m N₀ hGen hBase ℓ γ hγ)

end BridgeB3AllDimInduction

/-! ============================================================================
    SECTION 3 — UNCONDITIONAL ALL-DIMENSION (`∀ ℓ : ℕ`) PROOFS FOR `m = 3, 4, 5, 6`
    ============================================================================ -/

section UnconditionalLowDegreesAllDim

/-- Exact multiplicity counter `cnt v l` of `v` in `l`. -/
def cnt (v : Nat) : List Nat → Nat
  | [] => 0
  | x :: xs => (if x = v then 1 else 0) + cnt v xs

private lemma cnt_perm {v : Nat} {l₁ l₂ : List Nat} (hp : l₁.Perm l₂) :
    cnt v l₁ = cnt v l₂ := by
  induction hp with
  | nil => rfl
  | cons x _ ih => simp [cnt, ih]
  | swap x y l => simp [cnt]; omega
  | trans _ _ ih1 ih2 => exact ih1.trans ih2

private lemma cnt_pos_iff {v : Nat} : ∀ {l : List Nat}, 0 < cnt v l ↔ v ∈ l
  | [] => by simp [cnt]
  | x :: xs => by
      simp only [cnt, List.mem_cons]
      by_cases h : x = v
      · subst h; simp
      · have hne : v ≠ x := fun hvx => h hvx.symm
        simp [h, hne, ← cnt_pos_iff]

private lemma exists_perm_cons_of_mem {x : Nat} :
    ∀ {l : List Nat}, x ∈ l → ∃ rest : List Nat, l.Perm (x :: rest)
  | [], h => by cases h
  | y :: ys, h => by
      rcases List.mem_cons.mp h with rfl | hmem
      · exact ⟨ys, List.Perm.refl _⟩
      · obtain ⟨r, hr⟩ := exists_perm_cons_of_mem hmem
        exact ⟨y :: r, (hr.cons y).trans (List.Perm.swap x y r)⟩

private lemma extract_one {v : Nat} {l : List Nat} (h : 1 ≤ cnt v l) :
    ∃ rest : List Nat, l.Perm (v :: rest) :=
  exists_perm_cons_of_mem (cnt_pos_iff.mp (by omega))

private lemma extract_pair_of_cnt {a b : Nat} {l : List Nat}
    (ha : 1 ≤ cnt a l) (hb : (if b = a then 2 else 1) ≤ cnt b l) :
    ∃ rest : List Nat, l.Perm ([a, b] ++ rest) := by
  obtain ⟨r1, hp1⟩ := extract_one ha
  have hcb := cnt_perm hp1 (v := b)
  simp only [cnt] at hcb
  have hb1 : 1 ≤ cnt b r1 := by split_ifs at hb hcb <;> omega
  obtain ⟨r2, hp2⟩ := extract_one hb1
  exact ⟨r2, hp1.trans (hp2.cons a)⟩

/-- Base dimension `n = 0`: every `γ ∈ 𝔅_m^0` has the form `[a, m - a]` and satisfies `IsAlgCert`. -/
lemma inB_zero_isAlgCert {m : Nat} {γ : List Nat} (hγ : InB m 0 γ) : IsAlgCert m γ := by
  have ⟨⟨hm, _, hlen, hmem, hsum⟩, _⟩ := hγ
  rcases γ with _ | ⟨a, _ | ⟨b, _ | _⟩⟩
  · simp at hlen
  · simp at hlen
  · have ha : 0 < a ∧ a < m := hmem a (by simp)
    have hb : 0 < b ∧ b < m := hmem b (by simp)
    simp only [List.sum_cons, List.sum_nil, add_zero] at hsum
    have hab : b = m - a := by
      by_cases hlt : a + b < m
      · rw [Nat.mod_eq_of_lt hlt] at hsum; omega
      · by_cases heq : a + b = m
        · omega
        · have hsub : (a + b) % m = (m * 1 + (a + b - m)) % m := by congr 1; omega
          rw [hsub, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)] at hsum
          omega
    subst hab
    exact IsAlgCert.vp hm ha.1 ha.2
  · simp at hlen

/-! ### Degree `m = 3`: Unconditional `P_3` for `N₀ = 0` & All Even Dimensions `2ℓ` -/

private lemma m3_counts :
    ∀ l : List Nat, (∀ a ∈ l, 0 < a ∧ a < 3) →
      l.length = cnt 1 l + cnt 2 l ∧
      weightSum 3 1 l = cnt 1 l + 2 * cnt 2 l
  | [], _ => ⟨rfl, rfl⟩
  | a :: as, hmem => by
      obtain ⟨ha0, ha3⟩ := hmem a (by simp)
      obtain ⟨hl, hw⟩ := m3_counts as (fun x hx => hmem x (by simp [hx]))
      have hcases : a = 1 ∨ a = 2 := by omega
      rcases hcases with rfl | rfl <;>
        · simp [cnt, weightSum] at hl hw ⊢
          omega

theorem m3_semigroup_generated_N0_zero : ShiodaSemigroupGeneratedUpTo 3 0 := by
  intro ℓ γ hgt hγ
  have ⟨⟨_, _, hlen, hmem, _⟩, hall⟩ := hγ
  obtain ⟨hc_len, hc_w1⟩ := m3_counts γ hmem
  have hw1 : weightSum 3 1 γ = (ℓ + 1) * 3 := by
    have h := hall 1 (by decide) (by decide) (by decide)
    have hd : (2 * ℓ) / 2 = ℓ := by omega
    rwa [hd] at h
  have h1 : 1 ≤ cnt 1 γ := by omega
  have h2 : 1 ≤ cnt 2 γ := by omega
  obtain ⟨rest, hp⟩ := extract_pair_of_cnt (l := γ) (a := 1) (b := 2) h1 (by simpa using h2)
  have hvp : InB 3 0 [1, 2] := inB_vp (m := 3) (a := 1) (by decide) (by decide) (by decide)
  have hrest : InB 3 (2 * ℓ - 0 - 2) rest := inB_right_of_perm_append hγ hvp hgt hp
  exact ⟨0, 2 * ℓ - 2, [1, 2], rest, hvp, by simpa using hrest, hp⟩

theorem fermat_m3_all_even_dimensions_certified :
    ∀ (ℓ : Nat) (γ : List Nat), InB 3 (2 * ℓ) γ → IsAlgCert 3 γ :=
  bridge_B3_semigroup_all_even_dimensions_induction 3 0 m3_semigroup_generated_N0_zero
    (fun k γ hk hγ => by
      have hk0 : k = 0 := by omega
      subst hk0
      exact inB_zero_isAlgCert hγ)

/-! ### Prime Power `m = 4 = 2²`: Unconditional `P_4` for `N₀ = 0` & All Even Dimensions `2ℓ` -/

private lemma m4_counts :
    ∀ l : List Nat, (∀ a ∈ l, 0 < a ∧ a < 4) →
      l.length = cnt 1 l + cnt 2 l + cnt 3 l ∧
      weightSum 4 1 l = cnt 1 l + 2 * cnt 2 l + 3 * cnt 3 l
  | [], _ => ⟨rfl, rfl⟩
  | a :: as, hmem => by
      obtain ⟨ha0, ha4⟩ := hmem a (by simp)
      obtain ⟨hl, hw⟩ := m4_counts as (fun x hx => hmem x (by simp [hx]))
      have hcases : a = 1 ∨ a = 2 ∨ a = 3 := by omega
      rcases hcases with rfl | rfl | rfl <;>
        · simp [cnt, weightSum] at hl hw ⊢
          omega

theorem m4_semigroup_generated_N0_zero : ShiodaSemigroupGeneratedUpTo 4 0 := by
  intro ℓ γ hgt hγ
  have ⟨⟨_, _, hlen, hmem, _⟩, hall⟩ := hγ
  obtain ⟨hc_len, hc_w1⟩ := m4_counts γ hmem
  have hw1 : weightSum 4 1 γ = (ℓ + 1) * 4 := by
    have h := hall 1 (by decide) (by decide) (by decide)
    have hd : (2 * ℓ) / 2 = ℓ := by omega
    rwa [hd] at h
  by_cases h1 : 1 ≤ cnt 1 γ
  · have h3 : 1 ≤ cnt 3 γ := by omega
    obtain ⟨rest, hp⟩ := extract_pair_of_cnt (l := γ) (a := 1) (b := 3) h1 (by simpa using h3)
    have hvp : InB 4 0 [1, 3] := inB_vp (m := 4) (a := 1) (by decide) (by decide) (by decide)
    have hrest : InB 4 (2 * ℓ - 0 - 2) rest := inB_right_of_perm_append hγ hvp hgt hp
    exact ⟨0, 2 * ℓ - 2, [1, 3], rest, hvp, by simpa using hrest, hp⟩
  · have h2 : 2 ≤ cnt 2 γ := by omega
    obtain ⟨rest, hp⟩ := extract_pair_of_cnt (l := γ) (a := 2) (b := 2) (by omega) (by simpa using h2)
    have hvp : InB 4 0 [2, 2] := inB_vp (m := 4) (a := 2) (by decide) (by decide) (by decide)
    have hrest : InB 4 (2 * ℓ - 0 - 2) rest := inB_right_of_perm_append hγ hvp hgt hp
    exact ⟨0, 2 * ℓ - 2, [2, 2], rest, hvp, by simpa using hrest, hp⟩

theorem fermat_m4_all_even_dimensions_certified :
    ∀ (ℓ : Nat) (γ : List Nat), InB 4 (2 * ℓ) γ → IsAlgCert 4 γ :=
  bridge_B3_semigroup_all_even_dimensions_induction 4 0 m4_semigroup_generated_N0_zero
    (fun k γ hk hγ => by
      have hk0 : k = 0 := by omega
      subst hk0
      exact inB_zero_isAlgCert hγ)

/-! ### Prime `m = 5`: Unconditional `P_5` for `N₀ = 0` & All Even Dimensions `2ℓ` -/

private lemma m5_counts :
    ∀ l : List Nat, (∀ a ∈ l, 0 < a ∧ a < 5) →
      l.length = cnt 1 l + cnt 2 l + cnt 3 l + cnt 4 l ∧
      weightSum 5 1 l = cnt 1 l + 2 * cnt 2 l + 3 * cnt 3 l + 4 * cnt 4 l ∧
      weightSum 5 2 l = 2 * cnt 1 l + 4 * cnt 2 l + cnt 3 l + 3 * cnt 4 l
  | [], _ => ⟨rfl, rfl, rfl⟩
  | a :: as, hmem => by
      obtain ⟨ha0, ha5⟩ := hmem a (by simp)
      obtain ⟨hl, hw1, hw2⟩ := m5_counts as (fun x hx => hmem x (by simp [hx]))
      have hcases : a = 1 ∨ a = 2 ∨ a = 3 ∨ a = 4 := by omega
      rcases hcases with rfl | rfl | rfl | rfl <;>
        · simp [cnt, weightSum] at hl hw1 hw2 ⊢
          omega

theorem m5_semigroup_generated_N0_zero : ShiodaSemigroupGeneratedUpTo 5 0 := by
  intro ℓ γ hgt hγ
  have ⟨⟨_, _, hlen, hmem, _⟩, hall⟩ := hγ
  obtain ⟨hc_len, hc_w1, hc_w2⟩ := m5_counts γ hmem
  have hw1 : weightSum 5 1 γ = (ℓ + 1) * 5 := by
    have h := hall 1 (by decide) (by decide) (by decide)
    have hd : (2 * ℓ) / 2 = ℓ := by omega
    rwa [hd] at h
  have hw2 : weightSum 5 2 γ = (ℓ + 1) * 5 := by
    have h := hall 2 (by decide) (by decide) (by decide)
    have hd : (2 * ℓ) / 2 = ℓ := by omega
    rwa [hd] at h
  by_cases h1 : 1 ≤ cnt 1 γ
  · have h4 : 1 ≤ cnt 4 γ := by omega
    obtain ⟨rest, hp⟩ := extract_pair_of_cnt (l := γ) (a := 1) (b := 4) h1 (by simpa using h4)
    have hvp : InB 5 0 [1, 4] := inB_vp (m := 5) (a := 1) (by decide) (by decide) (by decide)
    have hrest : InB 5 (2 * ℓ - 0 - 2) rest := inB_right_of_perm_append hγ hvp hgt hp
    exact ⟨0, 2 * ℓ - 2, [1, 4], rest, hvp, by simpa using hrest, hp⟩
  · have h2 : 1 ≤ cnt 2 γ := by omega
    have h3 : 1 ≤ cnt 3 γ := by omega
    obtain ⟨rest, hp⟩ := extract_pair_of_cnt (l := γ) (a := 2) (b := 3) h2 (by simpa using h3)
    have hvp : InB 5 0 [2, 3] := inB_vp (m := 5) (a := 2) (by decide) (by decide) (by decide)
    have hrest : InB 5 (2 * ℓ - 0 - 2) rest := inB_right_of_perm_append hγ hvp hgt hp
    exact ⟨0, 2 * ℓ - 2, [2, 3], rest, hvp, by simpa using hrest, hp⟩

theorem fermat_m5_all_even_dimensions_certified :
    ∀ (ℓ : Nat) (γ : List Nat), InB 5 (2 * ℓ) γ → IsAlgCert 5 γ :=
  bridge_B3_semigroup_all_even_dimensions_induction 5 0 m5_semigroup_generated_N0_zero
    (fun k γ hk hγ => by
      have hk0 : k = 0 := by omega
      subst hk0
      exact inB_zero_isAlgCert hγ)

/-! ### Composite `m = 6`: Unconditional `P_6` (`N₀ = 4` Semigroup & `N₀ = 2` Full Shioda) -/

private lemma m6_counts :
    ∀ l : List Nat, (∀ a ∈ l, 0 < a ∧ a < 6) →
      l.length = cnt 1 l + cnt 2 l + cnt 3 l + cnt 4 l + cnt 5 l ∧
      weightSum 6 1 l = cnt 1 l + 2 * cnt 2 l + 3 * cnt 3 l + 4 * cnt 4 l + 5 * cnt 5 l
  | [], _ => ⟨rfl, rfl⟩
  | a :: as, hmem => by
      obtain ⟨ha0, ha6⟩ := hmem a (by simp)
      obtain ⟨hl, hw1⟩ := m6_counts as (fun x hx => hmem x (by simp [hx]))
      have hcases : a = 1 ∨ a = 2 ∨ a = 3 ∨ a = 4 ∨ a = 5 := by omega
      rcases hcases with rfl | rfl | rfl | rfl | rfl <;>
        · simp [cnt, weightSum] at hl hw1 ⊢
          omega

private lemma extract_sext_aabbbb {a b : Nat} {l : List Nat}
    (hab : a ≠ b) (ha : 2 ≤ cnt a l) (hb : 4 ≤ cnt b l) :
    ∃ rest : List Nat, l.Perm ([a, a, b, b, b, b] ++ rest) := by
  have ha1 : 1 ≤ cnt a l := by omega
  have ha2 : (if a = a then 2 else 1) ≤ cnt a l := by simpa using ha
  obtain ⟨r1, hp1⟩ := extract_pair_of_cnt (l := l) (a := a) (b := a) ha1 ha2
  have hb1 : 4 ≤ cnt b r1 := by
    have h := cnt_perm hp1 (v := b)
    simp [cnt, hab] at h; omega
  have hb1_1 : 1 ≤ cnt b r1 := by omega
  have hb1_2 : (if b = b then 2 else 1) ≤ cnt b r1 := by simp; omega
  obtain ⟨r2, hp2⟩ := extract_pair_of_cnt (l := r1) (a := b) (b := b) hb1_1 hb1_2
  have hb2 : 2 ≤ cnt b r2 := by
    have h := cnt_perm hp2 (v := b)
    simp [cnt] at h; omega
  have hb2_1 : 1 ≤ cnt b r2 := by omega
  have hb2_2 : (if b = b then 2 else 1) ≤ cnt b r2 := by simpa using hb2
  obtain ⟨r3, hp3⟩ := extract_pair_of_cnt (l := r2) (a := b) (b := b) hb2_1 hb2_2
  have hp_r1 : r1.Perm ([b, b, b, b] ++ r3) :=
    hp2.trans ((hp3.cons b).cons b)
  exact ⟨r3, hp1.trans ((hp_r1.cons a).cons a)⟩

private lemma inB_m6_of_sum12 {α : List Nat}
    (hlen : α.length = 4) (hmem : ∀ a ∈ α, 0 < a ∧ a < 6) (hsum : α.sum = 12) :
    InB 6 2 α := by
  refine ⟨⟨by decide, rfl, hlen, hmem, by rw [hsum]⟩, fun t ht0 ht6 ht => ?_⟩
  have hcases : t = 1 ∨ t = 5 := by
    interval_cases t <;> simp_all
  rcases hcases with rfl | rfl
  · rw [weightSum_one_eq_sum (fun a ha => (hmem a ha).2), hsum]
  · have hw5 : ∀ l : List Nat, (∀ a ∈ l, 0 < a ∧ a < 6) →
        weightSum 6 5 l + weightSum 6 1 l = 6 * l.length := by
      intro l hl
      induction l with
      | nil => rfl
      | cons x xs ih =>
          obtain ⟨hx0, hx6⟩ := hl x (by simp)
          have ih' := ih (fun y hy => hl y (by simp [hy]))
          have hxc : x = 1 ∨ x = 2 ∨ x = 3 ∨ x = 4 ∨ x = 5 := by omega
          rcases hxc with rfl | rfl | rfl | rfl | rfl <;>
            · simp [weightSum] at ih' ⊢
              omega
    have h51 := hw5 α hmem
    rw [weightSum_one_eq_sum (fun a ha => (hmem a ha).2), hsum, hlen] at h51
    omega

private lemma inB_m6_1344 : InB 6 2 [1, 3, 4, 4] :=
  inB_m6_of_sum12 rfl (by decide) rfl

private lemma inB_m6_2235 : InB 6 2 [2, 2, 3, 5] :=
  inB_m6_of_sum12 rfl (by decide) rfl

private lemma inB_m6_114444 : InB 6 4 [1, 1, 4, 4, 4, 4] :=
  inB_perm (show [1, 1, 4, 4, 4, 4].Perm ([1, 4, 4] ++ [1, 4, 4]) by decide)
    (shioda_glue_nonzero_inB (α := [1, 4, 4]) (β := [1, 4, 4]) (n₁ := 2) (n₂ := 2) (b := 3)
      (by decide) (by decide)
      (inB_perm (show ([1, 4, 4] ++ [3]).Perm [1, 3, 4, 4] by decide) inB_m6_1344)
      (inB_perm (show ([1, 4, 4] ++ [6 - 3]).Perm [1, 3, 4, 4] by decide) inB_m6_1344))

private lemma inB_m6_222255 : InB 6 4 [2, 2, 2, 2, 5, 5] :=
  inB_perm (show [2, 2, 2, 2, 5, 5].Perm ([2, 2, 5] ++ [2, 2, 5]) by decide)
    (shioda_glue_nonzero_inB (α := [2, 2, 5]) (β := [2, 2, 5]) (n₁ := 2) (n₂ := 2) (b := 3)
      (by decide) (by decide)
      (inB_perm (show ([2, 2, 5] ++ [3]).Perm [2, 2, 3, 5] by decide) inB_m6_2235)
      (inB_perm (show ([2, 2, 5] ++ [6 - 3]).Perm [2, 2, 3, 5] by decide) inB_m6_2235))

/-- **Unconditional Semigroup Generation for `m = 6` (`N₀ = 4`):**
    Every Hodge character `γ ∈ 𝔅_6^{2ℓ}` with `2ℓ > 4` (`2ℓ ≥ 6`) decomposes in the pure
    Shioda semigroup! -/
theorem m6_semigroup_generated_N0_four : ShiodaSemigroupGeneratedUpTo 6 4 := by
  intro ℓ γ hgt hγ
  have ⟨⟨_, _, hlen, hmem, _⟩, hall⟩ := hγ
  obtain ⟨hc_len, hc_w1⟩ := m6_counts γ hmem
  have hw1 : weightSum 6 1 γ = (ℓ + 1) * 6 := by
    have h := hall 1 (by decide) (by decide) (by decide)
    have hd : (2 * ℓ) / 2 = ℓ := by omega
    rwa [hd] at h
  by_cases h15 : 1 ≤ cnt 1 γ ∧ 1 ≤ cnt 5 γ
  · obtain ⟨rest, hp⟩ := extract_pair_of_cnt (l := γ) (a := 1) (b := 5) h15.1 (by simpa using h15.2)
    have hvp : InB 6 0 [1, 5] := inB_vp (m := 6) (a := 1) (by decide) (by decide) (by decide)
    have hrest := inB_right_of_perm_append hγ hvp (by omega) hp
    exact ⟨0, 2 * ℓ - 2, [1, 5], rest, hvp, by simpa using hrest, hp⟩
  · by_cases h24 : 1 ≤ cnt 2 γ ∧ 1 ≤ cnt 4 γ
    · obtain ⟨rest, hp⟩ := extract_pair_of_cnt (l := γ) (a := 2) (b := 4) h24.1 (by simpa using h24.2)
      have hvp : InB 6 0 [2, 4] := inB_vp (m := 6) (a := 2) (by decide) (by decide) (by decide)
      have hrest := inB_right_of_perm_append hγ hvp (by omega) hp
      exact ⟨0, 2 * ℓ - 2, [2, 4], rest, hvp, by simpa using hrest, hp⟩
    · by_cases h33 : 2 ≤ cnt 3 γ
      · obtain ⟨rest, hp⟩ := extract_pair_of_cnt (l := γ) (a := 3) (b := 3) (by omega) (by simpa using h33)
        have hvp : InB 6 0 [3, 3] := inB_vp (m := 6) (a := 3) (by decide) (by decide) (by decide)
        have hrest := inB_right_of_perm_append hγ hvp (by omega) hp
        exact ⟨0, 2 * ℓ - 2, [3, 3], rest, hvp, by simpa using hrest, hp⟩
      · by_cases hc1 : 1 ≤ cnt 1 γ
        · have hc5_0 : cnt 5 γ = 0 := by omega
          have hc4_pos : 1 ≤ cnt 4 γ := by omega
          have hc2_0 : cnt 2 γ = 0 := by omega
          have hge2 : 2 ≤ cnt 1 γ := by omega
          have hge4 : 4 ≤ cnt 4 γ := by omega
          obtain ⟨rest, hp⟩ := extract_sext_aabbbb (l := γ) (a := 1) (b := 4) (by decide) hge2 hge4
          have hrest := inB_right_of_perm_append hγ inB_m6_114444 (by omega) hp
          exact ⟨4, 2 * ℓ - 6, [1, 1, 4, 4, 4, 4], rest, inB_m6_114444,
            by simpa [show 2 * ℓ - 4 - 2 = 2 * ℓ - 6 by omega] using hrest, hp⟩
        · have hc1_0 : cnt 1 γ = 0 := by omega
          have hc5_ge1 : 1 ≤ cnt 5 γ := by omega
          have hc2_pos : 1 ≤ cnt 2 γ := by omega
          have hc4_0 : cnt 4 γ = 0 := by omega
          have hc5_ge2 : 2 ≤ cnt 5 γ := by omega
          have hc2_ge4 : 4 ≤ cnt 2 γ := by omega
          obtain ⟨rest, hp⟩ := extract_sext_aabbbb (l := γ) (a := 5) (b := 2) (by decide) hc5_ge2 hc2_ge4
          have hp' : γ.Perm ([2, 2, 2, 2, 5, 5] ++ rest) :=
            hp.trans ((show [5, 5, 2, 2, 2, 2].Perm [2, 2, 2, 2, 5, 5] by decide).append_right rest)
          have hrest := inB_right_of_perm_append hγ inB_m6_222255 (by omega) hp'
          exact ⟨4, 2 * ℓ - 6, [2, 2, 2, 2, 5, 5], rest, inB_m6_222255,
            by simpa [show 2 * ℓ - 4 - 2 = 2 * ℓ - 6 by omega] using hrest, hp'⟩

/-- **Unconditional Full Shioda Generation for `m = 6` at Shioda's Exact Bound `N₀ = 2 (φ(6) - 1) = 2`:**
    Even in `n = 4`, the two pure-semigroup indecomposables `[1,1,4,4,4,4]` and `[2,2,2,2,5,5]`
    decompose via Case-2 Shioda gluing of `𝔅_6^2` along `b = 3`! -/
theorem m6_full_shioda_generated_N0_two : ShiodaFullGeneratedUpTo 6 2 := by
  intro ℓ γ hgt hγ
  by_cases h4 : 4 < 2 * ℓ
  · exact Or.inl (m6_semigroup_generated_N0_four ℓ γ h4 hγ)
  · have hℓ2 : ℓ = 2 := by omega
    subst hℓ2
    have ⟨⟨_, _, hlen, hmem, _⟩, hall⟩ := hγ
    obtain ⟨hc_len, hc_w1⟩ := m6_counts γ hmem
    have hw1 : weightSum 6 1 γ = 18 := by
      simpa using hall 1 (by decide) (by decide) (by decide)
    by_cases h15 : 1 ≤ cnt 1 γ ∧ 1 ≤ cnt 5 γ
    · obtain ⟨rest, hp⟩ := extract_pair_of_cnt (l := γ) (a := 1) (b := 5) h15.1 (by simpa using h15.2)
      have hvp : InB 6 0 [1, 5] := inB_vp (m := 6) (a := 1) (by decide) (by decide) (by decide)
      have hrest := inB_right_of_perm_append hγ hvp (by decide) hp
      exact Or.inl ⟨0, 2, [1, 5], rest, hvp, hrest, hp⟩
    · by_cases h24 : 1 ≤ cnt 2 γ ∧ 1 ≤ cnt 4 γ
      · obtain ⟨rest, hp⟩ := extract_pair_of_cnt (l := γ) (a := 2) (b := 4) h24.1 (by simpa using h24.2)
        have hvp : InB 6 0 [2, 4] := inB_vp (m := 6) (a := 2) (by decide) (by decide) (by decide)
        have hrest := inB_right_of_perm_append hγ hvp (by decide) hp
        exact Or.inl ⟨0, 2, [2, 4], rest, hvp, hrest, hp⟩
      · by_cases h33 : 2 ≤ cnt 3 γ
        · obtain ⟨rest, hp⟩ := extract_pair_of_cnt (l := γ) (a := 3) (b := 3) (by omega) (by simpa using h33)
          have hvp : InB 6 0 [3, 3] := inB_vp (m := 6) (a := 3) (by decide) (by decide) (by decide)
          have hrest := inB_right_of_perm_append hγ hvp (by decide) hp
          exact Or.inl ⟨0, 2, [3, 3], rest, hvp, hrest, hp⟩
        · by_cases hc1 : 1 ≤ cnt 1 γ
          · have hc5_0 : cnt 5 γ = 0 := by omega
            have hc4_pos : 1 ≤ cnt 4 γ := by omega
            have hc2_0 : cnt 2 γ = 0 := by omega
            have h1_ge2 : 2 ≤ cnt 1 γ := by omega
            have h4_ge4 : 4 ≤ cnt 4 γ := by omega
            obtain ⟨rest, hp⟩ := extract_sext_aabbbb (l := γ) (a := 1) (b := 4) (by decide) h1_ge2 h4_ge4
            have hrest_nil : rest = [] := by
              have hl := hp.length_eq
              rw [hlen] at hl
              simp at hl
              exact hl
            subst hrest_nil
            have hp_glue : γ.Perm ([1, 4, 4] ++ [1, 4, 4]) :=
              hp.trans (show ([1, 1, 4, 4, 4, 4] ++ []).Perm ([1, 4, 4] ++ [1, 4, 4]) by decide)
            have hg : InB 6 2 ([1, 4, 4] ++ [3]) :=
              inB_perm (show ([1, 4, 4] ++ [3]).Perm [1, 3, 4, 4] by decide) inB_m6_1344
            exact Or.inr ⟨2, 2, 3, [1, 4, 4], [1, 4, 4], by decide, by decide, by decide, by decide,
              hg, hg, hp_glue⟩
          · have hc1_0 : cnt 1 γ = 0 := by omega
            have hc5_ge1 : 1 ≤ cnt 5 γ := by omega
            have hc2_pos : 1 ≤ cnt 2 γ := by omega
            have hc4_0 : cnt 4 γ = 0 := by omega
            have h5_ge2 : 2 ≤ cnt 5 γ := by omega
            have h2_ge4 : 4 ≤ cnt 2 γ := by omega
            obtain ⟨rest, hp⟩ := extract_sext_aabbbb (l := γ) (a := 5) (b := 2) (by decide) h5_ge2 h2_ge4
            have hrest_nil : rest = [] := by
              have hl := hp.length_eq
              rw [hlen] at hl
              simp at hl
              exact hl
            subst hrest_nil
            have hp_glue : γ.Perm ([2, 2, 5] ++ [2, 2, 5]) :=
              hp.trans (show ([5, 5, 2, 2, 2, 2] ++ []).Perm ([2, 2, 5] ++ [2, 2, 5]) by decide)
            have hg : InB 6 2 ([2, 2, 5] ++ [3]) :=
              inB_perm (show ([2, 2, 5] ++ [3]).Perm [2, 2, 3, 5] by decide) inB_m6_2235
            exact Or.inr ⟨2, 2, 3, [2, 2, 5], [2, 2, 5], by decide, by decide, by decide, by decide,
              hg, hg, hp_glue⟩

theorem fermat_m6_all_even_dimensions_certified :
    ∀ (ℓ : Nat) (γ : List Nat), InB 6 (2 * ℓ) γ → IsAlgCert 6 γ :=
  bridge_B3_full_shioda_all_even_dimensions_induction 6 2 m6_full_shioda_generated_N0_two
    (fun k γ hk hγ => by
      have hk_cases : k = 0 ∨ k = 1 := by omega
      rcases hk_cases with rfl | rfl
      · exact inB_zero_isAlgCert hγ
      · exact IsAlgCert.surface hγ)

/-- **Combined Unconditional All-Dimension Certification Theorem (`m ∈ {3, 4, 5, 6}`, `∀ ℓ : ℕ`):**
    Every Fermat Hodge character in `𝔅_m^{2ℓ}` for `m = 3, 4, 5, 6` and EVERY `ℓ : ℕ` (`ℓ → ∞`)
    is algebraically certified! -/
theorem fermat_low_degrees_3_4_5_6_all_even_dimensions_certified
    (m : Nat) (hm3 : 3 ≤ m) (hm6 : m ≤ 6) :
    ∀ (ℓ : Nat) (γ : List Nat), InB m (2 * ℓ) γ → IsAlgCert m γ := by
  interval_cases m
  · exact fermat_m3_all_even_dimensions_certified
  · exact fermat_m4_all_even_dimensions_certified
  · exact fermat_m5_all_even_dimensions_certified
  · exact fermat_m6_all_even_dimensions_certified

end UnconditionalLowDegreesAllDim

/-! ============================================================================
    SECTION 4 — DECIDABLE GENERATOR & PRIME-POWER CHECKER (`by decide`, ZERO `native_decide`)
    ============================================================================ -/

section DecidableGeneratorAndPrimePowerAudit

def allTrue {α : Type*} (p : α → Bool) : List α → Bool
  | [] => true
  | x :: xs => p x && allTrue p xs

/-- Computable unit list `(ℤ/mℤ)×` (`1 ≤ t < m`, `gcd(t, m) = 1`). -/
def unitsMod (m : Nat) : List Nat :=
  (List.range m).filter fun t => decide (0 < t ∧ Nat.gcd t m = 1)

/-- Decidable Bool checker for `InB m n α`. -/
def checkInB (m n : Nat) (α : List Nat) : Bool :=
  decide (2 ≤ m) &&
  decide (n % 2 = 0) &&
  decide (α.length = n + 2) &&
  allTrue (fun a => decide (0 < a ∧ a < m)) α &&
  decide (α.sum % m = 0) &&
  allTrue (fun t => decide (weightSum m t α = (n / 2 + 1) * m)) (unitsMod m)

lemma allTrue_iff {α : Type*} {p : α → Bool} :
    ∀ l : List α, allTrue p l = true ↔ ∀ x ∈ l, p x = true
  | [] => by simp [allTrue]
  | a :: as => by
      simp only [allTrue, Bool.and_eq_true, List.mem_cons, allTrue_iff as]
      exact ⟨fun ⟨ha, has⟩ x hx => hx.elim (fun h => h ▸ ha) (has x),
             fun h => ⟨h a (Or.inl rfl), fun x hx => h x (Or.inr hx)⟩⟩

theorem checkInB_sound {m n : Nat} {α : List Nat} (h : checkInB m n α = true) :
    InB m n α := by
  simp only [checkInB, Bool.and_eq_true, decide_eq_true_eq, allTrue_iff] at h
  rcases h with ⟨⟨⟨⟨⟨hm, hn⟩, hlen⟩, hmem_b⟩, hsum⟩, hunits⟩
  refine ⟨⟨hm, hn, hlen, fun a ha => by simpa using hmem_b a ha, hsum⟩, fun t ht0 htm ht => ?_⟩
  have hmem_t : t ∈ unitsMod m := by
    simp [unitsMod, List.mem_filter, List.mem_range]
    exact ⟨htm, ht0, ht⟩
  simpa using hunits t hmem_t

/-- Enumerates all nondecreasing tuples of length `k` with entries in `[lo, m - 1]`. -/
def enumSortedTuples (m : Nat) : Nat → Nat → List (List Nat)
  | 0, _ => [[]]
  | k + 1, lo =>
      ((List.range (m - lo)).map (· + lo)).flatMap fun x =>
        (enumSortedTuples m k x).map (x :: ·)

/-- Enumerates all sorted Fermat Hodge characters in `𝔅_m^n`. -/
def enumSortedB (m n : Nat) : List (List Nat) :=
  (enumSortedTuples m (n + 2) 1).filter (checkInB m n)

/-- Splits a list `l` into all `(chosen, unchosen)` sub-partitions where `chosen.length = k`. -/
def splitSublists : Nat → List Nat → List (List Nat × List Nat)
  | 0, xs => [([], xs)]
  | _ + 1, [] => []
  | k + 1, x :: xs =>
      ((splitSublists k xs).map fun p => (x :: p.1, p.2)) ++
      ((splitSublists (k + 1) xs).map fun p => (p.1, x :: p.2))

lemma splitSublists_perm :
    ∀ (k : Nat) (l : List Nat) (p : List Nat × List Nat),
      p ∈ splitSublists k l → l.Perm (p.1 ++ p.2)
  | 0, xs, p, hp => by
      simp only [splitSublists, List.mem_singleton] at hp
      subst hp; simp
  | _ + 1, [], _, hp => by simp [splitSublists] at hp
  | k + 1, x :: xs, p, hp => by
      simp only [splitSublists, List.mem_append, List.mem_map] at hp
      rcases hp with ⟨q, hq, rfl⟩ | ⟨q, hq, rfl⟩
      · exact (splitSublists_perm k xs q hq).cons x
      · exact ((splitSublists_perm (k + 1) xs q hq).cons x).trans
          (List.perm_middle.symm)

/-- Decidable Bool check testing whether `γ ∈ 𝔅_m^n` is pure-semigroup decomposable (`γ ~ α ++ β`). -/
def isSemigroupDecompBool (m n : Nat) (γ : List Nat) : Bool :=
  let ks := ((List.range (n / 2)).map fun j => 2 * (j + 1))
  ks.any fun k =>
    (splitSublists k γ).any fun p =>
      checkInB m (k - 2) p.1 && checkInB m (n - k) p.2

theorem isSemigroupDecompBool_sound {m n : Nat} {γ : List Nat}
    (h : isSemigroupDecompBool m n γ = true) :
    IsSemigroupDecomposable m n γ := by
  simp only [isSemigroupDecompBool, List.any_eq_true, List.mem_map, List.mem_range,
    Bool.and_eq_true] at h
  rcases h with ⟨k, ⟨j, _, rfl⟩, p, hp_mem, hB1, hB2⟩
  exact ⟨2 * (j + 1) - 2, n - 2 * (j + 1), p.1, p.2,
    checkInB_sound hB1, checkInB_sound hB2, splitSublists_perm (2 * (j + 1)) γ p hp_mem⟩

/-- Lists all sorted pure-semigroup indecomposable generators of `𝔅_m^n`
    (for `n = 0`, all of `enumSortedB m 0`; for `n > 0`, those with `isSemigroupDecompBool = false`). -/
def indecomposableGeneratorsB (m n : Nat) : List (List Nat) :=
  if n == 0 then enumSortedB m 0
  else (enumSortedB m n).filter fun γ => !isSemigroupDecompBool m n γ

/-- Decidable zero-sum-triple detector on length-6 characters. -/
def hasZST6Bool (m : Nat) : List Nat → Bool
  | [a0, a1, a2, a3, a4, a5] =>
      ((a0 + a1 + a2) % m == 0) || ((a0 + a1 + a3) % m == 0) ||
      ((a0 + a1 + a4) % m == 0) || ((a0 + a1 + a5) % m == 0) ||
      ((a0 + a2 + a3) % m == 0) || ((a0 + a2 + a4) % m == 0) ||
      ((a0 + a2 + a5) % m == 0) || ((a0 + a3 + a4) % m == 0) ||
      ((a0 + a3 + a5) % m == 0) || ((a0 + a4 + a5) % m == 0)
  | _ => false

/-- Decidable Case-2 gluing detector from `𝔅_m^2 × 𝔅_m^2 → 𝔅_m^4`. -/
def isSurfaceGlued4Bool (m : Nat) (γ : List Nat) : Bool :=
  (splitSublists 3 γ).any fun p =>
    ((List.range (m - 1)).map (· + 1)).any fun b =>
      checkInB m 2 (p.1 ++ [b]) && checkInB m 2 (p.2 ++ [m - b])

/-- Decidable recursive certificate checker up to even dimension `n` (`fuel` inductive steps). -/
def checkCertBool (m : Nat) : Nat → Nat → List Nat → Bool
  | _, 0, γ => checkInB m 0 γ
  | _, 2, γ => checkInB m 2 γ
  | 0, 4, γ => checkInB m 4 γ && (hasZST6Bool m γ || isSurfaceGlued4Bool m γ)
  | 0, _, _ => false
  | fuel + 1, n, γ =>
      if n == 0 then checkInB m 0 γ
      else if n == 2 then checkInB m 2 γ
      else if n == 4 && checkInB m 4 γ && (hasZST6Bool m γ || isSurfaceGlued4Bool m γ) then true
      else
        let ks := ((List.range (n / 2)).map fun j => 2 * (j + 1))
        ks.any fun k =>
          (splitSublists k γ).any fun p =>
            checkInB m (k - 2) p.1 && checkInB m (n - k) p.2 &&
            checkCertBool m fuel (k - 2) p.1 && checkCertBool m fuel (n - k) p.2

/-- Computable prime-power classifier `m = p^k` (`p` prime, `k ≥ 1`). -/
def isPrimeBool (p : Nat) : Bool :=
  decide (2 ≤ p) &&
  allTrue (fun d => decide (¬ (d ∣ p))) ((List.range (p - 2)).map (· + 2))

def isPowerOf (p : Nat) : Nat → Nat → Bool
  | 0, _ => false
  | _ + 1, 1 => true
  | fuel + 1, m => (m % p == 0) && isPowerOf p fuel (m / p)

def isPrimePowerBool (m : Nat) : Bool :=
  decide (2 ≤ m) &&
  ((List.range (m - 1)).map (· + 2)).any fun p =>
    isPrimeBool p && isPowerOf p m m

/-- Computable Euler totient `φ(m)` and Shioda bound `2(φ(m) - 1)` for decidable audits. -/
def shiodaBoundBool (m : Nat) : Nat :=
  2 * ((unitsMod m).length - 1)

set_option maxHeartbeats 800000 in
/-- **Theorem 3a (Decidable Generator & Semigroup Certification Check on Low Degrees `m = 3, 4, 5, 6`):**
    Verified by pure kernel `decide` (zero `native_decide`):
      - Exact Shioda totient bounds `2(φ(m) - 1)` for `m = 3, 4, 5, 6` are `2, 2, 6, 2`;
      - `m = 3, 4, 5`: ZERO pure-semigroup indecomposable generators in `n = 2, 4, 6`
        (including all dimensions up to `N₀(5) = 6` for `m = 5`!);
      - `m = 6`: exact indecomposable generators `[[1,3,4,4], [2,2,3,5]]` in `n = 2`,
        `[[1,1,4,4,4,4], [2,2,2,2,5,5]]` in `n = 4` (both certified via `isSurfaceGlued4Bool` & ZST),
        and `0` indecomposables in `n = 6`;
      - 100% of `enumSortedB m n` passes `checkCertBool m 3 n` across `m ∈ {3, 4, 5, 6}`, `n ∈ {0, 2, 4, 6}`! -/
theorem decidable_generator_and_cert_check_m_3_4_5_6 :
    -- 1. Shioda totient bounds 2*(phi(m) - 1)
    (shiodaBoundBool 3 = 2 ∧ shiodaBoundBool 4 = 2 ∧
     shiodaBoundBool 5 = 6 ∧ shiodaBoundBool 6 = 2) ∧
    -- 2. Base n = 0 vanishing-pair generators
    (indecomposableGeneratorsB 3 0 = [[1, 2]] ∧
     indecomposableGeneratorsB 4 0 = [[1, 3], [2, 2]] ∧
     indecomposableGeneratorsB 5 0 = [[1, 4], [2, 3]] ∧
     indecomposableGeneratorsB 6 0 = [[1, 5], [2, 4], [3, 3]]) ∧
    -- 3. Higher-dimension indecomposable generator audit up to n = 6
    (indecomposableGeneratorsB 3 2 = [] ∧ indecomposableGeneratorsB 3 4 = [] ∧
     indecomposableGeneratorsB 4 2 = [] ∧ indecomposableGeneratorsB 4 4 = [] ∧
     indecomposableGeneratorsB 5 2 = [] ∧ indecomposableGeneratorsB 5 4 = [] ∧
     indecomposableGeneratorsB 5 6 = [] ∧
     indecomposableGeneratorsB 6 2 = [[1, 3, 4, 4], [2, 2, 3, 5]] ∧
     indecomposableGeneratorsB 6 4 = [[1, 1, 4, 4, 4, 4], [2, 2, 2, 2, 5, 5]] ∧
     indecomposableGeneratorsB 6 6 = []) ∧
    -- 4. 100% decidable certificate verification across m = 3, 4, 5, 6 and n = 0, 2, 4, 6
    (allTrue (fun m =>
      allTrue (fun n =>
        allTrue (checkCertBool m 3 n) (enumSortedB m n)) [0, 2, 4, 6]) [3, 4, 5, 6] = true) := by
  decide

set_option maxHeartbeats 1200000 in
/-- **Theorem 3b (Decidable Prime vs. Prime-Power Generator Dichotomy Check: `m = 3, 4, 5, 7, 8, 9`):**
    Verified by pure kernel `decide` (zero `native_decide`):
      - `isPrimePowerBool` separates prime powers `{3, 4, 5, 7, 8, 9}` from composites `{6, 10}`;
      - Odd prime `m = 7` (`7¹`): ZERO non-VP indecomposables in `𝔅_7^2` and `𝔅_7^4`;
      - Prime power `m = 8` (`2³`): exact Aoki/surface indecomposables `[[1,4,5,6], [2,3,4,7]]` in `𝔅_8^2`
        and Case-2 surface-glued fourfold generators `[[1,1,5,5,6,6], [2,2,3,3,7,7]]` in `𝔅_8^4`,
        with 100% `checkCertBool 8 2 n` closure on `n ∈ {0, 2, 4}`;
      - Prime power `m = 9` (`3²`): exact Aoki surface indecomposables `[[1,4,6,7], [2,3,5,8]]` in `𝔅_9^2`,
        ZERO new indecomposables in `𝔅_9^4` (`indecomposableGeneratorsB 9 4 = []`), and 100%
        `checkCertBool 9 2 n` closure on `n ∈ {0, 2, 4}`! -/
theorem decidable_prime_power_generator_check_3_4_5_7_8_9 :
    (allTrue isPrimePowerBool [3, 4, 5, 7, 8, 9] = true ∧
     isPrimePowerBool 6 = false ∧ isPrimePowerBool 10 = false) ∧
    (indecomposableGeneratorsB 7 2 = [] ∧ indecomposableGeneratorsB 7 4 = [] ∧
     indecomposableGeneratorsB 8 2 = [[1, 4, 5, 6], [2, 3, 4, 7]] ∧
     indecomposableGeneratorsB 8 4 = [[1, 1, 5, 5, 6, 6], [2, 2, 3, 3, 7, 7]] ∧
     indecomposableGeneratorsB 9 2 = [[1, 4, 6, 7], [2, 3, 5, 8]] ∧
     indecomposableGeneratorsB 9 4 = []) ∧
    (allTrue (fun m =>
      allTrue (fun n =>
        allTrue (checkCertBool m 2 n) (enumSortedB m n)) [0, 2, 4]) [7, 8, 9] = true) := by
  decide

end DecidableGeneratorAndPrimePowerAudit

end BridgeB3ShiodaSemigroupPropagationAllDimensions

#print axioms BridgeB3ShiodaSemigroupPropagationAllDimensions.shioda_semigroup_join_inB
#print axioms BridgeB3ShiodaSemigroupPropagationAllDimensions.pm_join_propagation
#print axioms BridgeB3ShiodaSemigroupPropagationAllDimensions.bridge_B3_semigroup_all_even_dimensions_induction
#print axioms BridgeB3ShiodaSemigroupPropagationAllDimensions.bridge_B3_shioda_totient_bound_all_dimensions
#print axioms BridgeB3ShiodaSemigroupPropagationAllDimensions.fermat_low_degrees_3_4_5_6_all_even_dimensions_certified
#print axioms BridgeB3ShiodaSemigroupPropagationAllDimensions.decidable_generator_and_cert_check_m_3_4_5_6
#print axioms BridgeB3ShiodaSemigroupPropagationAllDimensions.decidable_prime_power_generator_check_3_4_5_7_8_9
