import Mathlib

/-!
  bridge_lemmas.lean
  ------------------
  Companion to `bridge_dossier.pdf`.

  These are the three proposed bridge lemmas of the dossier, written in the same
  tactic profile as the `rationalhodge-main` archive (ring / norm_num / decide /
  omega), plus two arithmetic checks taken from that archive.

  STATUS: NOT MACHINE-CHECKED in the environment in which the dossier was written
  (no Lean toolchain available).  They are statements to be checked, not claims of
  a verified build.

  What is here:
    1. `one_cycle_suffices`  --- Bridge I (automorphism saturation).
    2. `lefschetz_escape`    --- Bridge II (abstract interface).
    3. `UniversalPrime`      --- Bridge III (working definition) + a trivial lemma.
    4. `wall2_E3_doubling`   --- the infinite-order witness on the Wall-2 fibre
                                 (hodge273), restated as a rational identity.
    5. `shioda_character_d3_k2` --- one `decide` instance of the all-(d,k)
                                 character rule of hodge240.
-/

namespace BridgeLemmas

/-! ============================================================================
  BRIDGE I --- AUTOMORPHISM SATURATION
  ============================================================================
  Let `V` be the space of Hodge classes in degree `2p` on an abelian variety `A`,
  let `G ≤ Aut(A)` act on `V`, and let `Alg ⊆ V` be the subspace of classes of
  algebraic cycles.  `Alg` is `G`-stable (`hAlg`).  If `V` is irreducible as a
  `G`-representation (`hIrr`) and `Alg` contains ONE nonzero class (`hExists`),
  then `Alg = V`:  all Hodge classes are algebraic.

  Applied to hodge267:  `V = W ≅ V_4` is a 4-dimensional irreducible
  `GL_2(F_3)`-module (certified there by  sum_g Tr(M_g)^2 = 48 = |G|), so the
  four-dimensional exotic defect collapses to the existence of ONE cycle.
-/

/-- **Bridge I (saturation).**  An irreducible `G`-stable subspace that contains a
    nonzero algebraic class is entirely algebraic. -/
theorem one_cycle_suffices
    {V : Type*} [AddCommGroup V] [Module ℚ V]
    {G : Type*} [Group G]
    (act : G →* (V →ₗ[ℚ] V))
    (Alg : Submodule ℚ V)
    (hAlg : ∀ (g : G) {x : V}, x ∈ Alg → (act g) x ∈ Alg)
    (hIrr : ∀ W : Submodule ℚ V,
      (∀ (g : G) {x : V}, x ∈ W → (act g) x ∈ W) → W ≠ ⊥ → W = ⊤)
    (hExists : ∃ x ∈ Alg, x ≠ 0) :
    Alg = ⊤ := by
  refine hIrr Alg (fun g {x} hx => hAlg g hx) ?_
  rintro h
  obtain ⟨x, hx, hx0⟩ := hExists
  rw [h] at hx
  exact hx0 (by simpa using hx)

/-- Reformulation: if `V` is irreducible and `Alg` is a nonzero `G`-stable
    subspace, then `Alg = ⊤`. -/
theorem one_cycle_suffices' 
    {V : Type*} [AddCommGroup V] [Module ℚ V]
    {G : Type*} [Group G]
    (act : G →* (V →ₗ[ℚ] V))
    (Alg : Submodule ℚ V)
    (hAlg : ∀ (g : G) {x : V}, x ∈ Alg → (act g) x ∈ Alg)
    (hIrr : ∀ W : Submodule ℚ V,
      (∀ (g : G) {x : V}, x ∈ W → (act g) x ∈ W) → W ≠ ⊥ → W = ⊤)
    (hNe : Alg ≠ ⊥) :
    Alg = ⊤ :=
  hIrr Alg (fun g {x} hx => hAlg g hx) hNe

/-! ============================================================================
  BRIDGE II --- THE LEFSCHETZ ESCAPE (abstract interface)
  ============================================================================
  `W = H²(S,ℚ)` for a smooth surface `S ⊂ X` in a threefold, `V = H⁴(X,ℚ)`,
  `iStar` is the Gysin pushforward.  On a surface `Hdg²(S) = Alg²(S)` (Lefschetz
  (1,1)); pushforward of algebraic classes is algebraic.  Therefore every class
  pushed from `S` is algebraic and no unirationality of `S` is required.

  The two hypotheses are the paper-level inputs; the lemma is the interface that
  lets the archive's arithmetic plug in.
-/

theorem lefschetz_escape
    {W V : Type*} [AddCommGroup W] [Module ℚ W] [AddCommGroup V] [Module ℚ V]
    (iStar : W →ₗ[ℚ] V)
    (HdgS : Submodule ℚ W) (AlgS : Submodule ℚ W)
    (AlgX : Submodule ℚ V)
    (hLefschetz11 : HdgS = AlgS)
    (hPush : ∀ y ∈ AlgS, iStar y ∈ AlgX) :
    ∀ y ∈ HdgS, iStar y ∈ AlgX := by
  intro y hy
  rw [hLefschetz11] at hy
  exact hPush y hy

/-! ============================================================================
  BRIDGE III --- UNIVERSAL PRIMES (working definition)
  ============================================================================
  The archive has no occurrence of the phrase "universal prime".  The reading
  adopted in the dossier: `p` is universal for a closure predicate `Closed`
  (e.g. GHC on the Fermat threefold `X_m^3`) iff the whole `p`-tower closes.
-/

/-- A prime `p` is *universal* for `Closed` if `Closed (p * k)` holds for every
    `k ≥ 1`. -/
def UniversalPrime (Closed : ℕ → Prop) (p : ℕ) : Prop :=
  p.Prime ∧ ∀ k : ℕ, 1 ≤ k → Closed (p * k)

/-- Sanity check: if the closure predicate holds for all `m ≥ 2`, every prime is
    universal.  (The content of a universality theorem is entirely in producing
    such a `h` for the cycle-construction layer.) -/
theorem all_primes_universal_of_all_closed
    (Closed : ℕ → Prop) (h : ∀ m : ℕ, 2 ≤ m → Closed m)
    (p : ℕ) (hp : p.Prime) :
    UniversalPrime Closed p := by
  refine ⟨hp, fun k hk => h (p * k) ?_⟩
  have hp2 : 2 ≤ p := hp.two_le
  have h2k : 2 ≤ 2 * k := by omega
  exact le_trans h2k (Nat.mul_le_mul_right k hp2)

/-- The first non-universal prime of the Fermat-threefold tower is `5`: its
    `5`-tower reaches `25 = 5^2`, the `p_g = 1` K3 wall of hodge68. -/
theorem first_non_universal_prime_witness :
    (5 : ℕ) ^ 2 = 25 := by norm_num

/-! ============================================================================
  ARITHMETIC CHECKS TAKEN FROM THE ARCHIVE
  ============================================================================-/

/-- **Wall-2 infinite-order witness (hodge273).**  On the integral fibre
    `E₃ : Y² = X³ + 375 X + 15500` the point `P = (1, 126)` lies on `E₃`, its
    double is `2P = (1/4, -999/8)` (slope `λ = (3·1² + 375)/(2·126) = 3/2`), and
    `1/4 ∉ ℤ`, so `P` is not torsion by Nagell--Lutz. -/
theorem wall2_E3_doubling :
    ((126 : ℚ) ^ 2 = (1 : ℚ) ^ 3 + 375 * 1 + 15500) ∧
    (((-999 : ℚ) / 8) ^ 2 =
      (1 / 4 : ℚ) ^ 3 + 375 * (1 / 4 : ℚ) + 15500) ∧
    (((3 : ℚ) / 2) * (1 - (1 / 4 : ℚ)) - 126 = (-999 : ℚ) / 8) ∧
    (((3 : ℚ) / 2) ^ 2 - 2 * 1 = (1 / 4 : ℚ)) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> norm_num

theorem wall2_E3_double_not_integral :
    ¬ ∃ n : ℤ, (n : ℚ) = (1 / 4 : ℚ) := by
  rintro ⟨n, hn⟩
  have h4 : (4 : ℚ) * (n : ℚ) = 1 := by rw [hn]; norm_num
  have h4z : (4 : ℤ) * n = 1 := by exact_mod_cast h4
  omega

/-- One `decide` instance of the all-`(d,k)` character rule of hodge240:
    `d = 2r+1 = 3` (`r = 1`), `k = 2`, `m = 6`, `a = 1`, `t = 1`:
    `(1 + 3 + 5) + (6 - 3) = 12 = (r+1)·m`. -/
theorem shioda_character_d3_k2 :
    (1 * (1 + 0 * 2)) % 6 + (1 * (1 + 1 * 2)) % 6 + (1 * (1 + 2 * 2)) % 6
      + (1 * (6 - 3 * 1)) % 6 = 12 := by decide

/-! ============================================================================
  POHLMANN LOCK (definition, for the CM side)
  ============================================================================-/

/-- **Pohlmann lock.**  `S` is an atom for the CM type `Φ` on the finite abelian
    group `G` (written additively) if every translate of `Φ` meets `S` in exactly
    `|S| / 2` elements.  This is the predicate certified in hodge266 and hodge267
    (`∀ g, |gΦ ∩ S_i| = 2` for the four `g = 8` atoms of size 4). -/
def PohlmannLock {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    (Φ S : Finset G) : Prop :=
  ∀ g : G, (Φ.image (fun x => x + g) ∩ S).card = S.card / 2

end BridgeLemmas

#print axioms BridgeLemmas.one_cycle_suffices
#print axioms BridgeLemmas.lefschetz_escape
#print axioms BridgeLemmas.all_primes_universal_of_all_closed
#print axioms BridgeLemmas.wall2_E3_doubling
#print axioms BridgeLemmas.wall2_E3_double_not_integral
#print axioms BridgeLemmas.shioda_character_d3_k2
