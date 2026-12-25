/-
  hodge100_graft.lean (SparseTaylorGraftAndBrokenSymmetryVortexCert)

  Self-contained Lean 4 + Mathlib4 formalization connecting:
    1. Exact Algebraic Taylor-Graft Recentering & Overlap Invariance (`Section 1`):
       * `taylor_graft_recenter_exact`: over ANY commutative ring `K` and ANY truncation
         order `N : ℕ`, proves exact binomial recentering shift invariance
           `∑_{k < N+1} c_k (u + h)^k = ∑_{j < N+1} (∑_{k ∈ [j, N]} C(k, j) c_k h^(k - j)) u^j`;
       * `deg3_taylor_graft_recenter_ring` & `deg3_taylor_graft_cocycle`: closed-form
         degree-3 Taylor-graft recentering and transitive 2-step overlap cocycle
         `recenter(recenter(c, h₁), h₂) = recenter(c, h₁ + h₂)` over any `CommRing K`;
       * `Pgraft_overlap_agreement_exact`: exact algebraic agreement on overlapping disks
         for the exported Mode-B Gaussian-dyadic complex Taylor polynomial `Pgraft : ℂ → ℂ`
         extracted near `hodge99`'s Poncelet–Humbert double-pinch corner `s = √2`.

    2. Universal 2-Parameter Broken-Symmetry Pole-Shift, Dual Vortical Darboux Bridges,
       & Khovanskii `p_g = 2` Newton Lattice Enumeration (`Section 2`):
       * `generalized2_darboux_bridge` & `Pgraft_darboux_bridge`: exact `z ↔ w` root
         equivalence `Pgraft(z) = f_{β,γ}(z) ↔ g_{β,γ}(Pgraft(z), e^(-z)) = 0` and exact
         Darboux derivative factorization `dg = D_{β,γ}(e^(-z)) · (Pgraft'(z) - f'_{β,γ}(z))`;
       * `complex_pole_shift_exact` & `exp_neg_eq_split_vortex_shift`: universal pole-shift
         factorization `D_{β,γ}(e^(-z)) = w_* (e^u - 1)(β + γ w_* (e^u + 1))` and exact
         Gaussian split-vortex shift `e^(-w) = (-1 + i) e^(-(w - p_+))` at `(β, γ) = (1, 1/2)`;
       * `polynomial_vortical_sigmoid_bridge`: exact cleared-cubic bridge and automatic
         vortex-pole avoidance (`G_comp(0) = 64 c_3 ≠ 0`) for the dual composition
         `Pgraft(f_{β,γ}(z)) = τ_0` ("Polynomial Vortical Sigmoid");
       * `horikawa_pg2_newton_interior_card`: exact kernel verification that the 3D
         meromorphic sigmoid Newton simplex `Δ₁₀ ⊂ ℤ³` (`X₁₀ ⊂ ℙ(1,1,2,5)`) has strictly
         interior lattice point set `{(1,1,1), (2,1,1)}` of cardinality `2` (`p_g = 2`),
         versus cardinality `1` (`{(1,1,1)}`, `p_g = 1`) for the quartic K3 simplex `Δ₄`.

    3. Rigorous Complex Interval / Banach Contraction Certificate for Exported `Pgraft`
       at Pure Dyadic Center `z₀ ∈ (1/512) ℤ[i]` (`Section 3`):
       * `T_GRAFT_VORTEX_split_half_interval_verified`: using `Complex.exp_bound` on
         `Metric.closedBall z0Graft (1/256)` (`z0Graft = (-172 + 1940 i)/512`), certifies
         uniform pole-avoidance `9/100 < ‖D_{1,1/2}(e^(-w))‖ ≤ 31/100`, uniform second-
         derivative bound `‖g''(w)‖ ≤ 443`, and Banach contraction `K = 1/10 < 1/2`,
         yielding a UNIQUE root `z* ∈ closedBall z0Graft (1/256)` with `g(z*) = 0`,
         `Pgraft(z*) = f_{1,1/2}(z*)`, `22 < ‖g'(z*)‖`, and `70 < ‖Pgraft'(z*) - f'_{1,1/2}(z*)‖`.

    4. Multivariate `2 × 2` `ℂ²` Vector Meromorphic Sigmoid Banach–Kantorovich Certificate
       (`Section 4`):
       * `banach_closedBall_C2` & `T_C2_VECTOR_SIGMOID_hartogs_isolation_verified`:
         certifies an isolated transverse root `(z₁*, z₂*) ∈ closedBall (0, 0) (1/32)` in
         `ℂ × ℂ` (`K_2D = 5/16 < 1/2`) of a coupled 2-component vector meromorphic sigmoid
         system with non-vanishing `2 × 2` Darboux Jacobian determinant `180 < ‖det J_G(z*)‖`.

  SCOPE NOTICE (respecting `OBS_SIG_TO_HODGE_CYCLE` in `cert_graph_engine9.py`):
  Strictly an analytic continuation, Taylor-graft overlap, and complex Banach interval-
  verification module; makes zero claim to construct Hodge cycles or prove the Hodge Conjecture.

  Axiom discipline: standard `[propext, Classical.choice, Quot.sound]` only —
  zero `sorry`, zero `native_decide`, zero custom axioms, zero warnings.
-/
import Mathlib

open scoped BigOperators
open Filter Topology

namespace SparseTaylorGraftAndBrokenSymmetryVortexCert

/-! ============================================================================
    SECTION 1 — EXACT ALGEBRAIC TAYLOR-GRAFT RECENTERING & OVERLAP INVARIANCE
    ============================================================================ -/

section TaylorGraftRecentering

/-- Recentered Taylor jet coefficient `c'_j = ∑_{k ∈ [j, N]} C(k, j) c_k h^(k - j)`
    under the chart shift `z_old ↦ z_new = z_old + h` (`z - z_old = (z - z_new) + h`). -/
def recenterJetCoeff {K : Type*} [CommRing K] (N : ℕ) (c : ℕ → K) (h : K) (j : ℕ) : K :=
  ∑ k ∈ Finset.Icc j N, ((k.choose j : ℕ) : K) * c k * h ^ (k - j)

/-- **Theorem 1A (Exact Arbitrary-Order Binomial Taylor-Graft Recentering Identity):**
    Over ANY commutative ring `K` and ANY truncation order `N : ℕ`,
      `∑_{k < N+1} c_k (u + h)^k = ∑_{j < N+1} recenterJetCoeff N c h j · u^j`. -/
theorem taylor_graft_recenter_exact {K : Type*} [CommRing K]
    (N : ℕ) (c : ℕ → K) (u h : K) :
    (∑ k ∈ Finset.range (N + 1), c k * (u + h) ^ k) =
      ∑ j ∈ Finset.range (N + 1), recenterJetCoeff N c h j * u ^ j := by
  induction N with
  | zero =>
      simp [recenterJetCoeff]
  | succ n ih =>
      rw [Finset.sum_range_succ, ih, add_pow]
      rw [Finset.mul_sum]
      have hsplit_top :
          (∑ x ∈ Finset.range (n + 2), c (n + 1) * (u ^ x * h ^ (n + 1 - x) * ↑((n + 1).choose x))) =
          (∑ j ∈ Finset.range (n + 1), c (n + 1) * (u ^ j * h ^ (n + 1 - j) * ↑((n + 1).choose j))) +
            c (n + 1) * u ^ (n + 1) := by
        rw [Finset.sum_range_succ]
        simp only [Nat.sub_self, pow_zero, mul_one, Nat.choose_self, Nat.cast_one]
      rw [hsplit_top, ← add_assoc, ← Finset.sum_add_distrib]
      symm
      rw [Finset.sum_range_succ]
      have htop_coeff : recenterJetCoeff (n + 1) c h (n + 1) * u ^ (n + 1) = c (n + 1) * u ^ (n + 1) := by
        unfold recenterJetCoeff
        rw [Finset.Icc_self, Finset.sum_singleton, Nat.choose_self, Nat.cast_one,
            Nat.sub_self, pow_zero, one_mul, mul_one]
      rw [htop_coeff]
      congr 1
      refine Finset.sum_congr rfl fun j hj => ?_
      have hj_le : j ≤ n + 1 := Nat.le_succ_of_le (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))
      unfold recenterJetCoeff
      rw [Finset.sum_Icc_succ_top hj_le]
      ring

/-- Closed-form degree-3 Taylor-graft coefficient transformation `(c₀, c₁, c₂, c₃) ↦ (c'₀, c'₁, c'₂, c'₃)`. -/
def recenterDeg3 {K : Type*} [CommRing K] (c0 c1 c2 c3 h : K) : K × K × K × K :=
  (c0 + c1 * h + c2 * h ^ 2 + c3 * h ^ 3,
   c1 + 2 * c2 * h + 3 * c3 * h ^ 2,
   c2 + 3 * c3 * h,
   c3)

/-- Evaluate a degree-3 Taylor polynomial `c₀ + c₁ u + c₂ u² + c₃ u³`. -/
def evalDeg3 {K : Type*} [CommRing K] (c : K × K × K × K) (u : K) : K :=
  c.1 + c.2.1 * u + c.2.2.1 * u ^ 2 + c.2.2.2 * u ^ 3

/-- **Theorem 1B (Closed-Form Degree-3 Recentering & Transitive 2-Step Overlap Cocycle):**
    Over ANY commutative ring `K`:
      1. `evalDeg3 c (u + h) = evalDeg3 (recenterDeg3 c h) u` (exact overlap agreement);
      2. `recenterDeg3 (recenterDeg3 c h₁) h₂ = recenterDeg3 c (h₁ + h₂)` (exact cocycle law). -/
theorem deg3_taylor_graft_recenter_and_cocycle {K : Type*} [CommRing K]
    (c0 c1 c2 c3 u h h1 h2 : K) :
    evalDeg3 (c0, c1, c2, c3) (u + h) = evalDeg3 (recenterDeg3 c0 c1 c2 c3 h) u ∧
    (let r1 := recenterDeg3 c0 c1 c2 c3 h1
     recenterDeg3 r1.1 r1.2.1 r1.2.2.1 r1.2.2.2 h2 = recenterDeg3 c0 c1 c2 c3 (h1 + h2)) := by
  constructor
  · unfold evalDeg3 recenterDeg3; ring
  · dsimp only; unfold recenterDeg3
    refine Prod.ext (by ring) (Prod.ext (by ring) (Prod.ext (by ring) rfl))

end TaylorGraftRecentering

/-! ============================================================================
    SECTION 2 — EXPORTED COMPLEX-TAYLOR `Pgraft`, BROKEN-SYMMETRY POLE-SHIFT,
                DUAL VORTICAL DARBOUX BRIDGES & KHOVANSKII `p_g = 2` LATTICE COUNT
    ============================================================================ -/

section UniversalBridgesAndPgraft

/-- Gaussian-rational constructor `a + b i ∈ ℂ`. -/
noncomputable def cRat (a b : ℝ) : ℂ := (a : ℂ) + (b : ℂ) * Complex.I

/-- Mode-B Gaussian-dyadic complex Taylor coefficients `c₀, c₁, c₂, c₃ ∈ (1/64) ℤ[i]`
    exported by `tensor_graft_vortex_engine.py` from `hodge99`'s `s = √2` corner chart. -/
noncomputable def c0Graft : ℂ := cRat (-713 / 64) (-1723 / 64)
noncomputable def c1Graft : ℂ := cRat (-357 / 64) (-861 / 64)
noncomputable def c2Graft : ℂ := cRat (-89 / 64) (-215 / 64)
noncomputable def c3Graft : ℂ := cRat (-15 / 64) (-9 / 16)

/-- Exported degree-3 complex-Taylor grafted segment polynomial `Pgraft(z)`. -/
noncomputable def Pgraft (z : ℂ) : ℂ :=
  c0Graft + c1Graft * z + c2Graft * z ^ 2 + c3Graft * z ^ 3

/-- Exact first derivative `Pgraft'(z)`. -/
noncomputable def dPgraft (z : ℂ) : ℂ :=
  c1Graft + 2 * c2Graft * z + 3 * c3Graft * z ^ 2

/-- Exact second derivative `Pgraft''(z)`. -/
noncomputable def d2Pgraft (z : ℂ) : ℂ :=
  2 * c2Graft + 6 * c3Graft * z

/-- **Theorem 1C (Exact Overlap Disk Gluing Identity for Exported `Pgraft`):**
    For any two disk centers `z_a, z_b ∈ ℂ` and any point `z` in their overlap,
    recentering `Pgraft` from `z_a` by `h = z_b - z_a` agrees identically at `u = z - z_b`. -/
theorem Pgraft_overlap_agreement_exact (za zb z : ℂ) :
    Pgraft z = evalDeg3 (recenterDeg3 c0Graft c1Graft c2Graft c3Graft za) (z - za) ∧
    evalDeg3 (recenterDeg3 c0Graft c1Graft c2Graft c3Graft za) ((z - zb) + (zb - za)) =
      evalDeg3 (recenterDeg3 c0Graft c1Graft c2Graft c3Graft zb) (z - zb) := by
  constructor
  · unfold Pgraft evalDeg3 recenterDeg3; ring
  · unfold evalDeg3 recenterDeg3; ring

/-- 2-parameter quadratic exponential denominator `D_{β,γ}(w) = 1 + β w + γ w²`. -/
def denomBG {K : Type*} [Field K] (β γ w : K) : K := 1 + β * w + γ * w ^ 2

/-- Derivative `D'_{β,γ}(w) = β + 2 γ w`. -/
def dDenomBG {K : Type*} [Field K] (β γ w : K) : K := β + 2 * γ * w

/-- 2-parameter broken-symmetry sigmoid `f_{β,γ}(w) = 1 + 4 / (1 + β w + γ w²)`. -/
def sigBG {K : Type*} [Field K] (β γ w : K) : K := 1 + 4 / denomBG β γ w

/-- Exact `z`-derivative `-w · d/dw f_{β,γ}(w) = 4 w (β + 2 γ w) / (1 + β w + γ w²)²`. -/
def dSigBG {K : Type*} [Field K] (β γ w : K) : K :=
  4 * w * dDenomBG β γ w / denomBG β γ w ^ 2

/-- Cleared-denominator entire intersection function `g_{β,γ}(P, w) = (P - 1)(β w + γ w²) + (P - 5)`. -/
def interEntireBG {K : Type*} [Field K] (β γ P w : K) : K :=
  (P - 1) * (β * w + γ * w ^ 2) + (P - 5)

/-- Exact `z`-derivative `dg_{β,γ} = D_{β,γ} · dP - (P - 1) · w · D'_{β,γ}`. -/
def dInterEntireBG {K : Type*} [Field K] (β γ P dP w : K) : K :=
  denomBG β γ w * dP - (P - 1) * (w * dDenomBG β γ w)

/-- **Theorem 2A (Universal 2-Parameter Generalized Darboux Bridge over ANY Field `K`):**
    Inlined self-contained proof matching `hodge65.lean`. -/
theorem generalized2_darboux_bridge {K : Type*} [Field K]
    (β γ P dP w : K) (hD : denomBG β γ w ≠ 0) :
    (P = sigBG β γ w ↔ interEntireBG β γ P w = 0) ∧
    dInterEntireBG β γ P dP w =
      denomBG β γ w * (dP - dSigBG β γ w) -
        (w * dDenomBG β γ w / denomBG β γ w) * interEntireBG β γ P w ∧
    (interEntireBG β γ P w = 0 → dInterEntireBG β γ P dP w = denomBG β γ w * (dP - dSigBG β γ w)) := by
  have h1 : P = sigBG β γ w ↔ interEntireBG β γ P w = 0 := by
    set D : K := denomBG β γ w
    have hsub : β * w + γ * w ^ 2 = D - 1 := by dsimp only [D, denomBG]; ring
    unfold sigBG interEntireBG
    change P = 1 + 4 / D ↔ (P - 1) * (β * w + γ * w ^ 2) + (P - 5) = 0
    rw [hsub]
    constructor
    · intro hP
      rw [hP]
      have hmul : (1 + 4 / D - 1) * (D - 1) + (1 + 4 / D - 5) = (4 / D) * D - 4 := by ring
      rw [hmul, div_mul_cancel₀ 4 hD, sub_self]
    · intro hg
      have hmul : (P - 1) * D = 4 := by linear_combination hg
      have hdiv : P - 1 = 4 / D := (eq_div_iff hD).mpr hmul
      linear_combination hdiv
  have h2 : dInterEntireBG β γ P dP w =
      denomBG β γ w * (dP - dSigBG β γ w) -
        (w * dDenomBG β γ w / denomBG β γ w) * interEntireBG β γ P w := by
    set D : K := denomBG β γ w
    set D' : K := dDenomBG β γ w
    have hsub : β * w + γ * w ^ 2 = D - 1 := by dsimp only [D, denomBG]; ring
    unfold dInterEntireBG dSigBG interEntireBG
    change D * dP - (P - 1) * (w * D') =
      D * (dP - 4 * w * D' / D ^ 2) - (w * D' / D) * ((P - 1) * (β * w + γ * w ^ 2) + (P - 5))
    rw [hsub]
    have hD2 : D ^ 2 ≠ 0 := pow_ne_zero 2 hD
    have hc1 : D * (4 * w * D' / D ^ 2) * D = 4 * w * D' := by
      have : D * (4 * w * D' / D ^ 2) * D = (4 * w * D' / D ^ 2) * D ^ 2 := by ring
      rw [this, div_mul_cancel₀ _ hD2]
    have hc2 : (w * D' / D) * ((P - 1) * (D - 1) + (P - 5)) * D =
        (w * D') * ((P - 1) * (D - 1) + (P - 5)) := by
      have : (w * D' / D) * ((P - 1) * (D - 1) + (P - 5)) * D =
          ((w * D') / D * D) * ((P - 1) * (D - 1) + (P - 5)) := by ring
      rw [this, div_mul_cancel₀ _ hD]
    apply mul_right_cancel₀ hD
    have hrhs : (D * (dP - 4 * w * D' / D ^ 2) - (w * D' / D) * ((P - 1) * (D - 1) + (P - 5))) * D =
        D * dP * D - D * (4 * w * D' / D ^ 2) * D - (w * D' / D) * ((P - 1) * (D - 1) + (P - 5)) * D := by ring
    rw [hrhs, hc1, hc2]
    ring
  refine ⟨h1, h2, fun hg => ?_⟩
  rw [h2, hg, mul_zero, sub_zero]

/-- **Theorem 2B (Darboux Bridge Specialized to Exported Complex-Taylor `Pgraft(z)`):**
    For any `(β, γ)` and `z ∈ ℂ` away from vortex poles (`D_{β,γ}(e^(-z)) ≠ 0`),
    `Pgraft z = sigBG β γ (e^(-z))` iff `interEntireBG β γ (Pgraft z) (e^(-z)) = 0`,
    with exact root-slope factorization `dg = D_{β,γ}(e^(-z)) · (dPgraft z - dSigBG β γ (e^(-z)))`. -/
theorem Pgraft_darboux_bridge (β γ z : ℂ) (hD : denomBG β γ (Complex.exp (-z)) ≠ 0) :
    (Pgraft z = sigBG β γ (Complex.exp (-z)) ↔
      interEntireBG β γ (Pgraft z) (Complex.exp (-z)) = 0) ∧
    (interEntireBG β γ (Pgraft z) (Complex.exp (-z)) = 0 →
      dInterEntireBG β γ (Pgraft z) (dPgraft z) (Complex.exp (-z)) =
        denomBG β γ (Complex.exp (-z)) * (dPgraft z - dSigBG β γ (Complex.exp (-z)))) := by
  have h := generalized2_darboux_bridge β γ (Pgraft z) (dPgraft z) (Complex.exp (-z)) hD
  exact ⟨h.1, h.2.2⟩

/-- **Theorem 2C (Universal Complex Vortex Pole-Shift Factorization for `(β, γ)`):**
    Around any complex vortex pole `p_*` (`D_{β,γ}(e^(-p_*)) = 0`), setting `u = -(z - p_*)`
    factors `D_{β,γ}(e^(-z)) = w_* (e^u - 1)(β + γ w_* (e^u + 1))`. -/
theorem complex_pole_shift_exact (β γ z p_star : ℂ)
    (hpole : denomBG β γ (Complex.exp (-p_star)) = 0) :
    let w_star := Complex.exp (-p_star)
    let u := -(z - p_star)
    Complex.exp (-z) = w_star * Complex.exp u ∧
    denomBG β γ (Complex.exp (-z)) =
      w_star * (Complex.exp u - 1) * (β + γ * w_star * (Complex.exp u + 1)) := by
  intro w_star u
  have h1 : Complex.exp (-z) = w_star * Complex.exp u := by
    dsimp only [w_star, u]
    rw [← Complex.exp_add]
    congr 1; ring
  refine ⟨h1, ?_⟩
  unfold denomBG at hpole ⊢
  rw [h1]
  have hid :
      1 + β * (w_star * Complex.exp u) + γ * (w_star * Complex.exp u) ^ 2 -
        w_star * (Complex.exp u - 1) * (β + γ * w_star * (Complex.exp u + 1)) =
      1 + β * w_star + γ * w_star ^ 2 := by ring
  linear_combination hid + hpole

/-- Cleared entire cubic numerator for the dual **Polynomial Vortical Sigmoid**
    `P(f_{β,γ}(w)) = τ_0` (`P(ζ) = c₀ + c₁ ζ + c₂ ζ² + c₃ ζ³`, `f = 1 + 4/D = (D + 4)/D`). -/
def polyVorticalEntire {K : Type*} [CommRing K] (c0 c1 c2 c3 tau0 D : K) : K :=
  (c0 - tau0) * D ^ 3 + c1 * (D + 4) * D ^ 2 + c2 * (D + 4) ^ 2 * D + c3 * (D + 4) ^ 3

/-- **Theorem 2D (Dual Bridge & Automatic Pole Avoidance for Polynomial Vortical Sigmoid):**
    Over ANY field `K` (`(64 : K) ≠ 0`, `c₃ ≠ 0`):
      1. At any vortex pole `D = 0`, `polyVorticalEntire c₀ c₁ c₂ c₃ τ₀ 0 = 64 c₃ ≠ 0`, so
         NO zero of the cleared entire composition can ever hit a pole `D_{β,γ}(w) = 0`;
      2. Consequently, without needing an a priori `D ≠ 0` hypothesis on cleared roots,
         `polyVorticalEntire c₀ c₁ c₂ c₃ τ₀ (denomBG β γ w) = 0 ↔
          (denomBG β γ w ≠ 0 ∧ evalDeg3 (c₀, c₁, c₂, c₃) (sigBG β γ w) = τ₀)`. -/
theorem polynomial_vortical_sigmoid_bridge {K : Type*} [Field K]
    (β γ c0 c1 c2 c3 tau0 w : K) (h64 : (64 : K) ≠ 0) (hc3 : c3 ≠ 0) :
    polyVorticalEntire c0 c1 c2 c3 tau0 0 = 64 * c3 ∧
    (polyVorticalEntire c0 c1 c2 c3 tau0 (denomBG β γ w) = 0 ↔
      denomBG β γ w ≠ 0 ∧ evalDeg3 (c0, c1, c2, c3) (sigBG β γ w) = tau0) := by
  have h0 : polyVorticalEntire c0 c1 c2 c3 tau0 0 = 64 * c3 := by
    unfold polyVorticalEntire; ring
  refine ⟨h0, ?_⟩
  set D : K := denomBG β γ w
  constructor
  · intro hG
    have hD : D ≠ 0 := by
      intro hDz
      rw [hDz, h0] at hG
      exact mul_ne_zero h64 hc3 hG
    refine ⟨hD, ?_⟩
    unfold evalDeg3 sigBG
    change c0 + c1 * (1 + 4 / D) + c2 * (1 + 4 / D) ^ 2 + c3 * (1 + 4 / D) ^ 3 = tau0
    have hD3 : D ^ 3 ≠ 0 := pow_ne_zero 3 hD
    apply mul_right_cancel₀ hD3
    have hsum : 1 + 4 / D = (D + 4) / D := by
      rw [add_div, div_self hD]
    rw [hsum]
    have hexp :
        (c0 + c1 * ((D + 4) / D) + c2 * ((D + 4) / D) ^ 2 + c3 * ((D + 4) / D) ^ 3) * D ^ 3 =
          polyVorticalEntire c0 c1 c2 c3 tau0 D + tau0 * D ^ 3 := by
      unfold polyVorticalEntire
      field_simp [hD]
      ring
    rw [hexp, hG, zero_add]
  · rintro ⟨hD, hev⟩
    unfold evalDeg3 sigBG at hev
    change c0 + c1 * (1 + 4 / D) + c2 * (1 + 4 / D) ^ 2 + c3 * (1 + 4 / D) ^ 3 = tau0 at hev
    have hsum : 1 + 4 / D = (D + 4) / D := by
      rw [add_div, div_self hD]
    rw [hsum] at hev
    have hexp :
        polyVorticalEntire c0 c1 c2 c3 tau0 D =
          (c0 + c1 * ((D + 4) / D) + c2 * ((D + 4) / D) ^ 2 + c3 * ((D + 4) / D) ^ 3 - tau0) * D ^ 3 := by
      unfold polyVorticalEntire
      field_simp [hD]
      ring
    rw [hexp, hev, sub_self, zero_mul]

/-- Strictly interior integer lattice points of the 3D Horikawa `X₁₀ ⊂ ℙ(1,1,2,5)`
    meromorphic sigmoid Newton simplex `Δ₁₀ = conv{(0,0,0), (10,0,0), (0,5,0), (0,0,2)}`. -/
def horikawaDelta10Interior : Finset (ℕ × ℕ × ℕ) :=
  ((Finset.Icc 0 10) ×ˢ (Finset.Icc 0 5) ×ˢ (Finset.Icc 0 2)).filter
    fun m => 1 ≤ m.1 ∧ 1 ≤ m.2.1 ∧ 1 ≤ m.2.2 ∧ m.1 + 2 * m.2.1 + 5 * m.2.2 < 10

/-- Strictly interior integer lattice points of the quartic K3 Newton simplex `Δ₄`. -/
def quarticK3Delta4Interior : Finset (ℕ × ℕ × ℕ) :=
  ((Finset.Icc 0 4) ×ˢ (Finset.Icc 0 4) ×ˢ (Finset.Icc 0 4)).filter
    fun m => 1 ≤ m.1 ∧ 1 ≤ m.2.1 ∧ 1 ≤ m.2.2 ∧ m.1 + m.2.1 + m.2.2 < 4

/-- **Theorem 2E (Exact Khovanskii–Batyrev Interior Lattice Enumeration for `p_g = 2` vs `p_g = 1`):**
    The 3D meromorphic sigmoid polar surface Newton simplex `Δ₁₀` has exact interior
    lattice point set `{(1,1,1), (2,1,1)}` of cardinality `2` (`p_g = 2`), whereas `Δ₄`
    has exact interior lattice point set `{(1,1,1)}` of cardinality `1` (`p_g = 1`). -/
theorem horikawa_pg2_newton_interior_card :
    horikawaDelta10Interior = {(1, 1, 1), (2, 1, 1)} ∧
    horikawaDelta10Interior.card = 2 ∧
    quarticK3Delta4Interior = {(1, 1, 1)} ∧
    quarticK3Delta4Interior.card = 1 := by
  decide

end UniversalBridgesAndPgraft

/-! ============================================================================
    SECTION 3 — RIGOROUS COMPLEX INTERVAL / BANACH CONTRACTION CERTIFICATE
                FOR EXPORTED `Pgraft(z) = f_{1, 1/2}(z)` AT `z₀ ∈ (1/512) ℤ[i]`
    ============================================================================ -/

section SplitVortexGraftBanachCert

/-- Complex split-vortex sigmoid `f_{1, 1/2}(z) = 1 + 4 / (1 + e^(-z) + (1/2) e^(-2z))`. -/
noncomputable def fHalf (z : ℂ) : ℂ := sigBG 1 (1 / 2 : ℂ) (Complex.exp (-z))

/-- Exact complex derivative `f'_{1, 1/2}(z)`. -/
noncomputable def dfHalf (z : ℂ) : ℂ := dSigBG 1 (1 / 2 : ℂ) (Complex.exp (-z))

/-- Cleared entire intersection function `gGraft(z) = interEntireBG 1 (1/2) (Pgraft z) (e^(-z))`. -/
noncomputable def gGraft (z : ℂ) : ℂ :=
  interEntireBG 1 (1 / 2 : ℂ) (Pgraft z) (Complex.exp (-z))

/-- Exact first derivative `dgGraft(z)`. -/
noncomputable def dgGraft (z : ℂ) : ℂ :=
  dInterEntireBG 1 (1 / 2 : ℂ) (Pgraft z) (dPgraft z) (Complex.exp (-z))

/-- Exact second derivative `d2gGraft(z)`. -/
noncomputable def d2gGraft (z : ℂ) : ℂ :=
  denomBG 1 (1 / 2 : ℂ) (Complex.exp (-z)) * d2Pgraft z -
    2 * (Complex.exp (-z) + Complex.exp (-z) ^ 2) * dPgraft z +
    (Pgraft z - 1) * (Complex.exp (-z) + 2 * Complex.exp (-z) ^ 2)

/-- Upper split vortex pole `p_+ = -ln(2)/2 + (5π/4) i` where `e^(-p_+) = -1 + i`. -/
noncomputable def pPlus : ℂ := cRat (-(Real.log 2 / 2)) (5 * Real.pi / 4)

/-- Pure dyadic center `z0Graft = (-172 + 1940 i) / 512 = -43/128 + (485/128) i ∈ (1/512) ℤ[i]`
    exported by `tensor_graft_vortex_engine.py`. -/
noncomputable def z0Graft : ℂ := cRat (-43 / 128) (485 / 128)

/-- Preconditioner `AGraft ∈ (1/2048) ℤ[i]` exported by `tensor_graft_vortex_engine.py`. -/
noncomputable def AGraft : ℂ := cRat (9 / 2048) (-41 / 1024)

private noncomputable def u0HatGraft : ℂ := cRat (-851 / 80000) (1103 / 8000)
private noncomputable def expHatGraft : ℂ :=
  cRat (3010606776222649 / 3072000000000000) (41772850968409 / 307200000000000)
private noncomputable def wHatGraft : ℂ :=
  cRat (-3428335285906739 / 3072000000000000) (864292755512853 / 1024000000000000)

private lemma norm_cRat_le {a b c : ℝ} (hc : 0 ≤ c) (h : a ^ 2 + b ^ 2 ≤ c ^ 2) :
    ‖cRat a b‖ ≤ c := by
  rw [Complex.norm_def]
  refine Real.sqrt_le_iff.mpr ⟨hc, ?_⟩
  have hns : Complex.normSq (cRat a b) = a ^ 2 + b ^ 2 := by
    simp [cRat, Complex.normSq_apply]; ring
  linarith

private lemma le_norm_cRat {a b c : ℝ} (h : c ^ 2 ≤ a ^ 2 + b ^ 2) :
    c ≤ ‖cRat a b‖ := by
  rw [Complex.norm_def]
  have hns : Complex.normSq (cRat a b) = a ^ 2 + b ^ 2 := by
    simp [cRat, Complex.normSq_apply]; ring
  rw [hns]
  exact Real.le_sqrt_of_sq_le h

private lemma hasDerivAt_Pgraft (z : ℂ) : HasDerivAt Pgraft (dPgraft z) z := by
  have h0 : HasDerivAt (fun _ : ℂ => c0Graft) 0 z := hasDerivAt_const z c0Graft
  have h1 : HasDerivAt (fun t : ℂ => c1Graft * t) (c1Graft * 1) z :=
    (hasDerivAt_id' z).const_mul c1Graft
  have h2 : HasDerivAt (fun t : ℂ => c2Graft * t ^ 2) (c2Graft * ((2 : ℕ) * z ^ (2 - 1) * 1)) z :=
    ((hasDerivAt_id' z).pow 2).const_mul c2Graft
  have h3 : HasDerivAt (fun t : ℂ => c3Graft * t ^ 3) (c3Graft * ((3 : ℕ) * z ^ (3 - 1) * 1)) z :=
    ((hasDerivAt_id' z).pow 3).const_mul c3Graft
  refine (((h0.add h1).add h2).add h3).congr_deriv ?_
  unfold dPgraft
  simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one]
  ring

private lemma hasDerivAt_dPgraft (z : ℂ) : HasDerivAt dPgraft (d2Pgraft z) z := by
  have h1 : HasDerivAt (fun _ : ℂ => c1Graft) 0 z := hasDerivAt_const z c1Graft
  have h2 : HasDerivAt (fun t : ℂ => (2 * c2Graft) * t) ((2 * c2Graft) * 1) z :=
    (hasDerivAt_id' z).const_mul (2 * c2Graft)
  have h3 : HasDerivAt (fun t : ℂ => (3 * c3Graft) * t ^ 2)
      ((3 * c3Graft) * ((2 : ℕ) * z ^ (2 - 1) * 1)) z :=
    ((hasDerivAt_id' z).pow 2).const_mul (3 * c3Graft)
  have hfn : dPgraft = fun t : ℂ => c1Graft + (2 * c2Graft) * t + (3 * c3Graft) * t ^ 2 := by
    funext t; unfold dPgraft; ring
  rw [hfn]
  refine ((h1.add h2).add h3).congr_deriv ?_
  unfold d2Pgraft
  simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one]
  ring

private lemma hasDerivAt_gGraft (z : ℂ) : HasDerivAt gGraft (dgGraft z) z := by
  have hneg : HasDerivAt (fun t : ℂ => -t) (-1) z := (hasDerivAt_id' z).neg
  have hexp : HasDerivAt (fun t : ℂ => Complex.exp (-t)) (Complex.exp (-z) * -1) z :=
    (Complex.hasDerivAt_exp (-z)).comp z hneg
  have hexp2 : HasDerivAt (fun t : ℂ => Complex.exp (-t) * Complex.exp (-t))
      ((Complex.exp (-z) * -1) * Complex.exp (-z) + Complex.exp (-z) * (Complex.exp (-z) * -1)) z :=
    hexp.mul hexp
  have hquad : HasDerivAt (fun t : ℂ => 1 * Complex.exp (-t) + (1 / 2 : ℂ) * (Complex.exp (-t) * Complex.exp (-t)))
      (1 * (Complex.exp (-z) * -1) + (1 / 2 : ℂ) * ((Complex.exp (-z) * -1) * Complex.exp (-z) +
        Complex.exp (-z) * (Complex.exp (-z) * -1))) z :=
    (hexp.const_mul 1).add (hexp2.const_mul (1 / 2 : ℂ))
  have hmul := ((hasDerivAt_Pgraft z).sub_const 1).mul hquad
  have hadd := hmul.add ((hasDerivAt_Pgraft z).sub_const 5)
  have hfn : gGraft = fun t : ℂ =>
      (Pgraft t - 1) * (1 * Complex.exp (-t) + (1 / 2 : ℂ) * (Complex.exp (-t) * Complex.exp (-t))) +
        (Pgraft t - 5) := by
    funext t; unfold gGraft interEntireBG; ring
  rw [hfn]
  refine hadd.congr_deriv ?_
  unfold dgGraft dInterEntireBG denomBG dDenomBG; ring

private lemma hasDerivAt_dgGraft (z : ℂ) : HasDerivAt dgGraft (d2gGraft z) z := by
  have hneg : HasDerivAt (fun t : ℂ => -t) (-1) z := (hasDerivAt_id' z).neg
  have hexp : HasDerivAt (fun t : ℂ => Complex.exp (-t)) (Complex.exp (-z) * -1) z :=
    (Complex.hasDerivAt_exp (-z)).comp z hneg
  have hexp2 : HasDerivAt (fun t : ℂ => Complex.exp (-t) * Complex.exp (-t))
      ((Complex.exp (-z) * -1) * Complex.exp (-z) + Complex.exp (-z) * (Complex.exp (-z) * -1)) z :=
    hexp.mul hexp
  have hD : HasDerivAt (fun t : ℂ => 1 + Complex.exp (-t) + (1 / 2 : ℂ) * (Complex.exp (-t) * Complex.exp (-t)))
      (Complex.exp (-z) * -1 + (1 / 2 : ℂ) * ((Complex.exp (-z) * -1) * Complex.exp (-z) +
        Complex.exp (-z) * (Complex.exp (-z) * -1))) z :=
    (hexp.const_add 1).add (hexp2.const_mul (1 / 2 : ℂ))
  have hwD : HasDerivAt (fun t : ℂ => Complex.exp (-t) + Complex.exp (-t) * Complex.exp (-t))
      (Complex.exp (-z) * -1 + ((Complex.exp (-z) * -1) * Complex.exp (-z) +
        Complex.exp (-z) * (Complex.exp (-z) * -1))) z :=
    hexp.add hexp2
  have h1 := hD.mul (hasDerivAt_dPgraft z)
  have h2 := ((hasDerivAt_Pgraft z).sub_const 1).mul hwD
  have hfn : dgGraft = fun t : ℂ =>
      (1 + Complex.exp (-t) + (1 / 2 : ℂ) * (Complex.exp (-t) * Complex.exp (-t))) * dPgraft t -
        (Pgraft t - 1) * (Complex.exp (-t) + Complex.exp (-t) * Complex.exp (-t)) := by
    funext t; unfold dgGraft dInterEntireBG denomBG dDenomBG; ring
  rw [hfn]
  refine (h1.sub h2).congr_deriv ?_
  unfold d2gGraft denomBG; ring

/-- Complex Mean-Value Inequality on `Metric.closedBall z0 r`. -/
private lemma complex_mvt_closedBall {f f' : ℂ → ℂ} {z0 x y : ℂ} {r C : ℝ}
    (hf : ∀ w : ℂ, HasDerivAt f (f' w) w)
    (hbound : ∀ w ∈ Metric.closedBall z0 r, ‖f' w‖ ≤ C)
    (hx : x ∈ Metric.closedBall z0 r) (hy : y ∈ Metric.closedBall z0 r) :
    ‖f y - f x‖ ≤ C * ‖y - x‖ := by
  let γ : ℝ → ℂ := fun t => x + t • (y - x)
  have hγ_mem : ∀ t ∈ Set.Icc (0 : ℝ) 1, γ t ∈ Metric.closedBall z0 r := by
    intro t ht
    rw [Metric.mem_closedBall, dist_eq_norm] at hx hy ⊢
    have hcomb : γ t - z0 = (1 - t) • (x - z0) + t • (y - z0) := by
      dsimp only [γ]; rw [Complex.real_smul, Complex.real_smul, Complex.real_smul]; push_cast; ring
    rw [hcomb]
    have ht0 : 0 ≤ t := ht.1
    have ht1 : 0 ≤ 1 - t := by linarith [ht.2]
    calc ‖(1 - t) • (x - z0) + t • (y - z0)‖
        ≤ ‖(1 - t) • (x - z0)‖ + ‖t • (y - z0)‖ := norm_add_le _ _
      _ = (1 - t) * ‖x - z0‖ + t * ‖y - z0‖ := by
          rw [norm_smul, norm_smul, Real.norm_of_nonneg ht1, Real.norm_of_nonneg ht0]
      _ ≤ (1 - t) * r + t * r := by nlinarith
      _ = r := by ring
  have hγ_deriv : ∀ t : ℝ, HasDerivAt γ (y - x) t := fun t => by
    have h1 : HasDerivAt (fun s : ℝ => x + s • (y - x)) ((1 : ℝ) • (y - x)) t :=
      ((hasDerivAt_id t).smul_const (y - x)).const_add x
    rwa [one_smul] at h1
  have hcomp : ∀ t : ℝ, HasDerivAt (f ∘ γ) ((y - x) * f' (γ t)) t := fun t => by
    simpa [smul_eq_mul] using (hf (γ t)).scomp t (hγ_deriv t)
  have hmv := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun t _ => (hcomp t).hasDerivWithinAt)
    (fun t ht => by
      rw [norm_mul, mul_comm]
      exact mul_le_mul_of_nonneg_right (hbound (γ t) (hγ_mem t ht)) (norm_nonneg _))
    (convex_Icc (0 : ℝ) 1)
    (by simp : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1)
    (by simp : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1)
  have h0 : (f ∘ γ) 0 = f x := by simp [γ]
  have h1 : (f ∘ γ) 1 = f y := by simp [γ]
  rw [h0, h1] at hmv
  simpa using hmv

/-- Generic Complete-Metric-Space Banach Contraction on `Metric.closedBall x0 r`
    (instantiated at `E = ℂ` in Section 3 and `E = ℂ × ℂ` in Section 4). -/
theorem banach_closedBall_metric {E : Type*} [NormedAddCommGroup E] [CompleteSpace E]
    {T : E → E} {x0 : E} {r K : ℝ}
    (hr : 0 ≤ r) (hK0 : 0 ≤ K) (hK1 : K < 1)
    (hLip : ∀ x ∈ Metric.closedBall x0 r, ∀ y ∈ Metric.closedBall x0 r, ‖T y - T x‖ ≤ K * ‖y - x‖)
    (h0 : ‖T x0 - x0‖ ≤ (1 - K) * r) :
    ∃! z : E, z ∈ Metric.closedBall x0 r ∧ T z = z := by
  have hx0_mem : x0 ∈ Metric.closedBall x0 r := Metric.mem_closedBall_self hr
  have hmaps : ∀ z ∈ Metric.closedBall x0 r, T z ∈ Metric.closedBall x0 r := by
    intro z hz
    rw [Metric.mem_closedBall, dist_eq_norm] at hz ⊢
    have h1 := hLip x0 hx0_mem z (by simpa [Metric.mem_closedBall, dist_eq_norm] using hz)
    have htri : ‖T z - x0‖ ≤ ‖T z - T x0‖ + ‖T x0 - x0‖ := by
      simpa [sub_add_sub_cancel] using norm_add_le (T z - T x0) (T x0 - x0)
    nlinarith
  let seq : ℕ → E := fun n => T^[n] x0
  have hseq_mem : ∀ n : ℕ, seq n ∈ Metric.closedBall x0 r := by
    intro n
    induction n with
    | zero => exact hx0_mem
    | succ k ih => simpa [seq, Function.iterate_succ_apply'] using hmaps (seq k) ih
  have hstep : ∀ n : ℕ, dist (seq n) (seq (n + 1)) ≤ ‖T x0 - x0‖ * K ^ n := by
    intro n
    induction n with
    | zero =>
        simp only [seq, Function.iterate_zero, id_eq, pow_zero, mul_one,
          dist_eq_norm, norm_sub_rev]
        exact le_rfl
    | succ k ih =>
        have heq1 : seq (k + 1) = T (seq k) := Function.iterate_succ_apply' T k x0
        have heq2 : seq (k + 2) = T (seq (k + 1)) := Function.iterate_succ_apply' T (k + 1) x0
        have hl := hLip (seq k) (hseq_mem k) (seq (k + 1)) (hseq_mem (k + 1))
        rw [dist_eq_norm, norm_sub_rev] at ih ⊢
        calc ‖seq (k + 2) - seq (k + 1)‖
            = ‖T (seq (k + 1)) - T (seq k)‖ := by rw [heq2, heq1]
          _ ≤ K * ‖seq (k + 1) - seq k‖ := hl
          _ ≤ K * (‖T x0 - x0‖ * K ^ k) := mul_le_mul_of_nonneg_left ih hK0
          _ = ‖T x0 - x0‖ * K ^ (k + 1) := by rw [pow_succ]; ring
  have hcauchy : CauchySeq seq := cauchySeq_of_le_geometric K ‖T x0 - x0‖ hK1 hstep
  obtain ⟨z_star, hz_lim⟩ := cauchySeq_tendsto_of_complete hcauchy
  have hz_mem : z_star ∈ Metric.closedBall x0 r :=
    Metric.isClosed_closedBall.mem_of_tendsto hz_lim (Filter.Eventually.of_forall hseq_mem)
  have hT_lim : Tendsto (fun n => T (seq n)) atTop (nhds (T z_star)) := by
    rw [Metric.tendsto_nhds] at hz_lim ⊢
    intro ε hε
    by_cases hKz : K = 0
    · filter_upwards [hz_lim 1 zero_lt_one] with n _
      rw [dist_eq_norm]
      have hl := hLip z_star hz_mem (seq n) (hseq_mem n)
      rw [hKz, zero_mul] at hl
      linarith
    · have hKpos : 0 < K := lt_of_le_of_ne hK0 (Ne.symm hKz)
      filter_upwards [hz_lim (ε / K) (div_pos hε hKpos)] with n hn
      rw [dist_eq_norm] at hn ⊢
      have hl := hLip z_star hz_mem (seq n) (hseq_mem n)
      have hmul : K * ‖seq n - z_star‖ < K * (ε / K) := mul_lt_mul_of_pos_left hn hKpos
      rw [mul_div_cancel₀ ε hKz] at hmul
      linarith
  have hshift_lim : Tendsto (fun n => T (seq n)) atTop (nhds z_star) := by
    have h1 := (tendsto_add_atTop_iff_nat 1).mpr hz_lim
    refine h1.congr fun n => ?_
    exact Function.iterate_succ_apply' T n x0
  have hTz : T z_star = z_star := tendsto_nhds_unique hT_lim hshift_lim
  refine ⟨z_star, ⟨hz_mem, hTz⟩, ?_⟩
  rintro y ⟨hy_mem, hTy⟩
  have hle : ‖y - z_star‖ ≤ K * ‖y - z_star‖ := by
    have hl := hLip z_star hz_mem y hy_mem
    rwa [hTy, hTz] at hl
  have hzero : ‖y - z_star‖ = 0 := by nlinarith [norm_nonneg (y - z_star)]
  exact sub_eq_zero.mp (norm_eq_zero.mp hzero)

/-- **Exact Gaussian Split-Vortex Euler Pole-Shift at `(β, γ) = (1, 1/2)`:**
    At `p_+ = -ln(2)/2 + (5π/4) i`, `e^(-p_+) = -1 + i` identically. -/
theorem exp_neg_eq_split_vortex_shift (w : ℂ) :
    Complex.exp (-w) = (-1 + Complex.I) * Complex.exp (-(w - pPlus)) ∧
    denomBG 1 (1 / 2 : ℂ) (Complex.exp (-w)) =
      (-1 - Complex.I) * (-(w - pPlus)) +
      (-1 + Complex.I) * (Complex.exp (-(w - pPlus)) - (1 + (-(w - pPlus)))) -
      Complex.I * (Complex.exp (2 * (-(w - pPlus))) - (1 + 2 * (-(w - pPlus)))) := by
  have hexp_p : Complex.exp (-pPlus) = -1 + Complex.I := by
    have hsplit : -pPlus = ((Real.log 2 / 2 : ℝ) : ℂ) + ((-(5 * Real.pi / 4) : ℝ) : ℂ) * Complex.I := by
      unfold pPlus; apply Complex.ext
      · simp [cRat]
      · simp [cRat]; ring
    rw [hsplit, Complex.exp_add, ← Complex.ofReal_exp, Complex.exp_mul_I,
        ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    have hsq : Real.exp (Real.log 2 / 2) * Real.exp (Real.log 2 / 2) = 2 := by
      rw [← Real.exp_add, show Real.log 2 / 2 + Real.log 2 / 2 = Real.log 2 by ring,
          Real.exp_log (by norm_num : (0 : ℝ) < 2)]
    have hrt : Real.exp (Real.log 2 / 2) = Real.sqrt 2 := by
      rw [← Real.sqrt_mul_self (Real.exp_pos _).le, hsq]
    have hcos : Real.cos (-(5 * Real.pi / 4)) = -(Real.sqrt 2 / 2) := by
      rw [Real.cos_neg, show (5 * Real.pi / 4 : ℝ) = Real.pi / 4 + Real.pi by ring,
          Real.cos_add_pi, Real.cos_pi_div_four]
    have hsin : Real.sin (-(5 * Real.pi / 4)) = Real.sqrt 2 / 2 := by
      rw [Real.sin_neg, show (5 * Real.pi / 4 : ℝ) = Real.pi / 4 + Real.pi by ring,
          Real.sin_add_pi, Real.sin_pi_div_four, neg_neg]
    rw [hrt, hcos, hsin]
    have hs2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)
    apply Complex.ext
    · simp; nlinarith
    · simp; nlinarith
  have h1 : Complex.exp (-w) = (-1 + Complex.I) * Complex.exp (-(w - pPlus)) := by
    have harg : -w = -pPlus + -(w - pPlus) := by ring
    rw [harg, Complex.exp_add, hexp_p]
  refine ⟨h1, ?_⟩
  set u : ℂ := -(w - pPlus)
  have he2 : Complex.exp u ^ 2 = Complex.exp (2 * u) := by
    rw [pow_two, ← Complex.exp_add, two_mul]
  unfold denomBG
  rw [h1, mul_pow, he2]
  have hgi : (-1 + Complex.I) ^ 2 = -2 * Complex.I := by
    ring_nf; rw [Complex.I_sq]; ring
  rw [hgi]
  ring

private lemma pi_approx : |Real.pi - (62831 / 20000 : ℝ)| ≤ (1 / 20000 : ℝ) := by
  have hlo : (31415 / 10000 : ℝ) < Real.pi := by linarith [Real.pi_gt_d4]
  have hhi : Real.pi < (31416 / 10000 : ℝ) := by linarith [Real.pi_lt_d4]
  exact abs_le.mpr ⟨by linarith, by linarith⟩

private lemma log2_half_approx : |Real.log 2 / 2 - (69315 / 200000 : ℝ)| ≤ (1 / 200000 : ℝ) := by
  have hlo : (0.6931471803 : ℝ) < Real.log 2 := Real.log_two_gt_d9
  have hhi : Real.log 2 < (0.6931471808 : ℝ) := Real.log_two_lt_d9
  exact abs_le.mpr ⟨by linarith, by linarith⟩

private lemma u0_shift_approx :
    ‖(-(z0Graft - pPlus)) - u0HatGraft‖ ≤ (27 / 400000 : ℝ) := by
  have hdiff : (-(z0Graft - pPlus)) - u0HatGraft =
      ((-(Real.log 2 / 2 - 69315 / 200000) : ℝ) : ℂ) +
      ((5 / 4 * (Real.pi - 62831 / 20000) : ℝ) : ℂ) * Complex.I := by
    unfold z0Graft pPlus u0HatGraft
    apply Complex.ext <;> simp [cRat] <;> ring
  rw [hdiff]
  have hre : ‖((-(Real.log 2 / 2 - 69315 / 200000) : ℝ) : ℂ)‖ ≤ (1 / 200000 : ℝ) := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_neg]; exact log2_half_approx
  have him : ‖((5 / 4 * (Real.pi - 62831 / 20000) : ℝ) : ℂ) * Complex.I‖ ≤ (5 / 4 : ℝ) * (1 / 20000 : ℝ) := by
    rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_mul,
        abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 5 / 4)]
    linarith [pi_approx]
  have htri := norm_add_le (((-(Real.log 2 / 2 - 69315 / 200000) : ℝ) : ℂ))
    (((5 / 4 * (Real.pi - 62831 / 20000) : ℝ) : ℂ) * Complex.I)
  linarith

private lemma exp_z0Graft_approx :
    ‖Complex.exp (-z0Graft) - wHatGraft‖ ≤ (1 / 4000 : ℝ) := by
  rw [(exp_neg_eq_split_vortex_shift z0Graft).1]
  set u0 : ℂ := -(z0Graft - pPlus)
  set δ : ℂ := u0 - u0HatGraft
  have hδ : ‖δ‖ ≤ (27 / 400000 : ℝ) := u0_shift_approx
  have huHat_ub : ‖u0HatGraft‖ ≤ (7 / 50 : ℝ) := by
    unfold u0HatGraft; exact norm_cRat_le (by norm_num) (by norm_num)
  have hb4 := Complex.exp_bound (huHat_ub.trans (by norm_num)) (show 0 < 4 by norm_num)
  have hp2 : u0HatGraft ^ 2 = cRat (-120936699 / 6400000000) (-938653 / 320000000) := by
    rw [pow_two]; unfold u0HatGraft; apply Complex.ext <;> simp [cRat] <;> norm_num
  have hp3 : u0HatGraft ^ 3 = cRat (309983982649 / 512000000000000) (-131795591591 / 51200000000000) := by
    rw [pow_succ, hp2]; unfold u0HatGraft; apply Complex.ext <;> simp [cRat] <;> norm_num
  have hsum : (∑ m ∈ Finset.range 4, u0HatGraft ^ m / (m.factorial : ℂ)) = expHatGraft := by
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add, pow_zero, pow_one, hp2, hp3]
    unfold u0HatGraft expHatGraft
    apply Complex.ext <;> simp [cRat, Nat.factorial] <;> norm_num
  rw [hsum] at hb4
  norm_num [Nat.factorial] at hb4
  have hexpHat_err : ‖Complex.exp u0HatGraft - expHatGraft‖ ≤ (1 / 49000 : ℝ) := by
    have hpow : ‖u0HatGraft‖ ^ 4 ≤ (7 / 50 : ℝ) ^ 4 := by gcongr
    have h1 := hb4.trans (mul_le_mul_of_nonneg_right hpow (by norm_num))
    linarith [show (7 / 50 : ℝ) ^ 4 * (5 / 96 : ℝ) ≤ 1 / 49000 by norm_num]
  have hexpHat_norm : ‖expHatGraft‖ ≤ (1 : ℝ) := by
    unfold expHatGraft; exact norm_cRat_le (by norm_num) (by norm_num)
  have hexp_uHat_ub : ‖Complex.exp u0HatGraft‖ ≤ (21 / 20 : ℝ) := by
    have htri : ‖Complex.exp u0HatGraft‖ ≤ ‖expHatGraft‖ + ‖Complex.exp u0HatGraft - expHatGraft‖ := by
      simpa [add_sub_cancel] using norm_add_le expHatGraft (Complex.exp u0HatGraft - expHatGraft)
    linarith
  have hb1 := Complex.exp_bound (hδ.trans (by norm_num)) (show 0 < 1 by norm_num)
  have hs1 : (∑ m ∈ Finset.range 1, δ ^ m / (m.factorial : ℂ)) = 1 := by
    simp [Nat.factorial]
  rw [hs1] at hb1
  norm_num [Nat.factorial] at hb1
  have hδ_exp : ‖Complex.exp δ - 1‖ ≤ (27 / 200000 : ℝ) := by
    have h1 := hb1.trans (mul_le_mul_of_nonneg_right hδ (by norm_num))
    linarith
  have hu0_split : Complex.exp u0 - expHatGraft =
      Complex.exp u0HatGraft * (Complex.exp δ - 1) + (Complex.exp u0HatGraft - expHatGraft) := by
    have hu : u0 = u0HatGraft + δ := by dsimp only [δ]; ring
    rw [hu, Complex.exp_add]; ring
  have hu0_err : ‖Complex.exp u0 - expHatGraft‖ ≤ (1 / 6000 : ℝ) := by
    rw [hu0_split]
    have hmul : ‖Complex.exp u0HatGraft * (Complex.exp δ - 1)‖ ≤ (21 / 20 : ℝ) * (27 / 200000 : ℝ) := by
      rw [norm_mul]; exact mul_le_mul hexp_uHat_ub hδ_exp (norm_nonneg _) (by norm_num)
    have htri := norm_add_le (Complex.exp u0HatGraft * (Complex.exp δ - 1)) (Complex.exp u0HatGraft - expHatGraft)
    linarith
  have hw_fac : wHatGraft = (-1 + Complex.I) * expHatGraft := by
    unfold wHatGraft expHatGraft; apply Complex.ext <;> simp [cRat] <;> norm_num
  rw [hw_fac, ← mul_sub, norm_mul]
  have hgi : ‖(-1 : ℂ) + Complex.I‖ ≤ (71 / 50 : ℝ) := by
    have : (-1 : ℂ) + Complex.I = cRat (-1) 1 := by simp [cRat]
    rw [this]; exact norm_cRat_le (by norm_num) (by norm_num)
  have hmul := mul_le_mul hgi hu0_err (norm_nonneg _) (by norm_num)
  linarith

/-- Uniform pole avoidance & exponential bounds across `closedBall z0Graft (1 / 256)`. -/
private lemma ball_exp_bounds_graft (w : ℂ) (hw : w ∈ Metric.closedBall z0Graft (1 / 256 : ℝ)) :
    (9 / 100 : ℝ) < ‖denomBG 1 (1 / 2 : ℂ) (Complex.exp (-w))‖ ∧
    ‖denomBG 1 (1 / 2 : ℂ) (Complex.exp (-w))‖ ≤ (31 / 100 : ℝ) ∧
    ‖Complex.exp (-w)‖ ≤ (17 / 10 : ℝ) := by
  have hdist : ‖w - z0Graft‖ ≤ (1 / 256 : ℝ) := by
    simpa [Metric.mem_closedBall, dist_eq_norm] using hw
  set u : ℂ := -(w - pPlus)
  set u0 : ℂ := -(z0Graft - pPlus)
  have hu_diff : u - u0HatGraft = -(w - z0Graft) + (u0 - u0HatGraft) := by
    dsimp only [u, u0]; ring
  have hdiff_n : ‖u - u0HatGraft‖ ≤ (1 / 250 : ℝ) := by
    rw [hu_diff]
    have htri := norm_add_le (-(w - z0Graft)) (u0 - u0HatGraft)
    rw [norm_neg] at htri
    linarith [u0_shift_approx]
  have huHat_ub : ‖u0HatGraft‖ ≤ (7 / 50 : ℝ) := by
    unfold u0HatGraft; exact norm_cRat_le (by norm_num) (by norm_num)
  have huHat_lb : (69 / 500 : ℝ) ≤ ‖u0HatGraft‖ := by
    unfold u0HatGraft; exact le_norm_cRat (by norm_num)
  have hu_ub : ‖u‖ ≤ (3 / 20 : ℝ) := by
    have htri : ‖u‖ ≤ ‖u0HatGraft‖ + ‖u - u0HatGraft‖ := by
      simpa [add_sub_cancel] using norm_add_le u0HatGraft (u - u0HatGraft)
    linarith
  have hu_lb : (67 / 500 : ℝ) ≤ ‖u‖ := by
    have htri : ‖u0HatGraft‖ ≤ ‖u‖ + ‖u - u0HatGraft‖ := by
      simpa [sub_sub_cancel] using norm_sub_le u (u - u0HatGraft)
    linarith
  have h2u_ub : ‖(2 : ℂ) * u‖ ≤ (3 / 10 : ℝ) := by
    rw [norm_mul, show ‖(2 : ℂ)‖ = 2 by norm_num]; linarith
  have hb1 := Complex.exp_bound (hu_ub.trans (by norm_num)) (show 0 < 2 by norm_num)
  have hb2 := Complex.exp_bound (h2u_ub.trans (by norm_num)) (show 0 < 2 by norm_num)
  have hs1 : (∑ m ∈ Finset.range 2, u ^ m / (m.factorial : ℂ)) = 1 + u := by
    simp [Finset.sum_range_succ, Nat.factorial]
  have hs2 : (∑ m ∈ Finset.range 2, (2 * u) ^ m / (m.factorial : ℂ)) = 1 + 2 * u := by
    simp [Finset.sum_range_succ, Nat.factorial]
  rw [hs1] at hb1; rw [hs2] at hb2
  norm_num [Nat.factorial] at hb1 hb2
  have hR1 : ‖Complex.exp u - (1 + u)‖ ≤ (27 / 1600 : ℝ) := by
    have hsq : ‖u‖ ^ 2 ≤ (3 / 20 : ℝ) ^ 2 := by gcongr
    have h1 := hb1.trans (mul_le_mul_of_nonneg_right hsq (by norm_num))
    linarith [show (3 / 20 : ℝ) ^ 2 * (3 / 4 : ℝ) = 27 / 1600 by norm_num]
  have hR2 : ‖Complex.exp (2 * u) - (1 + 2 * u)‖ ≤ (27 / 400 : ℝ) := by
    have hsq : (2 * ‖u‖) ^ 2 ≤ (3 / 10 : ℝ) ^ 2 := by nlinarith [norm_nonneg u]
    have h1 := hb2.trans (mul_le_mul_of_nonneg_right hsq (by norm_num))
    linarith [show (3 / 10 : ℝ) ^ 2 * (3 / 4 : ℝ) = 27 / 400 by norm_num]
  have hgi_p_ub : ‖(-1 : ℂ) + Complex.I‖ ≤ (71 / 50 : ℝ) := by
    have : (-1 : ℂ) + Complex.I = cRat (-1) 1 := by simp [cRat]
    rw [this]; exact norm_cRat_le (by norm_num) (by norm_num)
  have hgi_m_ub : ‖(-1 : ℂ) - Complex.I‖ ≤ (71 / 50 : ℝ) := by
    have : (-1 : ℂ) - Complex.I = cRat (-1) (-1) := by simp [cRat]; ring
    rw [this]; exact norm_cRat_le (by norm_num) (by norm_num)
  have hgi_m_lb : (7 / 5 : ℝ) ≤ ‖(-1 : ℂ) - Complex.I‖ := by
    have : (-1 : ℂ) - Complex.I = cRat (-1) (-1) := by simp [cRat]; ring
    rw [this]; exact le_norm_cRat (by norm_num)
  obtain ⟨hw_sh, hD_sh⟩ := exp_neg_eq_split_vortex_shift w
  have hlin_lb : (469 / 2500 : ℝ) ≤ ‖((-1 : ℂ) - Complex.I) * u‖ := by
    rw [norm_mul]
    have h1 := mul_le_mul hgi_m_lb hu_lb (by norm_num) (by norm_num)
    linarith
  have hlin_ub : ‖((-1 : ℂ) - Complex.I) * u‖ ≤ (213 / 1000 : ℝ) := by
    rw [norm_mul]
    have h1 := mul_le_mul hgi_m_ub hu_ub (norm_nonneg _) (by norm_num)
    linarith
  have hr1_t : ‖((-1 : ℂ) + Complex.I) * (Complex.exp u - (1 + u))‖ ≤ (1917 / 80000 : ℝ) := by
    rw [norm_mul]
    have h1 := mul_le_mul hgi_p_ub hR1 (norm_nonneg _) (by norm_num)
    linarith
  have hr2_t : ‖Complex.I * (Complex.exp (2 * u) - (1 + 2 * u))‖ ≤ (27 / 400 : ℝ) := by
    rw [norm_mul, Complex.norm_I, one_mul]; exact hR2
  refine ⟨?_, ?_, ?_⟩
  · have hdecomp : ((-1 : ℂ) - Complex.I) * u =
        denomBG 1 (1 / 2 : ℂ) (Complex.exp (-w)) -
        ((-1 + Complex.I) * (Complex.exp u - (1 + u))) +
        (Complex.I * (Complex.exp (2 * u) - (1 + 2 * u))) := by rw [hD_sh]; ring
    have htri : ‖((-1 : ℂ) - Complex.I) * u‖ ≤
        ‖denomBG 1 (1 / 2 : ℂ) (Complex.exp (-w))‖ +
        ‖((-1 : ℂ) + Complex.I) * (Complex.exp u - (1 + u))‖ +
        ‖Complex.I * (Complex.exp (2 * u) - (1 + 2 * u))‖ := by
      calc ‖((-1 : ℂ) - Complex.I) * u‖
          = ‖denomBG 1 (1 / 2 : ℂ) (Complex.exp (-w)) - ((-1 + Complex.I) * (Complex.exp u - (1 + u))) +
              (Complex.I * (Complex.exp (2 * u) - (1 + 2 * u)))‖ := by rw [← hdecomp]
        _ ≤ ‖denomBG 1 (1 / 2 : ℂ) (Complex.exp (-w)) - ((-1 + Complex.I) * (Complex.exp u - (1 + u)))‖ +
              ‖Complex.I * (Complex.exp (2 * u) - (1 + 2 * u))‖ := norm_add_le _ _
        _ ≤ _ := by gcongr; exact norm_sub_le _ _
    linarith
  · rw [hD_sh]
    have htri : ‖((-1 : ℂ) - Complex.I) * u + ((-1 : ℂ) + Complex.I) * (Complex.exp u - (1 + u)) -
        Complex.I * (Complex.exp (2 * u) - (1 + 2 * u))‖ ≤
        ‖((-1 : ℂ) - Complex.I) * u‖ + ‖((-1 : ℂ) + Complex.I) * (Complex.exp u - (1 + u))‖ +
        ‖Complex.I * (Complex.exp (2 * u) - (1 + 2 * u))‖ := by
      calc _ ≤ ‖((-1 : ℂ) - Complex.I) * u + ((-1 : ℂ) + Complex.I) * (Complex.exp u - (1 + u))‖ +
              ‖Complex.I * (Complex.exp (2 * u) - (1 + 2 * u))‖ := norm_sub_le _ _
        _ ≤ _ := by gcongr; exact norm_add_le _ _
    linarith
  · rw [hw_sh, norm_mul]
    have heu : ‖Complex.exp u‖ ≤ (1867 / 1600 : ℝ) := by
      have hdecomp : Complex.exp u = (1 + u) + (Complex.exp u - (1 + u)) := by ring
      have htri : ‖Complex.exp u‖ ≤ ‖(1 : ℂ)‖ + ‖u‖ + ‖Complex.exp u - (1 + u)‖ := by
        calc ‖Complex.exp u‖ = ‖(1 + u) + (Complex.exp u - (1 + u))‖ := by rw [← hdecomp]
          _ ≤ ‖(1 : ℂ) + u‖ + ‖Complex.exp u - (1 + u)‖ := norm_add_le _ _
          _ ≤ _ := by gcongr; exact norm_add_le _ _
      rw [norm_one] at htri; linarith
    have hmul := mul_le_mul hgi_p_ub heu (norm_nonneg _) (by norm_num)
    linarith

private lemma Pgraft_z0_evals :
    Pgraft z0Graft = cRat (1322284295 / 67108864) (817718449 / 67108864) ∧
    dPgraft z0Graft = cRat (3477783 / 131072) (2145707 / 524288) ∧
    d2Pgraft z0Graft = cRat (42923 / 4096) (-44701 / 4096) := by
  refine ⟨?_, ?_, ?_⟩
  · unfold Pgraft c0Graft c1Graft c2Graft c3Graft z0Graft
    apply Complex.ext <;> simp [cRat, pow_succ] <;> norm_num
  · unfold dPgraft c1Graft c2Graft c3Graft z0Graft
    apply Complex.ext <;> simp [cRat, pow_two] <;> norm_num
  · unfold d2Pgraft c2Graft c3Graft z0Graft
    apply Complex.ext <;> simp [cRat] <;> norm_num

private lemma d2gGraft_bound (w : ℂ) (hw : w ∈ Metric.closedBall z0Graft (1 / 256 : ℝ)) :
    ‖d2gGraft w‖ ≤ (443 : ℝ) := by
  obtain ⟨hP0, hdP0, hd2P0⟩ := Pgraft_z0_evals
  obtain ⟨-, hD_ub, hexp_ub⟩ := ball_exp_bounds_graft w hw
  have hdist : ‖w - z0Graft‖ ≤ (1 / 256 : ℝ) := by
    simpa [Metric.mem_closedBall, dist_eq_norm] using hw
  set h : ℂ := w - z0Graft
  have hh2 : ‖h ^ 2‖ ≤ (1 / 256 : ℝ) ^ 2 := by rw [norm_pow]; gcongr
  have hh3 : ‖h ^ 3‖ ≤ (1 / 256 : ℝ) ^ 3 := by rw [norm_pow]; gcongr
  have hc3_ub : ‖c3Graft‖ ≤ (5 / 8 : ℝ) := by
    unfold c3Graft; exact norm_cRat_le (by norm_num) (by norm_num)
  have hPm1_0 : ‖Pgraft z0Graft - 1‖ ≤ (23 : ℝ) := by
    rw [hP0, show cRat (1322284295 / 67108864) (817718449 / 67108864) - (1 : ℂ) =
      cRat (1255175431 / 67108864) (817718449 / 67108864) by apply Complex.ext <;> simp [cRat]; norm_num]
    exact norm_cRat_le (by norm_num) (by norm_num)
  have hdP_0 : ‖dPgraft z0Graft‖ ≤ (27 : ℝ) := by
    rw [hdP0]; exact norm_cRat_le (by norm_num) (by norm_num)
  have hd2P_0 : ‖d2Pgraft z0Graft‖ ≤ (16 : ℝ) := by
    rw [hd2P0]; exact norm_cRat_le (by norm_num) (by norm_num)
  have hd2P_w : ‖d2Pgraft w‖ ≤ (17 : ℝ) := by
    have hsh : d2Pgraft w = d2Pgraft z0Graft + 6 * c3Graft * h := by
      dsimp only [h]; unfold d2Pgraft; ring
    rw [hsh]
    have hm : ‖6 * c3Graft * h‖ ≤ 6 * (5 / 8 : ℝ) * (1 / 256 : ℝ) := by
      rw [norm_mul, norm_mul, show ‖(6 : ℂ)‖ = 6 by norm_num]
      exact mul_le_mul (by linarith) hdist (norm_nonneg _) (by norm_num)
    have htri := norm_add_le (d2Pgraft z0Graft) (6 * c3Graft * h)
    linarith
  have hdP_w : ‖dPgraft w‖ ≤ (28 : ℝ) := by
    have hsh : dPgraft w = dPgraft z0Graft + d2Pgraft z0Graft * h + 3 * c3Graft * h ^ 2 := by
      dsimp only [h]; unfold dPgraft d2Pgraft; ring
    rw [hsh]
    have hm1 : ‖d2Pgraft z0Graft * h‖ ≤ 16 * (1 / 256 : ℝ) := by
      rw [norm_mul]; exact mul_le_mul hd2P_0 hdist (norm_nonneg _) (by norm_num)
    have hm2 : ‖3 * c3Graft * h ^ 2‖ ≤ 3 * (5 / 8 : ℝ) * (1 / 256 : ℝ) ^ 2 := by
      rw [norm_mul, norm_mul, show ‖(3 : ℂ)‖ = 3 by norm_num]
      exact mul_le_mul (by linarith) hh2 (norm_nonneg _) (by norm_num)
    have htri : ‖dPgraft z0Graft + d2Pgraft z0Graft * h + 3 * c3Graft * h ^ 2‖ ≤
        ‖dPgraft z0Graft‖ + ‖d2Pgraft z0Graft * h‖ + ‖3 * c3Graft * h ^ 2‖ := by
      calc _ ≤ ‖dPgraft z0Graft + d2Pgraft z0Graft * h‖ + ‖3 * c3Graft * h ^ 2‖ := norm_add_le _ _
        _ ≤ _ := by gcongr; exact norm_add_le _ _
    linarith
  have hPm1_w : ‖Pgraft w - 1‖ ≤ (24 : ℝ) := by
    have hsh : Pgraft w - 1 = (Pgraft z0Graft - 1) + dPgraft z0Graft * h +
        (1 / 2 : ℂ) * d2Pgraft z0Graft * h ^ 2 + c3Graft * h ^ 3 := by
      dsimp only [h]; unfold Pgraft dPgraft d2Pgraft; ring
    rw [hsh]
    have hm1 : ‖dPgraft z0Graft * h‖ ≤ 27 * (1 / 256 : ℝ) := by
      rw [norm_mul]; exact mul_le_mul hdP_0 hdist (norm_nonneg _) (by norm_num)
    have hm2 : ‖(1 / 2 : ℂ) * d2Pgraft z0Graft * h ^ 2‖ ≤ (1 / 2 : ℝ) * 16 * (1 / 256 : ℝ) ^ 2 := by
      rw [norm_mul, norm_mul, show ‖(1 / 2 : ℂ)‖ = 1 / 2 by norm_num]
      exact mul_le_mul (by linarith) hh2 (norm_nonneg _) (by norm_num)
    have hm3 : ‖c3Graft * h ^ 3‖ ≤ (5 / 8 : ℝ) * (1 / 256 : ℝ) ^ 3 := by
      rw [norm_mul]; exact mul_le_mul hc3_ub hh3 (norm_nonneg _) (by norm_num)
    have htri : ‖(Pgraft z0Graft - 1) + dPgraft z0Graft * h +
        (1 / 2 : ℂ) * d2Pgraft z0Graft * h ^ 2 + c3Graft * h ^ 3‖ ≤
        ‖Pgraft z0Graft - 1‖ + ‖dPgraft z0Graft * h‖ +
        ‖(1 / 2 : ℂ) * d2Pgraft z0Graft * h ^ 2‖ + ‖c3Graft * h ^ 3‖ := by
      calc _ ≤ ‖(Pgraft z0Graft - 1) + dPgraft z0Graft * h +
            (1 / 2 : ℂ) * d2Pgraft z0Graft * h ^ 2‖ + ‖c3Graft * h ^ 3‖ := norm_add_le _ _
        _ ≤ (‖(Pgraft z0Graft - 1) + dPgraft z0Graft * h‖ +
            ‖(1 / 2 : ℂ) * d2Pgraft z0Graft * h ^ 2‖) + _ := by gcongr; exact norm_add_le _ _
        _ ≤ _ := by gcongr; exact norm_add_le _ _
    linarith
  have hw2_ub : ‖Complex.exp (-w) ^ 2‖ ≤ (17 / 10 : ℝ) ^ 2 := by rw [norm_pow]; gcongr
  have hwDp : ‖Complex.exp (-w) + Complex.exp (-w) ^ 2‖ ≤ (23 / 5 : ℝ) := by
    have := norm_add_le (Complex.exp (-w)) (Complex.exp (-w) ^ 2); linarith
  have hw2Dp : ‖Complex.exp (-w) + 2 * Complex.exp (-w) ^ 2‖ ≤ (15 / 2 : ℝ) := by
    have h1 := norm_add_le (Complex.exp (-w)) (2 * Complex.exp (-w) ^ 2)
    rw [norm_mul, show ‖(2 : ℂ)‖ = 2 by norm_num] at h1; linarith
  unfold d2gGraft
  have ht1 : ‖denomBG 1 (1 / 2 : ℂ) (Complex.exp (-w)) * d2Pgraft w‖ ≤ (31 / 100 : ℝ) * 17 := by
    rw [norm_mul]; exact mul_le_mul hD_ub hd2P_w (norm_nonneg _) (by norm_num)
  have ht2 : ‖2 * (Complex.exp (-w) + Complex.exp (-w) ^ 2) * dPgraft w‖ ≤ 2 * (23 / 5 : ℝ) * 28 := by
    rw [norm_mul, norm_mul, show ‖(2 : ℂ)‖ = 2 by norm_num]
    exact mul_le_mul (by linarith) hdP_w (norm_nonneg _) (by norm_num)
  have ht3 : ‖(Pgraft w - 1) * (Complex.exp (-w) + 2 * Complex.exp (-w) ^ 2)‖ ≤ 24 * (15 / 2 : ℝ) := by
    rw [norm_mul]; exact mul_le_mul hPm1_w hw2Dp (norm_nonneg _) (by norm_num)
  have hsub_t := norm_sub_le (denomBG 1 (1 / 2 : ℂ) (Complex.exp (-w)) * d2Pgraft w)
    (2 * (Complex.exp (-w) + Complex.exp (-w) ^ 2) * dPgraft w)
  have hadd_t := norm_add_le
    (denomBG 1 (1 / 2 : ℂ) (Complex.exp (-w)) * d2Pgraft w -
      2 * (Complex.exp (-w) + Complex.exp (-w) ^ 2) * dPgraft w)
    ((Pgraft w - 1) * (Complex.exp (-w) + 2 * Complex.exp (-w) ^ 2))
  linarith only [ht1, ht2, ht3, hsub_t, hadd_t]

set_option maxHeartbeats 800000 in
/-- **Theorem 3 (MAIN 1D VORTEX CERTIFICATE — Exported Complex-Taylor `Pgraft(z) = f_{1, 1/2}(z)`):**
    Around the pure dyadic center `z0Graft = (-172 + 1940 i) / 512 ∈ (1/512) ℤ[i]`, there
    exists a UNIQUE complex root `z* ∈ Metric.closedBall z0Graft (1 / 256)` satisfying:
      1. Strict rational box enclosure `-17/50 < Re(z*) < -33/100` and `189/50 < Im(z*) < 19/5`;
      2. Exact root equivalence `Pgraft z* = fHalf z* ∧ gGraft z* = 0`;
      3. Exact Darboux decomposition `dgGraft z* = denomBG 1 (1/2) (e^(-z*)) · (dPgraft z* - dfHalf z*)`;
      4. Certified complex Darboux transversality gaps `22 < ‖dgGraft z*‖` and
         `70 < ‖dPgraft z* - dfHalf z*‖` (certified via Banach contraction `K = 1/10 < 1/2`). -/
theorem T_GRAFT_VORTEX_split_half_interval_verified :
    ∃! z : ℂ, z ∈ Metric.closedBall z0Graft (1 / 256 : ℝ) ∧ Pgraft z = fHalf z ∧
      -(17 / 50 : ℝ) < z.re ∧ z.re < -(33 / 100 : ℝ) ∧
      (189 / 50 : ℝ) < z.im ∧ z.im < (19 / 5 : ℝ) ∧
      gGraft z = 0 ∧
      dgGraft z = denomBG 1 (1 / 2 : ℂ) (Complex.exp (-z)) * (dPgraft z - dfHalf z) ∧
      (22 : ℝ) < ‖dgGraft z‖ ∧
      (70 : ℝ) < ‖dPgraft z - dfHalf z‖ := by
  obtain ⟨hP0_eq, hdP0_eq, -⟩ := Pgraft_z0_evals
  have hw0_err := exp_z0Graft_approx
  have hz0_mem : z0Graft ∈ Metric.closedBall z0Graft (1 / 256 : ℝ) :=
    Metric.mem_closedBall_self (by norm_num)
  obtain ⟨-, -, hw0_ub⟩ := ball_exp_bounds_graft z0Graft hz0_mem
  have hA_ne : AGraft ≠ 0 := by
    intro h0; have := congrArg Complex.re h0; simp [AGraft, cRat] at this
  have hA_ub : ‖AGraft‖ ≤ (1 / 24 : ℝ) := by
    unfold AGraft; exact norm_cRat_le (by norm_num) (by norm_num)
  have hwHat_ub : ‖wHatGraft‖ ≤ (7 / 5 : ℝ) := by
    unfold wHatGraft; exact norm_cRat_le (by norm_num) (by norm_num)
  have hPm1_ub : ‖Pgraft z0Graft - 1‖ ≤ (23 : ℝ) := by
    rw [hP0_eq, show cRat (1322284295 / 67108864) (817718449 / 67108864) - (1 : ℂ) =
      cRat (1255175431 / 67108864) (817718449 / 67108864) by apply Complex.ext <;> simp [cRat]; norm_num]
    exact norm_cRat_le (by norm_num) (by norm_num)
  have hdP0_ub : ‖dPgraft z0Graft‖ ≤ (27 : ℝ) := by
    rw [hdP0_eq]; exact norm_cRat_le (by norm_num) (by norm_num)
  let DHat : ℂ := 1 + wHatGraft + (1 / 2 : ℂ) * wHatGraft ^ 2
  let wDpHat : ℂ := wHatGraft + wHatGraft ^ 2
  let gHat : ℂ := (Pgraft z0Graft - 1) * (DHat - 1) + (Pgraft z0Graft - 5)
  let dgHat : ℂ := DHat * dPgraft z0Graft - (Pgraft z0Graft - 1) * wDpHat
  have hD0_err : ‖denomBG 1 (1 / 2 : ℂ) (Complex.exp (-z0Graft)) - DHat‖ ≤ (13 / 20000 : ℝ) := by
    have hfac : denomBG 1 (1 / 2 : ℂ) (Complex.exp (-z0Graft)) - DHat =
        (Complex.exp (-z0Graft) - wHatGraft) * (1 + (1 / 2 : ℂ) * (Complex.exp (-z0Graft) + wHatGraft)) := by
      unfold denomBG; dsimp only [DHat]; ring
    rw [hfac, norm_mul]
    have hsum : ‖(1 : ℂ) + (1 / 2 : ℂ) * (Complex.exp (-z0Graft) + wHatGraft)‖ ≤ (13 / 5 : ℝ) := by
      have h1 := norm_add_le (1 : ℂ) ((1 / 2 : ℂ) * (Complex.exp (-z0Graft) + wHatGraft))
      have h2 := norm_add_le (Complex.exp (-z0Graft)) wHatGraft
      rw [norm_one, norm_mul, show ‖(1 / 2 : ℂ)‖ = 1 / 2 by norm_num] at h1
      linarith
    have hm := mul_le_mul hw0_err hsum (norm_nonneg _) (by norm_num)
    linarith
  have hwDp0_err : ‖(Complex.exp (-z0Graft) + Complex.exp (-z0Graft) ^ 2) - wDpHat‖ ≤ (21 / 20000 : ℝ) := by
    have hfac : (Complex.exp (-z0Graft) + Complex.exp (-z0Graft) ^ 2) - wDpHat =
        (Complex.exp (-z0Graft) - wHatGraft) * (1 + Complex.exp (-z0Graft) + wHatGraft) := by
      dsimp only [wDpHat]; ring
    rw [hfac, norm_mul]
    have hsum : ‖(1 : ℂ) + Complex.exp (-z0Graft) + wHatGraft‖ ≤ (21 / 5 : ℝ) := by
      have h1 := norm_add_le ((1 : ℂ) + Complex.exp (-z0Graft)) wHatGraft
      have h2 := norm_add_le (1 : ℂ) (Complex.exp (-z0Graft))
      rw [norm_one] at h2; linarith
    have hm := mul_le_mul hw0_err hsum (norm_nonneg _) (by norm_num)
    linarith
  have hg_err : ‖gGraft z0Graft - gHat‖ ≤ (3 / 200 : ℝ) := by
    have hd : gGraft z0Graft - gHat =
        (Pgraft z0Graft - 1) * (denomBG 1 (1 / 2 : ℂ) (Complex.exp (-z0Graft)) - DHat) := by
      unfold gGraft interEntireBG denomBG; dsimp only [gHat, DHat]; ring
    rw [hd, norm_mul]
    have hm := mul_le_mul hPm1_ub hD0_err (norm_nonneg _) (by norm_num)
    linarith
  have hdg_err : ‖dgGraft z0Graft - dgHat‖ ≤ (1 / 20 : ℝ) := by
    have hd : dgGraft z0Graft - dgHat =
        (denomBG 1 (1 / 2 : ℂ) (Complex.exp (-z0Graft)) - DHat) * dPgraft z0Graft -
        (Pgraft z0Graft - 1) * ((Complex.exp (-z0Graft) + Complex.exp (-z0Graft) ^ 2) - wDpHat) := by
      unfold dgGraft dInterEntireBG denomBG dDenomBG; dsimp only [dgHat, DHat, wDpHat]; ring
    rw [hd]
    have h1 : ‖(denomBG 1 (1 / 2 : ℂ) (Complex.exp (-z0Graft)) - DHat) * dPgraft z0Graft‖ ≤ (13 / 20000 : ℝ) * 27 := by
      rw [norm_mul]; exact mul_le_mul hD0_err hdP0_ub (norm_nonneg _) (by norm_num)
    have h2 : ‖(Pgraft z0Graft - 1) * ((Complex.exp (-z0Graft) + Complex.exp (-z0Graft) ^ 2) - wDpHat)‖ ≤ 23 * (21 / 20000 : ℝ) := by
      rw [norm_mul]; exact mul_le_mul hPm1_ub hwDp0_err (norm_nonneg _) (by norm_num)
    have htri := norm_sub_le
      ((denomBG 1 (1 / 2 : ℂ) (Complex.exp (-z0Graft)) - DHat) * dPgraft z0Graft)
      ((Pgraft z0Graft - 1) * ((Complex.exp (-z0Graft) + Complex.exp (-z0Graft) ^ 2) - wDpHat))
    linarith
  have hDHat_eq : DHat = cRat (71028528272355870434649295441 / 471859200000000000000000000000)
      (-102659335380931914586357938789 / 1048576000000000000000000000000) := by
    dsimp only [DHat]; unfold wHatGraft; rw [pow_two]; apply Complex.ext <;> simp [cRat] <;> norm_num
  have hwDpHat_eq : wDpHat = cRat (-137534521770006574365350704559 / 235929600000000000000000000000)
      (-545177226203512650586357938789 / 524288000000000000000000000000) := by
    dsimp only [wDpHat]; unfold wHatGraft; rw [pow_two]; apply Complex.ext <;> simp [cRat] <;> norm_num
  have hgHat_eq : gHat = cRat (5308373882693525495235547168472365769 / 633318697598976000000000000000000000000)
      (1927479676056953304044441681353582649 / 633318697598976000000000000000000000000) := by
    dsimp only [gHat]; rw [hP0_eq, hDHat_eq]; apply Complex.ext <;> simp [cRat] <;> norm_num
  have hdgHat_eq : dgHat = cRat (832016896125893151585099009991280827639 / 316659348799488000000000000000000000000)
      (7780418102821007658883429257120639595463 / 316659348799488000000000000000000000000) := by
    dsimp only [dgHat]; rw [hP0_eq, hdP0_eq, hDHat_eq, hwDpHat_eq]
    apply Complex.ext <;> simp [cRat] <;> norm_num
  have hAgHat_ub : ‖AGraft * gHat‖ ≤ (1 / 2500 : ℝ) := by
    rw [hgHat_eq, show AGraft * cRat (5308373882693525495235547168472365769 / 633318697598976000000000000000000000000)
      (1927479676056953304044441681353582649 / 633318697598976000000000000000000000000) =
      cRat (205828698380911900388764142387245069139 / 1297036692682702848000000000000000000000000)
        (-417939341296356510872914892682551749217 / 1297036692682702848000000000000000000000000) by
      unfold AGraft; apply Complex.ext <;> simp [cRat] <;> norm_num]
    exact norm_cRat_le (by norm_num) (by norm_num)
  have hIAdgHat_ub : ‖1 - AGraft * dgHat‖ ≤ (1 / 150 : ℝ) := by
    rw [hdgHat_eq, show (1 : ℂ) - AGraft * cRat (832016896125893151585099009991280827639 / 316659348799488000000000000000000000000)
      (7780418102821007658883429257120639595463 / 316659348799488000000000000000000000000) =
      cRat (3035909844895757607292909826186025723283 / 648518346341351424000000000000000000000000)
        (-1798377443065830499972744494800728492769 / 648518346341351424000000000000000000000000) by
      unfold AGraft; apply Complex.ext <;> simp [cRat] <;> norm_num]
    exact norm_cRat_le (by norm_num) (by norm_num)
  have hdgHat_lb : (24 : ℝ) ≤ ‖dgHat‖ := by
    rw [hdgHat_eq]; exact le_norm_cRat (by norm_num)
  clear hP0_eq hdP0_eq hDHat_eq hwDpHat_eq hgHat_eq hdgHat_eq
  let T : ℂ → ℂ := fun z => z - AGraft * gGraft z
  have hT_deriv : ∀ z : ℂ, HasDerivAt T (1 - AGraft * dgGraft z) z := fun z =>
    (hasDerivAt_id z).sub ((hasDerivAt_gGraft z).const_mul AGraft)
  have hdg_lip : ∀ z ∈ Metric.closedBall z0Graft (1 / 256 : ℝ),
      ‖dgGraft z - dgGraft z0Graft‖ ≤ (443 : ℝ) * (1 / 256 : ℝ) := by
    intro z hz
    have hmv := complex_mvt_closedBall hasDerivAt_dgGraft d2gGraft_bound hz0_mem hz
    have hz_dist : ‖z - z0Graft‖ ≤ (1 / 256 : ℝ) := by
      simpa [Metric.mem_closedBall, dist_eq_norm] using hz
    nlinarith only [hmv, hz_dist]
  have hT'_ub : ∀ z ∈ Metric.closedBall z0Graft (1 / 256 : ℝ),
      ‖1 - AGraft * dgGraft z‖ ≤ (1 / 10 : ℝ) := by
    intro z hz
    have hsplit : 1 - AGraft * dgGraft z =
        (1 - AGraft * dgHat) - AGraft * (dgGraft z0Graft - dgHat) - AGraft * (dgGraft z - dgGraft z0Graft) := by ring
    rw [hsplit]
    have h1 : ‖AGraft * (dgGraft z0Graft - dgHat)‖ ≤ (1 / 24 : ℝ) * (1 / 20 : ℝ) := by
      rw [norm_mul]; exact mul_le_mul hA_ub hdg_err (norm_nonneg _) (by norm_num)
    have h2 : ‖AGraft * (dgGraft z - dgGraft z0Graft)‖ ≤ (1 / 24 : ℝ) * (443 * (1 / 256 : ℝ)) := by
      rw [norm_mul]; exact mul_le_mul hA_ub (hdg_lip z hz) (norm_nonneg _) (by norm_num)
    have htri : ‖(1 - AGraft * dgHat) - AGraft * (dgGraft z0Graft - dgHat) - AGraft * (dgGraft z - dgGraft z0Graft)‖ ≤
        ‖1 - AGraft * dgHat‖ + ‖AGraft * (dgGraft z0Graft - dgHat)‖ + ‖AGraft * (dgGraft z - dgGraft z0Graft)‖ := by
      calc _ ≤ ‖(1 - AGraft * dgHat) - AGraft * (dgGraft z0Graft - dgHat)‖ +
            ‖AGraft * (dgGraft z - dgGraft z0Graft)‖ := norm_sub_le _ _
        _ ≤ _ := by gcongr; exact norm_sub_le _ _
    linarith only [hIAdgHat_ub, h1, h2, htri]
  have hT_lip : ∀ x ∈ Metric.closedBall z0Graft (1 / 256 : ℝ),
      ∀ y ∈ Metric.closedBall z0Graft (1 / 256 : ℝ), ‖T y - T x‖ ≤ (1 / 10 : ℝ) * ‖y - x‖ :=
    fun x hx y hy => complex_mvt_closedBall hT_deriv hT'_ub hx hy
  have hT0 : ‖T z0Graft - z0Graft‖ ≤ (1 - (1 / 10 : ℝ)) * (1 / 256 : ℝ) := by
    have hsub : T z0Graft - z0Graft = -(AGraft * gHat + AGraft * (gGraft z0Graft - gHat)) := by
      dsimp only [T]; ring
    rw [hsub, norm_neg]
    have h1 : ‖AGraft * (gGraft z0Graft - gHat)‖ ≤ (1 / 24 : ℝ) * (3 / 200 : ℝ) := by
      rw [norm_mul]; exact mul_le_mul hA_ub hg_err (norm_nonneg _) (by norm_num)
    have htri := norm_add_le (AGraft * gHat) (AGraft * (gGraft z0Graft - gHat))
    linarith only [hAgHat_ub, h1, htri]
  obtain ⟨z_star, ⟨hz_mem, hTz⟩, huniq⟩ :=
    banach_closedBall_metric (T := T) (x0 := z0Graft) (r := (1 / 256 : ℝ)) (K := (1 / 10 : ℝ))
      (by norm_num) (by norm_num) (by norm_num) hT_lip hT0
  have hgz : gGraft z_star = 0 := by
    have hAz : AGraft * gGraft z_star = 0 := by dsimp only [T] at hTz; linear_combination -hTz
    exact (mul_eq_zero.mp hAz).resolve_left hA_ne
  have hdist_z : ‖z_star - z0Graft‖ ≤ (1 / 256 : ℝ) := by
    simpa [Metric.mem_closedBall, dist_eq_norm] using hz_mem
  have hre_bd := abs_le.mp ((Complex.abs_re_le_norm (z_star - z0Graft)).trans hdist_z)
  have him_bd := abs_le.mp ((Complex.abs_im_le_norm (z_star - z0Graft)).trans hdist_z)
  have hz0re : z0Graft.re = -(43 / 128 : ℝ) := by
    unfold z0Graft cRat; simp; norm_num
  have hz0im : z0Graft.im = (485 / 128 : ℝ) := by
    unfold z0Graft cRat; simp
  simp only [Complex.sub_re, Complex.sub_im, hz0re, hz0im] at hre_bd him_bd
  have hre_lo : -(17 / 50 : ℝ) < z_star.re := by linarith only [hre_bd.1]
  have hre_hi : z_star.re < -(33 / 100 : ℝ) := by linarith only [hre_bd.2]
  have him_lo : (189 / 50 : ℝ) < z_star.im := by linarith only [him_bd.1]
  have him_hi : z_star.im < (19 / 5 : ℝ) := by linarith only [him_bd.2]
  obtain ⟨hD_lb, hD_ub, -⟩ := ball_exp_bounds_graft z_star hz_mem
  have hD_ne : denomBG 1 (1 / 2 : ℂ) (Complex.exp (-z_star)) ≠ 0 := by
    intro h0; rw [h0, norm_zero] at hD_lb; linarith only [hD_lb]
  have hbr := generalized2_darboux_bridge 1 (1 / 2 : ℂ) (Pgraft z_star) (dPgraft z_star)
    (Complex.exp (-z_star)) hD_ne
  have hfz : Pgraft z_star = fHalf z_star := hbr.1.mpr hgz
  have hdg_eq : dgGraft z_star = denomBG 1 (1 / 2 : ℂ) (Complex.exp (-z_star)) * (dPgraft z_star - dfHalf z_star) :=
    hbr.2.2 hgz
  have hdg_lb : (22 : ℝ) < ‖dgGraft z_star‖ := by
    have htri : ‖dgHat‖ ≤ ‖dgGraft z_star‖ + ‖dgGraft z_star - dgGraft z0Graft‖ + ‖dgGraft z0Graft - dgHat‖ := by
      have hdecomp : dgHat = dgGraft z_star - (dgGraft z_star - dgGraft z0Graft) - (dgGraft z0Graft - dgHat) := by ring
      calc ‖dgHat‖ = ‖dgGraft z_star - (dgGraft z_star - dgGraft z0Graft) - (dgGraft z0Graft - dgHat)‖ := by rw [← hdecomp]
        _ ≤ ‖dgGraft z_star - (dgGraft z_star - dgGraft z0Graft)‖ + ‖dgGraft z0Graft - dgHat‖ := norm_sub_le _ _
        _ ≤ _ := by gcongr; exact norm_sub_le _ _
    have hlip_z := hdg_lip z_star hz_mem
    linarith only [hdgHat_lb, htri, hlip_z, hdg_err]
  have hgap_lb : (70 : ℝ) < ‖dPgraft z_star - dfHalf z_star‖ := by
    have hmul : ‖dgGraft z_star‖ = ‖denomBG 1 (1 / 2 : ℂ) (Complex.exp (-z_star))‖ * ‖dPgraft z_star - dfHalf z_star‖ := by
      rw [hdg_eq, norm_mul]
    have hle : ‖dgGraft z_star‖ ≤ (31 / 100 : ℝ) * ‖dPgraft z_star - dfHalf z_star‖ := by
      rw [hmul]; exact mul_le_mul_of_nonneg_right hD_ub (norm_nonneg _)
    linarith only [hdg_lb, hle]
  refine ⟨z_star, ⟨hz_mem, hfz, hre_lo, hre_hi, him_lo, him_hi, hgz, hdg_eq, hdg_lb, hgap_lb⟩, ?_⟩
  rintro y ⟨hy_mem, -, -, -, -, -, hgy, -, -, -⟩
  have hTy : T y = y := by dsimp only [T]; rw [hgy, mul_zero, sub_zero]
  exact huniq y ⟨hy_mem, hTy⟩

end SplitVortexGraftBanachCert

/-! ============================================================================
    SECTION 4 — MULTIVARIATE `2 × 2` `ℂ²` VECTOR MEROMORPHIC SIGMOID
                BANACH–KANTOROVICH HARTOGS-ISOLATION CERTIFICATE
    ============================================================================ -/

section MultivariateC2VectorSigmoid

/-- Coupled 2D linear-vortical planes `P₁(z₁, z₂)` and `P₂(z₁, z₂)` on `ℂ × ℂ`. -/
noncomputable def P2D_1 (z : ℂ × ℂ) : ℂ :=
  (63 / 25 : ℂ) + 8 * z.1 - (1 / 2 : ℂ) * z.2

noncomputable def P2D_2 (z : ℂ × ℂ) : ℂ :=
  (13 / 5 : ℂ) + (2 / 25 : ℂ) * Complex.I + 8 * z.2 + (Complex.I / 2) * z.1

/-- Cleared entire 2-component vector meromorphic sigmoid `G_vec : ℂ × ℂ → ℂ × ℂ`. -/
noncomputable def GvecC2 (z : ℂ × ℂ) : ℂ × ℂ :=
  (interEntireBG 1 (1 / 2 : ℂ) (P2D_1 z) (Complex.exp (-z.1)),
   interEntireBG 1 (1 / 2 : ℂ) (P2D_2 z) (Complex.exp (-z.2)))

/-- `2 × 2` Darboux Jacobian determinant `det J_G(z₁, z₂) = J₁₁ J₂₂ - J₁₂ J₂₁` of `GvecC2`. -/
noncomputable def detDarbouxJacobianC2 (z : ℂ × ℂ) : ℂ :=
  let J11 := dInterEntireBG 1 (1 / 2 : ℂ) (P2D_1 z) 8 (Complex.exp (-z.1))
  let J12 := -(1 / 2 : ℂ) * denomBG 1 (1 / 2 : ℂ) (Complex.exp (-z.1))
  let J21 := (Complex.I / 2) * denomBG 1 (1 / 2 : ℂ) (Complex.exp (-z.2))
  let J22 := dInterEntireBG 1 (1 / 2 : ℂ) (P2D_2 z) 8 (Complex.exp (-z.2))
  J11 * J22 - J12 * J21

private lemma hasDerivAt_fHalf_near_zero {z : ℂ} (hz : ‖z‖ ≤ (1 / 32 : ℝ)) :
    (9 / 4 : ℝ) < ‖denomBG 1 (1 / 2 : ℂ) (Complex.exp (-z))‖ ∧
    ‖denomBG 1 (1 / 2 : ℂ) (Complex.exp (-z))‖ ≤ (11 / 4 : ℝ) ∧
    ‖dfHalf z‖ ≤ (2 : ℝ) ∧
    HasDerivAt fHalf (dfHalf z) z := by
  have hnz : ‖-z‖ ≤ (1 : ℝ) := by rw [norm_neg]; linarith
  have hb := Complex.exp_bound hnz (show 0 < 1 by norm_num)
  have hs : (∑ m ∈ Finset.range 1, (-z) ^ m / (m.factorial : ℂ)) = 1 := by simp [Nat.factorial]
  rw [hs, norm_neg] at hb
  norm_num [Nat.factorial] at hb
  have hexp_d : ‖Complex.exp (-z) - 1‖ ≤ (1 / 16 : ℝ) := by linarith
  have hexp_ub : ‖Complex.exp (-z)‖ ≤ (17 / 16 : ℝ) := by
    have htri : ‖Complex.exp (-z)‖ ≤ ‖(1 : ℂ)‖ + ‖Complex.exp (-z) - 1‖ := by
      simpa [add_sub_cancel] using norm_add_le (1 : ℂ) (Complex.exp (-z) - 1)
    rw [norm_one] at htri; linarith
  have hD_diff : ‖denomBG 1 (1 / 2 : ℂ) (Complex.exp (-z)) - (5 / 2 : ℂ)‖ ≤ (65 / 512 : ℝ) := by
    have hfac : denomBG 1 (1 / 2 : ℂ) (Complex.exp (-z)) - (5 / 2 : ℂ) =
        (Complex.exp (-z) - 1) * (1 + (1 / 2 : ℂ) * (Complex.exp (-z) + 1)) := by
      unfold denomBG; ring
    rw [hfac, norm_mul]
    have hsum : ‖(1 : ℂ) + (1 / 2 : ℂ) * (Complex.exp (-z) + 1)‖ ≤ (65 / 32 : ℝ) := by
      have h1 := norm_add_le (1 : ℂ) ((1 / 2 : ℂ) * (Complex.exp (-z) + 1))
      have h2 := norm_add_le (Complex.exp (-z)) (1 : ℂ)
      rw [norm_one, norm_mul, show ‖(1 / 2 : ℂ)‖ = 1 / 2 by norm_num] at h1
      rw [norm_one] at h2; linarith
    have hm := mul_le_mul hexp_d hsum (norm_nonneg _) (by norm_num)
    linarith
  have h52 : ‖(5 / 2 : ℂ)‖ = (5 / 2 : ℝ) := by norm_num
  have hD_lb : (9 / 4 : ℝ) < ‖denomBG 1 (1 / 2 : ℂ) (Complex.exp (-z))‖ := by
    have htri : ‖(5 / 2 : ℂ)‖ ≤ ‖denomBG 1 (1 / 2 : ℂ) (Complex.exp (-z))‖ +
        ‖denomBG 1 (1 / 2 : ℂ) (Complex.exp (-z)) - (5 / 2 : ℂ)‖ := by
      simpa [sub_sub_cancel] using norm_sub_le (denomBG 1 (1 / 2 : ℂ) (Complex.exp (-z)))
        (denomBG 1 (1 / 2 : ℂ) (Complex.exp (-z)) - (5 / 2 : ℂ))
    linarith
  have hD_ub : ‖denomBG 1 (1 / 2 : ℂ) (Complex.exp (-z))‖ ≤ (11 / 4 : ℝ) := by
    have htri : ‖denomBG 1 (1 / 2 : ℂ) (Complex.exp (-z))‖ ≤ ‖(5 / 2 : ℂ)‖ +
        ‖denomBG 1 (1 / 2 : ℂ) (Complex.exp (-z)) - (5 / 2 : ℂ)‖ := by
      simpa [add_sub_cancel] using norm_add_le (5 / 2 : ℂ)
        (denomBG 1 (1 / 2 : ℂ) (Complex.exp (-z)) - (5 / 2 : ℂ))
    linarith
  have hdf_ub : ‖dfHalf z‖ ≤ (2 : ℝ) := by
    unfold dfHalf dSigBG dDenomBG
    rw [norm_div, norm_mul, norm_mul, norm_pow, show ‖(4 : ℂ)‖ = 4 by norm_num]
    have hnum1 : ‖(1 : ℂ) + 2 * (1 / 2 : ℂ) * Complex.exp (-z)‖ ≤ (33 / 16 : ℝ) := by
      have hsim : (1 : ℂ) + 2 * (1 / 2 : ℂ) * Complex.exp (-z) = 1 + Complex.exp (-z) := by ring
      rw [hsim]; have h1 := norm_add_le (1 : ℂ) (Complex.exp (-z)); rw [norm_one] at h1; linarith
    have hnum : 4 * ‖Complex.exp (-z)‖ * ‖(1 : ℂ) + 2 * (1 / 2 : ℂ) * Complex.exp (-z)‖ ≤ (561 / 64 : ℝ) := by
      have hm := mul_le_mul hexp_ub hnum1 (norm_nonneg _) (by norm_num)
      linarith
    have hden : (9 / 4 : ℝ) ^ 2 ≤ ‖denomBG 1 (1 / 2 : ℂ) (Complex.exp (-z))‖ ^ 2 := by
      nlinarith
    have hden_pos : (0 : ℝ) < ‖denomBG 1 (1 / 2 : ℂ) (Complex.exp (-z))‖ ^ 2 := by positivity
    rw [div_le_iff₀ hden_pos]
    linarith
  have hD_ne : denomBG 1 (1 / 2 : ℂ) (Complex.exp (-z)) ≠ 0 := by
    intro h0; rw [h0, norm_zero] at hD_lb; linarith
  have hderiv : HasDerivAt fHalf (dfHalf z) z := by
    have hneg : HasDerivAt (fun t : ℂ => -t) (-1) z := (hasDerivAt_id' z).neg
    have hexp : HasDerivAt (fun t : ℂ => Complex.exp (-t)) (Complex.exp (-z) * -1) z :=
      (Complex.hasDerivAt_exp (-z)).comp z hneg
    have hexp2 : HasDerivAt (fun t : ℂ => Complex.exp (-t) * Complex.exp (-t))
        ((Complex.exp (-z) * -1) * Complex.exp (-z) + Complex.exp (-z) * (Complex.exp (-z) * -1)) z :=
      hexp.mul hexp
    have hDd : HasDerivAt (fun t : ℂ => 1 + 1 * Complex.exp (-t) + (1 / 2 : ℂ) * (Complex.exp (-t) * Complex.exp (-t)))
        (1 * (Complex.exp (-z) * -1) + (1 / 2 : ℂ) * ((Complex.exp (-z) * -1) * Complex.exp (-z) +
          Complex.exp (-z) * (Complex.exp (-z) * -1))) z :=
      ((hexp.const_mul 1).const_add 1).add (hexp2.const_mul (1 / 2 : ℂ))
    have hD_eq : 1 + 1 * Complex.exp (-z) + (1 / 2 : ℂ) * (Complex.exp (-z) * Complex.exp (-z)) =
        denomBG 1 (1 / 2 : ℂ) (Complex.exp (-z)) := by unfold denomBG; ring
    have hdiv := ((hasDerivAt_const z (4 : ℂ)).div hDd (by rwa [hD_eq])).const_add 1
    have hfn : fHalf = fun t : ℂ =>
        1 + 4 / (1 + 1 * Complex.exp (-t) + (1 / 2 : ℂ) * (Complex.exp (-t) * Complex.exp (-t))) := by
      funext t; unfold fHalf sigBG denomBG; ring
    rw [hfn]
    refine hdiv.congr_deriv ?_
    unfold dfHalf dSigBG dDenomBG
    rw [hD_eq]
    have hD2_ne : denomBG 1 (1 / 2 : ℂ) (Complex.exp (-z)) ^ 2 ≠ 0 := pow_ne_zero 2 hD_ne
    rw [div_eq_div_iff hD2_ne hD2_ne]
    ring
  exact ⟨hD_lb, hD_ub, hdf_ub, hderiv⟩

/-- **Theorem 4 (Multivariate `2 × 2` `ℂ²` Vector Meromorphic Sigmoid Isolation Certificate):**
    Escaping Hartogs' codimension-1 non-isolation in `ℂ²`, the coupled 2-component vector
    meromorphic sigmoid system `(P2D_1 z, P2D_2 z) = (fHalf z.1, fHalf z.2)` admits a UNIQUE
    isolated root `z* = (z₁*, z₂*) ∈ Metric.closedBall (0, 0) (1/32)` (`K_2D = 5/16 < 1/2`),
    with `z* ≠ (0, 0)`, `GvecC2 z* = (0, 0)`, and certified non-vanishing `2 × 2` Darboux
    Jacobian determinant `180 < ‖detDarbouxJacobianC2 z*‖` (`det J_G(z*) ≠ 0`). -/
theorem T_C2_VECTOR_SIGMOID_hartogs_isolation_verified :
    ∃! z : ℂ × ℂ, z ∈ Metric.closedBall (0 : ℂ × ℂ) (1 / 32 : ℝ) ∧
      P2D_1 z = fHalf z.1 ∧ P2D_2 z = fHalf z.2 ∧
      z ≠ (0 : ℂ × ℂ) ∧
      GvecC2 z = (0 : ℂ × ℂ) ∧
      (180 : ℝ) < ‖detDarbouxJacobianC2 z‖ ∧
      detDarbouxJacobianC2 z ≠ 0 := by
  let T2 : ℂ × ℂ → ℂ × ℂ := fun z =>
    ((1 / 8 : ℂ) * (fHalf z.1 - (63 / 25 : ℂ)) + (1 / 16 : ℂ) * z.2,
     (1 / 8 : ℂ) * (fHalf z.2 - (13 / 5 : ℂ) - (2 / 25 : ℂ) * Complex.I) - (Complex.I / 16) * z.1)
  have hf_lip : ∀ u ∈ Metric.closedBall (0 : ℂ) (1 / 32 : ℝ),
      ∀ v ∈ Metric.closedBall (0 : ℂ) (1 / 32 : ℝ), ‖fHalf v - fHalf u‖ ≤ 2 * ‖v - u‖ := by
    intro u hu v hv
    let γ : ℝ → ℂ := fun t => u + t • (v - u)
    have hγ_norm : ∀ t ∈ Set.Icc (0 : ℝ) 1, ‖γ t‖ ≤ (1 / 32 : ℝ) := by
      intro t ht
      rw [Metric.mem_closedBall, dist_zero_right] at hu hv
      have hcomb : γ t = (1 - t) • u + t • v := by
        dsimp only [γ]; rw [Complex.real_smul, Complex.real_smul, Complex.real_smul]; push_cast; ring
      rw [hcomb]
      have ht0 : 0 ≤ t := ht.1
      have ht1 : 0 ≤ 1 - t := by linarith [ht.2]
      calc ‖(1 - t) • u + t • v‖
          ≤ ‖(1 - t) • u‖ + ‖t • v‖ := norm_add_le _ _
        _ = (1 - t) * ‖u‖ + t * ‖v‖ := by
            rw [norm_smul, norm_smul, Real.norm_of_nonneg ht1, Real.norm_of_nonneg ht0]
        _ ≤ (1 - t) * (1 / 32 : ℝ) + t * (1 / 32 : ℝ) := by nlinarith
        _ = (1 / 32 : ℝ) := by ring
    have hγ_deriv : ∀ t : ℝ, HasDerivAt γ (v - u) t := fun t => by
      have h1 : HasDerivAt (fun s : ℝ => u + s • (v - u)) ((1 : ℝ) • (v - u)) t :=
        ((hasDerivAt_id t).smul_const (v - u)).const_add u
      rwa [one_smul] at h1
    have hmv := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := fHalf ∘ γ) (f' := fun t => (v - u) * dfHalf (γ t)) (s := Set.Icc (0 : ℝ) 1) (C := 2 * ‖v - u‖)
      (fun t ht => by
        have hd := (hasDerivAt_fHalf_near_zero (hγ_norm t ht)).2.2.2
        exact (by simpa [smul_eq_mul] using hd.scomp t (hγ_deriv t) : HasDerivAt (fHalf ∘ γ) _ t).hasDerivWithinAt)
      (fun t ht => by
        rw [norm_mul, mul_comm]
        exact mul_le_mul_of_nonneg_right (hasDerivAt_fHalf_near_zero (hγ_norm t ht)).2.2.1 (norm_nonneg _))
      (convex_Icc (0 : ℝ) 1)
      (by simp : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1)
      (by simp : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1)
    have h0 : (fHalf ∘ γ) 0 = fHalf u := by simp [γ]
    have h1 : (fHalf ∘ γ) 1 = fHalf v := by simp [γ]
    rw [h0, h1] at hmv
    simpa using hmv
  have hT2_lip : ∀ x ∈ Metric.closedBall (0 : ℂ × ℂ) (1 / 32 : ℝ),
      ∀ y ∈ Metric.closedBall (0 : ℂ × ℂ) (1 / 32 : ℝ),
      ‖T2 y - T2 x‖ ≤ (5 / 16 : ℝ) * ‖y - x‖ := by
    intro x hx y hy
    have hx1 : x.1 ∈ Metric.closedBall (0 : ℂ) (1 / 32 : ℝ) := by
      rw [Metric.mem_closedBall, dist_zero_right] at hx ⊢
      exact (le_max_left ‖x.1‖ ‖x.2‖).trans hx
    have hx2 : x.2 ∈ Metric.closedBall (0 : ℂ) (1 / 32 : ℝ) := by
      rw [Metric.mem_closedBall, dist_zero_right] at hx ⊢
      exact (le_max_right ‖x.1‖ ‖x.2‖).trans hx
    have hy1 : y.1 ∈ Metric.closedBall (0 : ℂ) (1 / 32 : ℝ) := by
      rw [Metric.mem_closedBall, dist_zero_right] at hy ⊢
      exact (le_max_left ‖y.1‖ ‖y.2‖).trans hy
    have hy2 : y.2 ∈ Metric.closedBall (0 : ℂ) (1 / 32 : ℝ) := by
      rw [Metric.mem_closedBall, dist_zero_right] at hy ⊢
      exact (le_max_right ‖y.1‖ ‖y.2‖).trans hy
    rw [Prod.norm_def]
    refine max_le ?_ ?_
    · have hc1 : (T2 y - T2 x).1 = (1 / 8 : ℂ) * (fHalf y.1 - fHalf x.1) + (1 / 16 : ℂ) * (y.2 - x.2) := by
        dsimp only [T2]; simp only [Prod.fst_sub]; ring
      rw [hc1]
      have htri := norm_add_le ((1 / 8 : ℂ) * (fHalf y.1 - fHalf x.1)) ((1 / 16 : ℂ) * (y.2 - x.2))
      rw [norm_mul, norm_mul, show ‖(1 / 8 : ℂ)‖ = 1 / 8 by norm_num,
          show ‖(1 / 16 : ℂ)‖ = 1 / 16 by norm_num] at htri
      have hl1 := hf_lip x.1 hx1 y.1 hy1
      have hm1 : ‖y.1 - x.1‖ ≤ ‖y - x‖ := le_max_left ‖y.1 - x.1‖ ‖y.2 - x.2‖
      have hm2 : ‖y.2 - x.2‖ ≤ ‖y - x‖ := le_max_right ‖y.1 - x.1‖ ‖y.2 - x.2‖
      linarith
    · have hc2 : (T2 y - T2 x).2 = (1 / 8 : ℂ) * (fHalf y.2 - fHalf x.2) - (Complex.I / 16) * (y.1 - x.1) := by
        dsimp only [T2]; simp only [Prod.snd_sub]; ring
      rw [hc2]
      have htri := norm_sub_le ((1 / 8 : ℂ) * (fHalf y.2 - fHalf x.2)) ((Complex.I / 16) * (y.1 - x.1))
      rw [norm_mul, norm_mul, show ‖(1 / 8 : ℂ)‖ = 1 / 8 by norm_num,
          norm_div, Complex.norm_I, show ‖(16 : ℂ)‖ = 16 by norm_num] at htri
      have hl2 := hf_lip x.2 hx2 y.2 hy2
      have hm1 : ‖y.1 - x.1‖ ≤ ‖y - x‖ := le_max_left ‖y.1 - x.1‖ ‖y.2 - x.2‖
      have hm2 : ‖y.2 - x.2‖ ≤ ‖y - x‖ := le_max_right ‖y.1 - x.1‖ ‖y.2 - x.2‖
      linarith
  have hf0 : fHalf 0 = (13 / 5 : ℂ) := by
    unfold fHalf sigBG denomBG; simp; norm_num
  have hT2_0 : ‖T2 (0 : ℂ × ℂ) - (0 : ℂ × ℂ)‖ ≤ (1 - (5 / 16 : ℝ)) * (1 / 32 : ℝ) := by
    rw [sub_zero, Prod.norm_def]
    have h1 : (T2 (0 : ℂ × ℂ)).1 = (1 / 100 : ℂ) := by
      dsimp only [T2]; simp only [Prod.fst_zero, Prod.snd_zero, hf0]; norm_num
    have h2 : (T2 (0 : ℂ × ℂ)).2 = -(1 / 100 : ℂ) * Complex.I := by
      dsimp only [T2]; simp only [Prod.fst_zero, Prod.snd_zero, hf0]; ring
    rw [h1, h2, norm_mul, norm_neg, Complex.norm_I, mul_one]
    norm_num
  obtain ⟨z_star, ⟨hz_mem, hTz⟩, huniq⟩ :=
    banach_closedBall_metric (T := T2) (x0 := (0 : ℂ × ℂ)) (r := (1 / 32 : ℝ)) (K := (5 / 16 : ℝ))
      (by norm_num) (by norm_num) (by norm_num) hT2_lip hT2_0
  have hz1_n : ‖z_star.1‖ ≤ (1 / 32 : ℝ) := by
    rw [Metric.mem_closedBall, dist_zero_right] at hz_mem
    exact (le_max_left ‖z_star.1‖ ‖z_star.2‖).trans hz_mem
  have hz2_n : ‖z_star.2‖ ≤ (1 / 32 : ℝ) := by
    rw [Metric.mem_closedBall, dist_zero_right] at hz_mem
    exact (le_max_right ‖z_star.1‖ ‖z_star.2‖).trans hz_mem
  obtain ⟨hD1_lb, hD1_ub, hdf1_ub, -⟩ := hasDerivAt_fHalf_near_zero hz1_n
  obtain ⟨hD2_lb, hD2_ub, hdf2_ub, -⟩ := hasDerivAt_fHalf_near_zero hz2_n
  have hD1_ne : denomBG 1 (1 / 2 : ℂ) (Complex.exp (-z_star.1)) ≠ 0 := by
    intro h0; rw [h0, norm_zero] at hD1_lb; linarith
  have hD2_ne : denomBG 1 (1 / 2 : ℂ) (Complex.exp (-z_star.2)) ≠ 0 := by
    intro h0; rw [h0, norm_zero] at hD2_lb; linarith
  have hT1 := congrArg Prod.fst hTz
  have hT2 := congrArg Prod.snd hTz
  have hP1_eq : P2D_1 z_star = fHalf z_star.1 := by
    dsimp only [T2] at hT1; unfold P2D_1; linear_combination -8 * hT1
  have hP2_eq : P2D_2 z_star = fHalf z_star.2 := by
    dsimp only [T2] at hT2; unfold P2D_2; linear_combination -8 * hT2
  have hne0 : z_star ≠ (0 : ℂ × ℂ) := by
    intro h0
    rw [h0] at hP1_eq
    unfold P2D_1 at hP1_eq
    simp only [Prod.fst_zero, Prod.snd_zero, hf0] at hP1_eq
    norm_num at hP1_eq
  have hb1 := generalized2_darboux_bridge 1 (1 / 2 : ℂ) (P2D_1 z_star) 8 (Complex.exp (-z_star.1)) hD1_ne
  have hb2 := generalized2_darboux_bridge 1 (1 / 2 : ℂ) (P2D_2 z_star) 8 (Complex.exp (-z_star.2)) hD2_ne
  have hg1 : interEntireBG 1 (1 / 2 : ℂ) (P2D_1 z_star) (Complex.exp (-z_star.1)) = 0 :=
    hb1.1.mp hP1_eq
  have hg2 : interEntireBG 1 (1 / 2 : ℂ) (P2D_2 z_star) (Complex.exp (-z_star.2)) = 0 :=
    hb2.1.mp hP2_eq
  have hGvec : GvecC2 z_star = (0 : ℂ × ℂ) := Prod.ext hg1 hg2
  have hdet_lb : (180 : ℝ) < ‖detDarbouxJacobianC2 z_star‖ := by
    unfold detDarbouxJacobianC2
    dsimp only
    rw [hb1.2.2 hg1, hb2.2.2 hg2]
    have hsl1 : (6 : ℝ) ≤ ‖(8 : ℂ) - dfHalf z_star.1‖ := by
      have htri : ‖(8 : ℂ)‖ ≤ ‖(8 : ℂ) - dfHalf z_star.1‖ + ‖dfHalf z_star.1‖ := by
        simpa [sub_add_cancel] using norm_add_le ((8 : ℂ) - dfHalf z_star.1) (dfHalf z_star.1)
      rw [show ‖(8 : ℂ)‖ = 8 by norm_num] at htri; linarith
    have hsl2 : (6 : ℝ) ≤ ‖(8 : ℂ) - dfHalf z_star.2‖ := by
      have htri : ‖(8 : ℂ)‖ ≤ ‖(8 : ℂ) - dfHalf z_star.2‖ + ‖dfHalf z_star.2‖ := by
        simpa [sub_add_cancel] using norm_add_le ((8 : ℂ) - dfHalf z_star.2) (dfHalf z_star.2)
      rw [show ‖(8 : ℂ)‖ = 8 by norm_num] at htri; linarith
    have hJ11 : (27 / 2 : ℝ) < ‖denomBG 1 (1 / 2 : ℂ) (Complex.exp (-z_star.1)) * (8 - dfHalf z_star.1)‖ := by
      rw [norm_mul]; nlinarith
    have hJ22 : (27 / 2 : ℝ) < ‖denomBG 1 (1 / 2 : ℂ) (Complex.exp (-z_star.2)) * (8 - dfHalf z_star.2)‖ := by
      rw [norm_mul]; nlinarith
    have hdiag : (729 / 4 : ℝ) <
        ‖(denomBG 1 (1 / 2 : ℂ) (Complex.exp (-z_star.1)) * (8 - dfHalf z_star.1)) *
          (denomBG 1 (1 / 2 : ℂ) (Complex.exp (-z_star.2)) * (8 - dfHalf z_star.2))‖ := by
      rw [norm_mul]; nlinarith
    have hoff :
        ‖(-(1 / 2 : ℂ) * denomBG 1 (1 / 2 : ℂ) (Complex.exp (-z_star.1))) *
          ((Complex.I / 2) * denomBG 1 (1 / 2 : ℂ) (Complex.exp (-z_star.2)))‖ ≤ (121 / 64 : ℝ) := by
      rw [norm_mul, norm_mul, norm_mul, norm_neg, show ‖(1 / 2 : ℂ)‖ = 1 / 2 by norm_num,
          norm_div, Complex.norm_I, show ‖(2 : ℂ)‖ = 2 by norm_num]
      nlinarith [norm_nonneg (denomBG 1 (1 / 2 : ℂ) (Complex.exp (-z_star.1))),
                 norm_nonneg (denomBG 1 (1 / 2 : ℂ) (Complex.exp (-z_star.2)))]
    have htri := norm_sub_le
      ((denomBG 1 (1 / 2 : ℂ) (Complex.exp (-z_star.1)) * (8 - dfHalf z_star.1)) *
        (denomBG 1 (1 / 2 : ℂ) (Complex.exp (-z_star.2)) * (8 - dfHalf z_star.2)) -
       (-(1 / 2 : ℂ) * denomBG 1 (1 / 2 : ℂ) (Complex.exp (-z_star.1))) *
        ((Complex.I / 2) * denomBG 1 (1 / 2 : ℂ) (Complex.exp (-z_star.2))))
      (-((-(1 / 2 : ℂ) * denomBG 1 (1 / 2 : ℂ) (Complex.exp (-z_star.1))) *
         ((Complex.I / 2) * denomBG 1 (1 / 2 : ℂ) (Complex.exp (-z_star.2)))))
    rw [sub_neg_eq_add, sub_add_cancel, norm_neg] at htri
    change (180 : ℝ) < ‖_ - _‖
    unfold dfHalf at hdiag htri
    linarith
  have hdet_ne : detDarbouxJacobianC2 z_star ≠ 0 := by
    intro h0; rw [h0, norm_zero] at hdet_lb; linarith
  refine ⟨z_star, ⟨hz_mem, hP1_eq, hP2_eq, hne0, hGvec, hdet_lb, hdet_ne⟩, ?_⟩
  rintro y ⟨hy_mem, hy1, hy2, -, -, -, -⟩
  have hTy : T2 y = y := by
    refine Prod.ext ?_ ?_
    · dsimp only [T2]; rw [← hy1]; unfold P2D_1; ring
    · dsimp only [T2]; rw [← hy2]; unfold P2D_2; ring
  exact huniq y ⟨hy_mem, hTy⟩

end MultivariateC2VectorSigmoid

end SparseTaylorGraftAndBrokenSymmetryVortexCert

#print axioms SparseTaylorGraftAndBrokenSymmetryVortexCert.taylor_graft_recenter_exact
#print axioms SparseTaylorGraftAndBrokenSymmetryVortexCert.deg3_taylor_graft_recenter_and_cocycle
#print axioms SparseTaylorGraftAndBrokenSymmetryVortexCert.Pgraft_overlap_agreement_exact
#print axioms SparseTaylorGraftAndBrokenSymmetryVortexCert.Pgraft_darboux_bridge
#print axioms SparseTaylorGraftAndBrokenSymmetryVortexCert.complex_pole_shift_exact
#print axioms SparseTaylorGraftAndBrokenSymmetryVortexCert.polynomial_vortical_sigmoid_bridge
#print axioms SparseTaylorGraftAndBrokenSymmetryVortexCert.horikawa_pg2_newton_interior_card
#print axioms SparseTaylorGraftAndBrokenSymmetryVortexCert.T_GRAFT_VORTEX_split_half_interval_verified
#print axioms SparseTaylorGraftAndBrokenSymmetryVortexCert.T_C2_VECTOR_SIGMOID_hartogs_isolation_verified
