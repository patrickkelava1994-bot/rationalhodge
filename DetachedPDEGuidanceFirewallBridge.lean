import CliffordHexeractCertifiedPDEReduction
import SpiralScrollEnvelopeFusionBridge
import Mathlib

/-!
# Detached Non-Backpropagated PDE Guidance Firewall & Blind Divisor Discovery
(`DetachedPDEGuidanceFirewallBridge.lean`)

Toolchain: `leanprover/lean4:v4.33.1`.
Discipline: Zero `sorry`, zero `sorryAx`, zero `native_decide`, zero custom axioms,
zero warnings (`[propext, Classical.choice, Quot.sound]` only).

Formalizes the strict zero-backprop orthogonality firewall matching
`hexeract_pde_resolver.HexeractPDEResolverDropIn`:
1. `detached_guidance_zero_backprop_firewall_and_strict_gain`
2. `detached_guidance_preserves_armijo_telescoping_bound`
3. `degree_one_impossibility_vs_degree_two_proper_divisor_on_X_S22`
4. `ursell_detached_guidance_selects_minimal_sufficient_degree`
-/

namespace DetachedPDEGuidanceFirewallBridge

open scoped BigOperators
open MvPolynomial

section FirewallAndArmijo

/-- **Theorem 1 — Zero-Backprop Firewall & Strict Optimal-Guidance Gain:**
1. Treating the PDE guidance domain `g_det` as a strictly detached constant (`target_loss = 0`)
   leaves the derivative of the trainable task loss `L_train` completely unchanged.
2. For any unguided prediction `h₀`, target `h_star`, and detached PDE guidance vector `u_pde`
   with nonzero alignment `ip = ⟨h_star - h₀, u_pde⟩ ≠ 0`, the optimal learnable guidance gain
   `γ_opt = ip / ‖u_pde‖²` strictly decreases the squared prediction error by exactly `ip² / ‖u_pde‖²`. -/
theorem detached_guidance_zero_backprop_firewall_and_strict_gain
    {N : ℕ} (L_train : ℝ → ℝ) (θ dθ g_det : ℝ)
    (hL : HasDerivAt L_train dθ θ)
    (h₀ h_star u_pde : Fin N → ℝ)
    (hip : (∑ i : Fin N, (h_star i - h₀ i) * u_pde i) ≠ 0) :
    let ip : ℝ := ∑ i : Fin N, (h_star i - h₀ i) * u_pde i
    let nu : ℝ := ∑ i : Fin N, (u_pde i) ^ 2
    let γ_opt : ℝ := ip / nu
    HasDerivAt (fun _ : ℝ => g_det) 0 θ ∧
    HasDerivAt (fun t : ℝ => L_train t + 0 * g_det) dθ θ ∧
    0 < nu ∧
    (∑ i : Fin N, (h₀ i + γ_opt * u_pde i - h_star i) ^ 2) =
      (∑ i : Fin N, (h₀ i - h_star i) ^ 2) - ip ^ 2 / nu ∧
    (∑ i : Fin N, (h₀ i + γ_opt * u_pde i - h_star i) ^ 2) <
      (∑ i : Fin N, (h₀ i - h_star i) ^ 2) := by
  intro ip nu γ_opt
  have hnu_nn : 0 ≤ nu := Finset.sum_nonneg fun i _ => sq_nonneg (u_pde i)
  have hnu_pos : 0 < nu := by
    by_contra hle
    push Not at hle
    have hnu0 : nu = 0 := le_antisymm hle hnu_nn
    have hall : ∀ i ∈ Finset.univ, (u_pde i) ^ 2 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => sq_nonneg (u_pde i))).mp hnu0
    have hip0 : ip = 0 := Finset.sum_eq_zero fun i hi => by
      have hui : u_pde i = 0 := sq_eq_zero_iff.mp (hall i hi)
      simp [hui]
    exact hip hip0
  have heq_err :
      (∑ i : Fin N, (h₀ i + γ_opt * u_pde i - h_star i) ^ 2) =
      (∑ i : Fin N, (h₀ i - h_star i) ^ 2) - ip ^ 2 / nu := by
    have hexp :
        (∑ i : Fin N, (h₀ i + γ_opt * u_pde i - h_star i) ^ 2) =
        (∑ i : Fin N, (h₀ i - h_star i) ^ 2) -
        2 * γ_opt * ip + γ_opt ^ 2 * nu := by
      have hterm : ∀ i : Fin N,
          (h₀ i + γ_opt * u_pde i - h_star i) ^ 2 =
            (h₀ i - h_star i) ^ 2 -
            2 * γ_opt * ((h_star i - h₀ i) * u_pde i) +
            γ_opt ^ 2 * (u_pde i) ^ 2 := fun i => by ring
      simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
      rfl
    rw [hexp]
    dsimp only [γ_opt]
    field_simp [hnu_pos.ne']
    ring
  have hgain_pos : 0 < ip ^ 2 / nu := div_pos (sq_pos_of_ne_zero hip) hnu_pos
  have hzero_deriv : HasDerivAt (fun _ : ℝ => g_det) 0 θ := hasDerivAt_const θ g_det
  have hsum_deriv : HasDerivAt (fun t : ℝ => L_train t + 0 * g_det) dθ θ := by
    simpa only [zero_mul, add_zero] using hL
  exact ⟨hzero_deriv, hsum_deriv, hnu_pos, heq_err, by linarith⟩

/-- **Theorem 2 — Detached-Guidance Armijo Telescoping Bound:**
Even when the detached PDE guidance snapshot refreshes between steps with drift
`L(θ_{t+1}, g_{t+1}) - L(θ_{t+1}, g_t) ≤ η_t`, step-wise Armijo decrease on the
frozen guidance domain guarantees the exact telescoping bound on cumulative squared gradients. -/
theorem detached_guidance_preserves_armijo_telescoping_bound
    (L_guided : ℕ → ℕ → ℝ) (grad_sq η : ℕ → ℝ) (c₁ α : ℝ)
    (harmijo : ∀ t : ℕ, L_guided (t + 1) t ≤ L_guided t t - c₁ * α * grad_sq t)
    (hdrift : ∀ t : ℕ, L_guided (t + 1) (t + 1) - L_guided (t + 1) t ≤ η t) :
    ∀ T : ℕ,
      c₁ * α * (∑ t ∈ Finset.range T, grad_sq t) ≤
        L_guided 0 0 - L_guided T T + ∑ t ∈ Finset.range T, η t := by
  intro T
  induction T with
  | zero => simp
  | succ t ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ, mul_add]
    have h1 := harmijo t
    have h2 := hdrift t
    linarith

end FirewallAndArmijo

section BlindDivisorOnXS22

/-- Explicit off-scroll point `[0, 1, 0, 0, 0, 0]` lying on the quartic fourfold `X_S22`
but outside the `S(2,2)` scroll (`sF 0` evaluates to `-1 ≠ 0`). -/
def z_off : Fin 6 → ℂ := ![0, 1, 0, 0, 0, 0]

/-- **Theorem 3 — Degree-1 Impossibility vs. Proper Degree-2 Cartier Divisor on `X_S22`:**
1. Every nonzero degree-1 linear form fails to vanish on `S(2,2)`.
2. Every linear combination `∑ wᵢ sFᵢ` of the degree-2 scroll minors vanishes identically on `S(2,2)`.
3. The point `z_off = ![0, 1, 0, 0, 0, 0]` is nonzero, lies on `X_S22 = V(sG_env)`, and satisfies
   `eval z_off (sF 0) = -1 ≠ 0`, certifying `X_S22 ∩ V(sF 0) ⊂neq X_S22` is a proper divisor. -/
theorem degree_one_impossibility_vs_degree_two_proper_divisor_on_X_S22 :
    (∀ L : Fin 6 → ℂ, L ≠ 0 →
      ∃ k : Fin 6,
        MvPolynomial.eval (SpiralScrollEnvelopeFusionBridge.spanPt k)
          (∑ j : Fin 6, MvPolynomial.C (L j) * MvPolynomial.X j) ≠ 0) ∧
    (∀ (w : Fin 6 → ℂ) (u v a b : ℂ),
      MvPolynomial.eval (SpiralScrollEnvelopeFusionBridge.scrollPt u v a b)
        (∑ i : Fin 6, MvPolynomial.C (w i) * SpiralScrollEnvelopeFusionBridge.sF i) = 0) ∧
    z_off ≠ 0 ∧
    MvPolynomial.eval z_off SpiralScrollEnvelopeFusionBridge.sG_env = 0 ∧
    MvPolynomial.eval z_off (SpiralScrollEnvelopeFusionBridge.sF 0) = -1 ∧
    MvPolynomial.eval z_off (SpiralScrollEnvelopeFusionBridge.sF 0) ≠ 0 := by
  obtain ⟨_, _, _, _, _, hfull, _, _⟩ :=
    SpiralScrollEnvelopeFusionBridge.scroll_S22_full_P5_envelope_certificate
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro L hL
    by_contra hall
    push Not at hall
    have hall' : ∀ k : Fin 6,
        (∑ j : Fin 6, L j * SpiralScrollEnvelopeFusionBridge.spanPt k j) = 0 := by
      intro k
      have hk := hall k
      simpa [map_sum, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X] using hk
    exact hL (hfull L hall')
  · intro w u v a b
    rw [map_sum]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [map_mul, MvPolynomial.eval_C]
    have hsF0 : MvPolynomial.eval (SpiralScrollEnvelopeFusionBridge.scrollPt u v a b)
        (SpiralScrollEnvelopeFusionBridge.sF i) = 0 := by
      fin_cases i <;>
        simp [SpiralScrollEnvelopeFusionBridge.sF, SpiralScrollEnvelopeFusionBridge.scrollPt,
          SpiralScrollEnvelopeFusionBridge.pVer, SpiralScrollEnvelopeFusionBridge.qVer] <;>
        ring
    rw [hsF0, mul_zero]
  · intro h0
    have := congrFun h0 1
    simp [z_off] at this
  · unfold SpiralScrollEnvelopeFusionBridge.sG_env
    rw [map_sum, Fin.sum_univ_six]
    simp [SpiralScrollEnvelopeFusionBridge.sA, SpiralScrollEnvelopeFusionBridge.sF, z_off]
  · simp [SpiralScrollEnvelopeFusionBridge.sF, z_off]
  · simp [SpiralScrollEnvelopeFusionBridge.sF, z_off]

end BlindDivisorOnXS22

section UrsellDegreeSelection

/-- Detached Ursell guidance score combining vanishing fidelity `1 / (1 + β * δ)`
with Occam degree parsimony `-ε * e`. -/
noncomputable def ursellScore (β δ ε : ℝ) (e : ℕ) : ℝ :=
  1 / (1 + β * δ) - ε * (e : ℝ)

/-- **Theorem 4 — Ursell Detached Guidance Uniquely Selects Minimal Sufficient Degree `e_* = 2`:**
Whenever degree `e = 1` carries a positive vanishing floor `δ₁ > 0` and degree `e = 2`
achieves exact vanishing `δ₂ = 0`, any parsimony weight `0 < ε < β δ₁ / (1 + β δ₁)` makes
`e_* = 2` strictly beat both the impossible degree `e = 1` and every higher degree `e ≥ 3`. -/
theorem ursell_detached_guidance_selects_minimal_sufficient_degree
    (β δ₁ ε : ℝ) (hβ : 0 < β) (hδ₁ : 0 < δ₁) (hε_pos : 0 < ε)
    (hε_lt : ε < β * δ₁ / (1 + β * δ₁)) :
    ursellScore β δ₁ ε 1 < ursellScore β 0 ε 2 ∧
    ∀ (e : ℕ) (δ_e : ℝ), 3 ≤ e → 0 ≤ δ_e →
      ursellScore β δ_e ε e < ursellScore β 0 ε 2 := by
  have hden1 : 0 < 1 + β * δ₁ := by positivity
  refine ⟨?_, ?_⟩
  · unfold ursellScore
    have hdiff : 1 - 1 / (1 + β * δ₁) = β * δ₁ / (1 + β * δ₁) := by
      field_simp [hden1.ne']
      ring
    norm_num
    rw [one_div] at hdiff
    linarith
  · intro e δ_e he hδe
    unfold ursellScore
    have hden_e : 1 ≤ 1 + β * δ_e := by
      have : 0 ≤ β * δ_e := mul_nonneg hβ.le hδe
      linarith
    have hden_e_pos : 0 < 1 + β * δ_e := by linarith
    have hfrac_le : 1 / (1 + β * δ_e) ≤ 1 := (div_le_one hden_e_pos).mpr hden_e
    have he_cast : (2 : ℝ) < (e : ℝ) := by
      have : (2 : ℕ) < e := by omega
      exact_mod_cast this
    have hpen : ε * (2 : ℝ) < ε * (e : ℝ) := mul_lt_mul_of_pos_left he_cast hε_pos
    norm_num
    rw [one_div] at hfrac_le
    linarith

end UrsellDegreeSelection

end DetachedPDEGuidanceFirewallBridge
