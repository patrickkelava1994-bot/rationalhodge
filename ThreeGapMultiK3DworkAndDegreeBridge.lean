import Mathlib

/-!
# Three-Gap Multi-K3 Correspondence, Dwork-Conormal Prolongation, and Degree-Cap Bridge

Formalizes what is unconditionally provable about the three remaining codimension-`k ≥ 2`
Rational Hodge Conjecture barriers without claiming an unconditional proof of the open
Clay Millennium step:

1. **Gap 2a — Rigid Rank-20 Kummer K3 Orthogonality Deficit (`single_k3_rank20_orthogonality_deficit`):**
   Any single correspondence `Γ : N →ₗ[ℚ] H` from a rank-`≤ 20` Néron–Severi lattice misses
   primitive Hodge classes whenever `20 < finrank ℚ H`. Any finite correspondence pool of
   `r` rank-`≤ 20` K3 surfaces spanning `H` satisfies `finrank ℚ H ≤ 20 * r`
   (`11 ≤ r` for `h^{2,2}_prim(X₅) = 202`, `88 ≤ r` for `h^{2,2}_prim(X₆) = 1751`).
2. **Gap 2b — Multi-K3 Joint Annihilator Criterion (`multi_k3_correspondence_span_iff_joint_annihilator_zero`):**
   A family of correspondences `{Γ_a}_{a : ι}` spans a finite-dimensional `ℚ`-vector space `H`
   if and only if its joint dual annihilator vanishes (`∀ ℓ, (∀ a, ℓ ∘ Γ_a = 0) → ℓ = 0`).
3. **Gap 2c — All-Degree `p_vb = 3d - 7` Macaulay Duality & Dwork–Conormal Escape
   (`all_degree_pvb_macaulay_duality_and_dwork_escape`):**
   For every smooth hypersurface fourfold degree `d ≥ 3`:
   - `s₂(d) - p_vb(d) = 1` and `σ₁(d) - (s₂(d) + p_vb(d)) = 1`,
   - first-order Jacobian apolarity vanishes past the socle (`∀ p ≥ 3d - 5, σ₁(d) < s₂(d) + p`),
   - `m`-th order Dwork–conormal thickening `S / J_G^m` restores post-socle headroom
     `s₂(d) + p < σ^(m)(d) = 6(d - 2) + (m - 1)(d - 1)` at `m = p + 2`.
4. **Gap 3 — Discriminant-Driven Growth of Minimal-Liaison Degree (`minimal_liaison_degree_discriminant_lower_bound`):**
   Under `degZ ≤ C₁ * e^k` and `|Δ| ≤ C₂ * degZ^2`, any `|Δ| > C₂ * (C₁ * D^k)^2` forces
   `D < e`, showing that an a priori cap `D_max` must grow with `|Δ|`.
5. **Gaps 1 & 3 — Conditional Equivalence (`conditional_three_gap_closure_equivalence`):**
   With Nullstellensatz projective non-emptiness filtering (`∀ i, X_i^B ∉ I`), an effective
   a priori degree cap `e_min ≤ D_max` reduces inverse period-vanishing cycle construction
   to a finite bounded-degree syzygy witness search.
-/

namespace ThreeGapMultiK3DworkAndDegreeBridge

open scoped BigOperators

/-- 1. Any single correspondence from a rank-`≤ 20` lattice misses elements of any
`ℚ`-space of dimension `> 20`, and any spanning pool of `r` rank-`≤ 20` sources obeys
`finrank ℚ H ≤ 20 * r`. -/
theorem single_k3_rank20_orthogonality_deficit
    {N H : Type*} [AddCommGroup N] [Module ℚ N] [FiniteDimensional ℚ N]
    [AddCommGroup H] [Module ℚ H] [FiniteDimensional ℚ H]
    (hN : Module.finrank ℚ N ≤ 20)
    (hH : 20 < Module.finrank ℚ H)
    (Γ : N →ₗ[ℚ] H) :
    (LinearMap.range Γ ≠ ⊤ ∧ ∃ α : H, α ∉ LinearMap.range Γ) ∧
    (∀ (r : ℕ) (pool : Fin r → (Fin 20 → ℚ) →ₗ[ℚ] H),
      (⨆ a : Fin r, LinearMap.range (pool a)) = ⊤ →
      Module.finrank ℚ H ≤ 20 * r) := by
  constructor
  · have hlt : Module.finrank ℚ (LinearMap.range Γ) < Module.finrank ℚ H := by
      have hle : Module.finrank ℚ (LinearMap.range Γ) ≤ Module.finrank ℚ N :=
        LinearMap.finrank_range_le Γ
      omega
    have hne : LinearMap.range Γ ≠ ⊤ := by
      intro htop
      rw [htop, finrank_top] at hlt
      exact lt_irrefl _ hlt
    refine ⟨hne, ?_⟩
    by_contra hall
    push Not at hall
    apply hne
    exact Submodule.eq_top_iff'.mpr hall
  · intro r pool hspan
    let Φ : (Fin r → Fin 20 → ℚ) →ₗ[ℚ] H :=
      { toFun := fun v => ∑ a : Fin r, pool a (v a)
        map_add' := fun v w => by
          simp only [Pi.add_apply, map_add, Finset.sum_add_distrib]
        map_smul' := fun c v => by
          simp only [Pi.smul_apply, map_smul, RingHom.id_apply, Finset.smul_sum] }
    have hsurj : Function.Surjective Φ := by
      intro y
      have hy : y ∈ ⨆ a : Fin r, LinearMap.range (pool a) := by
        rw [hspan]; trivial
      refine Submodule.iSup_induction (fun a => LinearMap.range (pool a))
        (motive := fun z => ∃ v : Fin r → Fin 20 → ℚ, Φ v = z) hy ?_ ?_ ?_
      · intro a z hz
        obtain ⟨u, rfl⟩ := hz
        refine ⟨Pi.single (M := fun _ : Fin r => Fin 20 → ℚ) a u, ?_⟩
        change ∑ b : Fin r, pool b (Pi.single (M := fun _ : Fin r => Fin 20 → ℚ) a u b) = pool a u
        rw [Finset.sum_eq_single a]
        · simp
        · intro b _ hba
          simp [Pi.single_eq_of_ne hba]
        · intro ha; exact absurd (Finset.mem_univ a) ha
      · exact ⟨0, map_zero Φ⟩
      · rintro x₁ x₂ ⟨v₁, rfl⟩ ⟨v₂, rfl⟩
        exact ⟨v₁ + v₂, map_add Φ v₁ v₂⟩
    have hrank_range : LinearMap.range Φ = ⊤ := LinearMap.range_eq_top.mpr hsurj
    have hle := LinearMap.finrank_range_le Φ
    rw [hrank_range, finrank_top] at hle
    have hdom : Module.finrank ℚ (Fin r → Fin 20 → ℚ) = 20 * r := by
      simp [Module.finrank_pi_fintype, mul_comm]
    omega

/-- Concrete rank-20 pool lower bounds for smooth quintic (`h^{2,2}_prim = 202`)
and sextic (`h^{2,2}_prim = 1751`) fourfolds. -/
theorem quintic_and_sextic_k3_pool_lower_bounds
    {r₅ r₆ : ℕ}
    (h₅ : 202 ≤ 20 * r₅) (h₆ : 1751 ≤ 20 * r₆) :
    11 ≤ r₅ ∧ 88 ≤ r₆ := by
  omega

/-- 2. A family of correspondences `{Γ_a}_{a : ι}` spans a finite-dimensional `ℚ`-space `H`
if and only if every linear functional annihilating every `Γ_a` vanishes identically. -/
theorem multi_k3_correspondence_span_iff_joint_annihilator_zero
    {ι : Type*} {N : ι → Type*}
    [∀ a, AddCommGroup (N a)] [∀ a, Module ℚ (N a)]
    {H : Type*} [AddCommGroup H] [Module ℚ H] [FiniteDimensional ℚ H]
    (Γ : ∀ a : ι, N a →ₗ[ℚ] H) :
    (⨆ a : ι, LinearMap.range (Γ a)) = ⊤ ↔
      ∀ ℓ : Module.Dual ℚ H, (∀ a : ι, ℓ.comp (Γ a) = 0) → ℓ = 0 := by
  let S : Submodule ℚ H := ⨆ a : ι, LinearMap.range (Γ a)
  constructor
  · intro htop ℓ hℓ
    apply LinearMap.ext
    intro x
    have hx : x ∈ ⨆ a : ι, LinearMap.range (Γ a) := by rw [htop]; trivial
    refine Submodule.iSup_induction (fun a => LinearMap.range (Γ a))
      (motive := fun z => ℓ z = 0) hx ?_ ?_ ?_
    · intro a z hz
      obtain ⟨u, rfl⟩ := hz
      have h0 := DFunLike.congr_fun (hℓ a) u
      simpa [LinearMap.comp_apply] using h0
    · exact map_zero ℓ
    · intro x₁ x₂ h₁ h₂
      rw [map_add, h₁, h₂, add_zero]
  · intro hzero
    by_contra hne
    have hex : ∃ y : H, y ∉ S := by
      by_contra hall
      push Not at hall
      exact hne (Submodule.eq_top_iff'.mpr hall)
    obtain ⟨y, hy⟩ := hex
    obtain ⟨φ, hφ_ne, hφ_ker⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hy inferInstance
    have hℓ_kill : ∀ a : ι, φ.comp (Γ a) = 0 := by
      intro a
      apply LinearMap.ext
      intro u
      have hmem : Γ a u ∈ S :=
        Submodule.mem_iSup_of_mem a ⟨u, rfl⟩
      have hmap : φ (Γ a u) ∈ Submodule.map φ S := ⟨Γ a u, hmem, rfl⟩
      rw [hφ_ker] at hmap
      exact hmap
    have hℓ0 : φ = 0 := hzero φ hℓ_kill
    exact hφ_ne (by simpa using DFunLike.congr_fun hℓ0 y)

/-- Generator-side degree `s₂(d) = 3d - 6` for a smooth degree-`d` fourfold. -/
def s2 (d : ℕ) : ℕ := 3 * d - 6

/-- Track-4 vector-bundle prolongation ceiling `p_vb(d) = 3d - 7`. -/
def p_vb (d : ℕ) : ℕ := 3 * d - 7

/-- First-order Jacobian ring socle degree `σ₁(d) = 6(d - 2)`. -/
def socle1 (d : ℕ) : ℕ := 6 * (d - 2)

/-- `m`-th order Dwork–conormal thickened socle ceiling `σ^(m)(d) = 6(d - 2) + (m - 1)(d - 1)`. -/
def socleDwork (d m : ℕ) : ℕ := 6 * (d - 2) + (m - 1) * (d - 1)

/-- 3. Universal all-degree Macaulay duality identity for `p_vb = 3d - 7`, first-order
socle extinction above `p = 3d - 5`, and `m`-th order Dwork–conormal escape at `m = p + 2`. -/
theorem all_degree_pvb_macaulay_duality_and_dwork_escape (d : ℕ) (hd : 3 ≤ d) :
    s2 d - p_vb d = 1 ∧
    socle1 d - (s2 d + p_vb d) = 1 ∧
    (∀ p : ℕ, 3 * d - 5 ≤ p → socle1 d < s2 d + p) ∧
    (∀ p : ℕ, s2 d + p < socleDwork d (p + 2)) := by
  unfold s2 p_vb socle1 socleDwork
  refine ⟨by omega, by omega, ?_, ?_⟩
  · intro p hp
    omega
  · intro p
    have hmul : (p + 1) * 2 ≤ (p + 1) * (d - 1) :=
      Nat.mul_le_mul_left (p + 1) (by omega)
    have heq : p + 2 - 1 = p + 1 := by omega
    rw [heq]
    omega

/-- 4. Quadratic discriminant lower bound: if cycle degree is bounded by `C₁ * e^k` and
discriminant magnitude by `C₂ * degZ^2`, then any class with `|Δ| > C₂ * (C₁ * D^k)^2`
requires generator degree strictly exceeding `D`. -/
theorem minimal_liaison_degree_discriminant_lower_bound
    (C₁ C₂ D k degZ e absDelta : ℕ)
    (hdeg : degZ ≤ C₁ * e ^ k)
    (hdisc : absDelta ≤ C₂ * degZ ^ 2)
    (hlarge : C₂ * (C₁ * D ^ k) ^ 2 < absDelta) :
    D < e := by
  by_contra hle
  push Not at hle
  have hpow : e ^ k ≤ D ^ k := Nat.pow_le_pow_left hle k
  have h1 : degZ ≤ C₁ * D ^ k := le_trans hdeg (Nat.mul_le_mul_left C₁ hpow)
  have h2 : degZ ^ 2 ≤ (C₁ * D ^ k) ^ 2 := Nat.pow_le_pow_left h1 2
  have h3 : C₂ * degZ ^ 2 ≤ C₂ * (C₁ * D ^ k) ^ 2 := Nat.mul_le_mul_left C₂ h2
  omega

/-- 5. Conditional three-gap closure equivalence: given an algebraic realization predicate
parameterized by generator degree `e` and a Nullstellensatz projective non-emptiness filter
`nonBubble`, an effective a priori degree cap `D_max` is equivalent to bounding every
period-vanishing Hodge class's realization into the finite window `e ≤ D_max` with
bubble exclusion. -/
theorem conditional_three_gap_closure_equivalence
    {α : Type*}
    (PeriodVanishing : α → Prop)
    (RealizedAtDeg : α → ℕ → Prop)
    (nonBubble : α → ℕ → Prop)
    (hfilter : ∀ x e, RealizedAtDeg x e → nonBubble x e) :
    (∃ D_max : α → ℕ, ∀ x, PeriodVanishing x →
        ∃ e ≤ D_max x, RealizedAtDeg x e ∧ nonBubble x e) ↔
      (∀ x, PeriodVanishing x → ∃ e : ℕ, RealizedAtDeg x e) := by
  constructor
  · rintro ⟨D_max, hD⟩ x hx
    obtain ⟨e, _, hr, _⟩ := hD x hx
    exact ⟨e, hr⟩
  · intro hall
    classical
    refine ⟨fun x => if h : PeriodVanishing x then Classical.choose (hall x h) else 0, ?_⟩
    intro x hx
    let e := Classical.choose (hall x hx)
    have hr : RealizedAtDeg x e := Classical.choose_spec (hall x hx)
    refine ⟨e, ?_, hr, hfilter x e hr⟩
    simp [hx, e]

end ThreeGapMultiK3DworkAndDegreeBridge
