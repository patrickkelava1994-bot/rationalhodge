import Mathlib

/-!
  hodge284.lean (MixedPartialVennSieveInteriorH20AndHorikawaPDEBridge)
  --------------------------------------------------------------------
  Formalizes the 3-variable mixed-partial inclusion–exclusion sieve
  `D₁₁₁ = ∂_a ∂_b ∂_c` and `D₂₂₂ = D₁₁₁² = ∂_a² ∂_b² ∂_c²` using genuine
  Mathlib `HasDerivAt` / `deriv` calculus on `ℝ³ → ℝ`:
    1. **3-Circle Venn Inclusion–Exclusion Sieve:** `D₁₁₁` annihilates all
       1-variable (`A₁(a), A₂(b), A₃(c)`) and 2-variable (`A₁₂(a,b), A₁₃(a,c), A₂₃(b,c)`)
       terms identically, leaving strictly `D₁₁₁(A_core)`;
    2. **Toric Exponential Eigenvalue & Reciprocal-Volume Ratio Law:**
       On `m_{i,j,k}(a,b,c) = exp(-(i a + j b + k c))`, `D₁₁₁ m = (-i j k) m`,
       `D₂₂₂ m = (i j k)² m`, every coordinate boundary face (`i = 0 ∨ j = 0 ∨ k = 0`)
       is annihilated, and `D₁₁₁ m / D₂₂₂ m = -1 / (i j k)` on every interior lattice point;
    3. **Reflexive `p_g = 1` K3 & 3D Horikawa `p_g = 2` Exact Annihilating PDEs:**
       - `(D₂₂₂ + D₁₁₁) D_K3 = 0` on the Dwork quartic K3 (`h^{2,0} = 1`);
       - Individual separation of BOTH `H^{2,0}` modes on the 3D Horikawa `p_g = 2`
         surface (`hodge269`), exact 9th-order PDE `(D₂₂₂ + 3 D₁₁₁ + 2)(D₁₁₁ D₃) = 0`,
         and exact `b, c`-canceling Möbius ratio `-(R + 1)/(4 R + 2) = (c₂/c₁) e^{-a}`;
    4. **3D Non-Kummer K3 Quartic (`hodge265`):** `D₁₁₁ K₃ = -10` (isolates the
       triple-coupling modulus) and `D₂₂₂ K₃ = 0`.
-/

namespace MixedPartialVennSieveInteriorH20AndHorikawaPDEBridge

/-- Coordinate partial derivatives and mixed-partial sieve operators `D₁₁₁`, `D₂₂₂` on `ℝ³ → ℝ`. -/
noncomputable def Da (F : ℝ → ℝ → ℝ → ℝ) (a b c : ℝ) : ℝ := deriv (fun t => F t b c) a
noncomputable def Db (F : ℝ → ℝ → ℝ → ℝ) (a b c : ℝ) : ℝ := deriv (fun t => F a t c) b
noncomputable def Dc (F : ℝ → ℝ → ℝ → ℝ) (a b c : ℝ) : ℝ := deriv (fun t => F a b t) c
noncomputable def D111 (F : ℝ → ℝ → ℝ → ℝ) : ℝ → ℝ → ℝ → ℝ := Da (Db (Dc F))
noncomputable def D222 (F : ℝ → ℝ → ℝ → ℝ) : ℝ → ℝ → ℝ → ℝ := D111 (D111 F)

/-- Log-amoeba toric monomial `m_{i,j,k}(a, b, c) = exp(-(i a + j b + k c))`. -/
noncomputable def monoExp (i j k a b c : ℝ) : ℝ :=
  Real.exp (-(i * a + j * b + k * c))

/-- Reflexive `p_g = 1` Dwork quartic K3 exponential polynomial. -/
noncomputable def dworkK3 (c1 a b c : ℝ) : ℝ :=
  1 + monoExp 4 0 0 a b c + monoExp 0 4 0 a b c + monoExp 0 0 4 a b c +
    c1 * monoExp 1 1 1 a b c

/-- 3D Horikawa `p_g = 2` polar exponential polynomial (`hodge269`). -/
noncomputable def horikawaPg2 (c1 c2 a b c : ℝ) : ℝ :=
  1 + monoExp 10 0 0 a b c + monoExp 0 5 0 a b c + monoExp 0 0 2 a b c +
    c1 * monoExp 1 1 1 a b c + c2 * monoExp 2 1 1 a b c

/-- 3D Non-Kummer K3 affine quartic (`hodge265`). -/
def nonkummerK3 (a b c : ℝ) : ℝ :=
  6 + 6 * a ^ 4 + 6 * b ^ 4 + 6 * c ^ 4 +
    30 * (a ^ 2 + b ^ 2 * c ^ 2) + 15 * (b ^ 2 + a ^ 2 * c ^ 2) +
    20 * (c ^ 2 + a ^ 2 * b ^ 2) - 10 * a * b * c

/-! ### Helper `HasDerivAt` Lemmas for `monoExp` -/

private lemma hasDerivAt_monoExp_c (i j k a b c : ℝ) :
    HasDerivAt (fun t => monoExp i j k a b t) ((-k) * monoExp i j k a b c) c := by
  unfold monoExp
  have hlin : HasDerivAt (fun t : ℝ => -(i * a + j * b + k * t)) (-(k * 1)) c :=
    (((hasDerivAt_id' c).const_mul k).const_add (i * a + j * b)).neg
  exact ((Real.hasDerivAt_exp _).comp c hlin).congr_deriv (by ring)

private lemma hasDerivAt_monoExp_b (i j k a b c : ℝ) :
    HasDerivAt (fun t => monoExp i j k a t c) ((-j) * monoExp i j k a b c) b := by
  unfold monoExp
  have hlin : HasDerivAt (fun t : ℝ => -(i * a + j * t + k * c)) (-(j * 1)) b :=
    ((((hasDerivAt_id' b).const_mul j).const_add (i * a)).add_const (k * c)).neg
  exact ((Real.hasDerivAt_exp _).comp b hlin).congr_deriv (by ring)

private lemma hasDerivAt_monoExp_a (i j k a b c : ℝ) :
    HasDerivAt (fun t => monoExp i j k t b c) ((-i) * monoExp i j k a b c) a := by
  unfold monoExp
  have hlin : HasDerivAt (fun t : ℝ => -(i * t + j * b + k * c)) (-(i * 1)) a :=
    ((((hasDerivAt_id' a).const_mul i).add_const (j * b)).add_const (k * c)).neg
  exact ((Real.hasDerivAt_exp _).comp a hlin).congr_deriv (by ring)

private lemma D111_monoExp_eq (i j k : ℝ) :
    D111 (monoExp i j k) = fun a b c => (-i * j * k) * monoExp i j k a b c := by
  have hDc : Dc (monoExp i j k) = fun a b c => (-k) * monoExp i j k a b c := by
    funext a b c; exact (hasDerivAt_monoExp_c i j k a b c).deriv
  have hDb : Db (Dc (monoExp i j k)) = fun a b c => (j * k) * monoExp i j k a b c := by
    funext a b c; unfold Db; rw [hDc]
    exact (((hasDerivAt_monoExp_b i j k a b c).const_mul (-k)).congr_deriv (by ring)).deriv
  funext a b c; unfold D111 Da; rw [hDb]
  exact (((hasDerivAt_monoExp_a i j k a b c).const_mul (j * k)).congr_deriv (by ring)).deriv

private lemma D111_scaled_monoExp (α i j k : ℝ) :
    D111 (fun a b c => α * monoExp i j k a b c) =
      fun a b c => α * (-i * j * k) * monoExp i j k a b c := by
  have hDc : Dc (fun a b c => α * monoExp i j k a b c) =
      fun a b c => (α * (-k)) * monoExp i j k a b c := by
    funext a b c; unfold Dc
    exact (((hasDerivAt_monoExp_c i j k a b c).const_mul α).congr_deriv (by ring)).deriv
  have hDb : Db (Dc (fun a b c => α * monoExp i j k a b c)) =
      fun a b c => (α * (j * k)) * monoExp i j k a b c := by
    funext a b c; unfold Db; rw [hDc]
    exact (((hasDerivAt_monoExp_b i j k a b c).const_mul (α * (-k))).congr_deriv (by ring)).deriv
  funext a b c; unfold D111 Da; rw [hDb]
  exact (((hasDerivAt_monoExp_a i j k a b c).const_mul (α * (j * k))).congr_deriv (by ring)).deriv

/-- **Theorem 1 (3-Circle Venn Inclusion–Exclusion Mixed-Partial Sieve):**
    For any 3-circle decomposition `A_venn(a,b,c) = f(a) + g(b) + h(c) + u(a,b) + v(a,c) + w(b,c) + core(a,b,c)`
    with differentiable summands along the partial-derivative axes, `D₁₁₁` kills ALL 1-circle
    and ALL pairwise-overlap terms identically, leaving `D₁₁₁ A_venn = D₁₁₁ core`! -/
theorem venn_3circle_mixed_partial_sieve
    (f g h : ℝ → ℝ) (u v w : ℝ → ℝ → ℝ) (core : ℝ → ℝ → ℝ → ℝ)
    (hh : ∀ c, DifferentiableAt ℝ h c)
    (hv : ∀ a c, DifferentiableAt ℝ (v a) c)
    (hw : ∀ b c, DifferentiableAt ℝ (w b) c)
    (hcore_c : ∀ a b c, DifferentiableAt ℝ (core a b) c)
    (hw_bc : ∀ b c, DifferentiableAt ℝ (fun t => deriv (w t) c) b)
    (hcore_bc : ∀ a b c, DifferentiableAt ℝ (fun t => Dc core a t c) b)
    (hcore_abc : ∀ a b c, DifferentiableAt ℝ (fun t => Db (Dc core) t b c) a) :
    let A_venn : ℝ → ℝ → ℝ → ℝ :=
      fun a b c => f a + g b + h c + u a b + v a c + w b c + core a b c
    ∀ a b c : ℝ, D111 A_venn a b c = D111 core a b c := by
  intro A_venn
  have hDc : Dc A_venn =
      fun a b c => (deriv h c + deriv (v a) c) + deriv (w b) c + Dc core a b c := by
    funext a b c
    unfold Dc A_venn
    have hd :=
      (((((((hasDerivAt_const c (f a)).add (hasDerivAt_const c (g b))).add
        (hh c).hasDerivAt).add (hasDerivAt_const c (u a b))).add
        (hv a c).hasDerivAt).add (hw b c).hasDerivAt).add (hcore_c a b c).hasDerivAt)
    exact (hd.congr_deriv (by ring)).deriv
  have hDb : Db (Dc A_venn) =
      fun a b c => deriv (fun t => deriv (w t) c) b + Db (Dc core) a b c := by
    funext a b c
    unfold Db; rw [hDc]
    have hd := (((hasDerivAt_const b (deriv h c + deriv (v a) c)).add
      (hw_bc b c).hasDerivAt).add (hcore_bc a b c).hasDerivAt)
    exact (hd.congr_deriv (by ring)).deriv
  intro a b c
  unfold D111 Da; rw [hDb]
  have hd := (hasDerivAt_const a (deriv (fun t => deriv (w t) c) b)).add (hcore_abc a b c).hasDerivAt
  exact (hd.congr_deriv (by ring)).deriv

/-- **Theorem 2 (Toric Monomial Eigenvalue, Boundary Annihilation & Board Ratio `-1 / (i j k)`):** -/
theorem exp_monomial_D111_D222_eigenvalues_and_ratio (i j k a b c : ℝ) :
    (D111 (monoExp i j k) a b c = (-i * j * k) * monoExp i j k a b c) ∧
    (D222 (monoExp i j k) a b c = (i * j * k) ^ 2 * monoExp i j k a b c) ∧
    ((i = 0 ∨ j = 0 ∨ k = 0) →
      D111 (monoExp i j k) a b c = 0 ∧ D222 (monoExp i j k) a b c = 0) ∧
    (i ≠ 0 → j ≠ 0 → k ≠ 0 →
      D111 (monoExp i j k) a b c / D222 (monoExp i j k) a b c = -(1 / (i * j * k))) := by
  have h1 : D111 (monoExp i j k) a b c = (-i * j * k) * monoExp i j k a b c :=
    congrFun (congrFun (congrFun (D111_monoExp_eq i j k) a) b) c
  have h2 : D222 (monoExp i j k) a b c = (i * j * k) ^ 2 * monoExp i j k a b c := by
    unfold D222
    rw [D111_monoExp_eq, D111_scaled_monoExp]
    ring
  refine ⟨h1, h2, ?_, ?_⟩
  · rintro (rfl | rfl | rfl) <;> (rw [h1, h2]; constructor <;> ring)
  · intro hi hj hk
    rw [h1, h2]
    have hijk : i * j * k ≠ 0 := mul_ne_zero (mul_ne_zero hi hj) hk
    have hexp : monoExp i j k a b c ≠ 0 := Real.exp_ne_zero _
    field_simp [hijk, hexp]

/-- **Theorem 3 (Reflexive `p_g = 1` K3 PDE, 3D Horikawa `p_g = 2` Mode Separation, 9th-Order PDE & Ratio Lock):**
    Using genuine Mathlib `deriv`:
      1. Reflexive `p_g = 1` Dwork K3 obeys `(D₂₂₂ + D₁₁₁) D_K3 = 0` identically;
      2. 3D Horikawa `p_g = 2` isolates BOTH `H^{2,0}` interior modes individually:
         `(D₂₂₂ + 2 D₁₁₁) D₃ = -c₁ m_{1,1,1}` and `(D₂₂₂ + D₁₁₁) D₃ = 2 c₂ m_{2,1,1}`;
      3. Full `p_g = 2` surface obeys `(D₂₂₂ + 3 D₁₁₁ + 2)(D₁₁₁ D₃) = 0` identically;
      4. Board ratio `R = D₁₁₁ D₃ / D₂₂₂ D₃` cancels `b, c` identically and recovers
         `-(R + 1) / (4 R + 2) = (c₂ / c₁) e^{-a}`! -/
theorem dwork_k3_pg1_and_horikawa_pg2_exact_pdes_and_mode_separation (c1 c2 a b c : ℝ) :
    (D222 (dworkK3 c1) a b c + D111 (dworkK3 c1) a b c = 0) ∧
    (D111 (horikawaPg2 c1 c2) a b c =
      -c1 * monoExp 1 1 1 a b c - 2 * c2 * monoExp 2 1 1 a b c) ∧
    (D222 (horikawaPg2 c1 c2) a b c =
      c1 * monoExp 1 1 1 a b c + 4 * c2 * monoExp 2 1 1 a b c) ∧
    (D222 (horikawaPg2 c1 c2) a b c + 2 * D111 (horikawaPg2 c1 c2) a b c =
      -c1 * monoExp 1 1 1 a b c) ∧
    (D222 (horikawaPg2 c1 c2) a b c + D111 (horikawaPg2 c1 c2) a b c =
      2 * c2 * monoExp 2 1 1 a b c) ∧
    (D222 (D111 (horikawaPg2 c1 c2)) a b c + 3 * D111 (D111 (horikawaPg2 c1 c2)) a b c +
      2 * D111 (horikawaPg2 c1 c2) a b c = 0) ∧
    (c1 ≠ 0 → c1 + 4 * c2 * Real.exp (-a) ≠ 0 →
      let R := D111 (horikawaPg2 c1 c2) a b c / D222 (horikawaPg2 c1 c2) a b c
      R = -(c1 + 2 * c2 * Real.exp (-a)) / (c1 + 4 * c2 * Real.exp (-a)) ∧
      -(R + 1) / (4 * R + 2) = (c2 / c1) * Real.exp (-a)) := by
  -- 1. Compute D111 and D222 of dworkK3 c1
  have hK3_c : Dc (dworkK3 c1) =
      fun x y z => -4 * monoExp 0 0 4 x y z - c1 * monoExp 1 1 1 x y z := by
    funext x y z; unfold Dc dworkK3
    have hd := ((((hasDerivAt_const z (1 : ℝ)).add (hasDerivAt_monoExp_c 4 0 0 x y z)).add
      (hasDerivAt_monoExp_c 0 4 0 x y z)).add (hasDerivAt_monoExp_c 0 0 4 x y z)).add
      ((hasDerivAt_monoExp_c 1 1 1 x y z).const_mul c1)
    exact (hd.congr_deriv (by ring)).deriv
  have hK3_bc : Db (Dc (dworkK3 c1)) = fun x y z => c1 * monoExp 1 1 1 x y z := by
    funext x y z; unfold Db; rw [hK3_c]
    have hd := ((hasDerivAt_monoExp_b 0 0 4 x y z).const_mul (-4)).sub
      ((hasDerivAt_monoExp_b 1 1 1 x y z).const_mul c1)
    exact (hd.congr_deriv (by ring)).deriv
  have hK3_1 : D111 (dworkK3 c1) = fun x y z => (-c1) * monoExp 1 1 1 x y z := by
    funext x y z; unfold D111 Da; rw [hK3_bc]
    exact (((hasDerivAt_monoExp_a 1 1 1 x y z).const_mul c1).congr_deriv (by ring)).deriv
  have hK3_2 : D222 (dworkK3 c1) = fun x y z => c1 * monoExp 1 1 1 x y z := by
    unfold D222; rw [hK3_1, D111_scaled_monoExp]; funext x y z; ring
  -- 2. Compute D111, D222, and D222(D111) of horikawaPg2 c1 c2
  have hH_c : Dc (horikawaPg2 c1 c2) =
      fun x y z => -2 * monoExp 0 0 2 x y z - c1 * monoExp 1 1 1 x y z -
        c2 * monoExp 2 1 1 x y z := by
    funext x y z; unfold Dc horikawaPg2
    have hd := (((((hasDerivAt_const z (1 : ℝ)).add (hasDerivAt_monoExp_c 10 0 0 x y z)).add
      (hasDerivAt_monoExp_c 0 5 0 x y z)).add (hasDerivAt_monoExp_c 0 0 2 x y z)).add
      ((hasDerivAt_monoExp_c 1 1 1 x y z).const_mul c1)).add
      ((hasDerivAt_monoExp_c 2 1 1 x y z).const_mul c2)
    exact (hd.congr_deriv (by ring)).deriv
  have hH_bc : Db (Dc (horikawaPg2 c1 c2)) =
      fun x y z => c1 * monoExp 1 1 1 x y z + c2 * monoExp 2 1 1 x y z := by
    funext x y z; unfold Db; rw [hH_c]
    have hd := (((hasDerivAt_monoExp_b 0 0 2 x y z).const_mul (-2)).sub
      ((hasDerivAt_monoExp_b 1 1 1 x y z).const_mul c1)).sub
      ((hasDerivAt_monoExp_b 2 1 1 x y z).const_mul c2)
    exact (hd.congr_deriv (by ring)).deriv
  have hH_1 : D111 (horikawaPg2 c1 c2) =
      fun x y z => -c1 * monoExp 1 1 1 x y z - 2 * c2 * monoExp 2 1 1 x y z := by
    funext x y z; unfold D111 Da; rw [hH_bc]
    have hd := ((hasDerivAt_monoExp_a 1 1 1 x y z).const_mul c1).add
      ((hasDerivAt_monoExp_a 2 1 1 x y z).const_mul c2)
    exact (hd.congr_deriv (by ring)).deriv
  -- Helper: D111 of `fun x y z => p * m_{1,1,1} + q * m_{2,1,1}`
  have hLin : ∀ (p q : ℝ),
      D111 (fun x y z => p * monoExp 1 1 1 x y z + q * monoExp 2 1 1 x y z) =
        fun x y z => (-p) * monoExp 1 1 1 x y z + (-2 * q) * monoExp 2 1 1 x y z := by
    intro p q
    have hc : Dc (fun x y z => p * monoExp 1 1 1 x y z + q * monoExp 2 1 1 x y z) =
        fun x y z => (-p) * monoExp 1 1 1 x y z + (-q) * monoExp 2 1 1 x y z := by
      funext x y z; unfold Dc
      exact ((((hasDerivAt_monoExp_c 1 1 1 x y z).const_mul p).add
        ((hasDerivAt_monoExp_c 2 1 1 x y z).const_mul q)).congr_deriv (by ring)).deriv
    have hbc : Db (Dc (fun x y z => p * monoExp 1 1 1 x y z + q * monoExp 2 1 1 x y z)) =
        fun x y z => p * monoExp 1 1 1 x y z + q * monoExp 2 1 1 x y z := by
      funext x y z; unfold Db; rw [hc]
      exact ((((hasDerivAt_monoExp_b 1 1 1 x y z).const_mul (-p)).add
        ((hasDerivAt_monoExp_b 2 1 1 x y z).const_mul (-q))).congr_deriv (by ring)).deriv
    funext x y z; unfold D111 Da; rw [hbc]
    exact ((((hasDerivAt_monoExp_a 1 1 1 x y z).const_mul p).add
      ((hasDerivAt_monoExp_a 2 1 1 x y z).const_mul q)).congr_deriv (by ring)).deriv
  have hH_1' : D111 (horikawaPg2 c1 c2) =
      fun x y z => (-c1) * monoExp 1 1 1 x y z + (-2 * c2) * monoExp 2 1 1 x y z := by
    rw [hH_1]; funext x y z; ring
  have hH_2 : D222 (horikawaPg2 c1 c2) =
      fun x y z => c1 * monoExp 1 1 1 x y z + 4 * c2 * monoExp 2 1 1 x y z := by
    unfold D222; rw [hH_1', hLin]; funext x y z; ring
  have hH_3 : D222 (D111 (horikawaPg2 c1 c2)) =
      fun x y z => (-c1) * monoExp 1 1 1 x y z + (-8 * c2) * monoExp 2 1 1 x y z := by
    unfold D222
    have h2' : D111 (D111 (horikawaPg2 c1 c2)) =
        fun x y z => c1 * monoExp 1 1 1 x y z + (4 * c2) * monoExp 2 1 1 x y z := by
      rw [hH_1', hLin]; funext x y z; ring
    rw [h2', hLin]; funext x y z; ring
  have h1_pt : D111 (horikawaPg2 c1 c2) a b c =
      -c1 * monoExp 1 1 1 a b c - 2 * c2 * monoExp 2 1 1 a b c :=
    congrFun (congrFun (congrFun hH_1 a) b) c
  have h2_pt : D222 (horikawaPg2 c1 c2) a b c =
      c1 * monoExp 1 1 1 a b c + 4 * c2 * monoExp 2 1 1 a b c :=
    congrFun (congrFun (congrFun hH_2 a) b) c
  have h3_pt : D222 (D111 (horikawaPg2 c1 c2)) a b c =
      (-c1) * monoExp 1 1 1 a b c + (-8 * c2) * monoExp 2 1 1 a b c :=
    congrFun (congrFun (congrFun hH_3 a) b) c
  refine ⟨?_, h1_pt, h2_pt, ?_, ?_, ?_, ?_⟩
  · rw [congrFun (congrFun (congrFun hK3_2 a) b) c, congrFun (congrFun (congrFun hK3_1 a) b) c]; ring
  · rw [h2_pt, h1_pt]; ring
  · rw [h2_pt, h1_pt]; ring
  · change D222 (D111 (horikawaPg2 c1 c2)) a b c + 3 * D222 (horikawaPg2 c1 c2) a b c +
      2 * D111 (horikawaPg2 c1 c2) a b c = 0
    rw [h3_pt, h2_pt, h1_pt]; ring
  · intro hc1 hden R
    have hm2 : monoExp 2 1 1 a b c = Real.exp (-a) * monoExp 1 1 1 a b c := by
      unfold monoExp; rw [← Real.exp_add]; congr 1; ring
    have hexp : monoExp 1 1 1 a b c ≠ 0 := Real.exp_ne_zero _
    have hR : R = -(c1 + 2 * c2 * Real.exp (-a)) / (c1 + 4 * c2 * Real.exp (-a)) := by
      dsimp only [R]; rw [h1_pt, h2_pt, hm2]
      have hnum : -c1 * monoExp 1 1 1 a b c - 2 * c2 * (Real.exp (-a) * monoExp 1 1 1 a b c) =
          -(c1 + 2 * c2 * Real.exp (-a)) * monoExp 1 1 1 a b c := by ring
      have hdd : c1 * monoExp 1 1 1 a b c + 4 * c2 * (Real.exp (-a) * monoExp 1 1 1 a b c) =
          (c1 + 4 * c2 * Real.exp (-a)) * monoExp 1 1 1 a b c := by ring
      rw [hnum, hdd]; field_simp [hden, hexp]
    refine ⟨hR, ?_⟩
    rw [hR]
    have hnumR : -((-(c1 + 2 * c2 * Real.exp (-a)) / (c1 + 4 * c2 * Real.exp (-a))) + 1) =
        (-2 * c2 * Real.exp (-a)) / (c1 + 4 * c2 * Real.exp (-a)) := by
      apply mul_right_cancel₀ hden
      rw [neg_mul, add_mul, one_mul, div_mul_cancel₀ _ hden, div_mul_cancel₀ _ hden]
      ring
    have h4R2 : 4 * (-(c1 + 2 * c2 * Real.exp (-a)) / (c1 + 4 * c2 * Real.exp (-a))) + 2 =
        (-2 * c1) / (c1 + 4 * c2 * Real.exp (-a)) := by
      apply mul_right_cancel₀ hden
      rw [add_mul, mul_assoc, div_mul_cancel₀ _ hden, div_mul_cancel₀ _ hden]
      ring
    rw [hnumR, h4R2, div_div_div_cancel_right₀ hden]
    have h2c1 : (-2 : ℝ) * c1 ≠ 0 := mul_ne_zero (by norm_num) hc1
    apply mul_right_cancel₀ h2c1
    rw [div_mul_cancel₀ _ h2c1]
    have hmul : (c2 / c1) * Real.exp (-a) * (-2 * c1) = -2 * c2 * Real.exp (-a) := by
      calc (c2 / c1) * Real.exp (-a) * (-2 * c1)
          = (c2 / c1 * c1) * (-2 * Real.exp (-a)) := by ring
        _ = c2 * (-2 * Real.exp (-a)) := by rw [div_mul_cancel₀ _ hc1]
        _ = -2 * c2 * Real.exp (-a) := by ring
    exact hmul.symm

/-- **Theorem 4 (3D Non-Kummer K3 Quartic `hodge265` Under `D₁₁₁` & `D₂₂₂`):**
    `D₁₁₁(nonkummerK3) = -10` isolates the exact triple-coupling modulus, and
    `D₂₂₂(nonkummerK3) = 0` annihilates the quartic identically! -/
theorem nonkummer_3d_k3_quartic_D111_and_D222 (a b c : ℝ) :
    D111 nonkummerK3 a b c = -10 ∧ D222 nonkummerK3 a b c = 0 := by
  have hDc : Dc nonkummerK3 =
      fun x y z => -10 * x * y + 2 * (30 * y ^ 2 + 15 * x ^ 2 + 20) * z + 24 * z ^ 3 := by
    funext x y z; unfold Dc
    let C0 : ℝ := 6 + 6 * x ^ 4 + 6 * y ^ 4 + 30 * x ^ 2 + 15 * y ^ 2 + 20 * x ^ 2 * y ^ 2
    have hrew : (fun t => nonkummerK3 x y t) =
        fun t => C0 + (-10 * x * y) * t + (30 * y ^ 2 + 15 * x ^ 2 + 20) * t ^ 2 + 6 * t ^ 4 := by
      funext t; dsimp only [C0]; unfold nonkummerK3; ring
    rw [hrew]
    have hd := (((hasDerivAt_const z C0).add ((hasDerivAt_id' z).const_mul (-10 * x * y))).add
      ((hasDerivAt_pow 2 z).const_mul (30 * y ^ 2 + 15 * x ^ 2 + 20))).add
      ((hasDerivAt_pow 4 z).const_mul (6 : ℝ))
    exact (hd.congr_deriv (by norm_num; ring)).deriv
  have hDb : Db (Dc nonkummerK3) = fun x y z => -10 * x + 120 * y * z := by
    funext x y z; unfold Db; rw [hDc]
    let C1 : ℝ := 30 * x ^ 2 * z + 40 * z + 24 * z ^ 3
    have hrew : (fun t => -10 * x * t + 2 * (30 * t ^ 2 + 15 * x ^ 2 + 20) * z + 24 * z ^ 3) =
        fun t => (-10 * x) * t + (60 * z) * t ^ 2 + C1 := by
      funext t; dsimp only [C1]; ring
    rw [hrew]
    have hd := (((hasDerivAt_id' y).const_mul (-10 * x)).add
      ((hasDerivAt_pow 2 y).const_mul (60 * z))).add (hasDerivAt_const y C1)
    exact (hd.congr_deriv (by norm_num; ring)).deriv
  have hD1 : D111 nonkummerK3 = fun _ _ _ => (-10 : ℝ) := by
    funext x y z; unfold D111 Da; rw [hDb]
    have hd := ((hasDerivAt_id' x).const_mul (-10 : ℝ)).add (hasDerivAt_const x (120 * y * z))
    exact (hd.congr_deriv (by ring)).deriv
  have hD2 : D222 nonkummerK3 = fun _ _ _ => (0 : ℝ) := by
    unfold D222; rw [hD1]; unfold D111 Da Db Dc
    funext x y z
    simp [deriv_const]
  exact ⟨congrFun (congrFun (congrFun hD1 a) b) c, congrFun (congrFun (congrFun hD2 a) b) c⟩

end MixedPartialVennSieveInteriorH20AndHorikawaPDEBridge

#print axioms MixedPartialVennSieveInteriorH20AndHorikawaPDEBridge.venn_3circle_mixed_partial_sieve
#print axioms MixedPartialVennSieveInteriorH20AndHorikawaPDEBridge.exp_monomial_D111_D222_eigenvalues_and_ratio
#print axioms MixedPartialVennSieveInteriorH20AndHorikawaPDEBridge.dwork_k3_pg1_and_horikawa_pg2_exact_pdes_and_mode_separation
#print axioms MixedPartialVennSieveInteriorH20AndHorikawaPDEBridge.nonkummer_3d_k3_quartic_D111_and_D222
