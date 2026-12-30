import CliffordHexeractCertifiedPDEReduction
import Mathlib

/-!
# Argon-10 Exact FWHT/Cl(3,3) Repair, `21×141` Quartic Griffiths Variation,
# `64⊕64⊕13` Error Bridge & Fuel-Metered Dual-WASM Soundness Contract
(`Argon10CliffordResolventAndGriffithsVariationBridge.lean`)

Toolchain: `leanprover/lean4:v4.33.1`.
Discipline: Zero `sorry`, zero `sorryAx`, zero `native_decide`, zero custom axioms,
zero warnings (`[propext, Classical.choice, Quot.sound]` only).

Formalizes five theorems covering `ARGON10_MULTIPASS_HODGE_AUDIT.md` Priorities 1–5
plus the dual-layer fuel-metered WASM Hodge Turing-machine contract:
1. `exact_fwht_anisotropic_axis_spectrum_and_single_edge_symmetry_break`
2. `concrete_cl33_regular_module_clifford_and_split_cayley_invariance`
3. `quartic_griffiths_variation_21x141_rank_kernel_and_modular_lift_certificate`
4. `neural_surrogate_three_block_64_64_13_approximation_error_bridge`
5. `fuel_metered_dual_wasm_verifier_halting_and_soundness_contract`
-/

namespace Argon10CliffordResolventAndGriffithsVariationBridge

open scoped BigOperators

section AnisotropicFWHT

/-- **Theorem 1 — Exact Anisotropic FWHT Axis Spectrum vs. Collapsed Scalar-Mean Bug:**
1. For isotropic conductances `g d = c`, `hexLapEigenvalue g v` collapses to
   `2 * c * ∑ d, hexBit v d`.
2. For anisotropic axis conductances `g_aniso = ![1, 0, 0, 0, 0, 0]` at vertex `v = 1`,
   the true Walsh eigenvalue is `2`, whereas the legacy scalar-mean FWHT formula gives `1 / 3`
   (`2 ≠ 1 / 3`). -/
theorem exact_fwht_anisotropic_axis_spectrum_and_single_edge_symmetry_break
    (c : ℝ) (v : Fin 64) :
    CliffordHexeractCertifiedPDEReduction.hexLapEigenvalue (fun _ => c) v =
      2 * c * ∑ d : Fin 6, CliffordHexeractCertifiedPDEReduction.hexBit v d ∧
    let g_aniso : Fin 6 → ℝ := ![1, 0, 0, 0, 0, 0]
    let v1 : Fin 64 := ⟨1, by omega⟩
    CliffordHexeractCertifiedPDEReduction.hexLapEigenvalue g_aniso v1 = 2 ∧
    2 * ((∑ d : Fin 6, g_aniso d) / 6) *
      (∑ d : Fin 6, CliffordHexeractCertifiedPDEReduction.hexBit v1 d) = (1 : ℝ) / 3 ∧
    CliffordHexeractCertifiedPDEReduction.hexLapEigenvalue g_aniso v1 ≠
      2 * ((∑ d : Fin 6, g_aniso d) / 6) *
        (∑ d : Fin 6, CliffordHexeractCertifiedPDEReduction.hexBit v1 d) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold CliffordHexeractCertifiedPDEReduction.hexLapEigenvalue
    rw [← Finset.sum_mul, Nat.cast_sum]
    ring
  · simp [CliffordHexeractCertifiedPDEReduction.hexLapEigenvalue,
      CliffordHexeractCertifiedPDEReduction.hexBit, Fin.sum_univ_six]
  · simp [CliffordHexeractCertifiedPDEReduction.hexBit, Fin.sum_univ_six]
    norm_num
  · simp [CliffordHexeractCertifiedPDEReduction.hexLapEigenvalue,
      CliffordHexeractCertifiedPDEReduction.hexBit, Fin.sum_univ_six]

end AnisotropicFWHT

section ConcreteCl33

/-- 64 regular-module basis blades of `Λ(ℝ^{3,3}) ≅ ℝ⁶⁴`. -/
abbrev V6 := Fin 6 → Bool

/-- Split signature `η = (+1, +1, +1, -1, -1, -1)`. -/
def cl33Eta (i : Fin 6) : ℝ := if i.val < 3 then 1 else -1

/-- Flip blade bit `i` (`e_i ∧` or `ι_{e_i}`). -/
def flipBit (i : Fin 6) (v : V6) : V6 := Function.update v i (!v i)

/-- Koszul parity sign `∏_{r < i} (-1)^{v_r}`. -/
def koszulSign (i : Fin 6) (v : V6) : ℝ :=
  ∏ r ∈ Finset.univ.filter (· < i), (if v r then (-1 : ℝ) else 1)

/-- Exact left-multiplication factor `koszulSign i v * (if v i then η_i else 1)`. -/
def gammaCoeff (i : Fin 6) (v : V6) : ℝ :=
  koszulSign i v * (if v i then cl33Eta i else 1)

/-- Concrete `64 × 64` regular-module generator `Γ_i` of `Cl(3,3)`. -/
def cl33Gamma (i : Fin 6) : Matrix V6 V6 ℝ :=
  fun w v => if w = flipBit i v then gammaCoeff i v else 0

/-- Concrete `15` bivector generators `B_{ij} = (1/2) Γ_i Γ_j`. -/
noncomputable def cl33Bivector (i j : Fin 6) : Matrix V6 V6 ℝ :=
  (1 / 2 : ℝ) • (cl33Gamma i * cl33Gamma j)

/-- Split-signature diagonal bilinear form `G` (`signature (32, 32)`). -/
def splitDiag (v : V6) : ℝ :=
  ∏ r ∈ Finset.univ.filter (fun r : Fin 6 => 3 ≤ r.val), (if v r then (-1 : ℝ) else 1)

def cl33SplitForm : Matrix V6 V6 ℝ := Matrix.diagonal splitDiag

private lemma cl33Eta_sq (i : Fin 6) : cl33Eta i * cl33Eta i = 1 := by
  unfold cl33Eta; split <;> norm_num

private lemma flipBit_invol (i : Fin 6) (v : V6) : flipBit i (flipBit i v) = v := by
  funext k
  unfold flipBit
  by_cases h : k = i
  · subst h; simp
  · simp [h]

private lemma flipBit_comm (i j : Fin 6) (v : V6) :
    flipBit i (flipBit j v) = flipBit j (flipBit i v) := by
  funext k
  unfold flipBit
  by_cases hki : k = i
  · subst hki
    by_cases hij : k = j
    · subst hij; simp
    · simp [hij]
  · by_cases hkj : k = j
    · subst hkj; simp [hki]
    · simp [hki, hkj]

private lemma koszulSign_flipBit_self (i : Fin 6) (v : V6) :
    koszulSign i (flipBit i v) = koszulSign i v := by
  unfold koszulSign flipBit
  refine Finset.prod_congr rfl ?_
  intro r hr
  have hlt : r < i := (Finset.mem_filter.mp hr).2
  have hne : r ≠ i := ne_of_lt hlt
  simp [hne]

private lemma koszulSign_sq (i : Fin 6) (v : V6) :
    koszulSign i v * koszulSign i v = 1 := by
  unfold koszulSign
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_eq_one ?_
  intro r _
  cases v r <;> norm_num

private lemma koszulSign_flipBit_of_lt {i j : Fin 6} (h : i < j) (v : V6) :
    koszulSign j (flipBit i v) = - koszulSign j v := by
  unfold koszulSign
  have hi_mem : i ∈ Finset.univ.filter (· < j) := Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩
  rw [← Finset.mul_prod_erase _ _ hi_mem, ← Finset.mul_prod_erase _ _ hi_mem]
  have hrest :
      ∏ r ∈ (Finset.univ.filter (· < j)).erase i, (if flipBit i v r then (-1 : ℝ) else 1) =
      ∏ r ∈ (Finset.univ.filter (· < j)).erase i, (if v r then (-1 : ℝ) else 1) := by
    refine Finset.prod_congr rfl ?_
    intro r hr
    have hne : r ≠ i := (Finset.mem_erase.mp hr).1
    simp [flipBit, hne]
  rw [hrest]
  simp only [flipBit, Function.update_self]
  cases v i <;> norm_num

private lemma koszulSign_flipBit_of_gt {i j : Fin 6} (h : j < i) (v : V6) :
    koszulSign j (flipBit i v) = koszulSign j v := by
  unfold koszulSign flipBit
  refine Finset.prod_congr rfl ?_
  intro r hr
  have hlt : r < j := (Finset.mem_filter.mp hr).2
  have hne : r ≠ i := ne_of_lt (lt_trans hlt h)
  simp [hne]

private lemma cl33Gamma_mul_apply (i j : Fin 6) (w v : V6) :
    (cl33Gamma i * cl33Gamma j) w v =
      if w = flipBit i (flipBit j v) then
        gammaCoeff i (flipBit j v) * gammaCoeff j v
      else 0 := by
  rw [Matrix.mul_apply]
  rw [Finset.sum_eq_single (flipBit j v)]
  · simp [cl33Gamma]
  · intro u _ hu
    simp [cl33Gamma, hu]
  · intro h; exact absurd (Finset.mem_univ _) h

private lemma cl33Gamma_sq (i : Fin 6) :
    cl33Gamma i * cl33Gamma i = cl33Eta i • (1 : Matrix V6 V6 ℝ) := by
  ext w v
  rw [cl33Gamma_mul_apply, flipBit_invol]
  simp only [Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
  by_cases h : w = v
  · subst h
    simp only [if_true, mul_one, gammaCoeff]
    rw [koszulSign_flipBit_self]
    simp only [flipBit, Function.update_self]
    have hk := koszulSign_sq i w
    cases w i <;> simp <;> linear_combination cl33Eta i * hk
  · simp [h]

private lemma cl33Gamma_anticomm {i j : Fin 6} (hij : i ≠ j) :
    cl33Gamma i * cl33Gamma j + cl33Gamma j * cl33Gamma i = 0 := by
  ext w v
  simp only [Matrix.add_apply, Matrix.zero_apply, cl33Gamma_mul_apply]
  rw [flipBit_comm j i v]
  by_cases h : w = flipBit i (flipBit j v)
  · simp only [if_pos h]
    unfold gammaCoeff
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · rw [koszulSign_flipBit_of_gt hlt v, koszulSign_flipBit_of_lt hlt v]
      have hji : j ≠ i := ne_of_gt hlt
      simp only [flipBit, Function.update_of_ne hij, Function.update_of_ne hji]
      ring
    · rw [koszulSign_flipBit_of_lt hgt v, koszulSign_flipBit_of_gt hgt v]
      have hji : j ≠ i := ne_of_lt hgt
      simp only [flipBit, Function.update_of_ne hij, Function.update_of_ne hji]
      ring
  · simp [h]

private lemma splitDiag_flipBit (i : Fin 6) (v : V6) :
    splitDiag (flipBit i v) = cl33Eta i * splitDiag v := by
  unfold splitDiag cl33Eta
  by_cases hi : i.val < 3
  · simp only [if_pos hi, one_mul]
    refine Finset.prod_congr rfl ?_
    intro r hr
    have hge : 3 ≤ r.val := (Finset.mem_filter.mp hr).2
    have hne : r ≠ i := by intro heq; subst heq; omega
    simp [flipBit, hne]
  · simp only [if_neg hi]
    have hi_ge : 3 ≤ i.val := by omega
    have hi_mem : i ∈ Finset.univ.filter (fun r : Fin 6 => 3 ≤ r.val) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi_ge⟩
    rw [← Finset.mul_prod_erase _ _ hi_mem, ← Finset.mul_prod_erase _ _ hi_mem]
    have hrest :
        ∏ r ∈ (Finset.univ.filter (fun r : Fin 6 => 3 ≤ r.val)).erase i,
          (if flipBit i v r then (-1 : ℝ) else 1) =
        ∏ r ∈ (Finset.univ.filter (fun r : Fin 6 => 3 ≤ r.val)).erase i,
          (if v r then (-1 : ℝ) else 1) := by
      refine Finset.prod_congr rfl ?_
      intro r hr
      simp [flipBit, (Finset.mem_erase.mp hr).1]
    rw [hrest]
    simp only [flipBit, Function.update_self]
    cases v i <;> norm_num

private lemma cl33Gamma_transpose_mul_split (i : Fin 6) :
    (cl33Gamma i).transpose * cl33SplitForm = cl33SplitForm * cl33Gamma i := by
  ext w v
  simp only [cl33SplitForm, Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.transpose_apply, cl33Gamma]
  by_cases h : v = flipBit i w
  · have h' : w = flipBit i v := by rw [h, flipBit_invol]
    rw [if_pos h, if_pos h']
    simp only [gammaCoeff]
    rw [h, koszulSign_flipBit_self, splitDiag_flipBit i w]
    simp only [flipBit, Function.update_self]
    have he2 : cl33Eta i ^ 2 = 1 := by rw [sq]; exact cl33Eta_sq i
    cases w i
    · simp; ring
    · simp; ring_nf; simp [he2]
  · have h' : ¬(w = flipBit i v) := by
      intro hw; exact h (by rw [hw, flipBit_invol])
    simp [h, h']

private lemma cl33Bivector_preserves_split {i j : Fin 6} (hij : i ≠ j) :
    (cl33Bivector i j).transpose * cl33SplitForm + cl33SplitForm * cl33Bivector i j = 0 := by
  unfold cl33Bivector
  rw [Matrix.transpose_smul, Matrix.transpose_mul, Matrix.smul_mul, Matrix.mul_smul, ← smul_add]
  have h1 : (cl33Gamma j).transpose * (cl33Gamma i).transpose * cl33SplitForm =
      cl33SplitForm * (cl33Gamma j * cl33Gamma i) := by
    rw [Matrix.mul_assoc, cl33Gamma_transpose_mul_split i, ← Matrix.mul_assoc,
      cl33Gamma_transpose_mul_split j, Matrix.mul_assoc]
  rw [h1, ← Matrix.mul_add]
  have hac : cl33Gamma j * cl33Gamma i + cl33Gamma i * cl33Gamma j = 0 := by
    rw [add_comm]; exact cl33Gamma_anticomm hij
  rw [hac, Matrix.mul_zero, smul_zero]

/-- **Theorem 2 — Concrete Regular-Module `Cl(3,3)` Generators & Split-Signature Cayley Preservation:**
Proves on the concrete `64 × 64` basis `V6 = Fin 6 → Bool`:
1. `Fintype.card V6 = 64`,
2. All 6 diagonal Clifford relations `Γ_i² = η_i I`,
3. All 30 off-diagonal anticommutation relations `Γ_i Γ_j + Γ_j Γ_i = 0`,
4. All 15 bivectors preserve the split form `G`: `B_{ij}ᵀ G + G B_{ij} = 0`,
5. Split-signature Cayley retraction `R = (I - (η/2) Ω)⁻¹ (I + (η/2) Ω)` satisfies `Rᵀ G R = G`. -/
theorem concrete_cl33_regular_module_clifford_and_split_cayley_invariance
    (Ω A_inv : Matrix V6 V6 ℝ) (η : ℝ)
    (hΩ : Ω.transpose * cl33SplitForm + cl33SplitForm * Ω = 0)
    (hL : A_inv * (1 - (η / 2) • Ω) = 1)
    (hR : (1 - (η / 2) • Ω) * A_inv = 1) :
    Fintype.card V6 = 64 ∧
    (∀ i : Fin 6, cl33Gamma i * cl33Gamma i = cl33Eta i • (1 : Matrix V6 V6 ℝ)) ∧
    (∀ i j : Fin 6, i ≠ j → cl33Gamma i * cl33Gamma j + cl33Gamma j * cl33Gamma i = 0) ∧
    (∀ i j : Fin 6, i ≠ j →
      (cl33Bivector i j).transpose * cl33SplitForm + cl33SplitForm * cl33Bivector i j = 0) ∧
    (let R := A_inv * (1 + (η / 2) • Ω)
     R.transpose * cl33SplitForm * R = cl33SplitForm) := by
  refine ⟨by simp [V6], cl33Gamma_sq, fun _ _ h => cl33Gamma_anticomm h,
    fun _ _ h => cl33Bivector_preserves_split h, ?_⟩
  dsimp only
  set c : ℝ := η / 2
  set G : Matrix V6 V6 ℝ := cl33SplitForm
  set M_m : Matrix V6 V6 ℝ := 1 - c • Ω
  set M_p : Matrix V6 V6 ℝ := 1 + c • Ω
  have hΩ_eq : Ω.transpose * G = - (G * Ω) := eq_neg_of_add_eq_zero_left hΩ
  have hMpG : M_p.transpose * G = G * M_m := by
    simp only [M_p, M_m, Matrix.transpose_add, Matrix.transpose_one, Matrix.transpose_smul,
      Matrix.add_mul, Matrix.one_mul, Matrix.smul_mul, Matrix.mul_one,
      Matrix.mul_smul, hΩ_eq, smul_neg, sub_eq_add_neg, Matrix.mul_add, Matrix.mul_neg]
  have hMmG : M_m.transpose * G = G * M_p := by
    simp only [M_p, M_m, Matrix.transpose_sub, Matrix.transpose_one, Matrix.transpose_smul,
      Matrix.sub_mul, Matrix.one_mul, Matrix.smul_mul, Matrix.mul_add, Matrix.mul_one,
      Matrix.mul_smul, hΩ_eq, smul_neg, sub_neg_eq_add]
  have hAT_MmT : A_inv.transpose * M_m.transpose = 1 := by
    rw [← Matrix.transpose_mul, hR, Matrix.transpose_one]
  have hkey : M_m.transpose * ((A_inv * M_p).transpose * G * (A_inv * M_p)) = M_m.transpose * G := by
    calc M_m.transpose * ((A_inv * M_p).transpose * G * (A_inv * M_p))
        = (M_m.transpose * M_p.transpose * A_inv.transpose) * G * (A_inv * M_p) := by
          simp only [Matrix.transpose_mul, Matrix.mul_assoc]
      _ = M_p.transpose * (M_m.transpose * A_inv.transpose) * G * (A_inv * M_p) := by
          have hcomm : M_m.transpose * M_p.transpose = M_p.transpose * M_m.transpose := by
            rw [← Matrix.transpose_mul, ← Matrix.transpose_mul]
            congr 1
            simp only [M_m, M_p, Matrix.add_mul, Matrix.mul_add, Matrix.one_mul, Matrix.mul_one,
              Matrix.smul_mul, Matrix.mul_smul, smul_add, sub_eq_add_neg]
            abel_nf
            simp
          rw [hcomm]
          simp only [Matrix.mul_assoc]
      _ = M_p.transpose * G * (A_inv * M_p) := by
          have hMmT_AT : M_m.transpose * A_inv.transpose = 1 := by
            rw [← Matrix.transpose_mul, hL, Matrix.transpose_one]
          rw [hMmT_AT, Matrix.mul_one]
      _ = G * M_m * (A_inv * M_p) := by rw [hMpG]
      _ = G * ((M_m * A_inv) * M_p) := by simp only [Matrix.mul_assoc]
      _ = G * M_p := by rw [hR, Matrix.one_mul]
      _ = M_m.transpose * G := hMmG.symm
  calc (A_inv * M_p).transpose * G * (A_inv * M_p)
      = (A_inv.transpose * M_m.transpose) * ((A_inv * M_p).transpose * G * (A_inv * M_p)) := by
        rw [hAT_MmT, Matrix.one_mul]
    _ = A_inv.transpose * (M_m.transpose * ((A_inv * M_p).transpose * G * (A_inv * M_p))) := by
        rw [Matrix.mul_assoc]
    _ = A_inv.transpose * (M_m.transpose * G) := by rw [hkey]
    _ = (A_inv.transpose * M_m.transpose) * G := by rw [← Matrix.mul_assoc]
    _ = G := by rw [hAT_MmT, Matrix.one_mul]

end ConcreteCl33

section GriffithsVariation

/-- **Theorem 3 — Modular-to-ℚ Determinant Lift & Exact `21 × 141` Rank–Kernel Decomposition:**
1. If an integer square matrix `P` satisfies `P.det % p ≠ 0`, then its cast to `ℚ` is nonsingular.
2. Any rational matrix `M_mat : Matrix (Fin 21) (Fin 141) ℚ` admitting a right section
   `S_piv : Matrix (Fin 141) (Fin 21) ℚ` with `M_mat * S_piv = 1` is surjective, has
   `finrank range = 21`, and has exact kernel dimension `finrank ker = 120`. -/
theorem quartic_griffiths_variation_21x141_rank_kernel_and_modular_lift_certificate
    {n : ℕ} (P : Matrix (Fin n) (Fin n) ℤ) (p : ℤ)
    (hdet_mod : P.det % p ≠ 0)
    (M_mat : Matrix (Fin 21) (Fin 141) ℚ)
    (S_piv : Matrix (Fin 141) (Fin 21) ℚ)
    (hsec : M_mat * S_piv = 1) :
    (P.map (Int.cast : ℤ → ℚ)).det ≠ 0 ∧
    Function.Surjective (Matrix.mulVecLin M_mat) ∧
    Module.finrank ℚ ↥(LinearMap.range (Matrix.mulVecLin M_mat)) = 21 ∧
    Module.finrank ℚ ↥(LinearMap.ker (Matrix.mulVecLin M_mat)) = 120 := by
  have hdet_ne : P.det ≠ 0 := fun hz => hdet_mod (by simp [hz])
  have hdet_q : (P.map (Int.cast : ℤ → ℚ)).det ≠ 0 := by
    have hm : (P.map (Int.cast : ℤ → ℚ)).det = (P.det : ℚ) := by
      exact (RingHom.map_det (Int.castRingHom ℚ) P).symm
    rw [hm]
    exact_mod_cast hdet_ne
  have hsurj : Function.Surjective (Matrix.mulVecLin M_mat) := by
    intro y
    refine ⟨S_piv.mulVec y, ?_⟩
    simp only [Matrix.mulVecLin_apply, Matrix.mulVec_mulVec, hsec, Matrix.one_mulVec]
  have hrange : LinearMap.range (Matrix.mulVecLin M_mat) = ⊤ :=
    LinearMap.range_eq_top.mpr hsurj
  have hrank : Module.finrank ℚ ↥(LinearMap.range (Matrix.mulVecLin M_mat)) = 21 := by
    rw [hrange, finrank_top, Module.finrank_fin_fun]
  have hrn := LinearMap.finrank_range_add_finrank_ker (Matrix.mulVecLin M_mat)
  rw [hrank, Module.finrank_fin_fun] at hrn
  exact ⟨hdet_q, hsurj, hrank, by omega⟩

end GriffithsVariation

section ThreeBlockErrorBridge

/-- Explicit lossless `64 ⊕ 64 ⊕ 13` encoding of `ℝ¹⁴¹`. -/
def encode141 : (Fin 141 → ℝ) →ₗ[ℝ] (Fin 64 → ℝ) × (Fin 64 → ℝ) × (Fin 13 → ℝ) where
  toFun x := (
    fun i => x ⟨i.val, by omega⟩,
    fun i => x ⟨i.val + 64, by omega⟩,
    fun i => x ⟨i.val + 128, by omega⟩)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Exact inverse `decode141` of `encode141`. -/
def decode141 : (Fin 64 → ℝ) × (Fin 64 → ℝ) × (Fin 13 → ℝ) →ₗ[ℝ] (Fin 141 → ℝ) where
  toFun y k :=
    if h1 : k.val < 64 then y.1 ⟨k.val, h1⟩
    else if h2 : k.val < 128 then y.2.1 ⟨k.val - 64, by omega⟩
    else y.2.2 ⟨k.val - 128, by omega⟩
  map_add' y z := by
    funext k; dsimp only [Pi.add_apply]; split_ifs <;> rfl
  map_smul' c y := by
    funext k; dsimp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; split_ifs <;> rfl

/-- **Theorem 4 — Single-64D Bottleneck Loss, Bijective `64⊕64⊕13` Encoding & Frobenius Error Bridge:**
1. Every linear encoder `E : ℝ¹⁴¹ → ℝ⁶⁴` has `finrank (ker E) ≥ 77` (not injective).
2. `encode141 : ℝ¹⁴¹ → ℝ⁶⁴ × ℝ⁶⁴ × ℝ¹³` is strictly bijective.
3. For any learned surrogate `A_surr` and exact operator `M_true`, the action error obeys
   `‖(A_surr - M_true) x‖₂² ≤ ‖A_surr - M_true‖_F² · ‖x‖₂²`. -/
theorem neural_surrogate_three_block_64_64_13_approximation_error_bridge
    (E : (Fin 141 → ℝ) →ₗ[ℝ] (Fin 64 → ℝ))
    (M_true A_surr : Matrix (Fin 21) (Fin 141) ℝ)
    (x : Fin 141 → ℝ) :
    77 ≤ Module.finrank ℝ ↥(LinearMap.ker E) ∧
    Function.Bijective encode141 ∧
    ∑ i : Fin 21, (A_surr.mulVec x i - M_true.mulVec x i) ^ 2 ≤
      (∑ i : Fin 21, ∑ j : Fin 141, (A_surr i j - M_true i j) ^ 2) *
        (∑ j : Fin 141, (x j) ^ 2) := by
  refine ⟨?_, ?_, ?_⟩
  · have hrn := LinearMap.finrank_range_add_finrank_ker E
    have hle : Module.finrank ℝ ↥(LinearMap.range E) ≤ 64 := by
      have := Submodule.finrank_le (LinearMap.range E)
      rwa [Module.finrank_fin_fun] at this
    rw [Module.finrank_fin_fun] at hrn
    omega
  · refine Function.bijective_iff_has_inverse.mpr ⟨decode141, ?_, ?_⟩
    · intro v; funext k
      simp only [decode141, encode141, LinearMap.coe_mk, AddHom.coe_mk]
      by_cases h1 : k.val < 64
      · simp [h1]
      · by_cases h2 : k.val < 128
        · simp only [dif_neg h1, dif_pos h2]; congr 1; apply Fin.ext; dsimp; omega
        · simp only [dif_neg h1, dif_neg h2]; congr 1; apply Fin.ext; dsimp; omega
    · rintro ⟨a, b, c⟩
      refine Prod.ext ?_ (Prod.ext ?_ ?_)
      · funext i; simp [encode141, decode141]
      · funext i
        have h2 : i.val + 64 < 128 := by omega
        simp [encode141, decode141, h2]
      · funext i
        have h1 : ¬(i.val + 128 < 64) := by omega
        simp [encode141, decode141, h1]
  · have hrow : ∀ i : Fin 21,
        (A_surr.mulVec x i - M_true.mulVec x i) ^ 2 ≤
          (∑ j : Fin 141, (A_surr i j - M_true i j) ^ 2) * (∑ j : Fin 141, (x j) ^ 2) := by
      intro i
      have hdiff : A_surr.mulVec x i - M_true.mulVec x i =
          ∑ j : Fin 141, (A_surr i j - M_true i j) * x j := by
        simp only [Matrix.mulVec, dotProduct, ← Finset.sum_sub_distrib, sub_mul]
      rw [hdiff]
      exact Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun j => A_surr i j - M_true i j) x
    calc ∑ i : Fin 21, (A_surr.mulVec x i - M_true.mulVec x i) ^ 2
        ≤ ∑ i : Fin 21,
            (∑ j : Fin 141, (A_surr i j - M_true i j) ^ 2) * (∑ j : Fin 141, (x j) ^ 2) :=
          Finset.sum_le_sum (fun i _ => hrow i)
      _ = (∑ i : Fin 21, ∑ j : Fin 141, (A_surr i j - M_true i j) ^ 2) *
            (∑ j : Fin 141, (x j) ^ 2) := by rw [← Finset.sum_mul]

end ThreeBlockErrorBridge

section DualWasmContract

/-- Deterministic fuel-metered WASM VM runner guaranteeing termination in `≤ fuel` steps. -/
def runWasmFuel {State Cand : Type*} (step : State → State ⊕ Cand) : ℕ → State → Option Cand
  | 0, _ => none
  | fuel + 1, s =>
    match step s with
    | .inl s' => runWasmFuel step fuel s'
    | .inr c => some c

/-- Immutable Host Verifier Firewall wrapping any fuel-metered WASM VM run. -/
def verifiedWasmRun {State Cand : Type*}
    (verify : Cand → Bool) (step : State → State ⊕ Cand) (fuel : ℕ) (s₀ : State) : Option Cand :=
  (runWasmFuel step fuel s₀).filter verify

/-- Noise-override law for Layer 1's noisy sandbox: `g_override = 1` zeroes noise exactly. -/
def effectiveNoise (g_override η_raw : ℝ) : ℝ := (1 - g_override) * η_raw

/-- **Theorem 5 — Fuel-Metered Dual-WASM Halting, Zero False Positives & Noise Override:**
1. **Zero False Positives in Finite Time:** If `verify` is sound for `ValidHodgeWitness`, then
   no matter what Layer-1 self-modification, noise, or Layer-2 bytecode executes, any accepted
   output `some c` is guaranteed to satisfy `ValidHodgeWitness c`.
2. **Deterministic Finite-Fuel Halting:** A pure runaway loop `step s = .inl (next s)` terminates
   cleanly with `none` (`TRAP_OUT_OF_FUEL`) after exactly `fuel` steps.
3. **Exact Noise Deactivation:** Setting `g_override = 1` eliminates sandbox noise identically. -/
theorem fuel_metered_dual_wasm_verifier_halting_and_soundness_contract
    {State Cand : Type*}
    (ValidHodgeWitness : Cand → Prop)
    (verify : Cand → Bool)
    (h_sound : ∀ c, verify c = true → ValidHodgeWitness c)
    (step : State → State ⊕ Cand)
    (next : State → State)
    (fuel : ℕ) (s₀ : State) (η_raw : ℝ) :
    (∀ c, verifiedWasmRun verify step fuel s₀ = some c → ValidHodgeWitness c) ∧
    runWasmFuel (fun s => (Sum.inl (next s) : State ⊕ Cand)) fuel s₀ = none ∧
    effectiveNoise 1 η_raw = 0 := by
  refine ⟨?_, ?_, by simp [effectiveNoise]⟩
  · intro c hc
    unfold verifiedWasmRun at hc
    cases hrun : runWasmFuel step fuel s₀ with
    | none => simp [hrun] at hc
    | some c' =>
      simp only [hrun, Option.filter_some] at hc
      split at hc
      · rename_i hok
        have heq : c' = c := Option.some.inj hc
        exact heq ▸ h_sound c' hok
      · cases hc
  · induction fuel generalizing s₀ with
    | zero => rfl
    | succ k ih => exact ih (next s₀)

end DualWasmContract

end Argon10CliffordResolventAndGriffithsVariationBridge
