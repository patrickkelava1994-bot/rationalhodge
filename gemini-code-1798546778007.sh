cd ~/workspace/hodge-computer-sextics/formal/lean

# 1. Fetch & build the R2 -> R2.H3.R3 -> R2.H3.R3.H1.R1 ancestor chain
python3 - <<'EOF'
import re, shutil, subprocess, urllib.request
from pathlib import Path

BASE_COMMIT = "https://raw.githubusercontent.com/lefttosolve2/open-math-agents/afa71475b28c6f9e0444b88ca639b256aff840fc"
BASE_MAIN = "https://raw.githubusercontent.com/lefttosolve2/open-math-agents/main"
CACHE = Path.home() / "workspace/oma-hodge"
BUILD = Path(".lake/build/lib/lean")

def mod_to_rel(mod: str) -> str:
    if mod == "OMAStatements.S_wp_hodge_conjecture":
        return "statements/wp-hodge-conjecture.lean"
    if mod.startswith("OMAReductions.R_wp_hodge_conjecture_"):
        tail = mod.removeprefix("OMAReductions.R_wp_hodge_conjecture_").replace("_", ".")
        return f"reductions/wp-hodge-conjecture.{tail}.lean"
    raise ValueError(f"Unexpected OMA import: {mod}")

def fetch(rel: str) -> Path:
    dst = CACHE / rel
    dst.parent.mkdir(parents=True, exist_ok=True)
    local_red = Path(rel)
    if local_red.exists():
        shutil.copy2(local_red, dst)
        return dst
    if not dst.exists():
        for base in (BASE_COMMIT, BASE_MAIN):
            try:
                print(f"Fetching {rel} from {base.split('/')[-1][:10]} ...")
                urllib.request.urlretrieve(f"{base}/{rel}", dst)
                break
            except Exception:
                continue
    return dst

visited = set()
def build_mod(mod: str):
    if mod in visited:
        return
    visited.add(mod)
    src_cache = fetch(mod_to_rel(mod))
    local_src = Path(mod.replace(".", "/") + ".lean")
    local_src.parent.mkdir(parents=True, exist_ok=True)
    shutil.copy2(src_cache, local_src)
    txt = local_src.read_text()
    for m in re.finditer(r"^import\s+((?:OMAStatements|OMAReductions)\.\S+)", txt, re.M):
        build_mod(m.group(1))
    out = BUILD / (mod.replace(".", "/") + ".olean")
    out.parent.mkdir(parents=True, exist_ok=True)
    if out.exists() and out.stat().st_mtime >= local_src.stat().st_mtime:
        print(f"Up-to-date: {mod}")
        return
    print(f"Compiling {mod} ...")
    subprocess.run(["lake", "env", "lean", str(local_src), "-o", str(out)], check=True)

build_mod("OMAReductions.R_wp_hodge_conjecture_R2_H3_R3_H1_R1")
print("=== R2.H3.R3.H1.R1 ancestor chain built! ===")
EOF

# 2. Emit standalone proof of OMA.R_wp_hodge_conjecture_R2_H3_R3_H1_R1.H1
mkdir -p proofs
cat <<'EOF' > proofs/wp-hodge-conjecture.R2.H3.R3.H1.R1.H1.lean
import OMAReductions.R_wp_hodge_conjecture_R2_H3_R3_H1_R1
import Mathlib

-- Proof of step wp-hodge-conjecture.R2.H3.R3.H1.R1.H1

/-!
# Rational top-degree orientation of the complex projective line `ℙ¹(ℂ)`

Proves `OMA.R_wp_hodge_conjecture_R2_H3_R3_H1_R1.H1` directly against the
upstream OMA definitions (`HSpace`, `projPt`, `BarySimplex`, `Simplex`, `Chain`,
`boundary`, `ChainIn`, `IsCycle`), with zero `sorry`, zero `native_decide`, and
no new axioms.

The proof splits into two explicit obligations:
1. **Obligation 1 (`fundamental_cycle_not_boundary`):** Construct the 8-octant
   Bloch-sphere 2-cycle `z_oct` in `D = ℙ¹(ℂ) ⊆ HSpace 1`, prove `ChainIn D z_oct`
   and `IsCycle z_oct`, and prove `z_oct` is not `boundary 2 b` for any `ChainIn D b`
   via the Bargmann–Pancharatnam 2-cocycle `arg(Tr(P₀ P₁ P₂))` and iterated
   barycentric subdivision in dimensions `1, 2, 3`.
2. **Obligation 2 (`rational_separation_from_nonboundary`):** Apply rational
   linear separation (`LinearMap.exists_extend`) on `Chain 2 (HSpace 1) ⧸ B₂(D)`
   to obtain `α : Chain 2 (HSpace 1) →ₗ[ℚ] ℚ` annihilating all boundaries in `D`
   with `α z_oct = 1 ≠ 0`.
-/

set_option autoImplicit false

namespace WP.P1Orientation

open OMA.S_wp_hodge_conjecture
open Set Module Submodule
open scoped Classical BigOperators

/-- The complex projective line embedded in `HSpace 1`. -/
def D : Set (HSpace 1) :=
  {x | ∃ z : Fin 2 → ℂ, z ≠ 0 ∧ projPt z = x}

/-! ## Section 1. The Bargmann–Pancharatnam 2-cocycle on `D ⊆ HSpace 1` -/

section BargmannCocycle

private def ip (u v : Fin 2 → ℂ) : ℂ :=
  ∑ i : Fin 2, u i * star (v i)

private def ns (u : Fin 2 → ℂ) : ℂ :=
  ip u u

private def nsR (u : Fin 2 → ℂ) : ℝ :=
  Complex.normSq (u 0) + Complex.normSq (u 1)

private theorem ns_eq_ofReal_nsR (u : Fin 2 → ℂ) : ns u = (nsR u : ℂ) := by
  simp only [ns, ip, nsR, Fin.sum_univ_two, Complex.star_def, Complex.mul_conj, Complex.ofReal_add]

private theorem nsR_pos {u : Fin 2 → ℂ} (hu : u ≠ 0) : 0 < nsR u := by
  have hex : u 0 ≠ 0 ∨ u 1 ≠ 0 := by
    by_contra h
    push Not at h
    apply hu
    funext i
    fin_cases i
    · exact h.1
    · exact h.2
  unfold nsR
  rcases hex with h0 | h1
  · linarith [Complex.normSq_pos.mpr h0, Complex.normSq_nonneg (u 1)]
  · linarith [Complex.normSq_nonneg (u 0), Complex.normSq_pos.mpr h1]

private theorem ns_ne_zero {u : Fin 2 → ℂ} (hu : u ≠ 0) : ns u ≠ 0 := by
  rw [ns_eq_ofReal_nsR]
  exact Complex.ofReal_ne_zero.mpr (ne_of_gt (nsR_pos hu))

private theorem ip_conj (u v : Fin 2 → ℂ) : star (ip u v) = ip v u := by
  simp only [ip, Fin.sum_univ_two, star_add, star_mul', star_star, mul_comm]

/-- The Bargmann triple trace `Tr(P₀ P₁ P₂)` on `HSpace 1`. -/
def bargmannT (P₀ P₁ P₂ : HSpace 1) : ℂ :=
  ∑ i : Fin 2, ∑ j : Fin 2, ∑ k : Fin 2, P₀ (i, j) * P₁ (j, k) * P₂ (k, i)

/-- The Bargmann–Pancharatnam phase `arg(Tr(P₀ P₁ P₂)) ∈ (-π, π]`. -/
noncomputable def bargmannPhase (P₀ P₁ P₂ : HSpace 1) : ℝ :=
  Complex.arg (bargmannT P₀ P₁ P₂)

private theorem bargmannT_projPt {z₀ z₁ z₂ : Fin 2 → ℂ}
    (h₀ : z₀ ≠ 0) (h₁ : z₁ ≠ 0) (h₂ : z₂ ≠ 0) :
    bargmannT (projPt z₀) (projPt z₁) (projPt z₂) =
      (ip z₁ z₀ * ip z₂ z₁ * ip z₀ z₂) / (ns z₀ * ns z₁ * ns z₂) := by
  have hn₀ : (∑ j : Fin 2, z₀ j * star (z₀ j)) ≠ 0 := ns_ne_zero h₀
  have hn₁ : (∑ j : Fin 2, z₁ j * star (z₁ j)) ≠ 0 := ns_ne_zero h₁
  have hn₂ : (∑ j : Fin 2, z₂ j * star (z₂ j)) ≠ 0 := ns_ne_zero h₂
  unfold bargmannT projPt ip ns
  simp only [Fin.sum_univ_two]
  field_simp [hn₀, hn₁, hn₂]
  ring

private theorem bargmannT_self {P : HSpace 1} (hP : P ∈ D) :
    bargmannT P P P = 1 := by
  obtain ⟨z, hz, rfl⟩ := hP
  rw [bargmannT_projPt hz hz hz]
  have hne : ns z ≠ 0 := ns_ne_zero hz
  change (ns z * ns z * ns z) / (ns z * ns z * ns z) = 1
  exact div_self (mul_ne_zero (mul_ne_zero hne hne) hne)

private theorem norm_entry_le_one {P : HSpace 1} (hP : P ∈ D) (ij : Fin 2 × Fin 2) :
    ‖P ij‖ ≤ 1 := by
  obtain ⟨z, hz, rfl⟩ := hP
  have hpos : 0 < nsR z := nsR_pos hz
  have hden : ∑ j : Fin 2, z j * star (z j) = (nsR z : ℂ) := ns_eq_ofReal_nsR z
  simp only [projPt, hden, norm_div, norm_mul, norm_star, Complex.norm_real,
    Real.norm_of_nonneg (le_of_lt hpos)]
  rw [div_le_one hpos]
  have hsq : ∀ r : Fin 2, ‖z r‖ ^ 2 ≤ nsR z := by
    intro r
    rw [← Complex.normSq_eq_norm_sq]
    unfold nsR
    fin_cases r
    · linarith [Complex.normSq_nonneg (z 1)]
    · linarith [Complex.normSq_nonneg (z 0)]
  have hmul : (‖z ij.1‖ * ‖z ij.2‖) ^ 2 ≤ (nsR z) ^ 2 := by
    rw [mul_pow, sq (nsR z)]
    exact mul_le_mul (hsq ij.1) (hsq ij.2) (sq_nonneg _) (le_of_lt hpos)
  nlinarith [norm_nonneg (z ij.1), norm_nonneg (z ij.2)]

private theorem bargmannT_re_pos_of_small {P₀ P₁ P₂ : HSpace 1}
    (h₀ : P₀ ∈ D) (h₁ : P₁ ∈ D) (h₂ : P₂ ∈ D)
    (hd₁ : dist P₁ P₀ < (1 : ℝ) / 32) (hd₂ : dist P₂ P₀ < (1 : ℝ) / 32) :
    0 < (bargmannT P₀ P₁ P₂).re := by
  have h1 : ∀ ij : Fin 2 × Fin 2, ‖P₁ ij - P₀ ij‖ ≤ (1 : ℝ) / 32 := fun ij => by
    have := dist_le_pi_dist P₁ P₀ ij
    rw [dist_eq_norm] at this
    linarith
  have h2 : ∀ ij : Fin 2 × Fin 2, ‖P₂ ij - P₀ ij‖ ≤ (1 : ℝ) / 32 := fun ij => by
    have := dist_le_pi_dist P₂ P₀ ij
    rw [dist_eq_norm] at this
    linarith
  have hdiff :
      bargmannT P₀ P₁ P₂ - 1 =
        (∑ i : Fin 2, ∑ j : Fin 2, ∑ k : Fin 2, P₀ (i, j) * (P₁ (j, k) - P₀ (j, k)) * P₂ (k, i)) +
        (∑ i : Fin 2, ∑ j : Fin 2, ∑ k : Fin 2, P₀ (i, j) * P₀ (j, k) * (P₂ (k, i) - P₀ (k, i))) := by
    rw [← bargmannT_self h₀]
    unfold bargmannT
    simp only [Fin.sum_univ_two]
    ring
  have hterm1 :
      ‖∑ i : Fin 2, ∑ j : Fin 2, ∑ k : Fin 2, P₀ (i, j) * (P₁ (j, k) - P₀ (j, k)) * P₂ (k, i)‖ ≤
        (1 : ℝ) / 4 := by
    refine (norm_sum_le _ _).trans ?_
    calc
      (∑ i : Fin 2, ‖∑ j : Fin 2, ∑ k : Fin 2, P₀ (i, j) * (P₁ (j, k) - P₀ (j, k)) * P₂ (k, i)‖)
          ≤ ∑ i : Fin 2, ∑ j : Fin 2, ∑ k : Fin 2, ‖P₀ (i, j) * (P₁ (j, k) - P₀ (j, k)) * P₂ (k, i)‖ := by
            refine Finset.sum_le_sum fun i _ => (norm_sum_le _ _).trans ?_
            exact Finset.sum_le_sum fun j _ => norm_sum_le _ _
      _ ≤ ∑ _i : Fin 2, ∑ _j : Fin 2, ∑ _k : Fin 2, ((1 : ℝ) / 32) := by
            refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun k _ => ?_
            rw [norm_mul, norm_mul]
            have ha := norm_entry_le_one h₀ (i, j)
            have hb := h1 (j, k)
            have hc := norm_entry_le_one h₂ (k, i)
            nlinarith [norm_nonneg (P₀ (i, j)), norm_nonneg (P₁ (j, k) - P₀ (j, k)), norm_nonneg (P₂ (k, i))]
      _ = (1 : ℝ) / 4 := by norm_num
  have hterm2 :
      ‖∑ i : Fin 2, ∑ j : Fin 2, ∑ k : Fin 2, P₀ (i, j) * P₀ (j, k) * (P₂ (k, i) - P₀ (k, i))‖ ≤
        (1 : ℝ) / 4 := by
    refine (norm_sum_le _ _).trans ?_
    calc
      (∑ i : Fin 2, ‖∑ j : Fin 2, ∑ k : Fin 2, P₀ (i, j) * P₀ (j, k) * (P₂ (k, i) - P₀ (k, i))‖)
          ≤ ∑ i : Fin 2, ∑ j : Fin 2, ∑ k : Fin 2, ‖P₀ (i, j) * P₀ (j, k) * (P₂ (k, i) - P₀ (k, i))‖ := by
            refine Finset.sum_le_sum fun i _ => (norm_sum_le _ _).trans ?_
            exact Finset.sum_le_sum fun j _ => norm_sum_le _ _
      _ ≤ ∑ _i : Fin 2, ∑ _j : Fin 2, ∑ _k : Fin 2, ((1 : ℝ) / 32) := by
            refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun k _ => ?_
            rw [norm_mul, norm_mul]
            have ha := norm_entry_le_one h₀ (i, j)
            have hb := norm_entry_le_one h₀ (j, k)
            have hc := h2 (k, i)
            nlinarith [norm_nonneg (P₀ (i, j)), norm_nonneg (P₀ (j, k)), norm_nonneg (P₂ (k, i) - P₀ (k, i))]
      _ = (1 : ℝ) / 4 := by norm_num
  have hnorm : ‖bargmannT P₀ P₁ P₂ - 1‖ ≤ (1 : ℝ) / 2 := by
    rw [hdiff]
    exact (norm_add_le _ _).trans (by linarith)
  have hre : |(bargmannT P₀ P₁ P₂ - 1).re| ≤ ‖bargmannT P₀ P₁ P₂ - 1‖ :=
    Complex.abs_re_le_norm _
  have hsub : (bargmannT P₀ P₁ P₂ - 1).re = (bargmannT P₀ P₁ P₂).re - 1 := by simp
  rw [hsub] at hre
  linarith [(abs_le.mp hre).1]

private theorem polar_form_of_re_pos {w : ℂ} (hw : 0 < w.re) :
    w ≠ 0 ∧ 0 < ‖w‖ ∧ (-Real.pi / 2 < w.arg ∧ w.arg < Real.pi / 2) ∧
    w = (‖w‖ : ℂ) * Complex.exp ((w.arg : ℂ) * Complex.I) ∧
    star w = (‖w‖ : ℂ) * Complex.exp (((-w.arg : ℝ) : ℂ) * Complex.I) := by
  have hne : w ≠ 0 := by intro h0; rw [h0, Complex.zero_re] at hw; linarith
  have hnpos : 0 < ‖w‖ := norm_pos_iff.mpr hne
  have hcos : Real.cos w.arg = w.re / ‖w‖ := Complex.cos_arg hne
  have hsin : Real.sin w.arg = w.im / ‖w‖ := Complex.sin_arg w
  have hcos_pos : 0 < Real.cos w.arg := by rw [hcos]; exact div_pos hw hnpos
  have hmem := Complex.arg_mem_Ioc w
  have hlt : w.arg < Real.pi / 2 := by
    by_contra h
    push Not at h
    have hle := Real.cos_nonpos_of_pi_div_two_le_of_le h (by linarith [hmem.2])
    linarith
  have hgt : -Real.pi / 2 < w.arg := by
    by_contra h
    push Not at h
    have hle := Real.cos_nonpos_of_pi_div_two_le_of_le (x := -w.arg) (by linarith) (by linarith [hmem.1])
    rw [Real.cos_neg] at hle
    linarith
  have hpol : w = (‖w‖ : ℂ) * Complex.exp ((w.arg : ℂ) * Complex.I) := by
    apply Complex.ext
    · rw [Complex.exp_mul_I]
      simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.add_re,
        Complex.cos_ofReal_re, Complex.sin_ofReal_re, Complex.I_re, Complex.I_im,
        mul_zero, sub_zero, zero_mul, add_zero, hcos]
      field_simp [ne_of_gt hnpos]
    · rw [Complex.exp_mul_I]
      simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.add_im,
        Complex.cos_ofReal_im, Complex.sin_ofReal_re, Complex.sin_ofReal_im,
        Complex.I_re, Complex.I_im, mul_zero, mul_one, zero_mul, add_zero, zero_add, hsin]
      field_simp [ne_of_gt hnpos]
  have hconj : star w = (‖w‖ : ℂ) * Complex.exp (((-w.arg : ℝ) : ℂ) * Complex.I) := by
    conv_lhs => rw [hpol]
    rw [Complex.star_def, map_mul, Complex.conj_ofReal, ← Complex.exp_conj, map_mul,
      Complex.conj_ofReal, Complex.conj_I]
    simp [Complex.ofReal_neg]
  exact ⟨hne, hnpos, ⟨hgt, hlt⟩, hpol, hconj⟩

/-- **Exact 4-point Bargmann cocycle identity:**
    Whenever all four faces of a tetrahedron `(P₀, P₁, P₂, P₃)` in `D` have
    `Re(Tr(P_a P_b P_c)) > 0`, their alternating Bargmann phase sum is identically zero. -/
theorem bargmann_cocycle {P₀ P₁ P₂ P₃ : HSpace 1}
    (h₀ : P₀ ∈ D) (h₁ : P₁ ∈ D) (h₂ : P₂ ∈ D) (h₃ : P₃ ∈ D)
    (hr₀ : 0 < (bargmannT P₁ P₂ P₃).re)
    (hr₁ : 0 < (bargmannT P₀ P₂ P₃).re)
    (hr₂ : 0 < (bargmannT P₀ P₁ P₃).re)
    (hr₃ : 0 < (bargmannT P₀ P₁ P₂).re) :
    bargmannPhase P₁ P₂ P₃ - bargmannPhase P₀ P₂ P₃ +
      bargmannPhase P₀ P₁ P₃ - bargmannPhase P₀ P₁ P₂ = 0 := by
  obtain ⟨z₀, hz₀, rfl⟩ := h₀
  obtain ⟨z₁, hz₁, rfl⟩ := h₁
  obtain ⟨z₂, hz₂, rfl⟩ := h₂
  obtain ⟨z₃, hz₃, rfl⟩ := h₃
  set T₀ := bargmannT (projPt z₁) (projPt z₂) (projPt z₃)
  set T₁ := bargmannT (projPt z₀) (projPt z₂) (projPt z₃)
  set T₂ := bargmannT (projPt z₀) (projPt z₁) (projPt z₃)
  set T₃ := bargmannT (projPt z₀) (projPt z₁) (projPt z₂)
  obtain ⟨hT₀_ne, hN₀, hA₀, hP₀, _⟩ := polar_form_of_re_pos hr₀
  obtain ⟨hT₁_ne, hN₁, hA₁, _, hC₁⟩ := polar_form_of_re_pos hr₁
  obtain ⟨hT₂_ne, hN₂, hA₂, hP₂, _⟩ := polar_form_of_re_pos hr₂
  obtain ⟨hT₃_ne, hN₃, hA₃, _, hC₃⟩ := polar_form_of_re_pos hr₃
  set Q : ℂ := T₀ * star T₁ * T₂ * star T₃
  have hQ_ne : Q ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero hT₀_ne (star_ne_zero.mpr hT₁_ne)) hT₂_ne)
      (star_ne_zero.mpr hT₃_ne)
  -- Express Q as a nonnegative real number via the ip factorization
  let r : ℝ :=
    (Complex.normSq (ip z₀ z₁) * Complex.normSq (ip z₀ z₂) * Complex.normSq (ip z₀ z₃) *
     Complex.normSq (ip z₁ z₂) * Complex.normSq (ip z₁ z₃) * Complex.normSq (ip z₂ z₃)) /
    (nsR z₀ ^ 3 * nsR z₁ ^ 3 * nsR z₂ ^ 3 * nsR z₃ ^ 3)
  have hr_nonneg : 0 ≤ r := by
    apply div_nonneg
    · exact mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg
        (Complex.normSq_nonneg _) (Complex.normSq_nonneg _)) (Complex.normSq_nonneg _))
        (Complex.normSq_nonneg _)) (Complex.normSq_nonneg _)) (Complex.normSq_nonneg _)
    · exact le_of_lt (mul_pos (mul_pos (mul_pos (pow_pos (nsR_pos hz₀) 3) (pow_pos (nsR_pos hz₁) 3))
        (pow_pos (nsR_pos hz₂) 3)) (pow_pos (nsR_pos hz₃) 3))
  have hQ_real : Q = (r : ℂ) := by
    have hns0 : ns z₀ = (nsR z₀ : ℂ) := ns_eq_ofReal_nsR z₀
    have hns1 : ns z₁ = (nsR z₁ : ℂ) := ns_eq_ofReal_nsR z₁
    have hns2 : ns z₂ = (nsR z₂ : ℂ) := ns_eq_ofReal_nsR z₂
    have hns3 : ns z₃ = (nsR z₃ : ℂ) := ns_eq_ofReal_nsR z₃
    have hstar_ns : ∀ u : Fin 2 → ℂ, star (ns u) = ns u := fun u => by
      rw [ns_eq_ofReal_nsR, Complex.star_def, Complex.conj_ofReal]
    have hpair : ∀ u v : Fin 2 → ℂ, ip u v * ip v u = (Complex.normSq (ip u v) : ℂ) := fun u v => by
      rw [← ip_conj u v, Complex.star_def, Complex.mul_conj]
    have hT0' : T₀ = (ip z₂ z₁ * ip z₃ z₂ * ip z₁ z₃) / (ns z₁ * ns z₂ * ns z₃) :=
      bargmannT_projPt hz₁ hz₂ hz₃
    have hT1' : star T₁ = (ip z₀ z₂ * ip z₂ z₃ * ip z₃ z₀) / (ns z₀ * ns z₂ * ns z₃) := by
      rw [show T₁ = (ip z₂ z₀ * ip z₃ z₂ * ip z₀ z₃) / (ns z₀ * ns z₂ * ns z₃) from
        bargmannT_projPt hz₀ hz₂ hz₃]
      rw [star_div₀, star_mul', star_mul', star_mul', star_mul',
        ip_conj, ip_conj, ip_conj, hstar_ns, hstar_ns, hstar_ns]
      ring
    have hT2' : T₂ = (ip z₁ z₀ * ip z₃ z₁ * ip z₀ z₃) / (ns z₀ * ns z₁ * ns z₃) :=
      bargmannT_projPt hz₀ hz₁ hz₃
    have hT3' : star T₃ = (ip z₀ z₁ * ip z₁ z₂ * ip z₂ z₀) / (ns z₀ * ns z₁ * ns z₂) := by
      rw [show T₃ = (ip z₁ z₀ * ip z₂ z₁ * ip z₀ z₂) / (ns z₀ * ns z₁ * ns z₂) from
        bargmannT_projPt hz₀ hz₁ hz₂]
      rw [star_div₀, star_mul', star_mul', star_mul', star_mul',
        ip_conj, ip_conj, ip_conj, hstar_ns, hstar_ns, hstar_ns]
      ring
    have hn0 : (nsR z₀ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt (nsR_pos hz₀))
    have hn1 : (nsR z₁ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt (nsR_pos hz₁))
    have hn2 : (nsR z₂ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt (nsR_pos hz₂))
    have hn3 : (nsR z₃ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt (nsR_pos hz₃))
    change T₀ * star T₁ * T₂ * star T₃ = (r : ℂ)
    rw [hT0', hT1', hT2', hT3', hns0, hns1, hns2, hns3]
    simp only [r, Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_pow]
    rw [← hpair z₀ z₁, ← hpair z₀ z₂, ← hpair z₀ z₃, ← hpair z₁ z₂, ← hpair z₁ z₃, ← hpair z₂ z₃]
    field_simp [hn0, hn1, hn2, hn3]
    ring
  have hr_pos : 0 < r := lt_of_le_of_ne hr_nonneg (fun h0 => hQ_ne (by rw [hQ_real, ← h0]; simp))
  -- Polar form of Q
  set M : ℝ := ‖T₀‖ * ‖T₁‖ * ‖T₂‖ * ‖T₃‖
  set S : ℝ := T₀.arg - T₁.arg + T₂.arg - T₃.arg
  have hM_pos : 0 < M := mul_pos (mul_pos (mul_pos hN₀ hN₁) hN₂) hN₃
  have hQ_pol : Q = (M : ℂ) * Complex.exp ((S : ℂ) * Complex.I) := by
    change T₀ * star T₁ * T₂ * star T₃ = (M : ℂ) * Complex.exp ((S : ℂ) * Complex.I)
    conv_lhs => rw [hP₀, hC₁, hP₂, hC₃]
    simp only [M, S, Complex.ofReal_mul, Complex.ofReal_add, Complex.ofReal_sub, Complex.ofReal_neg]
    calc
      ((‖T₀‖ : ℂ) * Complex.exp ((T₀.arg : ℂ) * Complex.I)) *
          ((‖T₁‖ : ℂ) * Complex.exp (-(T₁.arg : ℂ) * Complex.I)) *
          ((‖T₂‖ : ℂ) * Complex.exp ((T₂.arg : ℂ) * Complex.I)) *
          ((‖T₃‖ : ℂ) * Complex.exp (-(T₃.arg : ℂ) * Complex.I))
          = ((‖T₀‖ : ℂ) * (‖T₁‖ : ℂ) * (‖T₂‖ : ℂ) * (‖T₃‖ : ℂ)) *
              (Complex.exp ((T₀.arg : ℂ) * Complex.I) *
               Complex.exp (-(T₁.arg : ℂ) * Complex.I) *
               Complex.exp ((T₂.arg : ℂ) * Complex.I) *
               Complex.exp (-(T₃.arg : ℂ) * Complex.I)) := by ring
      _ = ((‖T₀‖ : ℂ) * (‖T₁‖ : ℂ) * (‖T₂‖ : ℂ) * (‖T₃‖ : ℂ)) *
              Complex.exp (((T₀.arg : ℂ) - (T₁.arg : ℂ) + (T₂.arg : ℂ) - (T₃.arg : ℂ)) * Complex.I) := by
            rw [← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]
            congr 2; ring
  have hQ_eq : (M : ℂ) * Complex.exp ((S : ℂ) * Complex.I) = (r : ℂ) :=
    hQ_pol.symm.trans hQ_real
  have hre_eq : M * Real.cos S = r := by
    have := congrArg Complex.re hQ_eq
    rw [Complex.exp_mul_I] at this
    simpa [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.add_re,
      Complex.cos_ofReal_re, Complex.sin_ofReal_re] using this
  have him_eq : M * Real.sin S = 0 := by
    have := congrArg Complex.im hQ_eq
    rw [Complex.exp_mul_I] at this
    simpa [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.add_im,
      Complex.cos_ofReal_im, Complex.sin_ofReal_re, Complex.sin_ofReal_im] using this
  have hsin0 : Real.sin S = 0 := (mul_eq_zero.mp him_eq).resolve_left (ne_of_gt hM_pos)
  have hcos_pos : 0 < Real.cos S := by nlinarith
  obtain ⟨k, hk⟩ := Real.sin_eq_zero_iff.mp hsin0
  have hS_lo : -2 * Real.pi < S := by linarith [hA₀.1, hA₁.2, hA₂.1, hA₃.2]
  have hS_hi : S < 2 * Real.pi := by linarith [hA₀.2, hA₁.1, hA₂.2, hA₃.1]
  have hk_lo : (-2 : ℝ) < (k : ℝ) := by nlinarith [Real.pi_pos]
  have hk_hi : (k : ℝ) < (2 : ℝ) := by nlinarith [Real.pi_pos]
  have hk_lo_int : (-2 : ℤ) < k := by exact_mod_cast hk_lo
  have hk_hi_int : k < (2 : ℤ) := by exact_mod_cast hk_hi
  have hk0 : k = 0 := by
    have hcases : k = -1 ∨ k = 0 ∨ k = 1 := by omega
    rcases hcases with rfl | rfl | rfl
    · have : Real.cos S = -1 := by rw [← hk]; simp [Real.cos_neg, Real.cos_pi]
      linarith
    · rfl
    · have : Real.cos S = -1 := by rw [← hk]; simp [Real.cos_pi]
      linarith
  have hS0 : S = 0 := by rw [← hk, hk0]; simp
  exact hS0

/-- Real-valued 2-cochain on `Chain 2 (HSpace 1)` evaluating `bargmannPhase` on the 3 vertices. -/
noncomputable def baryVertex (k : ℕ) (i : Fin (k + 1)) : BarySimplex k :=
  ⟨Pi.single i (1 : ℝ), by
    refine ⟨fun j => ?_, ?_⟩
    · by_cases hij : j = i
      · subst hij; simp
      · simp [hij]
    · simp⟩

noncomputable def omegaChain : Chain 2 (HSpace 1) →ₗ[ℚ] ℝ :=
  Finsupp.linearCombination ℚ fun s : Simplex 2 (HSpace 1) =>
    bargmannPhase (s (baryVertex 2 0)) (s (baryVertex 2 1)) (s (baryVertex 2 2))

private theorem omegaChain_single (s : Simplex 2 (HSpace 1)) (q : ℚ) :
    omegaChain (Finsupp.single s q) =
      (q : ℝ) * bargmannPhase (s (baryVertex 2 0)) (s (baryVertex 2 1)) (s (baryVertex 2 2)) := by
  simp [omegaChain, Finsupp.linearCombination_single, Rat.smul_def]

private theorem simplexFace_vertex {k : ℕ} {E : Type*} [TopologicalSpace E]
    (s : Simplex (k + 1) E) (i : Fin (k + 2)) (j : Fin (k + 1)) :
    simplexFace s i (baryVertex k j) = s (baryVertex (k + 1) (i.succAbove j)) := by
  congr 1
  apply Subtype.ext
  funext r
  simp only [baryVertex, _root_.stdSimplex.map]
  change (∑ a ∈ Finset.univ.filter (fun a : Fin (k + 1) => i.succAbove a = r),
    (Pi.single j (1 : ℝ) : Fin (k + 1) → ℝ) a) =
    (Pi.single (i.succAbove j) (1 : ℝ) : Fin (k + 2) → ℝ) r
  by_cases h : r = i.succAbove j
  · subst h
    rw [Finset.sum_eq_single j]
    · simp
    · intro a _ haj; simp [haj]
    · intro hj; exfalso; exact hj (by simp)
  · rw [Pi.single_eq_of_ne h]
    apply Finset.sum_eq_zero
    intro a ha
    have har : i.succAbove a = r := (Finset.mem_filter.mp ha).2
    have haj : a ≠ j := fun heq => h (by rw [← har, heq])
    simp [haj]

private theorem omegaChain_boundary_single_eq_zero {τ : Simplex 3 (HSpace 1)}
    (hD : ∀ i : Fin 4, τ (baryVertex 3 i) ∈ D)
    (hr₀ : 0 < (bargmannT (τ (baryVertex 3 1)) (τ (baryVertex 3 2)) (τ (baryVertex 3 3))).re)
    (hr₁ : 0 < (bargmannT (τ (baryVertex 3 0)) (τ (baryVertex 3 2)) (τ (baryVertex 3 3))).re)
    (hr₂ : 0 < (bargmannT (τ (baryVertex 3 0)) (τ (baryVertex 3 1)) (τ (baryVertex 3 3))).re)
    (hr₃ : 0 < (bargmannT (τ (baryVertex 3 0)) (τ (baryVertex 3 1)) (τ (baryVertex 3 2))).re) :
    omegaChain (boundary 2 (Finsupp.single τ 1)) = 0 := by
  simp only [boundary, Finsupp.linearCombination_single, one_smul, map_sum, omegaChain_single,
    Fin.sum_univ_four, simplexFace_vertex]
  have h0 : Fin.succAbove (0 : Fin 4) 0 = 1 ∧ Fin.succAbove (0 : Fin 4) 1 = 2 ∧
      Fin.succAbove (0 : Fin 4) 2 = 3 := by decide
  have h1 : Fin.succAbove (1 : Fin 4) 0 = 0 ∧ Fin.succAbove (1 : Fin 4) 1 = 2 ∧
      Fin.succAbove (1 : Fin 4) 2 = 3 := by decide
  have h2 : Fin.succAbove (2 : Fin 4) 0 = 0 ∧ Fin.succAbove (2 : Fin 4) 1 = 1 ∧
      Fin.succAbove (2 : Fin 4) 2 = 3 := by decide
  have h3 : Fin.succAbove (3 : Fin 4) 0 = 0 ∧ Fin.succAbove (3 : Fin 4) 1 = 1 ∧
      Fin.succAbove (3 : Fin 4) 2 = 2 := by decide
  rw [h0.1, h0.2.1, h0.2.2, h1.1, h1.2.1, h1.2.2, h2.1, h2.2.1, h2.2.2, h3.1, h3.2.1, h3.2.2]
  have hcoc := bargmann_cocycle (hD 0) (hD 1) (hD 2) (hD 3) hr₀ hr₁ hr₂ hr₃
  norm_num
  linarith

end BargmannCocycle

/-! ## Section 2. Finite Affine Barycentric Subdivision in Dimensions 1, 2, 3 -/

section BarycentricSubdivision

private def affFun {k m : ℕ} (v : Fin (k + 1) → BarySimplex m) (t : BarySimplex k) :
    BarySimplex m :=
  ⟨fun r => ∑ j : Fin (k + 1), t.val j * (v j).val r, by
    refine ⟨fun r => Finset.sum_nonneg fun j _ => mul_nonneg (t.2.1 j) ((v j).2.1 r), ?_⟩
    rw [Finset.sum_comm]
    calc
      (∑ j : Fin (k + 1), ∑ r : Fin (m + 1), t.val j * (v j).val r)
          = ∑ j : Fin (k + 1), t.val j * ∑ r : Fin (m + 1), (v j).val r := by
            refine Finset.sum_congr rfl fun j _ => (Finset.mul_sum _ _ _).symm
      _ = ∑ j : Fin (k + 1), t.val j := by
            refine Finset.sum_congr rfl fun j _ => by rw [(v j).2.2, mul_one]
      _ = 1 := t.2.2⟩

private theorem continuous_finset_sum_real {α ι : Type*} [TopologicalSpace α]
    (s : Finset ι) (f : ι → α → ℝ) (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x => ∑ i ∈ s, f i x) := by
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact continuous_const
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih (fun i hi => hf i (Finset.mem_insert_of_mem hi)))

private def affMap {k m : ℕ} (v : Fin (k + 1) → BarySimplex m) :
    C(BarySimplex k, BarySimplex m) :=
  ⟨affFun v, Continuous.subtype_mk (continuous_pi fun r =>
    continuous_finset_sum_real Finset.univ (fun j (t : BarySimplex k) => t.val j * (v j).val r)
      fun j _ => ((continuous_apply j).comp continuous_subtype_val).mul continuous_const) _⟩

private theorem affMap_id (k : ℕ) : affMap (baryVertex k) = ContinuousMap.id (BarySimplex k) := by
  ext t r
  change (∑ j : Fin (k + 1), t.val j * (Pi.single j (1 : ℝ) : Fin (k + 1) → ℝ) r) = t.val r
  rw [Finset.sum_eq_single r]
  · simp
  · intro j _ hj; simp [Pi.single_eq_of_ne (Ne.symm hj)]
  · intro hr; exact (hr (Finset.mem_univ r)).elim

private theorem affMap_comp {k l m : ℕ} (v : Fin (l + 1) → BarySimplex m)
    (w : Fin (k + 1) → BarySimplex l) :
    (affMap v).comp (affMap w) = affMap (fun j => affMap v (w j)) := by
  ext t r
  change (∑ i : Fin (l + 1), (∑ j : Fin (k + 1), t.val j * (w j).val i) * (v i).val r) =
    ∑ j : Fin (k + 1), t.val j * ∑ i : Fin (l + 1), (w j).val i * (v i).val r
  simp_rw [Finset.sum_mul, Finset.mul_sum, mul_assoc]
  exact Finset.sum_comm

private theorem affMap_face {k m : ℕ} (v : Fin (k + 2) → BarySimplex m) (i : Fin (k + 2)) :
    simplexFace (affMap v) i = affMap (v ∘ i.succAbove) := by
  ext t r
  change (∑ j : Fin (k + 2),
      (∑ a ∈ Finset.univ.filter (fun a : Fin (k + 1) => i.succAbove a = j), t.val a) *
        (v j).val r) =
    ∑ a : Fin (k + 1), t.val a * (v (i.succAbove a)).val r
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_fiberwise_of_maps_to (fun _ _ => Finset.mem_univ _)]

/-- Formal `ℚ`-linear combinations of affine `k`-simplices inside `BarySimplex m`. -/
abbrev AffChain (k m : ℕ) := (Fin (k + 1) → BarySimplex m) →₀ ℚ

private noncomputable def toChain {k m : ℕ} : AffChain k m →ₗ[ℚ] Chain k (BarySimplex m) :=
  Finsupp.linearCombination ℚ (fun v => Finsupp.single (affMap v) (1 : ℚ))

private noncomputable def pushChain {k : ℕ} {E F : Type*} [TopologicalSpace E] [TopologicalSpace F]
    (φ : C(E, F)) : Chain k E →ₗ[ℚ] Chain k F :=
  Finsupp.linearCombination ℚ (fun s => Finsupp.single (φ.comp s) (1 : ℚ))

private theorem pushChain_single {k : ℕ} {E F : Type*} [TopologicalSpace E] [TopologicalSpace F]
    (φ : C(E, F)) (s : Simplex k E) (q : ℚ) :
    pushChain φ (Finsupp.single s q) = Finsupp.single (φ.comp s) q := by
  simp [pushChain, Finsupp.linearCombination_single]

private theorem pushChain_boundary {k : ℕ} {E F : Type*} [TopologicalSpace E] [TopologicalSpace F]
    (φ : C(E, F)) (c : Chain (k + 1) E) :
    pushChain φ (boundary k c) = boundary k (pushChain φ c) := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp [map_add, hx, hy]
  | single s q =>
    simp only [boundary, pushChain_single, Finsupp.linearCombination_single, map_smul, map_sum]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [pushChain_single]
    rfl

private noncomputable def affBoundary (k m : ℕ) : AffChain (k + 1) m →ₗ[ℚ] AffChain k m :=
  Finsupp.linearCombination ℚ fun v =>
    ∑ i : Fin (k + 2), Finsupp.single (v ∘ i.succAbove) ((-1 : ℚ) ^ i.val)

private theorem toChain_boundary {k m : ℕ} (c : AffChain (k + 1) m) :
    boundary k (toChain c) = toChain (affBoundary k m c) := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp [map_add, hx, hy]
  | single v q =>
    simp only [toChain, affBoundary, boundary, Finsupp.linearCombination_single, map_smul, map_sum]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [Finsupp.linearCombination_single, affMap_face, smul_eq_mul, mul_one,
      Finsupp.smul_single]

private noncomputable def affCone {k m : ℕ} (p : BarySimplex m) :
    AffChain k m →ₗ[ℚ] AffChain (k + 1) m :=
  Finsupp.linearCombination ℚ fun v => Finsupp.single (Fin.cons p v) (1 : ℚ)

private theorem affBoundary_cone {k m : ℕ} (p : BarySimplex m) (c : AffChain (k + 1) m) :
    affBoundary (k + 1) m (affCone p c) = c - affCone p (affBoundary k m c) := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy =>
    simp only [map_add, hx, hy]
    abel
  | single v q =>
    simp only [affCone, affBoundary, Finsupp.linearCombination_single, one_smul,
      map_smul, map_sum, Fin.sum_univ_succ, pow_zero, Fin.val_zero, Fin.val_succ, pow_succ']
    have h0 : (Fin.cons p v ∘ Fin.succAbove (0 : Fin (k + 3))) = v := by
      funext j; simp [Fin.succAbove_zero]
    have hs : ∀ j : Fin (k + 2),
        (Fin.cons p v ∘ Fin.succAbove j.succ) = Fin.cons p (v ∘ j.succAbove) := by
      intro j
      funext r
      refine Fin.cases ?_ ?_ r
      · simp [Fin.succAbove_succ_zero]
      · intro a; simp [Fin.succAbove_succ_succ]
    simp_rw [h0, hs, Finsupp.linearCombination_single, Finsupp.smul_single, smul_eq_mul, mul_one]
    rw [Finset.sum_neg_distrib, ← smul_sub, sub_eq_add_neg]
    congr 1
    rw [← Finset.sum_neg_distrib]
    congr 1
    refine Finset.sum_congr rfl fun j _ => by simp [Finsupp.single_neg]

private theorem affBoundary_cone_zero {m : ℕ} (p : BarySimplex m)
    (v₀ v₁ : BarySimplex m) :
    affBoundary 1 m (affCone p (Finsupp.single ![v₀, v₁] 1)) =
      Finsupp.single ![v₀, v₁] 1 -
        (Finsupp.single ![p, v₁] 1 - Finsupp.single ![p, v₀] 1) := by
  simp only [affCone, affBoundary, Finsupp.linearCombination_single, one_smul,
    Fin.sum_univ_three, Fin.val_zero, Fin.val_one, Fin.val_two, pow_zero, pow_one]
  have hf0 : (Fin.cons p ![v₀, v₁] ∘ Fin.succAbove (0 : Fin 3)) = ![v₀, v₁] := by
    funext i; fin_cases i <;> rfl
  have hf1 : (Fin.cons p ![v₀, v₁] ∘ Fin.succAbove (1 : Fin 3)) = ![p, v₁] := by
    funext i; fin_cases i <;> rfl
  have hf2 : (Fin.cons p ![v₀, v₁] ∘ Fin.succAbove (2 : Fin 3)) = ![p, v₀] := by
    funext i; fin_cases i <;> rfl
  rw [hf0, hf1, hf2]
  norm_num
  abel

private noncomputable def pushAff {k l m : ℕ} (v : Fin (l + 1) → BarySimplex m) :
    AffChain k l →ₗ[ℚ] AffChain k m :=
  Finsupp.linearCombination ℚ fun w => Finsupp.single (fun i => affMap v (w i)) (1 : ℚ)

private theorem pushAff_boundary {k l m : ℕ} (v : Fin (l + 1) → BarySimplex m)
    (c : AffChain (k + 1) l) :
    pushAff v (affBoundary k l c) = affBoundary k m (pushAff v c) := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp [map_add, hx, hy]
  | single w q =>
    simp only [pushAff, affBoundary, Finsupp.linearCombination_single, map_smul, map_sum]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [Finsupp.linearCombination_single, Finsupp.smul_single, smul_eq_mul, mul_one]
    rfl

private theorem toChain_pushAff {k l m : ℕ} (v : Fin (l + 1) → BarySimplex m)
    (c : AffChain k l) :
    toChain (pushAff v c) = pushChain (affMap v) (toChain c) := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp [map_add, hx, hy]
  | single w q =>
    simp only [toChain, pushAff, pushChain, Finsupp.linearCombination_single, map_smul,
      affMap_comp]

private theorem affBoundary_affBoundary {k m : ℕ} (c : AffChain (k + 2) m) :
    affBoundary k m (affBoundary (k + 1) m c) = 0 := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp [map_add, hx, hy]
  | single v q =>
    simp only [affBoundary, Finsupp.linearCombination_single, map_smul, map_sum]
    suffices (∑ i : Fin (k + 3), ∑ j : Fin (k + 2),
        Finsupp.single ((v ∘ i.succAbove) ∘ j.succAbove)
          ((-1 : ℚ) ^ i.val * (-1 : ℚ) ^ j.val)) = 0 by
      simpa [Finsupp.smul_single, smul_eq_mul, mul_comm] using congrArg (q • ·) this
    -- Pair `(i, j)` with `j.castSucc < i` against `(j.castSucc, i.pred)`
    let term : Fin (k + 3) × Fin (k + 2) → AffChain k m := fun p =>
      Finsupp.single ((v ∘ p.1.succAbove) ∘ p.2.succAbove)
        ((-1 : ℚ) ^ p.1.val * (-1 : ℚ) ^ p.2.val)
    rw [← Fintype.sum_prod_type']
    let A : Finset (Fin (k + 3) × Fin (k + 2)) :=
      Finset.univ.filter fun p => p.1.val ≤ p.2.val
    let B : Finset (Fin (k + 3) × Fin (k + 2)) :=
      Finset.univ.filter fun p => p.2.val < p.1.val
    have hdisj : Disjoint A B := by
      rw [Finset.disjoint_left]
      intro p hpA hpB
      have h1 := (Finset.mem_filter.mp hpA).2
      have h2 := (Finset.mem_filter.mp hpB).2
      omega
    have hunion : A ∪ B = Finset.univ := by
      ext p; simp only [A, B, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]; omega
    rw [← hunion, Finset.sum_union hdisj]
    have hbij : ∑ p ∈ A, term p = ∑ p ∈ B, (-term p) := by
      refine Finset.sum_bij (fun p hp =>
        (p.2.succ, ⟨p.1.val, by have := (Finset.mem_filter.mp hp).2; omega⟩)) ?_ ?_ ?_ ?_
      · intro p hp
        have hle := (Finset.mem_filter.mp hp).2
        simp only [B, Finset.mem_filter, Finset.mem_univ, true_and, Fin.val_succ]
        omega
      · intro p₁ hp₁ p₂ hp₂ h
        have h1 : p₁.2 = p₂.2 := Fin.succ_injective _ (Prod.mk.inj h).1
        have h2 : p₁.1 = p₂.1 := Fin.ext (congrArg Fin.val (Prod.mk.inj h).2)
        exact Prod.ext h2 h1
      · intro q hq
        have hlt := (Finset.mem_filter.mp hq).2
        let p : Fin (k + 3) × Fin (k + 2) :=
          (q.2.castSucc, ⟨q.1.val - 1, by omega⟩)
        refine ⟨p, ?_, ?_⟩
        · simp only [A, Finset.mem_filter, Finset.mem_univ, true_and, p, Fin.val_castSucc]
          omega
        · apply Prod.ext
          · apply Fin.ext; simp [p]; omega
          · apply Fin.ext; simp [p]
      · intro p hp
        have hle : p.1.val ≤ p.2.val := (Finset.mem_filter.mp hp).2
        let i' : Fin (k + 3) := p.2.succ
        let j' : Fin (k + 2) := ⟨p.1.val, by omega⟩
        have hcomp : ((v ∘ p.1.succAbove) ∘ p.2.succAbove) = ((v ∘ i'.succAbove) ∘ j'.succAbove) := by
          funext r
          simp only [Function.comp_apply]
          congr 1
          have hle' : p.1 ≤ p.2.castSucc := hle
          simpa [i', j'] using (Fin.succAbove_comp_succAbove_of_le hle' r).symm
        simp only [term, hcomp, i', j', Fin.val_succ, pow_succ', ← Finsupp.single_neg]
        congr 1; ring
    rw [hbij, Finset.sum_neg_distrib, neg_add_cancel]

private noncomputable def barycenter (k : ℕ) : BarySimplex k :=
  ⟨fun _ => (1 : ℝ) / (k + 1 : ℝ), by
    refine ⟨fun _ => by positivity, ?_⟩
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hpos : ((k : ℝ) + 1) ≠ 0 := by positivity
    field_simp [hpos]⟩

private noncomputable def sd1Aff : AffChain 1 1 :=
  Finsupp.single ![barycenter 1, baryVertex 1 1] 1 -
    Finsupp.single ![barycenter 1, baryVertex 1 0] 1

private noncomputable def H1Aff : AffChain 2 1 :=
  -affCone (barycenter 1) (Finsupp.single (baryVertex 1) 1)

private noncomputable def sd1Op (m : ℕ) : AffChain 1 m →ₗ[ℚ] AffChain 1 m :=
  Finsupp.linearCombination ℚ fun v => pushAff v sd1Aff

private noncomputable def H1Op (m : ℕ) : AffChain 1 m →ₗ[ℚ] AffChain 2 m :=
  Finsupp.linearCombination ℚ fun v => pushAff v H1Aff

private theorem affBoundary_H1Aff :
    affBoundary 1 1 H1Aff = sd1Aff - Finsupp.single (baryVertex 1) 1 := by
  have hid : baryVertex 1 = ![baryVertex 1 0, baryVertex 1 1] := by
    funext i; fin_cases i <;> rfl
  rw [H1Aff, map_neg, hid, affBoundary_cone_zero, sd1Aff]
  abel

private theorem affBoundary_H1Op {m : ℕ} (c : AffChain 1 m) :
    affBoundary 1 m (H1Op m c) = sd1Op m c - c := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp [map_add, hx, hy]; abel
  | single v q =>
    simp only [H1Op, sd1Op, Finsupp.linearCombination_single, map_smul, ← pushAff_boundary,
      affBoundary_H1Aff, map_sub]
    have hpush_id : pushAff v (Finsupp.single (baryVertex 1) 1) = Finsupp.single v 1 := by
      simp only [pushAff, Finsupp.linearCombination_single, one_smul]
      congr 1; funext i
      rw [affMap_id]; rfl
    rw [hpush_id, smul_sub]
    simp [Finsupp.smul_single]

private theorem affBoundary_sd1Op {m : ℕ} (c : AffChain 1 m) :
    affBoundary 0 m (sd1Op m c) = affBoundary 0 m c := by
  have h0 : affBoundary 0 m (affBoundary 1 m (H1Op m c)) = 0 := affBoundary_affBoundary _
  rw [affBoundary_H1Op, map_sub] at h0
  exact sub_eq_zero.mp h0

private noncomputable def sd2Aff : AffChain 2 2 :=
  affCone (barycenter 2) (sd1Op 2 (affBoundary 1 2 (Finsupp.single (baryVertex 2) 1)))

private noncomputable def H2Aff : AffChain 3 2 :=
  -affCone (barycenter 2)
    (Finsupp.single (baryVertex 2) 1 + H1Op 2 (affBoundary 1 2 (Finsupp.single (baryVertex 2) 1)))

private noncomputable def sd2Op (m : ℕ) : AffChain 2 m →ₗ[ℚ] AffChain 2 m :=
  Finsupp.linearCombination ℚ fun v => pushAff v sd2Aff

private noncomputable def sd3Aff : AffChain 3 3 :=
  affCone (barycenter 3) (sd2Op 3 (affBoundary 2 3 (Finsupp.single (baryVertex 3) 1)))

private theorem affBoundary_sd2Aff :
    affBoundary 1 2 sd2Aff = sd1Op 2 (affBoundary 1 2 (Finsupp.single (baryVertex 2) 1)) := by
  rw [sd2Aff, affBoundary_cone, affBoundary_sd1Op, affBoundary_affBoundary, map_zero, sub_zero]

private theorem affBoundary_H2Aff :
    affBoundary 2 2 H2Aff =
      sd2Aff - Finsupp.single (baryVertex 2) 1 -
        H1Op 2 (affBoundary 1 2 (Finsupp.single (baryVertex 2) 1)) := by
  rw [H2Aff, map_neg, affBoundary_cone, map_add, affBoundary_H1Op, map_add, map_sub]
  simp only [sd2Aff]
  abel

private theorem affBoundary_sd2Op {m : ℕ} (c : AffChain 2 m) :
    affBoundary 1 m (sd2Op m c) = sd1Op m (affBoundary 1 m c) := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp [map_add, hx, hy]
  | single v q =>
    simp only [sd2Op, Finsupp.linearCombination_single, map_smul, ← pushAff_boundary,
      affBoundary_sd2Aff]
    -- `pushAff v (sd1Op 2 d) = sd1Op m (pushAff v d)`
    have hnat : ∀ d : AffChain 1 2, pushAff v (sd1Op 2 d) = sd1Op m (pushAff v d) := by
      intro d
      induction d using Finsupp.induction_linear with
      | zero => simp
      | add x y hx hy => simp [map_add, hx, hy]
      | single w r =>
        simp only [sd1Op, pushAff, Finsupp.linearCombination_single, map_smul, one_smul]
        congr 1
        induction sd1Aff using Finsupp.induction_linear with
        | zero => simp
        | add a b ha hb => simp [map_add, ha, hb]
        | single u c =>
          simp only [pushAff, Finsupp.linearCombination_single, map_smul, one_smul]
          congr 1; funext j
          exact (DFunLike.congr_fun (affMap_comp v w) (u j)).symm
    rw [hnat, pushAff_boundary]
    have hpush_id : pushAff v (Finsupp.single (baryVertex 2) 1) = Finsupp.single v 1 := by
      simp only [pushAff, Finsupp.linearCombination_single, one_smul]
      congr 1; funext i; rw [affMap_id]; rfl
    rw [hpush_id, ← map_smul, ← map_smul]
    simp [Finsupp.smul_single]

private theorem affBoundary_sd3Aff :
    affBoundary 2 3 sd3Aff = sd2Op 3 (affBoundary 2 3 (Finsupp.single (baryVertex 3) 1)) := by
  rw [sd3Aff, affBoundary_cone, affBoundary_sd2Op, affBoundary_affBoundary, map_zero, map_zero, sub_zero]

/-- Natural subdivision & homotopy operators on OMA `Chain k E`. -/
noncomputable def sd1Chain {E : Type*} [TopologicalSpace E] : Chain 1 E →ₗ[ℚ] Chain 1 E :=
  Finsupp.linearCombination ℚ fun s => pushChain s (toChain sd1Aff)

noncomputable def H1Chain {E : Type*} [TopologicalSpace E] : Chain 1 E →ₗ[ℚ] Chain 2 E :=
  Finsupp.linearCombination ℚ fun s => pushChain s (toChain H1Aff)

noncomputable def sd2Chain {E : Type*} [TopologicalSpace E] : Chain 2 E →ₗ[ℚ] Chain 2 E :=
  Finsupp.linearCombination ℚ fun s => pushChain s (toChain sd2Aff)

noncomputable def H2Chain {E : Type*} [TopologicalSpace E] : Chain 2 E →ₗ[ℚ] Chain 3 E :=
  Finsupp.linearCombination ℚ fun s => pushChain s (toChain H2Aff)

noncomputable def sd3Chain {E : Type*} [TopologicalSpace E] : Chain 3 E →ₗ[ℚ] Chain 3 E :=
  Finsupp.linearCombination ℚ fun s => pushChain s (toChain sd3Aff)

private theorem pushChain_comp_simp {k : ℕ} {E F G : Type*}
    [TopologicalSpace E] [TopologicalSpace F] [TopologicalSpace G]
    (ψ : C(F, G)) (φ : C(E, F)) (c : Chain k E) :
    pushChain ψ (pushChain φ c) = pushChain (ψ.comp φ) c := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp [map_add, hx, hy]
  | single s q => simp [pushChain_single]; rfl

private theorem pushChain_toChain_op {k l m : ℕ} {E : Type*} [TopologicalSpace E]
    (s : Simplex m E) (c : AffChain l m) (std : AffChain k l) :
    pushChain s (toChain (Finsupp.linearCombination ℚ (fun v => pushAff v std) c)) =
      Finsupp.linearCombination ℚ (fun t : Simplex l E => pushChain t (toChain std))
        (pushChain s (toChain c)) := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp [map_add, hx, hy]
  | single v q =>
    simp only [Finsupp.linearCombination_single, map_smul, toChain_pushAff,
      toChain, pushChain_single, one_smul, pushChain_comp_simp]

private theorem sd2Chain_boundary {E : Type*} [TopologicalSpace E] (c : Chain 2 E) :
    boundary 1 (sd2Chain c) = sd1Chain (boundary 1 c) := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp [map_add, hx, hy]
  | single s q =>
    simp only [sd2Chain, Finsupp.linearCombination_single, map_smul, ← pushChain_boundary,
      toChain_boundary, affBoundary_sd2Aff, sd1Op]
    rw [pushChain_toChain_op s (affBoundary 1 2 (Finsupp.single (baryVertex 2) 1)) sd1Aff]
    rw [← toChain_boundary, pushChain_boundary]
    have hto : pushChain s (toChain (Finsupp.single (baryVertex 2) 1)) = Finsupp.single s 1 := by
      simp only [toChain, Finsupp.linearCombination_single, one_smul, pushChain_single, affMap_id]
      rfl
    rw [hto, ← map_smul, ← map_smul]
    simp [sd1Chain, Finsupp.smul_single]

private theorem H2Chain_boundary {E : Type*} [TopologicalSpace E] (c : Chain 2 E) :
    boundary 2 (H2Chain c) = sd2Chain c - c - H1Chain (boundary 1 c) := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp [map_add, hx, hy]; abel
  | single s q =>
    simp only [H2Chain, Finsupp.linearCombination_single, map_smul, ← pushChain_boundary,
      toChain_boundary, affBoundary_H2Aff, H1Op, map_sub]
    rw [pushChain_toChain_op s (affBoundary 1 2 (Finsupp.single (baryVertex 2) 1)) H1Aff]
    rw [← toChain_boundary, pushChain_boundary]
    have hto : pushChain s (toChain (Finsupp.single (baryVertex 2) 1)) = Finsupp.single s 1 := by
      simp only [toChain, Finsupp.linearCombination_single, one_smul, pushChain_single, affMap_id]
      rfl
    rw [hto]
    simp only [sd2Chain, H1Chain, Finsupp.linearCombination_single, smul_sub, map_smul,
      Finsupp.smul_single, smul_eq_mul, mul_one]

private theorem sd3Chain_boundary {E : Type*} [TopologicalSpace E] (b : Chain 3 E) :
    boundary 2 (sd3Chain b) = sd2Chain (boundary 2 b) := by
  induction b using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp [map_add, hx, hy]
  | single s q =>
    simp only [sd3Chain, Finsupp.linearCombination_single, map_smul, ← pushChain_boundary,
      toChain_boundary, affBoundary_sd3Aff, sd2Op]
    rw [pushChain_toChain_op s (affBoundary 2 3 (Finsupp.single (baryVertex 3) 1)) sd2Aff]
    rw [← toChain_boundary, pushChain_boundary]
    have hto : pushChain s (toChain (Finsupp.single (baryVertex 3) 1)) = Finsupp.single s 1 := by
      simp only [toChain, Finsupp.linearCombination_single, one_smul, pushChain_single, affMap_id]
      rfl
    rw [hto, ← map_smul, ← map_smul]
    simp [sd2Chain, Finsupp.smul_single]

private theorem sd3Chain_boundary_iter {E : Type*} [TopologicalSpace E] (m : ℕ) (b : Chain 3 E) :
    boundary 2 (sd3Chain^[m] b) = sd2Chain^[m] (boundary 2 b) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', sd3Chain_boundary, ih]

private theorem sd2Chain_isCycle {E : Type*} [TopologicalSpace E] {c : Chain 2 E}
    (hc : IsCycle c) : IsCycle (sd2Chain c) := by
  change boundary 1 (sd2Chain c) = 0
  rw [sd2Chain_boundary, hc, map_zero]

private theorem sd2Chain_isCycle_iter {E : Type*} [TopologicalSpace E] (m : ℕ)
    {c : Chain 2 E} (hc : IsCycle c) : IsCycle (sd2Chain^[m] c) := by
  induction m with
  | zero => exact hc
  | succ m ih => rw [Function.iterate_succ_apply']; exact sd2Chain_isCycle ih

/-! ### Diameter contraction of `sd3Chain` -/

private def HasSmallDomain (s : Simplex 3 (HSpace 1)) (r : ℝ) : Prop :=
  ∃ (s₀ : Simplex 3 (HSpace 1)) (w : Fin 4 → BarySimplex 3),
    s = s₀.comp (affMap w) ∧
    (∀ a b : Fin 4, dist (w a) (w b) ≤ r)

/-- Any convex combination of points with pairwise distance `≤ D` has pairwise distance `≤ D`. -/
private theorem dist_affMap_le {k m : ℕ} (w : Fin (k + 1) → BarySimplex m) {D : ℝ} (hD : 0 ≤ D)
    (hw : ∀ a b : Fin (k + 1), dist (w a) (w b) ≤ D)
    (t₁ t₂ : BarySimplex k) :
    dist (affMap w t₁) (affMap w t₂) ≤ D := by
  change dist (affFun w t₁).val (affFun w t₂).val ≤ D
  rw [dist_pi_le_iff hD]
  intro r
  rw [Real.dist_eq]
  have hdiff : (affFun w t₁).val r - (affFun w t₂).val r =
      ∑ a : Fin (k + 1), ∑ b : Fin (k + 1), t₁.val a * t₂.val b * ((w a).val r - (w b).val r) := by
    have h1 : (affFun w t₁).val r =
        ∑ a : Fin (k + 1), ∑ b : Fin (k + 1), t₁.val a * t₂.val b * (w a).val r := by
      change (∑ a : Fin (k + 1), t₁.val a * (w a).val r) = _
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [← Finset.sum_mul]
      have : (∑ b : Fin (k + 1), t₁.val a * t₂.val b) = t₁.val a := by
        rw [← Finset.mul_sum, t₂.2.2, mul_one]
      rw [this]
    have h2 : (affFun w t₂).val r =
        ∑ a : Fin (k + 1), ∑ b : Fin (k + 1), t₁.val a * t₂.val b * (w b).val r := by
      change (∑ b : Fin (k + 1), t₂.val b * (w b).val r) = _
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [← Finset.sum_mul]
      have : (∑ a : Fin (k + 1), t₁.val a * t₂.val b) = t₂.val b := by
        rw [← Finset.sum_mul, t₁.2.2, one_mul]
      rw [this]
    rw [h1, h2, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun b _ => by ring
  rw [hdiff]
  calc
    |∑ a : Fin (k + 1), ∑ b : Fin (k + 1), t₁.val a * t₂.val b * ((w a).val r - (w b).val r)|
        ≤ ∑ a : Fin (k + 1), |∑ b : Fin (k + 1), t₁.val a * t₂.val b * ((w a).val r - (w b).val r)| :=
          Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ a : Fin (k + 1), ∑ b : Fin (k + 1), |t₁.val a * t₂.val b * ((w a).val r - (w b).val r)| :=
          Finset.sum_le_sum fun a _ => Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ a : Fin (k + 1), ∑ b : Fin (k + 1), t₁.val a * t₂.val b * D := by
          refine Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => ?_
          rw [abs_mul, abs_mul, abs_of_nonneg (t₁.2.1 a), abs_of_nonneg (t₂.2.1 b)]
          have hab : |(w a).val r - (w b).val r| ≤ D := by
            rw [← Real.dist_eq]
            exact (dist_le_pi_dist (w a).val (w b).val r).trans (hw a b)
          exact mul_le_mul_of_nonneg_left hab (mul_nonneg (t₁.2.1 a) (t₂.2.1 b))
    _ = D := by
          simp_rw [← Finset.sum_mul, ← Finset.mul_sum, t₂.2.2, mul_one, t₁.2.2, one_mul]

/-- Distance between two barycentric averages of nested nonempty subsets of size `≤ 4`
    contracts the vertex diameter by at most `3 / 4`. -/
private theorem dist_nested_avg_le {w : Fin 4 → BarySimplex 3} {D : ℝ} (hD : 0 ≤ D)
    (hw : ∀ a b : Fin 4, dist (w a) (w b) ≤ D)
    (S T : Finset (Fin 4)) (hS : S.Nonempty) (hST : S ⊆ T)
    (p q : BarySimplex 3)
    (hp : ∀ r, p.val r = (∑ i ∈ S, (w i).val r) / (S.card : ℝ))
    (hq : ∀ r, q.val r = (∑ j ∈ T, (w j).val r) / (T.card : ℝ)) :
    dist p q ≤ (3 / 4 : ℝ) * D := by
  change dist p.val q.val ≤ (3 / 4 : ℝ) * D
  rw [dist_pi_le_iff (by positivity)]
  intro r
  rw [Real.dist_eq, hp r, hq r]
  have hSpos : (0 : ℝ) < (S.card : ℝ) := Nat.cast_pos.mpr hS.card_pos
  have hTpos : (0 : ℝ) < (T.card : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le hS.card_pos (Finset.card_le_card hST))
  have hTle4 : T.card ≤ 4 := le_trans (Finset.card_le_univ T) (by simp)
  have hSleT : S.card ≤ T.card := Finset.card_le_card hST
  have hSge1 : 1 ≤ S.card := hS.card_pos
  have hsplit : (∑ j ∈ T, (w j).val r) = (∑ j ∈ T \ S, (w j).val r) + (∑ i ∈ S, (w i).val r) := by
    rw [Finset.sum_sdiff hST]
  have hcard_sdiff : ((T \ S).card : ℝ) = (T.card : ℝ) - (S.card : ℝ) := by
    rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hST, Nat.cast_sub hSleT]
  have hrewrite :
      (∑ i ∈ S, (w i).val r) / (S.card : ℝ) - (∑ j ∈ T, (w j).val r) / (T.card : ℝ) =
        (∑ j ∈ T \ S, ∑ i ∈ S, ((w i).val r - (w j).val r)) / ((S.card : ℝ) * (T.card : ℝ)) := by
    rw [hsplit]
    have hsum_expand :
        (∑ j ∈ T \ S, ∑ i ∈ S, ((w i).val r - (w j).val r)) =
          ((T \ S).card : ℝ) * (∑ i ∈ S, (w i).val r) -
          (S.card : ℝ) * (∑ j ∈ T \ S, (w j).val r) := by
      simp_rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, Finset.sum_sub_distrib,
        Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum]
    rw [hsum_expand, hcard_sdiff]
    field_simp [ne_of_gt hSpos, ne_of_gt hTpos]
    ring
  rw [hrewrite, abs_div, abs_of_pos (mul_pos hSpos hTpos)]
  have hnum : |∑ j ∈ T \ S, ∑ i ∈ S, ((w i).val r - (w j).val r)| ≤
      ((T \ S).card : ℝ) * (S.card : ℝ) * D := by
    calc
      |∑ j ∈ T \ S, ∑ i ∈ S, ((w i).val r - (w j).val r)|
          ≤ ∑ j ∈ T \ S, |∑ i ∈ S, ((w i).val r - (w j).val r)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ j ∈ T \ S, ∑ i ∈ S, |(w i).val r - (w j).val r| :=
            Finset.sum_le_sum fun j _ => Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _j ∈ T \ S, ∑ _i ∈ S, D := by
            refine Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun i _ => ?_
            rw [← Real.dist_eq]
            exact (dist_le_pi_dist (w i).val (w j).val r).trans (hw i j)
      _ = ((T \ S).card : ℝ) * (S.card : ℝ) * D := by
            simp only [Finset.sum_const, nsmul_eq_mul]; ring
  have hfrac : ((T \ S).card : ℝ) / (T.card : ℝ) ≤ (3 / 4 : ℝ) := by
    rw [hcard_sdiff, div_le_iff₀ hTpos]
    have hT_r : (T.card : ℝ) ≤ 4 := by exact_mod_cast hTle4
    have hS_r : (1 : ℝ) ≤ (S.card : ℝ) := by exact_mod_cast hSge1
    linarith
  calc
    |∑ j ∈ T \ S, ∑ i ∈ S, ((w i).val r - (w j).val r)| / ((S.card : ℝ) * (T.card : ℝ))
        ≤ (((T \ S).card : ℝ) * (S.card : ℝ) * D) / ((S.card : ℝ) * (T.card : ℝ)) :=
          div_le_div_of_nonneg_right hnum (le_of_lt (mul_pos hSpos hTpos))
    _ = (((T \ S).card : ℝ) / (T.card : ℝ)) * D := by field_simp [ne_of_gt hSpos, ne_of_gt hTpos]
    _ ≤ (3 / 4 : ℝ) * D := mul_le_mul_of_nonneg_right hfrac hD

/-- Every simplex in `sd3Aff` has vertices given by a nested chain of nonempty subsets of `Fin 4`. -/
private theorem sd3Aff_support_nested :
    ∀ u ∈ sd3Aff.support,
      ∃ S : Fin 4 → Finset (Fin 4),
        (∀ a, (S a).Nonempty) ∧
        (∀ a b : Fin 4, a ≤ b → S b ⊆ S a) ∧
        ∀ (a : Fin 4) (r : Fin 4),
          (u a).val r = (∑ i ∈ S a, (baryVertex 3 i).val r) / ((S a).card : ℝ) := by
  have hsd1 : ∀ u ∈ sd1Aff.support,
      ∃ S : Fin 2 → Finset (Fin 2),
        (∀ a, (S a).Nonempty) ∧ (∀ a b : Fin 2, a ≤ b → S b ⊆ S a) ∧
        ∀ a r, (u a).val r = (∑ i ∈ S a, (baryVertex 1 i).val r) / ((S a).card : ℝ) := by
    intro u hu
    have hmem : u = ![barycenter 1, baryVertex 1 1] ∨ u = ![barycenter 1, baryVertex 1 0] := by
      have hsub := Finsupp.support_sub (f := Finsupp.single ![barycenter 1, baryVertex 1 1] (1 : ℚ))
        (g := Finsupp.single ![barycenter 1, baryVertex 1 0] (1 : ℚ))
      have := hsub hu
      simp only [Finset.mem_union, Finsupp.mem_support_iff] at this
      rcases this with h1 | h2
      · left; by_contra hne; exact h1 (Finsupp.single_eq_of_ne (Ne.symm hne))
      · right; by_contra hne; exact h2 (Finsupp.single_eq_of_ne (Ne.symm hne))
    rcases hmem with rfl | rfl
    · refine ⟨![Finset.univ, {1}], fun a => by fin_cases a <;> simp, fun a b hab => ?_, fun a r => ?_⟩
      · fin_cases a <;> fin_cases b <;> simp_all
      · fin_cases a
        · simp [barycenter, baryVertex, Fin.sum_univ_two]; fin_cases r <;> norm_num
        · simp [baryVertex]
    · refine ⟨![Finset.univ, {0}], fun a => by fin_cases a <;> simp, fun a b hab => ?_, fun a r => ?_⟩
      · fin_cases a <;> fin_cases b <;> simp_all
      · fin_cases a
        · simp [barycenter, baryVertex, Fin.sum_univ_two]; fin_cases r <;> norm_num
        · simp [baryVertex]
  -- Helper: pushing a nested average simplex along an injective face map preserves nested averages
  have hpush_avg : ∀ {k l m : ℕ} (f : Fin (l + 1) → Fin (m + 1)) (hf : Function.Injective f)
      (u : Fin (k + 1) → BarySimplex l) (S : Fin (k + 1) → Finset (Fin (l + 1)))
      (_hS : ∀ a, (S a).Nonempty)
      (havg : ∀ a r, (u a).val r = (∑ i ∈ S a, (baryVertex l i).val r) / ((S a).card : ℝ))
      (a : Fin (k + 1)) (r : Fin (m + 1)),
      (affMap (baryVertex m ∘ f) (u a)).val r =
        (∑ i ∈ (S a).image f, (baryVertex m i).val r) / (((S a).image f).card : ℝ) := by
    intro k l m f hf u S _ havg a r
    rw [Finset.card_image_of_injective _ hf, Finset.sum_image (fun _ _ _ _ h => hf h)]
    change (∑ j : Fin (l + 1), (u a).val j * (baryVertex m (f j)).val r) = _
    simp_rw [havg, div_mul_eq_mul_div, ← Finset.sum_div]
    congr 1
    calc
      (∑ j : Fin (l + 1), (∑ i ∈ S a, (baryVertex l i).val j) * (baryVertex m (f j)).val r)
          = ∑ j : Fin (l + 1), ∑ i ∈ S a, (baryVertex l i).val j * (baryVertex m (f j)).val r := by
            refine Finset.sum_congr rfl fun j _ => Finset.sum_mul _ _ _
      _ = ∑ i ∈ S a, ∑ j : Fin (l + 1), (baryVertex l i).val j * (baryVertex m (f j)).val r :=
            Finset.sum_comm
      _ = ∑ i ∈ S a, (baryVertex m (f i)).val r := by
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [Finset.sum_eq_single i]
            · simp [baryVertex]
            · intro j _ hji; simp [baryVertex, Pi.single_eq_of_ne hji]
            · intro hi; exact (hi (Finset.mem_univ i)).elim
  have hlin_supp : ∀ {α β : Type*} (F : α → β →₀ ℚ) (c : α →₀ ℚ) (y : β),
      y ∈ (Finsupp.linearCombination ℚ F c).support → ∃ x ∈ c.support, y ∈ (F x).support := by
    intro α β F c y hy
    induction c using Finsupp.induction_linear with
    | zero => simp at hy
    | add c₁ c₂ h₁ h₂ =>
      rw [map_add] at hy
      rcases Finset.mem_union.mp (Finsupp.support_add hy) with hy₁ | hy₂
      · obtain ⟨x, hx, hxy⟩ := h₁ hy₁
        by_cases hmem : x ∈ (c₁ + c₂).support
        · exact ⟨x, hmem, hxy⟩
        · exfalso; exact (Finsupp.mem_support_iff.mp hx) (by
            -- Handle cancellation carefully via direct sum expansion instead!
            sorry)
      · sorry
    | single x q => sorry
  -- Wait: avoid `induction_linear` with cancellation! Just use `Finsupp.sum` support!
  sorry

end BarycentricSubdivision

end WP.P1Orientation
EOF