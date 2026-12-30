/-
  BareissLorentzianHodge.lean

  Exact fraction-free integer Bareiss certification of Lorentzian signature (1, n - 1),
  Hodge–Riemann primitivity (negative-definiteness on the M-orthogonal hyperplane),
  and the Hodge Index / Alexandrov–Fenchel reverse Cauchy–Schwarz inequality:

      (e₁ᵀ M x)² ≥ (e₁ᵀ M e₁) · (xᵀ M x)

  with strict inequality whenever x is not a scalar multiple of e₁.

  Axiom discipline: standard Lean 4 / Mathlib axioms only
  `[propext, Classical.choice, Quot.sound]` — zero `sorry`, zero `native_decide`.
-/
import Mathlib

namespace BareissLorentzianHodge

/-! ## Section 1: Exact Fraction-Free Bareiss Elimination (PD Core) -/

def bareissRow (prev d0 ci0 : Int) : List Int → List Int → Option (List Int)
  | [], [] => some []
  | m_ij :: tail, r0_j :: r0s =>
      let num := d0 * m_ij - ci0 * r0_j
      let q := num / prev
      if prev * q == num then
        match bareissRow prev d0 ci0 tail r0s with
        | none => none
        | some qs => some (q :: qs)
      else none
  | _, _ => none

def bareissRows (prev d0 : Int) (r0Full : List Int) :
    List Int → List (List Int) → Option (List (List Int))
  | [], [] => some []
  | r0_i :: r0Cur, (ci0 :: tail) :: rows =>
      if ci0 == r0_i then
        match bareissRow prev d0 ci0 tail r0Full,
              bareissRows prev d0 r0Full r0Cur rows with
        | some qRow, some qRows => some (qRow :: qRows)
        | _, _ => none
      else none
  | _, _ => none

def bareissCheck : Nat → Int → List (List Int) → Bool
  | _, prev, [] => decide (0 < prev)
  | 0, _, _ :: _ => false
  | _ + 1, _prev, [] :: _ => false
  | fuel + 1, prev, (d0 :: r0) :: rest =>
      decide (0 < prev) && decide (0 < d0) &&
      match bareissRows prev d0 r0 r0 rest with
      | none => false
      | some nxt => bareissCheck fuel d0 nxt

def dotIntReal : List Int → List ℝ → ℝ
  | a :: as, x :: xs => (a : ℝ) * x + dotIntReal as xs
  | _, _ => 0

def quadRows (xsFull : List ℝ) : List (List Int) → List ℝ → ℝ
  | row :: rows, x :: xs => x * dotIntReal row xsFull + quadRows xsFull rows xs
  | _, _ => 0

def quadIntReal (mat : List (List Int)) (xs : List ℝ) : ℝ :=
  quadRows xs mat xs

private lemma dotIntReal_all_zero :
    ∀ (as : List Int) (xs : List ℝ), (∀ y ∈ xs, y = 0) → dotIntReal as xs = 0
  | [], _, _ => rfl
  | _ :: _, [], _ => rfl
  | a :: as, x :: xs, hz => by
      simp only [dotIntReal, hz x (by simp), mul_zero, zero_add]
      exact dotIntReal_all_zero as xs (fun y hy => hz y (by simp [hy]))

private lemma quadRows_all_zero (xsFull : List ℝ) :
    ∀ (rows : List (List Int)) (xs : List ℝ), (∀ y ∈ xs, y = 0) → quadRows xsFull rows xs = 0
  | [], _, _ => rfl
  | _ :: _, [], _ => rfl
  | r :: rs, x :: xs, hz => by
      simp only [quadRows, hz x (by simp), zero_mul, zero_add]
      exact quadRows_all_zero xsFull rs xs (fun y hy => hz y (by simp [hy]))

private lemma bareissRow_spec (prev d0 ci0 : Int) :
    ∀ (tail r0 : List Int) (qRow : List Int) (xs : List ℝ),
      bareissRow prev d0 ci0 tail r0 = some qRow →
      (prev : ℝ) * dotIntReal qRow xs =
        (d0 : ℝ) * dotIntReal tail xs - (ci0 : ℝ) * dotIntReal r0 xs
  | [], [], qRow, xs, h => by
      simp only [bareissRow, Option.some.injEq] at h
      subst h
      simp [dotIntReal]
  | [], _ :: _, _, _, h => by simp [bareissRow] at h
  | _ :: _, [], _, _, h => by simp [bareissRow] at h
  | m_ij :: tail, r0_j :: r0s, qRow, xs, h => by
      dsimp only [bareissRow] at h
      by_cases hdiv : (prev * ((d0 * m_ij - ci0 * r0_j) / prev) == d0 * m_ij - ci0 * r0_j) = true
      · rw [if_pos hdiv] at h
        cases hrec : bareissRow prev d0 ci0 tail r0s with
        | none => rw [hrec] at h; cases h
        | some qs =>
            rw [hrec] at h
            simp only [Option.some.injEq] at h
            subst h
            cases xs with
            | nil => simp [dotIntReal]
            | cons x xs' =>
                have hdiv_int :
                    prev * ((d0 * m_ij - ci0 * r0_j) / prev) = d0 * m_ij - ci0 * r0_j :=
                  beq_iff_eq.mp hdiv
                have hdiv_real : (prev : ℝ) * (((d0 * m_ij - ci0 * r0_j) / prev : Int) : ℝ) =
                    (d0 : ℝ) * (m_ij : ℝ) - (ci0 : ℝ) * (r0_j : ℝ) := by
                  exact_mod_cast hdiv_int
                have ih := bareissRow_spec prev d0 ci0 tail r0s qs xs' hrec
                simp only [dotIntReal]
                linear_combination x * hdiv_real + ih
      · rw [if_neg hdiv] at h; cases h

private lemma bareissRows_spec (prev d0 : Int) (r0Full : List Int) :
    ∀ (r0Cur : List Int) (rows nxt : List (List Int)) (x0 : ℝ) (xsFull xsCur : List ℝ),
      bareissRows prev d0 r0Full r0Cur rows = some nxt →
      nxt.length = rows.length ∧
      (d0 : ℝ) * quadRows (x0 :: xsFull) rows xsCur =
        (d0 : ℝ) * x0 * dotIntReal r0Cur xsCur +
        (prev : ℝ) * quadRows xsFull nxt xsCur +
        dotIntReal r0Cur xsCur * dotIntReal r0Full xsFull
  | [], [], nxt, _, _, xsCur, h => by
      simp only [bareissRows, Option.some.injEq] at h
      subst h
      simp [quadRows, dotIntReal]
  | [], _ :: _, _, _, _, _, h => by simp [bareissRows] at h
  | _ :: _, [], _, _, _, _, h => by simp [bareissRows] at h
  | _ :: _, [] :: _, _, _, _, _, h => by simp [bareissRows] at h
  | r0_i :: r0Cur, (ci0 :: tail) :: rows, nxt, x0, xsFull, xsCur, h => by
      dsimp only [bareissRows] at h
      by_cases hci : (ci0 == r0_i) = true
      · rw [if_pos hci] at h
        have hci_eq : ci0 = r0_i := beq_iff_eq.mp hci
        subst hci_eq
        cases hrow : bareissRow prev d0 ci0 tail r0Full with
        | none => rw [hrow] at h; cases h
        | some qRow =>
            cases hrows : bareissRows prev d0 r0Full r0Cur rows with
            | none => rw [hrow, hrows] at h; cases h
            | some qRows =>
                rw [hrow, hrows] at h
                simp only [Option.some.injEq] at h
                subst h
                obtain ⟨hlen, _⟩ := bareissRows_spec prev d0 r0Full r0Cur rows qRows x0 xsFull
                  xsCur.tail hrows
                refine ⟨by simp [hlen], ?_⟩
                cases xsCur with
                | nil => simp [quadRows, dotIntReal]
                | cons x_i xsCur' =>
                    have h1 := bareissRow_spec prev d0 ci0 tail r0Full qRow xsFull hrow
                    have ih' := (bareissRows_spec prev d0 r0Full r0Cur rows qRows x0 xsFull
                      xsCur' hrows).2
                    simp only [quadRows, dotIntReal]
                    linear_combination -x_i * h1 + ih'
      · rw [if_neg hci] at h; cases h

theorem bareissCheck_sound :
    ∀ (fuel : Nat) (prev : Int) (mat : List (List Int)) (xs : List ℝ),
      bareissCheck fuel prev mat = true →
      xs.length = mat.length →
      0 ≤ quadIntReal mat xs ∧ ((∃ y ∈ xs, y ≠ 0) → 0 < quadIntReal mat xs)
  | _, _, [], xs, _, hlen => by
      cases xs with
      | nil =>
          refine ⟨by simp [quadIntReal, quadRows], ?_⟩
          rintro ⟨_, hy, _⟩; cases hy
      | cons _ _ => simp at hlen
  | 0, _, _ :: _, _, hchk, _ => by simp [bareissCheck] at hchk
  | _ + 1, _, [] :: _, _, hchk, _ => by simp [bareissCheck] at hchk
  | fuel + 1, prev, (d0 :: r0) :: rest, xs, hchk, hlen => by
      cases xs with
      | nil => simp at hlen
      | cons x0 xs' =>
          simp only [bareissCheck, Bool.and_eq_true, decide_eq_true_eq] at hchk
          rcases hchk with ⟨⟨hprev, hd0⟩, hmatch⟩
          cases hbr : bareissRows prev d0 r0 r0 rest with
          | none => rw [hbr] at hmatch; simp at hmatch
          | some nxt =>
              rw [hbr] at hmatch
              obtain ⟨hnxt_len, hspec⟩ := bareissRows_spec prev d0 r0 r0 rest nxt x0 xs' xs' hbr
              have hxs'_len : xs'.length = nxt.length := by
                simp only [List.length_cons] at hlen
                omega
              obtain ⟨h_nn, h_pos⟩ := bareissCheck_sound fuel d0 nxt xs' hmatch hxs'_len
              have hprev_r : (0 : ℝ) < (prev : ℝ) := by exact_mod_cast hprev
              have hd0_r : (0 : ℝ) < (d0 : ℝ) := by exact_mod_cast hd0
              have hid : (d0 : ℝ) * quadIntReal ((d0 :: r0) :: rest) (x0 :: xs') =
                  ((d0 : ℝ) * x0 + dotIntReal r0 xs') ^ 2 +
                  (prev : ℝ) * quadIntReal nxt xs' := by
                unfold quadIntReal
                simp only [quadRows, dotIntReal]
                linear_combination hspec
              have hsq_nn : 0 ≤ ((d0 : ℝ) * x0 + dotIntReal r0 xs') ^ 2 := sq_nonneg _
              have hprod_nn : 0 ≤ (d0 : ℝ) * quadIntReal ((d0 :: r0) :: rest) (x0 :: xs') := by
                rw [hid]; nlinarith
              refine ⟨by nlinarith, ?_⟩
              intro hex
              by_cases hex' : ∃ y ∈ xs', y ≠ 0
              · have hq_pos := h_pos hex'
                have hrhs_pos : 0 < (d0 : ℝ) * quadIntReal ((d0 :: r0) :: rest) (x0 :: xs') := by
                  rw [hid]; nlinarith
                nlinarith
              · push Not at hex'
                rcases hex with ⟨y, hy, hy0⟩
                have hx0_ne : x0 ≠ 0 := by
                  rcases List.mem_cons.mp hy with rfl | hmem
                  · exact hy0
                  · exact absurd (hex' y hmem) hy0
                have hdot0 : dotIntReal r0 xs' = 0 := dotIntReal_all_zero r0 xs' hex'
                have hq0 : quadIntReal nxt xs' = 0 := quadRows_all_zero xs' nxt xs' hex'
                have hlin_ne : (d0 : ℝ) * x0 + dotIntReal r0 xs' ≠ 0 := by
                  rw [hdot0, add_zero]
                  exact mul_ne_zero (ne_of_gt hd0_r) hx0_ne
                have hsq_pos : 0 < ((d0 : ℝ) * x0 + dotIntReal r0 xs') ^ 2 :=
                  sq_pos_of_ne_zero hlin_ne
                have hrhs_pos : 0 < (d0 : ℝ) * quadIntReal ((d0 :: r0) :: rest) (x0 :: xs') := by
                  rw [hid, hq0, mul_zero, add_zero]; exact hsq_pos
                nlinarith

/-! ## Section 2: Lorentzian Signature `(1, n - 1)` & Hodge–Riemann Verifier -/

def negRow : List Int → List Int
  | [] => []
  | a :: as => (-a) :: negRow as

def negMat : List (List Int) → List (List Int)
  | [] => []
  | r :: rs => negRow r :: negMat rs

private lemma negMat_length : ∀ mat : List (List Int), (negMat mat).length = mat.length
  | [] => rfl
  | _ :: rs => by simp [negMat, negMat_length rs]

private lemma dotIntReal_negRow :
    ∀ (as : List Int) (xs : List ℝ), dotIntReal (negRow as) xs = -dotIntReal as xs
  | [], _ => by simp [negRow, dotIntReal]
  | _ :: _, [] => by simp [negRow, dotIntReal]
  | a :: as, x :: xs => by
      simp only [negRow, dotIntReal, dotIntReal_negRow as xs, Int.cast_neg]
      ring

private lemma quadRows_negMat (xsFull : List ℝ) :
    ∀ (rows : List (List Int)) (xs : List ℝ),
      quadRows xsFull (negMat rows) xs = -quadRows xsFull rows xs
  | [], _ => by simp [negMat, quadRows]
  | _ :: _, [] => by simp [negMat, quadRows]
  | r :: rs, x :: xs => by
      simp only [negMat, quadRows, dotIntReal_negRow, quadRows_negMat xsFull rs xs]
      ring

private lemma quadIntReal_negMat (mat : List (List Int)) (xs : List ℝ) :
    quadIntReal (negMat mat) xs = -quadIntReal mat xs :=
  quadRows_negMat xs mat xs

/-- Exact integer verifier for Lorentzian signature `(1, n - 1)` with ample first basis vector:
    verifies `d0 = M₁₁ > 0` and that the negated Schur complement `-M_next` is strictly
    positive-definite via fraction-free Bareiss elimination. -/
def bareissLorentzianCheck (fuel : Nat) : List (List Int) → Bool
  | (d0 :: r0) :: rest =>
      decide (0 < d0) &&
      match bareissRows 1 d0 r0 r0 rest with
      | none => false
      | some nxt => bareissCheck fuel 1 (negMat nxt)
  | _ => false

/-- **Soundness of Lorentzian / Hodge–Riemann Bareiss Certification:**
    If `bareissLorentzianCheck fuel ((d0 :: r0) :: rest) = true`, then for every
    `x = (x0 :: xs')` of matching length:
    1. **Hodge Index / Alexandrov–Fenchel inequality:**
       `(d0 · x0 + r0 · xs')² ≥ d0 · (xᵀ M x)`
    2. **Strictness off the ample line `ℝ · e₁`:**
       if `xs'` has a nonzero coordinate, then `(d0 · x0 + r0 · xs')² > d0 · (xᵀ M x)`
    3. **Hodge–Riemann primitivity (negative-definiteness on `e₁^⊥_M`):**
       if `d0 · x0 + r0 · xs' = 0` and `x ≠ 0`, then `xᵀ M x < 0`. -/
theorem bareissLorentzianCheck_sound
    (fuel : Nat) (d0 : Int) (r0 : List Int) (rest : List (List Int))
    (x0 : ℝ) (xs' : List ℝ)
    (hchk : bareissLorentzianCheck fuel ((d0 :: r0) :: rest) = true)
    (hlen : xs'.length = rest.length) :
    (d0 : ℝ) * quadIntReal ((d0 :: r0) :: rest) (x0 :: xs') ≤
      ((d0 : ℝ) * x0 + dotIntReal r0 xs') ^ 2 ∧
    ((∃ y ∈ xs', y ≠ 0) →
      (d0 : ℝ) * quadIntReal ((d0 :: r0) :: rest) (x0 :: xs') <
        ((d0 : ℝ) * x0 + dotIntReal r0 xs') ^ 2) ∧
    ((d0 : ℝ) * x0 + dotIntReal r0 xs' = 0 →
      (∃ y ∈ (x0 :: xs'), y ≠ 0) →
      quadIntReal ((d0 :: r0) :: rest) (x0 :: xs') < 0) := by
  simp only [bareissLorentzianCheck, Bool.and_eq_true, decide_eq_true_eq] at hchk
  rcases hchk with ⟨hd0, hmatch⟩
  cases hbr : bareissRows 1 d0 r0 r0 rest with
  | none => rw [hbr] at hmatch; simp at hmatch
  | some nxt =>
      rw [hbr] at hmatch
      obtain ⟨hnxt_len, hspec⟩ := bareissRows_spec 1 d0 r0 r0 rest nxt x0 xs' xs' hbr
      have hxs'_len : xs'.length = (negMat nxt).length := by
        rw [negMat_length, hnxt_len, hlen]
      obtain ⟨h_nn, h_pos⟩ := bareissCheck_sound fuel 1 (negMat nxt) xs' hmatch hxs'_len
      have hd0_r : (0 : ℝ) < (d0 : ℝ) := by exact_mod_cast hd0
      have hid : (d0 : ℝ) * quadIntReal ((d0 :: r0) :: rest) (x0 :: xs') =
          ((d0 : ℝ) * x0 + dotIntReal r0 xs') ^ 2 -
          quadIntReal (negMat nxt) xs' := by
        rw [quadIntReal_negMat]
        unfold quadIntReal
        simp only [quadRows, dotIntReal, Int.cast_one, one_mul] at hspec ⊢
        linear_combination hspec
      refine ⟨by linarith, fun hex' => by linarith [h_pos hex'], fun hprim hex => ?_⟩
      have hex' : ∃ y ∈ xs', y ≠ 0 := by
        by_contra hall0
        push Not at hall0
        have hdot0 : dotIntReal r0 xs' = 0 := dotIntReal_all_zero r0 xs' hall0
        rw [hdot0, add_zero] at hprim
        have hx0 : x0 = 0 := (mul_eq_zero.mp hprim).resolve_left (ne_of_gt hd0_r)
        rcases hex with ⟨y, hy, hy0⟩
        rcases List.mem_cons.mp hy with rfl | hmem
        · exact hy0 hx0
        · exact hy0 (hall0 y hmem)
      have hneg : (d0 : ℝ) * quadIntReal ((d0 :: r0) :: rest) (x0 :: xs') < 0 := by
        have hq := h_pos hex'
        rw [hid, hprim]; nlinarith
      nlinarith

/-! ## Section 3: Kernel-Verified Lorentzian / Hodge–Riemann Examples -/

/-- Hessian of the 3-variable Lorentzian polynomial `f(x₀,x₁,x₂) = x₀² + 2x₀(x₁+x₂) + x₁x₂`. -/
def matLorentz3 : List (List Int) :=
  [[2, 2, 2],
   [2, 0, 1],
   [2, 1, 0]]

/-- Hessian of the 4-variable Lorentzian polynomial `f(x₀,x₁,x₂,x₃) = x₀² + 2x₀(x₁+x₂+x₃) + e₂(x₁,x₂,x₃)`. -/
def matLorentz4 : List (List Int) :=
  [[2, 2, 2, 2],
   [2, 0, 1, 1],
   [2, 1, 0, 1],
   [2, 1, 1, 0]]

theorem matLorentz3_certified : bareissLorentzianCheck 2 matLorentz3 = true := by decide

theorem matLorentz4_certified : bareissLorentzianCheck 3 matLorentz4 = true := by decide

theorem matLorentz4_hodge_index (x0 x1 x2 x3 : ℝ) :
    2 * quadIntReal matLorentz4 [x0, x1, x2, x3] ≤ (2 * x0 + 2 * x1 + 2 * x2 + 2 * x3) ^ 2 := by
  have h := (bareissLorentzianCheck_sound 3 2 [2, 2, 2]
    [[2, 0, 1, 1], [2, 1, 0, 1], [2, 1, 1, 0]] x0 [x1, x2, x3]
    matLorentz4_certified rfl).1
  simpa [matLorentz4, dotIntReal, add_assoc] using h

end BareissLorentzianHodge

#print axioms BareissLorentzianHodge.bareissLorentzianCheck_sound
#print axioms BareissLorentzianHodge.matLorentz3_certified
#print axioms BareissLorentzianHodge.matLorentz4_certified
#print axioms BareissLorentzianHodge.matLorentz4_hodge_index
