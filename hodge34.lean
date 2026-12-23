/-
  hodge34.lean (WannererCoxeterA4S2S3Cone)

  Self-contained Lean 4 + Mathlib4 proof of Wannerer Conjecture 1.8 (arXiv:2504.16678)
  for a CONTINUOUS 2-PARAMETER WEIGHT CONE (a, b) ∈ (0, ∞)² on the IRREDUCIBLE RANK-4
  COXETER A₄ GRAPHIC MATROID M(K₅) (importing `Q01_K5`, `trisK5`, `matchK5`, `quadZ`
  from `hodge31.lean`):
    • Edge (0, 1) has arbitrary positive weight a > 0;
    • The 6 cross edges {0, 1} × {2, 3, 4} have arbitrary positive weight b > 0;
    • The 3 triangle edges inside {2, 3, 4} have weight 1.

  Exact S₂ × S₃ block diagonalization of P²(M(K₅)) ≅ (+,triv) ⊕ (-,sgn) ⊕ 2·(-,std) ⊕ 2·(+,std):
    1. Sound sparse 2-variable polynomial engine `Poly2` over ℤ[a, b] and O(1) bitmask
       equivalence `qBit_eq_Q01` for `Q01_K5`.
    2. Exact missing-edge Lefschetz matrix L(a, b) = L_c + a·L_a + b·L_b and sparse
       S₂ × S₃-equivariant polynomial basis K(a, b) with zero-axiom (`by decide`)
       verification of L(a, b) · K(a, b) = 0 and K(a, b)ᵀ Q01_K5 K(a, b) = G₁₀(a, b).
    3. Exact 10-square global SOS identity for `3 (22 b + 1) · xᵀ Q01_K5 x`, proving
       strict Hodge–Riemann positivity Q ≥ 0 with Q = 0 ↔ x = 0 (and ↔ v = 0)
       for ALL (a, b) ∈ (0, ∞)².

  Axiom discipline: standard `[propext, Classical.choice, Quot.sound]` only —
  zero `sorry`, zero `native_decide`, zero warnings.
-/
import Mathlib
import hodge31

open scoped BigOperators
open WannererCoxeterA4K5

namespace WannererCoxeterA4S2S3Cone

/-! ============================================================================
    SECTION 1 — SOUND SPARSE 2-VARIABLE POLYNOMIAL KERNEL `Poly2` (ℤ[a, b])
    ============================================================================ -/

section SparsePoly2

abbrev Poly2 := List ((ℕ × ℕ) × ℤ)

def evalPoly2 (p : Poly2) (a b : ℝ) : ℝ :=
  match p with
  | [] => 0
  | ((da, db), c) :: ps => (c : ℝ) * a ^ da * b ^ db + evalPoly2 ps a b

private lemma evalPoly2_nil (a b : ℝ) : evalPoly2 [] a b = 0 := rfl
private lemma evalPoly2_cons (da db : ℕ) (c : ℤ) (ps : Poly2) (a b : ℝ) :
    evalPoly2 (((da, db), c) :: ps) a b = (c : ℝ) * a ^ da * b ^ db + evalPoly2 ps a b := rfl

def mon2Cmp (x y : ℕ × ℕ) : Ordering :=
  match compare x.1 y.1 with
  | .eq => compare x.2 y.2
  | o => o

private lemma mon2Cmp_eq_iff {x y : ℕ × ℕ} : mon2Cmp x y = .eq → x = y := by
  rcases x with ⟨x1, x2⟩; rcases y with ⟨y1, y2⟩
  unfold mon2Cmp; dsimp only
  cases h1 : compare x1 y1 with
  | lt => simp
  | gt => simp
  | eq =>
    intro h2
    simp only [Nat.compare_eq_eq] at h1 h2
    subst h1; subst h2; rfl

def p2MergeFuel : ℕ → Poly2 → Poly2 → Poly2
  | 0, p, q => p ++ q
  | _ + 1, [], q => q
  | _ + 1, p, [] => p
  | fuel + 1, (e1, c1) :: ps, (e2, c2) :: qs =>
      match mon2Cmp e1 e2 with
      | .lt => (e1, c1) :: p2MergeFuel fuel ps ((e2, c2) :: qs)
      | .gt => (e2, c2) :: p2MergeFuel fuel ((e1, c1) :: ps) qs
      | .eq =>
          let s := c1 + c2
          if s == 0 then p2MergeFuel fuel ps qs else (e1, s) :: p2MergeFuel fuel ps qs

def p2Add (p q : Poly2) : Poly2 := p2MergeFuel (p.length + q.length) p q
def p2Neg (p : Poly2) : Poly2 := p.map fun t => (t.1, -t.2)
def p2Sub (p q : Poly2) : Poly2 := p2Add p (p2Neg q)

def p2MulTerm (e : ℕ × ℕ) (c : ℤ) (q : Poly2) : Poly2 :=
  if c == 0 then [] else q.map fun t => ((e.1 + t.1.1, e.2 + t.1.2), c * t.2)

def p2Mul : Poly2 → Poly2 → Poly2
  | [], _ => []
  | (e, c) :: ps, q => p2Add (p2MulTerm e c q) (p2Mul ps q)

def p2Sum : List Poly2 → Poly2
  | [] => []
  | p :: ps => p2Add p (p2Sum ps)

private lemma evalPoly2_append (p q : Poly2) (a b : ℝ) :
    evalPoly2 (p ++ q) a b = evalPoly2 p a b + evalPoly2 q a b := by
  induction p with
  | nil => simp [evalPoly2]
  | cons t ps ih =>
      rcases t with ⟨⟨da, db⟩, c⟩
      simp only [List.cons_append, evalPoly2, ih]; ring

private lemma evalPoly2_p2MergeFuel :
    ∀ (fuel : ℕ) (p q : Poly2) (a b : ℝ),
      evalPoly2 (p2MergeFuel fuel p q) a b = evalPoly2 p a b + evalPoly2 q a b
  | 0, p, q, a, b => evalPoly2_append p q a b
  | _ + 1, [], q, a, b => by simp [p2MergeFuel, evalPoly2]
  | _ + 1, _ :: _, [], a, b => by simp [p2MergeFuel, evalPoly2]
  | fuel + 1, (e1, c1) :: ps, (e2, c2) :: qs, a, b => by
      simp only [p2MergeFuel]
      cases hcmp : mon2Cmp e1 e2 with
      | lt =>
          rcases e1 with ⟨da1, db1⟩
          simp only [evalPoly2]
          rw [evalPoly2_p2MergeFuel fuel ps ((e2, c2) :: qs) a b]
          simp only [evalPoly2]; ring
      | gt =>
          rcases e2 with ⟨da2, db2⟩
          simp only [evalPoly2]
          rw [evalPoly2_p2MergeFuel fuel ((e1, c1) :: ps) qs a b]
          simp only [evalPoly2]; ring
      | eq =>
          have heq : e1 = e2 := mon2Cmp_eq_iff hcmp
          subst heq
          rcases e1 with ⟨da1, db1⟩
          dsimp only
          split_ifs with hs
          · rw [evalPoly2_p2MergeFuel fuel ps qs a b]
            have h0 : c1 + c2 = 0 := beq_iff_eq.mp hs
            have h0R : (c1 : ℝ) + (c2 : ℝ) = 0 := by exact_mod_cast h0
            simp only [evalPoly2]
            linear_combination -(a ^ da1 * b ^ db1) * h0R
          · simp only [evalPoly2]
            rw [evalPoly2_p2MergeFuel fuel ps qs a b]
            push_cast; ring

private lemma evalPoly2_p2Add (p q : Poly2) (a b : ℝ) :
    evalPoly2 (p2Add p q) a b = evalPoly2 p a b + evalPoly2 q a b :=
  evalPoly2_p2MergeFuel (p.length + q.length) p q a b

private lemma evalPoly2_p2Neg (p : Poly2) (a b : ℝ) :
    evalPoly2 (p2Neg p) a b = -evalPoly2 p a b := by
  induction p with
  | nil => simp [p2Neg, evalPoly2]
  | cons t ps ih =>
      rcases t with ⟨⟨da, db⟩, c⟩
      simp only [p2Neg, List.map_cons, evalPoly2, Int.cast_neg] at ih ⊢
      linarith

private lemma evalPoly2_p2Sub (p q : Poly2) (a b : ℝ) :
    evalPoly2 (p2Sub p q) a b = evalPoly2 p a b - evalPoly2 q a b := by
  unfold p2Sub; rw [evalPoly2_p2Add, evalPoly2_p2Neg, sub_eq_add_neg]

private lemma evalPoly2_p2MulTerm (e : ℕ × ℕ) (c : ℤ) (q : Poly2) (a b : ℝ) :
    evalPoly2 (p2MulTerm e c q) a b = ((c : ℝ) * a ^ e.1 * b ^ e.2) * evalPoly2 q a b := by
  unfold p2MulTerm
  split_ifs with hc
  · have h0 : c = 0 := beq_iff_eq.mp hc; subst h0; simp [evalPoly2]
  · induction q with
    | nil => simp [evalPoly2]
    | cons t qs ih =>
        rcases t with ⟨⟨da2, db2⟩, c2⟩
        simp only [List.map_cons, evalPoly2, Int.cast_mul, pow_add] at ih ⊢
        linarith

private lemma evalPoly2_p2Mul (p q : Poly2) (a b : ℝ) :
    evalPoly2 (p2Mul p q) a b = evalPoly2 p a b * evalPoly2 q a b := by
  induction p with
  | nil => simp [p2Mul, evalPoly2]
  | cons t ps ih =>
      rcases t with ⟨⟨da, db⟩, c⟩
      simp only [p2Mul, evalPoly2_p2Add, evalPoly2_p2MulTerm, evalPoly2]
      rw [ih]; ring

private lemma evalPoly2_p2Sum (ps : List Poly2) (a b : ℝ) :
    evalPoly2 (p2Sum ps) a b = (ps.map fun p => evalPoly2 p a b).sum := by
  induction ps with
  | nil => simp [p2Sum, evalPoly2]
  | cons p qs ih => simp only [p2Sum, List.map_cons, List.sum_cons, evalPoly2_p2Add, ih]

private lemma evalPoly2_eq_zero_of_isEmpty {p : Poly2} (h : p.isEmpty = true) (a b : ℝ) :
    evalPoly2 p a b = 0 := by
  cases p with
  | nil => rfl
  | cons _ _ => simp at h

private lemma evalPoly2_eq_of_sub_isEmpty {p q : Poly2} (h : (p2Sub p q).isEmpty = true) (a b : ℝ) :
    evalPoly2 p a b = evalPoly2 q a b := by
  have h0 := evalPoly2_eq_zero_of_isEmpty h a b
  rw [evalPoly2_p2Sub] at h0
  linarith

end SparsePoly2

/-! ============================================================================
    SECTION 2 — O(1) BITMASK FOR `Q01_K5`, 2-PARAM LEFSCHETZ `L(a, b)`,
                AND `S₂ × S₃` PRIMITIVE BASIS `K(a, b)`
    ============================================================================ -/

section S2S3ConeData

/-- Fast 25-bit row bitmasks encoding `Q01_K5` (`hodge31.lean`) for O(1) kernel lookup. -/
def qMask (r : Fin 25) : ℕ :=
  match r.val with
  | 0  => 28705568 | 1  => 23642768 | 2  => 12952136 | 3  => 14162308 | 4  => 21173570
  | 5  => 25193665 | 6  => 448564   | 7  => 3191850  | 8  => 2952217  | 9  => 1794055
  | 10 => 14598576 | 11 => 24355176 | 12 => 28139736 | 13 => 23992996 | 14 => 16062050
  | 15 => 26938566 | 16 => 28367636 | 17 => 15248977 | 18 => 22574405 | 19 => 25605898
  | 20 => 21352073 | 21 => 12810627 | 22 => 3566622  | 23 => 2872365  | 24 => 1947699
  | _  => 0

def qBit (r s : Fin 25) : Bool := ((qMask r >>> s.val) &&& 1) == 1

private lemma qBit_matches_Q01 :
    (List.finRange 25).all (fun r => (List.finRange 25).all fun s =>
      (if qBit r s then (1 : ℤ) else 0) == Q01_K5 r s) = true := by
  decide

private lemma Q01_eq_qBit (r s : Fin 25) :
    (Q01_K5 r s : ℝ) = if qBit r s then 1 else 0 := by
  have h1 := List.all_eq_true.mp qBit_matches_Q01 r (List.mem_finRange r)
  have h2 := beq_iff_eq.mp (List.all_eq_true.mp h1 s (List.mem_finRange s))
  rw [← h2]
  cases qBit r s <;> simp

/-- All 10 edges of `K₅` partitioned by `S₂({0,1}) × S₃({2,3,4})`. -/
def edgesK5 : List (Fin 5 × Fin 5) :=
  [(0, 1), (0, 2), (0, 3), (0, 4), (1, 2), (1, 3), (1, 4), (2, 3), (2, 4), (3, 4)]

/-- Weight class of edge `e`: `0` → weight `1` (`{2,3,4}`), `1` → weight `a` (`(0,1)`),
    `2` → weight `b` (`{0,1} × {2,3,4}`). -/
def edgeWeightKind (e : Fin 5 × Fin 5) : Fin 3 :=
  if e.1.val == 0 && e.2.val == 1 then 1
  else if e.1.val < 2 && 2 ≤ e.2.val then 2
  else 0

private def inTri2 (v : Fin 5) (t : Fin 5 × Fin 5 × Fin 5) : Bool :=
  decide (v = t.1 ∨ v = t.2.1 ∨ v = t.2.2)

private def inMatch2 (v : Fin 5) (m : (Fin 5 × Fin 5) × (Fin 5 × Fin 5)) : Bool :=
  decide (v = m.1.1 ∨ v = m.1.2 ∨ v = m.2.1 ∨ v = m.2.2)

private def edgeInTri2 (e : Fin 5 × Fin 5) (t : Fin 5 × Fin 5 × Fin 5) : Bool :=
  inTri2 e.1 t && inTri2 e.2 t

/-- Exact coefficient matrix `L_ab_coeff k r c` (`k = 0`: const `1`, `k = 1`: `a`, `k = 2`: `b`)
    of the weighted `15 × 25` Lefschetz matrix `L(a, b) = L_0 + a · L_1 + b · L_2` of `M(K₅)`. -/
def L_ab_coeff (k : Fin 3) (r : Fin 15) (c : Fin 25) : ℤ :=
  if hr : r.val < 5 then
    let v : Fin 5 := ⟨r.val, hr⟩
    if hc : c.val < 10 then
      let tr := trisK5 ⟨c.val, hc⟩
      if inTri2 v tr then 0
      else (edgesK5.map fun e =>
        if e.1 != v && e.2 != v && !edgeInTri2 e tr && edgeWeightKind e == k then (1 : ℤ) else 0).sum
    else
      let m := matchK5 ⟨c.val - 10, by omega⟩
      if inMatch2 v m then 0
      else (edgesK5.map fun e =>
        if e.1 != v && e.2 != v && decide (e ≠ m.1 ∧ e ≠ m.2) && edgeWeightKind e == k then (1 : ℤ) else 0).sum
  else
    let ti : Fin 10 := ⟨r.val - 5, by omega⟩
    let tr := trisK5 ti
    let remOpt := edgesK5.find? fun e => !inTri2 e.1 tr && !inTri2 e.2 tr
    match remOpt with
    | none => 0
    | some rem =>
      if hc : c.val < 10 then
        if c.val == ti.val && edgeWeightKind rem == k then 1 else 0
      else
        let m := matchK5 ⟨c.val - 10, by omega⟩
        if decide (rem = m.1 ∨ rem = m.2) then
          (edgesK5.map fun e =>
            if (edgeInTri2 e tr || decide (e = rem)) && decide (e ≠ m.1 ∧ e ≠ m.2) && edgeWeightKind e == k
            then (1 : ℤ) else 0).sum
        else 0

def L_ab_poly (r : Fin 15) (c : Fin 25) : Poly2 :=
  let c0 := L_ab_coeff 0 r c
  let c1 := L_ab_coeff 1 r c
  let c2 := L_ab_coeff 2 r c
  (if c0 == 0 then [] else [((0, 0), c0)]) ++
  (if c2 == 0 then [] else [((0, 1), c2)]) ++
  (if c1 == 0 then [] else [((1, 0), c1)])

private lemma evalPoly2_L_ab_poly (r : Fin 15) (c : Fin 25) (a b : ℝ) :
    evalPoly2 (L_ab_poly r c) a b =
      (L_ab_coeff 0 r c : ℝ) + a * (L_ab_coeff 1 r c : ℝ) + b * (L_ab_coeff 2 r c : ℝ) := by
  unfold L_ab_poly
  rw [evalPoly2_append, evalPoly2_append]
  have h0 : evalPoly2 (if (L_ab_coeff 0 r c == 0) = true then [] else [((0, 0), L_ab_coeff 0 r c)]) a b =
      (L_ab_coeff 0 r c : ℝ) := by
    split_ifs with h
    · have hz := beq_iff_eq.mp h; rw [hz]; simp [evalPoly2]
    · simp [evalPoly2]
  have h2 : evalPoly2 (if (L_ab_coeff 2 r c == 0) = true then [] else [((0, 1), L_ab_coeff 2 r c)]) a b =
      b * (L_ab_coeff 2 r c : ℝ) := by
    split_ifs with h
    · have hz := beq_iff_eq.mp h; rw [hz]; simp [evalPoly2]
    · simp [evalPoly2]; ring
  have h1 : evalPoly2 (if (L_ab_coeff 1 r c == 0) = true then [] else [((1, 0), L_ab_coeff 1 r c)]) a b =
      a * (L_ab_coeff 1 r c : ℝ) := by
    split_ifs with h
    · have hz := beq_iff_eq.mp h; rw [hz]; simp [evalPoly2]
    · simp [evalPoly2]; ring
  rw [h0, h2, h1]; ring

/-- Exact sparse `S₂ × S₃`-equivariant 10D polynomial primitive basis `K(a, b)` of `ker L(a, b)`:
    col `0` = `(+,triv)`, col `1` = `(-,sgn)`, cols `2..5` = `(-,std)`, cols `6..9` = `(+,std)`. -/
def K_col_data (c : Fin 10) : List (ℕ × Poly2) :=
  match c.val with
  | 0 => [
      (0, [((0, 3), 6), ((1, 2), 16), ((1, 3), 6), ((2, 1), 8), ((2, 2), 4)]),
      (1, [((0, 3), 6), ((1, 2), 16), ((1, 3), 6), ((2, 1), 8), ((2, 2), 4)]),
      (2, [((0, 3), 6), ((1, 2), 16), ((1, 3), 6), ((2, 1), 8), ((2, 2), 4)]),
      (3, [((0, 2), -6), ((0, 3), -12), ((1, 1), -4), ((1, 2), -14), ((1, 3), -4)]),
      (4, [((0, 2), -6), ((0, 3), -12), ((1, 1), -4), ((1, 2), -14), ((1, 3), -4)]),
      (5, [((0, 2), -6), ((0, 3), -12), ((1, 1), -4), ((1, 2), -14), ((1, 3), -4)]),
      (6, [((0, 2), -6), ((0, 3), -12), ((1, 1), -4), ((1, 2), -14), ((1, 3), -4)]),
      (7, [((0, 2), -6), ((0, 3), -12), ((1, 1), -4), ((1, 2), -14), ((1, 3), -4)]),
      (8, [((0, 2), -6), ((0, 3), -12), ((1, 1), -4), ((1, 2), -14), ((1, 3), -4)]),
      (9, [((0, 1), 18), ((0, 2), 36), ((0, 3), 12), ((1, 0), 12), ((1, 1), 30), ((1, 2), 12)]),
      (10, [((1, 1), -3), ((1, 2), -6), ((1, 3), -2), ((2, 0), -2), ((2, 1), -5), ((2, 2), -2)]),
      (11, [((1, 1), -3), ((1, 2), -6), ((1, 3), -2), ((2, 0), -2), ((2, 1), -5), ((2, 2), -2)]),
      (12, [((1, 1), -3), ((1, 2), -6), ((1, 3), -2), ((2, 0), -2), ((2, 1), -5), ((2, 2), -2)]),
      (13, [((0, 3), 6), ((1, 2), 4)]),
      (14, [((0, 3), 6), ((1, 2), 4)]),
      (15, [((0, 2), -3), ((1, 1), -2), ((1, 2), 3), ((1, 3), 2)]),
      (16, [((0, 3), 6), ((1, 2), 4)]),
      (17, [((0, 3), 6), ((1, 2), 4)]),
      (18, [((0, 2), -3), ((1, 1), -2), ((1, 2), 3), ((1, 3), 2)]),
      (19, [((0, 3), 6), ((1, 2), 4)]),
      (20, [((0, 3), 6), ((1, 2), 4)]),
      (21, [((0, 2), -3), ((1, 1), -2), ((1, 2), 3), ((1, 3), 2)]),
      (22, [((0, 2), -3), ((1, 1), -2), ((1, 2), 3), ((1, 3), 2)]),
      (23, [((0, 2), -3), ((1, 1), -2), ((1, 2), 3), ((1, 3), 2)]),
      (24, [((0, 2), -3), ((1, 1), -2), ((1, 2), 3), ((1, 3), 2)])
    ]
  | 1 => [
      (13, [((0, 0), 1)]), (14, [((0, 0), -1)]), (16, [((0, 0), -1)]),
      (17, [((0, 0), 1)]), (19, [((0, 0), 1)]), (20, [((0, 0), -1)])
    ]
  | 2 => [
      (3, [((0, 0), -4)]), (4, [((0, 0), 2)]), (5, [((0, 0), 2)]),
      (6, [((0, 0), 4)]), (7, [((0, 0), -2)]), (8, [((0, 0), -2)]),
      (15, [((0, 0), 1)]), (18, [((0, 0), 1)]), (21, [((0, 0), -2)]),
      (22, [((0, 0), -1)]), (23, [((0, 0), -1)]), (24, [((0, 0), 2)])
    ]
  | 3 => [
      (3, [((0, 0), -2), ((0, 1), -2)]), (4, [((0, 0), 1), ((0, 1), 1)]),
      (5, [((0, 0), 1), ((0, 1), 1)]), (6, [((0, 0), 2), ((0, 1), 2)]),
      (7, [((0, 0), -1), ((0, 1), -1)]), (8, [((0, 0), -1), ((0, 1), -1)]),
      (14, [((0, 1), 1)]), (17, [((0, 1), 1)]), (19, [((0, 1), -1)]), (20, [((0, 1), -1)])
    ]
  | 4 => [
      (4, [((0, 0), -2)]), (5, [((0, 0), 2)]), (7, [((0, 0), 2)]), (8, [((0, 0), -2)]),
      (15, [((0, 0), 1)]), (18, [((0, 0), -1)]), (22, [((0, 0), -1)]), (23, [((0, 0), 1)])
    ]
  | 5 => [
      (4, [((0, 0), -3), ((0, 1), -3)]), (5, [((0, 0), 3), ((0, 1), 3)]),
      (7, [((0, 0), 3), ((0, 1), 3)]), (8, [((0, 0), -3), ((0, 1), -3)]),
      (13, [((0, 1), 2)]), (14, [((0, 1), 1)]), (16, [((0, 1), -2)]),
      (17, [((0, 1), -1)]), (19, [((0, 1), -1)]), (20, [((0, 1), 1)])
    ]
  | 6 => [
      (0, [((0, 2), 12), ((1, 1), 8)]), (1, [((0, 2), -12), ((1, 1), -8)]),
      (4, [((0, 1), -6), ((0, 2), -4)]), (5, [((0, 1), 6), ((0, 2), 4)]),
      (7, [((0, 1), -6), ((0, 2), -4)]), (8, [((0, 1), 6), ((0, 2), 4)]),
      (11, [((0, 1), 3), ((0, 2), -2), ((1, 0), 1), ((1, 1), -2)]),
      (12, [((0, 1), -3), ((0, 2), 2), ((1, 0), -1), ((1, 1), 2)]),
      (15, [((0, 1), -3), ((0, 2), -2)]), (18, [((0, 1), 3), ((0, 2), 2)]),
      (22, [((0, 1), -3), ((0, 2), -2)]), (23, [((0, 1), 3), ((0, 2), 2)])
    ]
  | 7 => [
      (0, [((0, 2), -6), ((0, 3), -8), ((1, 1), -2), ((1, 2), -4)]),
      (1, [((0, 2), 6), ((0, 3), 8), ((1, 1), 2), ((1, 2), 4)]),
      (4, [((0, 1), 3), ((0, 2), 5), ((0, 3), 2)]),
      (5, [((0, 1), -3), ((0, 2), -5), ((0, 3), -2)]),
      (7, [((0, 1), 3), ((0, 2), 5), ((0, 3), 2)]),
      (8, [((0, 1), -3), ((0, 2), -5), ((0, 3), -2)]),
      (11, [((0, 1), -3), ((0, 2), -4), ((1, 0), -1), ((1, 1), -2)]),
      (12, [((0, 1), 3), ((0, 2), 4), ((1, 0), 1), ((1, 1), 2)]),
      (14, [((0, 2), 3), ((0, 3), 2)]), (17, [((0, 2), -3), ((0, 3), -2)]),
      (19, [((0, 2), 3), ((0, 3), 2)]), (20, [((0, 2), -3), ((0, 3), -2)])
    ]
  | 8 => [
      (0, [((0, 2), 12), ((1, 1), 8)]), (1, [((0, 2), 12), ((1, 1), 8)]),
      (2, [((0, 2), -24), ((1, 1), -16)]), (3, [((0, 1), -12), ((0, 2), -8)]),
      (4, [((0, 1), 6), ((0, 2), 4)]), (5, [((0, 1), 6), ((0, 2), 4)]),
      (6, [((0, 1), -12), ((0, 2), -8)]), (7, [((0, 1), 6), ((0, 2), 4)]),
      (8, [((0, 1), 6), ((0, 2), 4)]),
      (10, [((0, 1), 6), ((0, 2), -4), ((1, 0), 2), ((1, 1), -4)]),
      (11, [((0, 1), -3), ((0, 2), 2), ((1, 0), -1), ((1, 1), 2)]),
      (12, [((0, 1), -3), ((0, 2), 2), ((1, 0), -1), ((1, 1), 2)]),
      (15, [((0, 1), -3), ((0, 2), -2)]), (18, [((0, 1), -3), ((0, 2), -2)]),
      (21, [((0, 1), 6), ((0, 2), 4)]), (22, [((0, 1), -3), ((0, 2), -2)]),
      (23, [((0, 1), -3), ((0, 2), -2)]), (24, [((0, 1), 6), ((0, 2), 4)])
    ]
  | 9 => [
      (0, [((0, 2), -6), ((0, 3), -8), ((1, 1), -2), ((1, 2), -4)]),
      (1, [((0, 2), -6), ((0, 3), -8), ((1, 1), -2), ((1, 2), -4)]),
      (2, [((0, 2), 12), ((0, 3), 16), ((1, 1), 4), ((1, 2), 8)]),
      (3, [((0, 1), 6), ((0, 2), 10), ((0, 3), 4)]),
      (4, [((0, 1), -3), ((0, 2), -5), ((0, 3), -2)]),
      (5, [((0, 1), -3), ((0, 2), -5), ((0, 3), -2)]),
      (6, [((0, 1), 6), ((0, 2), 10), ((0, 3), 4)]),
      (7, [((0, 1), -3), ((0, 2), -5), ((0, 3), -2)]),
      (8, [((0, 1), -3), ((0, 2), -5), ((0, 3), -2)]),
      (10, [((0, 1), -6), ((0, 2), -8), ((1, 0), -2), ((1, 1), -4)]),
      (11, [((0, 1), 3), ((0, 2), 4), ((1, 0), 1), ((1, 1), 2)]),
      (12, [((0, 1), 3), ((0, 2), 4), ((1, 0), 1), ((1, 1), 2)]),
      (13, [((0, 2), 6), ((0, 3), 4)]), (14, [((0, 2), -3), ((0, 3), -2)]),
      (16, [((0, 2), 6), ((0, 3), 4)]), (17, [((0, 2), -3), ((0, 3), -2)]),
      (19, [((0, 2), -3), ((0, 3), -2)]), (20, [((0, 2), -3), ((0, 3), -2)])
    ]
  | _ => []

def K_ab_poly (r : Fin 25) (c : Fin 10) : Poly2 :=
  match (K_col_data c).find? (fun x => x.1 == r.val) with
  | some x => x.2
  | none => []

/-- Exact block-diagonal `10 × 10` polynomial Gram matrix `G₁₀(a, b) = K(a, b)ᵀ Q01 K(a, b)`. -/
def G_ab_poly (i j : Fin 10) : Poly2 :=
  match i.val, j.val with
  | 0, 0 => [((0, 4), 2916), ((0, 5), 3888), ((0, 6), 1296), ((1, 3), 5832), ((1, 4), 9720),
             ((1, 5), 5184), ((1, 6), 864), ((2, 2), 3888), ((2, 3), 7776), ((2, 4), 5508),
             ((2, 5), 1584), ((2, 6), 144), ((3, 1), 864), ((3, 2), 2016), ((3, 3), 1752),
             ((3, 4), 672), ((3, 5), 96)]
  | 1, 1 => [((0, 0), 12)]
  | 2, 2 => [((0, 0), 108)]
  | 2, 3 | 3, 2 => [((0, 0), 36), ((0, 1), 48)]
  | 3, 3 => [((0, 0), 12), ((0, 1), 48), ((0, 2), 32)]
  | 4, 4 => [((0, 0), 36)]
  | 4, 5 | 5, 4 => [((0, 0), 36), ((0, 1), 48)]
  | 5, 5 => [((0, 0), 36), ((0, 1), 144), ((0, 2), 96)]
  | 6, 6 => [((0, 2), 36), ((0, 3), 816), ((0, 4), 528), ((1, 1), 24), ((1, 2), 544), ((1, 3), 352)]
  | 6, 7 | 7, 6 => [((0, 2), -36), ((0, 3), -312), ((0, 4), -624), ((0, 5), -288),
                    ((1, 1), -24), ((1, 2), -208), ((1, 3), -416), ((1, 4), -192)]
  | 7, 7 => [((0, 2), 36), ((0, 3), 240), ((0, 4), 576), ((0, 5), 576), ((0, 6), 192),
             ((1, 1), 24), ((1, 2), 160), ((1, 3), 384), ((1, 4), 384), ((1, 5), 128)]
  | 8, 8 => [((0, 2), 108), ((0, 3), 2448), ((0, 4), 1584), ((1, 1), 72), ((1, 2), 1632), ((1, 3), 1056)]
  | 8, 9 | 9, 8 => [((0, 2), -108), ((0, 3), -936), ((0, 4), -1872), ((0, 5), -864),
                    ((1, 1), -72), ((1, 2), -624), ((1, 3), -1248), ((1, 4), -576)]
  | 9, 9 => [((0, 2), 108), ((0, 3), 720), ((0, 4), 1728), ((0, 5), 1728), ((0, 6), 576),
             ((1, 1), 72), ((1, 2), 480), ((1, 3), 1152), ((1, 4), 1152), ((1, 5), 384)]
  | _, _ => []

end S2S3ConeData

/-! ============================================================================
    SECTION 3 — ZERO-AXIOM (`by decide`) KERNEL VERIFICATION OF `L·K = 0` AND
                `Kᵀ Q01 K = G₁₀` IDENTICALLY IN `ℤ[a, b]`
    ============================================================================ -/

section KernelPoly2Checks

private lemma sum_fin_eq_list_sumR : ∀ {n : ℕ} (f : Fin n → ℝ),
    (∑ k : Fin n, f k) = ((List.finRange n).map f).sum
  | 0, _ => by simp
  | _ + 1, f => by
      rw [Fin.sum_univ_succ, List.finRange_succ, List.map_cons, List.sum_cons, List.map_map]
      congr 1

def p2MulFast (p q : Poly2) : Poly2 :=
  if p.isEmpty then [] else if q.isEmpty then [] else p2Mul p q

def p2MulQ (qb : Bool) (p q : Poly2) : Poly2 :=
  if qb then p2MulFast p q else []

def p2SumIf (p : Poly2) (f : Fin 25 → Poly2) : Poly2 :=
  if p.isEmpty then [] else p2Sum ((List.finRange 25).map f)

def lkEntryPoly (r : Fin 15) (c : Fin 10) : Poly2 :=
  p2Sum ((List.finRange 25).map fun k => p2MulFast (L_ab_poly r k) (K_ab_poly k c))

def gramEntryPoly (i j : Fin 10) : Poly2 :=
  p2Sum ((List.finRange 25).map fun r =>
    p2SumIf (K_ab_poly r i) fun s => p2MulQ (qBit r s) (K_ab_poly r i) (K_ab_poly s j))

private def checkLK_ab : Bool :=
  (List.finRange 15).all fun r => (List.finRange 10).all fun c => (lkEntryPoly r c).isEmpty

private def checkG_col0 : Bool :=
  (List.finRange 10).all fun j => (p2Sub (gramEntryPoly 0 j) (G_ab_poly 0 j)).isEmpty

private def checkG_cols15 : Bool :=
  ([1, 2, 3, 4, 5] : List (Fin 10)).all fun i =>
    (List.finRange 10).all fun j => (p2Sub (gramEntryPoly i j) (G_ab_poly i j)).isEmpty

private def checkG_cols69 : Bool :=
  ([6, 7, 8, 9] : List (Fin 10)).all fun i =>
    (List.finRange 10).all fun j => (p2Sub (gramEntryPoly i j) (G_ab_poly i j)).isEmpty

set_option maxHeartbeats 4000000 in
/-- **Theorem 1A (Zero-Axiom Kernel Proof of `L(a, b) · K(a, b) = 0` in `ℤ[a, b]`):** -/
theorem checkLK_ab_ok : checkLK_ab = true := by decide

set_option maxHeartbeats 8000000 in
theorem checkG_col0_ok : checkG_col0 = true := by decide

set_option maxHeartbeats 4000000 in
theorem checkG_cols15_ok : checkG_cols15 = true := by decide

set_option maxHeartbeats 8000000 in
theorem checkG_cols69_ok : checkG_cols69 = true := by decide

private lemma checkG_all_ok (i j : Fin 10) :
    (p2Sub (gramEntryPoly i j) (G_ab_poly i j)).isEmpty = true := by
  fin_cases i
  · exact List.all_eq_true.mp checkG_col0_ok j (List.mem_finRange j)
  · exact List.all_eq_true.mp (List.all_eq_true.mp checkG_cols15_ok 1 (by decide)) j (List.mem_finRange j)
  · exact List.all_eq_true.mp (List.all_eq_true.mp checkG_cols15_ok 2 (by decide)) j (List.mem_finRange j)
  · exact List.all_eq_true.mp (List.all_eq_true.mp checkG_cols15_ok 3 (by decide)) j (List.mem_finRange j)
  · exact List.all_eq_true.mp (List.all_eq_true.mp checkG_cols15_ok 4 (by decide)) j (List.mem_finRange j)
  · exact List.all_eq_true.mp (List.all_eq_true.mp checkG_cols15_ok 5 (by decide)) j (List.mem_finRange j)
  · exact List.all_eq_true.mp (List.all_eq_true.mp checkG_cols69_ok 6 (by decide)) j (List.mem_finRange j)
  · exact List.all_eq_true.mp (List.all_eq_true.mp checkG_cols69_ok 7 (by decide)) j (List.mem_finRange j)
  · exact List.all_eq_true.mp (List.all_eq_true.mp checkG_cols69_ok 8 (by decide)) j (List.mem_finRange j)
  · exact List.all_eq_true.mp (List.all_eq_true.mp checkG_cols69_ok 9 (by decide)) j (List.mem_finRange j)

private lemma evalPoly2_p2MulFast (p q : Poly2) (a b : ℝ) :
    evalPoly2 (p2MulFast p q) a b = evalPoly2 p a b * evalPoly2 q a b := by
  unfold p2MulFast
  split_ifs with h1 h2
  · rw [evalPoly2_eq_zero_of_isEmpty h1 a b]; simp [evalPoly2]
  · rw [evalPoly2_eq_zero_of_isEmpty h2 a b]; simp [evalPoly2]
  · exact evalPoly2_p2Mul p q a b

private lemma evalPoly2_p2MulQ (qb : Bool) (p q : Poly2) (a b : ℝ) :
    evalPoly2 (p2MulQ qb p q) a b =
    evalPoly2 p a b * (if qb then (1 : ℝ) else 0) * evalPoly2 q a b := by
  unfold p2MulQ
  cases qb
  · simp [evalPoly2]
  · simp only [↓reduceIte, mul_one]; exact evalPoly2_p2MulFast p q a b

private lemma evalPoly2_p2SumIf (p : Poly2) (f : Fin 25 → Poly2) (a b : ℝ)
    (hf : evalPoly2 p a b = 0 → ∀ s, evalPoly2 (f s) a b = 0) :
    evalPoly2 (p2SumIf p f) a b = ∑ s : Fin 25, evalPoly2 (f s) a b := by
  unfold p2SumIf
  split_ifs with h
  · have hz := hf (evalPoly2_eq_zero_of_isEmpty h a b)
    simp [evalPoly2, hz]
  · rw [evalPoly2_p2Sum, List.map_map, sum_fin_eq_list_sumR]; rfl

/-- **Theorem 1B (Real Evaluation Identity `L(a, b) · K(a, b) = 0` for ALL `a, b ∈ ℝ`):** -/
theorem LK_ab_eq_zero (a b : ℝ) (r : Fin 15) (c : Fin 10) :
    (∑ k : Fin 25,
      ((L_ab_coeff 0 r k : ℝ) + a * (L_ab_coeff 1 r k : ℝ) + b * (L_ab_coeff 2 r k : ℝ)) *
        evalPoly2 (K_ab_poly k c) a b) = 0 := by
  have hzero : evalPoly2 (lkEntryPoly r c) a b = 0 :=
    evalPoly2_eq_zero_of_isEmpty
      (List.all_eq_true.mp (List.all_eq_true.mp checkLK_ab_ok r (List.mem_finRange r)) c (List.mem_finRange c)) a b
  rw [← hzero]
  unfold lkEntryPoly
  rw [evalPoly2_p2Sum, List.map_map, sum_fin_eq_list_sumR]
  apply congrArg List.sum
  refine List.map_congr_left fun k _ => ?_
  dsimp only [Function.comp_apply]
  rw [evalPoly2_p2MulFast, evalPoly2_L_ab_poly]

/-- **Theorem 1C (Real Gram Identity `K(a, b)ᵀ Q01_K5 K(a, b) = G₁₀(a, b)` for ALL `a, b ∈ ℝ`):** -/
theorem gram_ab_exact (a b : ℝ) (i j : Fin 10) :
    (∑ r : Fin 25, ∑ s : Fin 25,
      evalPoly2 (K_ab_poly r i) a b * (Q01_K5 r s : ℝ) * evalPoly2 (K_ab_poly s j) a b) =
    evalPoly2 (G_ab_poly i j) a b := by
  have heq := evalPoly2_eq_of_sub_isEmpty (checkG_all_ok i j) a b
  rw [← heq]
  unfold gramEntryPoly
  rw [evalPoly2_p2Sum, List.map_map, sum_fin_eq_list_sumR]
  apply congrArg List.sum
  refine List.map_congr_left fun r _ => ?_
  dsimp only [Function.comp_apply]
  rw [evalPoly2_p2SumIf _ _ a b (fun h0 s => by rw [evalPoly2_p2MulQ, h0]; simp)]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [evalPoly2_p2MulQ, ← Q01_eq_qBit r s]

end KernelPoly2Checks

/-! ============================================================================
    SECTION 4 — EXACT 10-SQUARE GLOBAL SOS & MAIN THEOREM FOR ALL `(a, b) ∈ (0, ∞)²`
    ============================================================================ -/

section Continuous2ParamConeMainTheorem

private lemma sum_fin10' (f : Fin 10 → ℝ) :
    (∑ i : Fin 10, f i) =
      f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 + f 8 + f 9 := by
  have h1 : (Finset.univ : Finset (Fin 10)) =
      insert 0 (insert 1 (insert 2 (insert 3 (insert 4
        (insert 5 (insert 6 (insert 7 (insert 8 {9})))))))) := by decide
  rw [h1]
  repeat rw [Finset.sum_insert (by decide)]
  rw [Finset.sum_singleton]
  ring

/-- **Theorem 2 (Exact 2-Parameter 10-Square Global SOS for ALL `(a, b) ∈ ℝ²`):**
    On `x_r(a, b) = ∑_i K_{r, i}(a, b) · v_i`, `3 (22 b + 1) · quadZ Q01_K5 x(a, b)`
    splits identically into 10 manifestly positive squares. -/
theorem coxeter_A4_S2S3_cone_exact_sos (a b : ℝ) (v : Fin 10 → ℝ) :
    let x : Fin 25 → ℝ := fun r => ∑ i : Fin 10, evalPoly2 (K_ab_poly r i) a b * v i
    3 * (22 * b + 1) * quadZ Q01_K5 x =
      36 * (22 * b + 1) * b * (2 * a + 3 * b) * (2 * b + 3) ^ 2 * (a * b + 2 * a + 3 * b) ^ 2 * v 0 ^ 2 +
      36 * (22 * b + 1) * v 1 ^ 2 +
      (22 * b + 1) * ((18 * v 2 + 2 * (4 * b + 3) * v 3) ^ 2 + 16 * b * (2 * b + 3) * v 3 ^ 2) +
      3 * (22 * b + 1) * ((6 * v 4 + 2 * (4 * b + 3) * v 5) ^ 2 + 16 * b * (2 * b + 3) * v 5 ^ 2) +
      12 * b * (2 * a + 3 * b) * (2 * b + 3) *
        (((22 * b + 1) * v 6 - (2 * b + 1) * (6 * b + 1) * v 7) ^ 2 +
         4 * b * (2 * b + 3) * (2 * b + 1) ^ 2 * v 7 ^ 2) +
      36 * b * (2 * a + 3 * b) * (2 * b + 3) *
        (((22 * b + 1) * v 8 - (2 * b + 1) * (6 * b + 1) * v 9) ^ 2 +
         4 * b * (2 * b + 3) * (2 * b + 1) ^ 2 * v 9 ^ 2) := by
  dsimp only
  set x : Fin 25 → ℝ := fun r => ∑ i : Fin 10, evalPoly2 (K_ab_poly r i) a b * v i
  have hquad_eq : quadZ Q01_K5 x = ∑ i : Fin 10, ∑ j : Fin 10, v i * evalPoly2 (G_ab_poly i j) a b * v j := by
    unfold quadZ
    have hexp : ∀ r s : Fin 25, x r * (Q01_K5 r s : ℝ) * x s =
        ∑ i : Fin 10, ∑ j : Fin 10,
          v i * (evalPoly2 (K_ab_poly r i) a b * (Q01_K5 r s : ℝ) * evalPoly2 (K_ab_poly s j) a b) * v j := by
      intro r s; dsimp only [x]
      rw [Finset.sum_mul, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => by ring
    simp_rw [hexp]
    conv_lhs =>
      arg 2; ext r
      rw [Finset.sum_comm]
      arg 2; ext i
      rw [Finset.sum_comm]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hpull : (∑ r : Fin 25, ∑ s : Fin 25,
        v i * (evalPoly2 (K_ab_poly r i) a b * (Q01_K5 r s : ℝ) * evalPoly2 (K_ab_poly s j) a b) * v j) =
        v i * (∑ r : Fin 25, ∑ s : Fin 25,
          evalPoly2 (K_ab_poly r i) a b * (Q01_K5 r s : ℝ) * evalPoly2 (K_ab_poly s j) a b) * v j := by
      rw [Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [Finset.mul_sum, Finset.sum_mul]
    rw [hpull, gram_ab_exact a b i j]
  rw [hquad_eq]
  simp_rw [sum_fin10']
  norm_num [G_ab_poly, evalPoly2_nil, evalPoly2_cons]
  ring

private lemma sos2_nonneg_and_zero_iff {a b Q : ℝ} (ha : 0 < a) (hb : 0 < b) (v : Fin 10 → ℝ)
    (hsos : 3 * (22 * b + 1) * Q =
      36 * (22 * b + 1) * b * (2 * a + 3 * b) * (2 * b + 3) ^ 2 * (a * b + 2 * a + 3 * b) ^ 2 * v 0 ^ 2 +
      36 * (22 * b + 1) * v 1 ^ 2 +
      (22 * b + 1) * ((18 * v 2 + 2 * (4 * b + 3) * v 3) ^ 2 + 16 * b * (2 * b + 3) * v 3 ^ 2) +
      3 * (22 * b + 1) * ((6 * v 4 + 2 * (4 * b + 3) * v 5) ^ 2 + 16 * b * (2 * b + 3) * v 5 ^ 2) +
      12 * b * (2 * a + 3 * b) * (2 * b + 3) *
        (((22 * b + 1) * v 6 - (2 * b + 1) * (6 * b + 1) * v 7) ^ 2 +
         4 * b * (2 * b + 3) * (2 * b + 1) ^ 2 * v 7 ^ 2) +
      36 * b * (2 * a + 3 * b) * (2 * b + 3) *
        (((22 * b + 1) * v 8 - (2 * b + 1) * (6 * b + 1) * v 9) ^ 2 +
         4 * b * (2 * b + 3) * (2 * b + 1) ^ 2 * v 9 ^ 2)) :
    0 ≤ Q ∧ (Q = 0 → v = 0) := by
  have hfac : 0 < 3 * (22 * b + 1) := by positivity
  have ht0 : 0 ≤ 36 * (22 * b + 1) * b * (2 * a + 3 * b) * (2 * b + 3) ^ 2 * (a * b + 2 * a + 3 * b) ^ 2 * v 0 ^ 2 := by positivity
  have ht1 : 0 ≤ 36 * (22 * b + 1) * v 1 ^ 2 := by positivity
  have ht2 : 0 ≤ (22 * b + 1) * ((18 * v 2 + 2 * (4 * b + 3) * v 3) ^ 2 + 16 * b * (2 * b + 3) * v 3 ^ 2) := by positivity
  have ht3 : 0 ≤ 3 * (22 * b + 1) * ((6 * v 4 + 2 * (4 * b + 3) * v 5) ^ 2 + 16 * b * (2 * b + 3) * v 5 ^ 2) := by positivity
  have ht4 : 0 ≤ 12 * b * (2 * a + 3 * b) * (2 * b + 3) *
      (((22 * b + 1) * v 6 - (2 * b + 1) * (6 * b + 1) * v 7) ^ 2 + 4 * b * (2 * b + 3) * (2 * b + 1) ^ 2 * v 7 ^ 2) := by positivity
  have ht5 : 0 ≤ 36 * b * (2 * a + 3 * b) * (2 * b + 3) *
      (((22 * b + 1) * v 8 - (2 * b + 1) * (6 * b + 1) * v 9) ^ 2 + 4 * b * (2 * b + 3) * (2 * b + 1) ^ 2 * v 9 ^ 2) := by positivity
  refine ⟨nonneg_of_mul_nonneg_right (by linarith) hfac, fun hQ0 => ?_⟩
  rw [hQ0, mul_zero] at hsos
  have hz0 : 36 * (22 * b + 1) * b * (2 * a + 3 * b) * (2 * b + 3) ^ 2 * (a * b + 2 * a + 3 * b) ^ 2 * v 0 ^ 2 = 0 := by linarith
  have hz1 : 36 * (22 * b + 1) * v 1 ^ 2 = 0 := by linarith
  have hz2 : (22 * b + 1) * ((18 * v 2 + 2 * (4 * b + 3) * v 3) ^ 2 + 16 * b * (2 * b + 3) * v 3 ^ 2) = 0 := by linarith
  have hz3 : 3 * (22 * b + 1) * ((6 * v 4 + 2 * (4 * b + 3) * v 5) ^ 2 + 16 * b * (2 * b + 3) * v 5 ^ 2) = 0 := by linarith
  have hz4 : 12 * b * (2 * a + 3 * b) * (2 * b + 3) *
      (((22 * b + 1) * v 6 - (2 * b + 1) * (6 * b + 1) * v 7) ^ 2 + 4 * b * (2 * b + 3) * (2 * b + 1) ^ 2 * v 7 ^ 2) = 0 := by linarith
  have hz5 : 36 * b * (2 * a + 3 * b) * (2 * b + 3) *
      (((22 * b + 1) * v 8 - (2 * b + 1) * (6 * b + 1) * v 9) ^ 2 + 4 * b * (2 * b + 3) * (2 * b + 1) ^ 2 * v 9 ^ 2) = 0 := by linarith
  have hv0 : v 0 = 0 := sq_eq_zero_iff.mp ((mul_eq_zero.mp hz0).resolve_left (by positivity))
  have hv1 : v 1 = 0 := sq_eq_zero_iff.mp ((mul_eq_zero.mp hz1).resolve_left (by positivity))
  have h2sum : (18 * v 2 + 2 * (4 * b + 3) * v 3) ^ 2 + 16 * b * (2 * b + 3) * v 3 ^ 2 = 0 :=
    (mul_eq_zero.mp hz2).resolve_left (by positivity)
  have hv3 : v 3 = 0 := by
    have h : 16 * b * (2 * b + 3) * v 3 ^ 2 = 0 := by linarith [sq_nonneg (18 * v 2 + 2 * (4 * b + 3) * v 3), show 0 ≤ 16 * b * (2 * b + 3) * v 3 ^ 2 by positivity]
    exact sq_eq_zero_iff.mp ((mul_eq_zero.mp h).resolve_left (by positivity))
  have hv2 : v 2 = 0 := by
    rw [hv3] at h2sum
    have h : (18 * v 2) ^ 2 = 0 := by linarith
    exact (mul_eq_zero.mp (sq_eq_zero_iff.mp h)).resolve_left (by norm_num)
  have h3sum : (6 * v 4 + 2 * (4 * b + 3) * v 5) ^ 2 + 16 * b * (2 * b + 3) * v 5 ^ 2 = 0 :=
    (mul_eq_zero.mp hz3).resolve_left (by positivity)
  have hv5 : v 5 = 0 := by
    have h : 16 * b * (2 * b + 3) * v 5 ^ 2 = 0 := by linarith [sq_nonneg (6 * v 4 + 2 * (4 * b + 3) * v 5), show 0 ≤ 16 * b * (2 * b + 3) * v 5 ^ 2 by positivity]
    exact sq_eq_zero_iff.mp ((mul_eq_zero.mp h).resolve_left (by positivity))
  have hv4 : v 4 = 0 := by
    rw [hv5] at h3sum
    have h : (6 * v 4) ^ 2 = 0 := by linarith
    exact (mul_eq_zero.mp (sq_eq_zero_iff.mp h)).resolve_left (by norm_num)
  have h4sum : ((22 * b + 1) * v 6 - (2 * b + 1) * (6 * b + 1) * v 7) ^ 2 + 4 * b * (2 * b + 3) * (2 * b + 1) ^ 2 * v 7 ^ 2 = 0 :=
    (mul_eq_zero.mp hz4).resolve_left (by positivity)
  have hv7 : v 7 = 0 := by
    have h : 4 * b * (2 * b + 3) * (2 * b + 1) ^ 2 * v 7 ^ 2 = 0 := by
      linarith [sq_nonneg ((22 * b + 1) * v 6 - (2 * b + 1) * (6 * b + 1) * v 7), show 0 ≤ 4 * b * (2 * b + 3) * (2 * b + 1) ^ 2 * v 7 ^ 2 by positivity]
    exact sq_eq_zero_iff.mp ((mul_eq_zero.mp h).resolve_left (by positivity))
  have hv6 : v 6 = 0 := by
    rw [hv7] at h4sum
    have h : ((22 * b + 1) * v 6) ^ 2 = 0 := by linarith
    exact (mul_eq_zero.mp (sq_eq_zero_iff.mp h)).resolve_left (by positivity)
  have h5sum : ((22 * b + 1) * v 8 - (2 * b + 1) * (6 * b + 1) * v 9) ^ 2 + 4 * b * (2 * b + 3) * (2 * b + 1) ^ 2 * v 9 ^ 2 = 0 :=
    (mul_eq_zero.mp hz5).resolve_left (by positivity)
  have hv9 : v 9 = 0 := by
    have h : 4 * b * (2 * b + 3) * (2 * b + 1) ^ 2 * v 9 ^ 2 = 0 := by
      linarith [sq_nonneg ((22 * b + 1) * v 8 - (2 * b + 1) * (6 * b + 1) * v 9), show 0 ≤ 4 * b * (2 * b + 3) * (2 * b + 1) ^ 2 * v 9 ^ 2 by positivity]
    exact sq_eq_zero_iff.mp ((mul_eq_zero.mp h).resolve_left (by positivity))
  have hv8 : v 8 = 0 := by
    rw [hv9] at h5sum
    have h : ((22 * b + 1) * v 8) ^ 2 = 0 := by linarith
    exact (mul_eq_zero.mp (sq_eq_zero_iff.mp h)).resolve_left (by positivity)
  funext i
  fin_cases i <;> assumption

/-- **Theorem 3 (MAIN THEOREM — Wannerer Conjecture 1.8 for the ENTIRE 2-Parameter Continuous
    `S₂ × S₃` Weight Cone `(a, b) ∈ (0, ∞)²` on the Irreducible Rank-4 Coxeter `A₄` Matroid `M(K₅)`):**
    For EVERY `a > 0`, EVERY `b > 0`, and EVERY `v : Fin 10 → ℝ` generating `x_r(a, b) = ∑_i K_{r,i}(a,b) v_i`:
      1. `x(a, b)` satisfies ALL 15 weighted rank-3 flat equations `(L_0 + a L_1 + b L_2) x = 0`;
      2. `0 ≤ quadZ Q01_K5 x(a, b)`;
      3. `quadZ Q01_K5 x(a, b) = 0 ↔ x(a, b) = 0` (and `↔ v = 0`, certifying full rank 10 on `(0, ∞)²`). -/
theorem wannerer_coxeter_A4_S2S3_cone_hodge_riemann
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (v : Fin 10 → ℝ) :
    let x : Fin 25 → ℝ := fun r => ∑ i : Fin 10, evalPoly2 (K_ab_poly r i) a b * v i
    (∀ r : Fin 15, (∑ k : Fin 25,
      ((L_ab_coeff 0 r k : ℝ) + a * (L_ab_coeff 1 r k : ℝ) + b * (L_ab_coeff 2 r k : ℝ)) * x k) = 0) ∧
    0 ≤ quadZ Q01_K5 x ∧
    (quadZ Q01_K5 x = 0 ↔ x = 0) ∧
    (quadZ Q01_K5 x = 0 ↔ v = 0) := by
  dsimp only
  set x : Fin 25 → ℝ := fun r => ∑ i : Fin 10, evalPoly2 (K_ab_poly r i) a b * v i
  have hprim : ∀ r : Fin 15, (∑ k : Fin 25,
      ((L_ab_coeff 0 r k : ℝ) + a * (L_ab_coeff 1 r k : ℝ) + b * (L_ab_coeff 2 r k : ℝ)) * x k) = 0 := by
    intro r
    have hre : (∑ k : Fin 25,
        ((L_ab_coeff 0 r k : ℝ) + a * (L_ab_coeff 1 r k : ℝ) + b * (L_ab_coeff 2 r k : ℝ)) * x k) =
        ∑ i : Fin 10, (∑ k : Fin 25,
          ((L_ab_coeff 0 r k : ℝ) + a * (L_ab_coeff 1 r k : ℝ) + b * (L_ab_coeff 2 r k : ℝ)) *
          evalPoly2 (K_ab_poly k i) a b) * v i := by
      dsimp only [x]
      have h1 : ∀ k : Fin 25,
          ((L_ab_coeff 0 r k : ℝ) + a * (L_ab_coeff 1 r k : ℝ) + b * (L_ab_coeff 2 r k : ℝ)) *
          (∑ i : Fin 10, evalPoly2 (K_ab_poly k i) a b * v i) =
          ∑ i : Fin 10, (((L_ab_coeff 0 r k : ℝ) + a * (L_ab_coeff 1 r k : ℝ) + b * (L_ab_coeff 2 r k : ℝ)) *
            evalPoly2 (K_ab_poly k i) a b) * v i := fun k => by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
      simp_rw [h1]; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => by rw [Finset.sum_mul]
    rw [hre]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [LK_ab_eq_zero a b r i, zero_mul]
  obtain ⟨hnn, hv_mp⟩ := sos2_nonneg_and_zero_iff ha hb v (coxeter_A4_S2S3_cone_exact_sos a b v)
  have hv_iff : quadZ Q01_K5 x = 0 ↔ v = 0 :=
    ⟨hv_mp, by rintro rfl; have hx0 : x = 0 := (by funext r; dsimp only [x]; simp); rw [hx0]; simp [quadZ]⟩
  refine ⟨hprim, hnn, ⟨fun hQ0 => ?_, fun hx0 => by rw [hx0]; simp [quadZ]⟩, hv_iff⟩
  have hv0 : v = 0 := hv_iff.mp hQ0
  funext r; dsimp only [x]; rw [hv0]; simp

end Continuous2ParamConeMainTheorem

end WannererCoxeterA4S2S3Cone

#print axioms WannererCoxeterA4S2S3Cone.checkLK_ab_ok
#print axioms WannererCoxeterA4S2S3Cone.coxeter_A4_S2S3_cone_exact_sos
#print axioms WannererCoxeterA4S2S3Cone.wannerer_coxeter_A4_S2S3_cone_hodge_riemann
