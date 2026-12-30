python3 - <<'EOF'
with open("hodge34.lean") as f:
    s = f.read()

# 1. Add evalPoly2_nil / evalPoly2_cons + abstract if-empty helpers right after evalPoly2
old_ev = """def evalPoly2 (p : Poly2) (a b : ℝ) : ℝ :=
  match p with
  | [] => 0
  | ((da, db), c) :: ps => (c : ℝ) * a ^ da * b ^ db + evalPoly2 ps a b"""

new_ev = old_ev + """

private lemma evalPoly2_nil (a b : ℝ) : evalPoly2 [] a b = 0 := rfl
private lemma evalPoly2_cons (da db : ℕ) (c : ℤ) (ps : Poly2) (a b : ℝ) :
    evalPoly2 (((da, db), c) :: ps) a b = (c : ℝ) * a ^ da * b ^ db + evalPoly2 ps a b := rfl"""

assert old_ev in s, "old_ev not found"
s = s.replace(old_ev, new_ev, 1)

# 2. Fix qMask exhaustiveness on Fin 25
old_qm = """def qMask : Fin 25 → ℕ
  | 0  => 28705568 | 1  => 23642768 | 2  => 12952136 | 3  => 14162308 | 4  => 21173570
  | 5  => 25193665 | 6  => 448564   | 7  => 3191850  | 8  => 2952217  | 9  => 1794055
  | 10 => 14598576 | 11 => 24355176 | 12 => 28139736 | 13 => 23992996 | 14 => 16062050
  | 15 => 26938566 | 16 => 28367636 | 17 => 15248977 | 18 => 22574405 | 19 => 25605898
  | 20 => 21352073 | 21 => 12810627 | 22 => 3566622  | 23 => 2872365  | 24 => 1947699"""

new_qm = """def qMask (r : Fin 25) : ℕ :=
  match r.val with
  | 0  => 28705568 | 1  => 23642768 | 2  => 12952136 | 3  => 14162308 | 4  => 21173570
  | 5  => 25193665 | 6  => 448564   | 7  => 3191850  | 8  => 2952217  | 9  => 1794055
  | 10 => 14598576 | 11 => 24355176 | 12 => 28139736 | 13 => 23992996 | 14 => 16062050
  | 15 => 26938566 | 16 => 28367636 | 17 => 15248977 | 18 => 22574405 | 19 => 25605898
  | 20 => 21352073 | 21 => 12810627 | 22 => 3566622  | 23 => 2872365  | 24 => 1947699
  | _  => 0"""

assert old_qm in s, "old_qm not found"
s = s.replace(old_qm, new_qm, 1)

# 3. Replace LK_ab_eq_zero and gram_ab_exact with whnf-free abstract helper rewrites
old_lk_gram = """/-- **Theorem 1B (Real Evaluation Identity `L(a, b) · K(a, b) = 0` for ALL `a, b ∈ ℝ`):** -/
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
  congr 1
  refine List.map_congr_left fun k _ => ?_
  dsimp only [Function.comp_apply]
  rw [← evalPoly2_L_ab_poly r k a b]
  split_ifs with h1 h2
  · rw [evalPoly2_eq_zero_of_isEmpty h1 a b]; simp [evalPoly2]
  · rw [evalPoly2_eq_zero_of_isEmpty h2 a b]; simp [evalPoly2]
  · rw [evalPoly2_p2Mul]

/-- **Theorem 1C (Real Gram Identity `K(a, b)ᵀ Q01_K5 K(a, b) = G₁₀(a, b)` for ALL `a, b ∈ ℝ`):** -/
theorem gram_ab_exact (a b : ℝ) (i j : Fin 10) :
    (∑ r : Fin 25, ∑ s : Fin 25,
      evalPoly2 (K_ab_poly r i) a b * (Q01_K5 r s : ℝ) * evalPoly2 (K_ab_poly s j) a b) =
    evalPoly2 (G_ab_poly i j) a b := by
  have heq := evalPoly2_eq_of_sub_isEmpty (checkG_all_ok i j) a b
  rw [← heq]
  unfold gramEntryPoly
  rw [evalPoly2_p2Sum, List.map_map, sum_fin_eq_list_sumR]
  congr 1
  refine List.map_congr_left fun r _ => ?_
  dsimp only [Function.comp_apply]
  split_ifs with hpr
  · rw [evalPoly2_eq_zero_of_isEmpty hpr a b]; simp [evalPoly2]
  · rw [evalPoly2_p2Sum, List.map_map, sum_fin_eq_list_sumR]
    congr 1
    refine List.map_congr_left fun s _ => ?_
    dsimp only [Function.comp_apply]
    rw [Q01_eq_qBit r s]
    split_ifs with hq hps
    · rw [evalPoly2_eq_zero_of_isEmpty hps a b]; simp [evalPoly2]
    · rw [evalPoly2_p2Mul]; ring
    · simp [evalPoly2]"""

new_lk_gram = """private lemma evalPoly2_ite_mul (p q : Poly2) (a b : ℝ) :
    evalPoly2 (if p.isEmpty then [] else if q.isEmpty then [] else p2Mul p q) a b =
    evalPoly2 p a b * evalPoly2 q a b := by
  split_ifs with h1 h2
  · rw [evalPoly2_eq_zero_of_isEmpty h1 a b]; simp [evalPoly2]
  · rw [evalPoly2_eq_zero_of_isEmpty h2 a b]; simp [evalPoly2]
  · exact evalPoly2_p2Mul p q a b

private lemma evalPoly2_ite_qbit (qb : Bool) (p q : Poly2) (a b : ℝ) :
    evalPoly2 (if qb then (if q.isEmpty then [] else p2Mul p q) else []) a b =
    evalPoly2 p a b * (if qb then (1 : ℝ) else 0) * evalPoly2 q a b := by
  cases qb
  · simp [evalPoly2]
  · simp only [↓reduceIte, mul_one]
    split_ifs with hq
    · rw [evalPoly2_eq_zero_of_isEmpty hq a b]; simp [evalPoly2]
    · exact evalPoly2_p2Mul p q a b

private lemma evalPoly2_ite_outer (p q : Poly2) (a b : ℝ)
    (hq : evalPoly2 p a b = 0 → evalPoly2 q a b = 0) :
    evalPoly2 (if p.isEmpty then [] else q) a b = evalPoly2 q a b := by
  split_ifs with h
  · rw [hq (evalPoly2_eq_zero_of_isEmpty h a b)]; rfl
  · rfl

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
  congr 1
  refine List.map_congr_left fun k _ => ?_
  dsimp only [Function.comp_apply]
  rw [evalPoly2_ite_mul, evalPoly2_L_ab_poly]

/-- **Theorem 1C (Real Gram Identity `K(a, b)ᵀ Q01_K5 K(a, b) = G₁₀(a, b)` for ALL `a, b ∈ ℝ`):** -/
theorem gram_ab_exact (a b : ℝ) (i j : Fin 10) :
    (∑ r : Fin 25, ∑ s : Fin 25,
      evalPoly2 (K_ab_poly r i) a b * (Q01_K5 r s : ℝ) * evalPoly2 (K_ab_poly s j) a b) =
    evalPoly2 (G_ab_poly i j) a b := by
  have heq := evalPoly2_eq_of_sub_isEmpty (checkG_all_ok i j) a b
  rw [← heq]
  unfold gramEntryPoly
  rw [evalPoly2_p2Sum, List.map_map, sum_fin_eq_list_sumR]
  congr 1
  refine List.map_congr_left fun r _ => ?_
  dsimp only [Function.comp_apply]
  have hinner :
      evalPoly2 (p2Sum ((List.finRange 25).map fun s =>
        if qBit r s then (if (K_ab_poly s j).isEmpty then [] else p2Mul (K_ab_poly r i) (K_ab_poly s j)) else [])) a b =
      ∑ s : Fin 25, evalPoly2 (K_ab_poly r i) a b * (Q01_K5 r s : ℝ) * evalPoly2 (K_ab_poly s j) a b := by
    rw [evalPoly2_p2Sum, List.map_map, sum_fin_eq_list_sumR]
    congr 1
    refine List.map_congr_left fun s _ => ?_
    dsimp only [Function.comp_apply]
    rw [evalPoly2_ite_qbit, ← Q01_eq_qBit r s]
  rw [evalPoly2_ite_outer (K_ab_poly r i) _ a b (fun h0 => by rw [hinner]; simp [h0]), hinner]"""

assert old_lk_gram in s, "old_lk_gram not found"
s = s.replace(old_lk_gram, new_lk_gram, 1)

# 4. Reduce evalPoly2 in coxeter_A4_S2S3_cone_exact_sos
old_simp = "  simp only [G_ab_poly, evalPoly2]"
new_simp = "  simp only [G_ab_poly, evalPoly2_nil, evalPoly2_cons]"
assert old_simp in s, "old_simp not found"
s = s.replace(old_simp, new_simp, 1)

with open("hodge34.lean", "w") as f:
    f.write(s)
print("Patched hodge34.lean cleanly.")
EOF
lake +leanprover/lean4:v4.34.0-rc2 build hodge34 && python3 ledger2.py
