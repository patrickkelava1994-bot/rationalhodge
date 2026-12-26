 hA_ne, hXw_ne]; ring", "field_simp [h2, h4, hA_ne, hXw_ne]; ring")
p = p.replace(
    "      have hp1 : (s_sol + W_inv) / 2 * ((s_sol - W_inv) / 2) = (s_sol ^ 2 - W_inv ^ 2) / 4 := by\n        field_simp [h2]; ring\n      rw [hp1, hW_sq]; field_simp [h2]; ring",
    "      have hp1 : (s_sol + W_inv) / 2 * ((s_sol - W_inv) / 2) = (s_sol ^ 2 - W_inv ^ 2) / 4 := by\n        field_simp [h2, h4]; ring\n      rw [hp1, hW_sq]; field_simp [h2, h4]; ring"
)

# 4. Replace List.flatMap 243-element list with O(18)-depth tail check (zero maxRecDepth error!)
old_243 = """/-- All `243` ordered Fermat-54 curve triples `1 ≤ a ≤ b ≤ c` with `a + b + c = 54`. -/
def allOrderedFermat54Triples : List (ℕ × ℕ × ℕ) :=
  (List.range 18).flatMap fun i =>
    let a := i + 1
    (List.range ((54 - a) / 2 + 1 - a)).map fun j =>
      let b := a + j
      (a, b, 54 - a - b)"""

new_243 = """/-- `O(18)`-depth kernel counter & verifier over all `243` ordered triples `1 ≤ a ≤ b ≤ c`, `a+b+c=54`. -/
def countTriples54 (a : ℕ) : ℕ → ℕ
  | 0 => 0
  | n + 1 => ((54 - a) / 2 + 1 - a) + countTriples54 (a + 1) n

def checkTriplesB (a b : ℕ) : ℕ → Bool
  | 0 => true
  | n + 1 => (cmType54 a b (54 - a - b) != Phi_B) && checkTriplesB a (b + 1) n

def checkAll243Triples54 (a : ℕ) : ℕ → Bool
  | 0 => true
  | n + 1 => checkTriplesB a a ((54 - a) / 2 + 1 - a) && checkAll243Triples54 (a + 1) n"""
assert old_243 in p
p = p.replace(old_243, new_243, 1)
p = p.replace(
    "    (allOrderedFermat54Triples.length = 243 ∧\n     allOrderedFermat54Triples.all (fun tr => cmType54 tr.1 tr.2.1 tr.2.2 != Phi_B) = true)",
    "    (countTriples54 1 18 = 243 ∧ checkAll243Triples54 1 18 = true)"
)

open("hodge228.lean", "w").write(p)
EOF
✖ [8853/8854] Building hodge228
trace: .> LEAN_PATH=/home/pat/workspace/math/.lake/packages/Cli/.lake/build/lib/lean:/home/pat/workspace/math/.lake/packages/batteries/.lake/build/lib/lean:/home/pat/workspace/math/.lake/packages/Qq/.lake/build/lib/lean:/home/pat/workspace/math/.lake/packages/aesop/.lake/build/lib/lean:/home/pat/workspace/math/.lake/packages/proofwidgets/.lake/build/lib/lean:/home/pat/workspace/math/.lake/packages/importGraph/.lake/build/lib/lean:/home/pat/workspace/math/.lake/packages/LeanSearchClient/.lake/build/lib/lean:/home/pat/workspace/math/.lake/packages/plausible/.lake/build/lib/lean:/home/pat/workspace/math/.lake/packages/mathlib/.lake/build/lib/lean:/home/pat/workspace/weather9_balanced_depth_fork/pint/certified_manifolds_lean/Stacks-012108/.lake/build/lib/lean:/home/pat/workspace/weather9_balanced_depth_fork/pint/certified_manifolds_lean/Weil-main/.lake/build/lib/lean:/home/pat/workspace/math/.lake/build/lib/lean /home/pat/.elan/toolchains/leanprover--lean4---v4.34.0-rc2/bin/lean /home/pat/workspace/math/hodge228.lean -o /home/pat/workspace/math/.lake/build/lib/lean/hodge228.olean -i /home/pat/workspace/math/.lake/build/lib/lean/hodge228.ilean -c /home/pat/workspace/math/.lake/build/ir/hodge228.c --setup /home/pat/workspace/math/.lake/build/ir/hodge228.setup.json --json
error: hodge228.lean:123:9: invalid 'calc' step, left-hand side is
  U ^ 36 * (W ^ 54 / U ^ 36 * U ^ 9) : K
but is expected to be
  U ^ 36 * ((r / q) ^ (2 * (3 * 18)) / U ^ (2 * 18) * U ^ 9) : K
error: hodge228.lean:127:6: invalid 'calc' step, right-hand side is
  U ^ 36 * (W ^ 54 / U ^ 27) : K
but is expected to be
  U ^ 36 * ((W ^ 2) ^ 27 / U ^ 27) : K
error: hodge228.lean:130:60: Tactic `rewrite` failed: Did not find an occurrence of the pattern
  ?m.3628 / p ^ 18 * p ^ 18
in the target expression
  (r / q) ^ (2 * (3 * 9)) / (U ^ 2) ^ 9 * U ^ 18 = (r / q) ^ (2 * (3 * 9))

K : Type u_1
inst✝ : Field K
h2 : 2 ≠ 0
lam s p r v q : K
hlam : lam ≠ 0
hlam1 : lam + 1 ≠ 0
hs : s ≠ 0
hp : p ≠ 0
hr : r ≠ 0
hq : q ≠ 0
hC1 : lam ^ 5 * (lam + 1) ^ 3 * s ^ 27 = 1
hD1 : r ^ 54 = p ^ 27 + 16
hD2 : q ^ 54 = v ^ 2 + 4
U : K := p
W : K := (r / q) ^ 2
ym : K := v * (r / q) ^ 27
zeta : K := W ^ 3 / U ^ 2
t2 : K := zeta * s
t3 : K := lam * t2 ^ 3
A : K := t3 ^ 2
C : K := t2 * t3 ^ 2 + t2 ^ 4 * t3
z : K := A * C ^ 3
Xz : K := zeta ^ 18 * U ^ 9
Yz : K := zeta ^ 27 * ym
Xw : K := Xz / C ^ 2
Yw : K := Yz / C ^ 3
u_inv : K := (4 * A - Yw) / (2 * A * Xw)
W_inv : K := -Xw / (2 * A) + A * u_inv ^ 2 + C
s_sol : K := -(A * u_inv ^ 2 + C)
t0 : K := (s_sol + W_inv) / 2
t1 : K := (s_sol - W_inv) / 2
hW_ne : W ≠ 0
hzeta_ne : zeta ≠ 0
ht2_ne : t2 ≠ 0
ht3_ne : t3 ≠ 0
hA_ne : A ≠ 0
hC_eq : C = lam * (lam + 1) * t2 ^ 7
hC_ne : C ≠ 0
hXz_ne : Xz ≠ 0
hXw_ne : Xw ≠ 0
hq54_ne : q ^ 54 ≠ 0
hS27 : ym ^ 2 = U ^ 27 - 4 * W ^ 27 + 16
hz_eq : z = zeta ^ 27
hXz_pow : Xz = (W ^ 2 / U) ^ 27
⊢ (r / q) ^ (2 * (3 * 9)) / (U ^ 2) ^ 9 * U ^ 18 = (r / q) ^ (2 * (3 * 9))
info: hodge228.lean:248:0: 'X27Wall3ThreeCurveOverQDominationAndPrimitiveCMTypePhiB.X27_wall3_over_Q_three_curve_product_domination' depends on axioms: [propext,
 sorryAx,
 Classical.choice,
 Quot.sound]
info: hodge228.lean:249:0: 'X27Wall3ThreeCurveOverQDominationAndPrimitiveCMTypePhiB.X27_wall3_primitive_CM_type_PhiB_and_fermat54_obstruction' does not depend on any axioms
Some required targets logged failures:
- hodge228
error: build failed
pat@pat-Alienware-16X-Aurora-AC16251:~/workspace/math$ 

