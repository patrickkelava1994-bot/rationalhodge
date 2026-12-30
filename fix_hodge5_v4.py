#!/usr/bin/env python3
"""Patch hodge5.lean with conservative Wronskian proofs and doc-comment ordering.

Run from the directory containing hodge5.lean:
    python3 fix_hodge5_v4.py

A backup is created before modifying the source. This script does not claim to
compile Lean; run the lake build afterwards.
"""
from pathlib import Path

path = Path("hodge5.lean")
if not path.is_file():
    raise SystemExit("ERROR: hodge5.lean was not found in the current directory")
source = path.read_text()

start_marker = "theorem gauss_manin_all_10_mixed_wronskians_ne_zero"
end_marker = "\nend GaussManinMixedRank"
if source.count(start_marker) != 1:
    raise SystemExit("ERROR: expected exactly one Gauss-Manin theorem")
start = source.index(start_marker)
end = source.index(end_marker, start)

replacement = """theorem gauss_manin_all_10_mixed_wronskians_ne_zero
    (h2 : (2 : K) ≠ 0) (h3 : (3 : K) ≠ 0) {ψ : K} (hψ : ψ ≠ 0) :
    Matrix.det (wronskianT1 (K := K)) ≠ 0 ∧
    Matrix.det (wronskianT2_red ψ) ≠ 0 ∧
    Matrix.det (wronskianT3_red ψ) ≠ 0 ∧
    Matrix.det (wronskianT4_T9 (K := K)) ≠ 0 ∧
    Matrix.det (wronskianT5 ψ) ≠ 0 ∧
    Matrix.det (wronskianT6 ψ) ≠ 0 ∧
    Matrix.det (wronskianT7 ψ) ≠ 0 ∧
    Matrix.det (wronskianT12 (K := K)) ≠ 0 ∧
    Matrix.det (wronskianT13 ψ) ≠ 0 := by
  have h6 : (6 : K) ≠ 0 := by
    have hmul : (6 : K) = 2 * 3 := by norm_num
    rw [hmul]
    exact mul_ne_zero h2 h3
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have hd : Matrix.det (wronskianT1 (K := K)) = (6 : K) ^ 10 := by
      unfold wronskianT1
      rw [Matrix.det_diagonal]
      simp [Fin.prod_univ_succ] <;> ring
    rw [hd]
    exact pow_ne_zero 10 h6
  · have hd : Matrix.det (wronskianT2_red ψ) = (6 : K) ^ 4 * ψ := by
      rw [Matrix.det_fin_three]
      dsimp [wronskianT2_red, Matrix.of]
      ring
    rw [hd]
    exact mul_ne_zero (pow_ne_zero 4 h6) hψ
  · have hd : Matrix.det (wronskianT3_red ψ) = -(2 * (6 : K) ^ 4 * ψ ^ 2) := by
      rw [Matrix.det_fin_three]
      dsimp [wronskianT3_red, Matrix.of]
      ring
    rw [hd]
    exact neg_ne_zero.mpr
      (mul_ne_zero (mul_ne_zero h2 (pow_ne_zero 4 h6)) (pow_ne_zero 2 hψ))
  · have hd : Matrix.det (wronskianT4_T9 (K := K)) = (6 : K) ^ 3 := by
      rw [Matrix.det_fin_three]
      dsimp [wronskianT4_T9, Matrix.of]
      ring
    rw [hd]
    exact pow_ne_zero 3 h6
  · have hd : Matrix.det (wronskianT5 ψ) = (6 : K) ^ 3 * ψ ^ 2 := by
      rw [Matrix.det_fin_three]
      dsimp [wronskianT5, Matrix.of]
      ring
    rw [hd]
    exact mul_ne_zero (pow_ne_zero 3 h6) (pow_ne_zero 2 hψ)
  · have hd : Matrix.det (wronskianT6 ψ) = (6 : K) ^ 3 * ψ := by
      rw [Matrix.det_fin_three]
      dsimp [wronskianT6, Matrix.of]
      ring
    rw [hd]
    exact mul_ne_zero (pow_ne_zero 3 h6) hψ
  · have hd : Matrix.det (wronskianT7 ψ) = (6 : K) ^ 3 * ψ ^ 3 := by
      rw [Matrix.det_fin_three]
      dsimp [wronskianT7, Matrix.of]
      ring
    rw [hd]
    exact mul_ne_zero (pow_ne_zero 3 h6) (pow_ne_zero 3 hψ)
  · have hd : Matrix.det (wronskianT12 (K := K)) = 6 := by
      rw [Matrix.det_fin_two]
      dsimp [wronskianT12, Matrix.of]
      ring
    rw [hd]
    exact h6
  · have hd : Matrix.det (wronskianT13 ψ) = (2 : K) ^ 3 * ψ ^ 4 := by
      rw [Matrix.det_fin_two]
      dsimp [wronskianT13, Matrix.of]
      ring
    rw [hd]
    exact mul_ne_zero (pow_ne_zero 3 h2) (pow_ne_zero 4 hψ)
"""
updated = source[:start] + replacement + source[end:]

# The doc comment must immediately precede the theorem, not the set_option commands.
doc = "/-- **Exhaustive GHC Coverage Theorem (`2600 / 2600` non-horizontal covered, `5 / 5` horizontal killed):**\n    Verified purely by Lean kernel reduction (`by decide`). -/"
options = "set_option maxRecDepth 250000\nset_option maxHeartbeats 2000000"
wrong = doc + "\n" + options
right = options + "\n\n" + doc
if updated.count(wrong) == 1:
    updated = updated.replace(wrong, right)
elif updated.count(right) == 1:
    pass
else:
    raise SystemExit("ERROR: expected doc-comment/options block not found exactly once; no file written")

backup = path.with_name("hodge5.lean.pre-v4-backup")
if backup.exists():
    raise SystemExit(f"ERROR: backup already exists: {backup}; no file written")
backup.write_text(source)
path.write_text(updated)
print(f"Patched {path}; original saved as {backup}")
print("Now run: lake +leanprover/lean4:v4.34.0-rc2 build hodge5")
