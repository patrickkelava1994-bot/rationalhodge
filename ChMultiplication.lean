import Mathlib
import Proposal.ChMonomials

/-!
# Fermat multiplication matrices for `cycle-hesse` (`G₇₂` target sector)

Defines the exact orbit-multiplication matrices
- `M1 e : Matrix (Fin 26) (Fin 6) ℤ` (`B6 → B12`),
- `M2 e : Matrix (Fin 6) (Fin 26) ℤ` (`B12 → B18`),
for the `8` Fermat-tangent `G₇₂` directions `e : Fin 8`, and certifies by kernel
`decide` that the two-step composite `M2 6 * M1 1` is unimodular over `ℤ`.
-/

set_option autoImplicit false

namespace CycleHesse.Multiplication

open CycleHesse.Monomials

def cyc (e : Exp6) : Exp6 :=
  mk6 (e 1) (e 2) (e 0) (e 4) (e 5) (e 3)

def addExp (a b : Exp6) : Exp6 :=
  fun i => a i + b i

def expEq (a b : Exp6) : Bool :=
  a 0 == b 0 && a 1 == b 1 && a 2 == b 2 && a 3 == b 3 && a 4 == b 4 && a 5 == b 5

def orbShifts (e : Exp6) : List Exp6 :=
  let e1 := cyc e
  let e2 := cyc e1
  if expEq e e1 then [e] else [e, e1, e2]

def multCoeff (a e b : Exp6) : ℤ :=
  ((orbShifts a).foldl (fun acc sa =>
    acc + (orbShifts e).foldl (fun acc2 se =>
      if expEq (addExp sa se) b then acc2 + 1 else acc2) 0) 0 : ℕ)

def M1 (e : Fin 8) : Matrix (Fin 26) (Fin 6) ℤ :=
  Matrix.of fun i j => multCoeff (B6 j) (E8 e) (B12 i)

def M2 (e : Fin 8) : Matrix (Fin 6) (Fin 26) ℤ :=
  Matrix.of fun i j => multCoeff (B12 j) (E8 e) (B18 i)

def C16_inv : Matrix (Fin 6) (Fin 6) ℤ :=
  !![0, 1, 0, 0, 0, 0;
     1, 0, 0, 0, 0, 0;
     0, 0, 0, 1, 0, 0;
     0, 0, -1, 0, 1, 0;
     0, 0, 1, 0, 0, 0;
     0, 0, 0, 0, 0, 1]

theorem C16_unimodular :
    (M2 6 * M1 1) * C16_inv = 1 ∧ C16_inv * (M2 6 * M1 1) = 1 := by
  constructor <;> decide

end CycleHesse.Multiplication
