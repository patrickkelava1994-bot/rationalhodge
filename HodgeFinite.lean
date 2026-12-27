import Std.Tactic
namespace WST.Hodge
-- Finite arithmetic only, not formal algebraic geometry.
def countSum : Nat → Nat → Nat
  | 0, s => if s = 0 then 1 else 0
  | n+1, s => ([1,2,3,4,5] : List Nat).foldl
      (fun acc a => acc + if a ≤ s then countSum n (s-a) else 0) 0
set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
theorem sexticMiddleCount : countSum 6 18 = 1751 := by decide
theorem pairedSum (a b c d e f : Nat)
    (h₁ : a+b=6) (h₂ : c+d=6) (h₃ : e+f=6) :
    a+b+c+d+e+f=18 := by omega
theorem rationalBlockTraceOne : (4 : Int) - 1*1 = 3 := by decide
theorem rationalBlockTraceMinusOne : (4 : Int) - (-1)*(-1) = 3 := by decide
theorem cycleRankTotal : 1001 + 720 + 30 = (1751 : Nat) := by decide
theorem planeScaledNorm : (6 : Int)^7 * 125 = 6 * (6^6 * 125) := by decide
#print axioms sexticMiddleCount
#print axioms pairedSum
#print axioms rationalBlockTraceOne
#print axioms rationalBlockTraceMinusOne
#print axioms cycleRankTotal
#print axioms planeScaledNorm
end WST.Hodge
