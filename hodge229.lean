import Mathlib

namespace All5WallsCMHodgeCollapseAndPohlmannContextInvariance

theorem context_invariance_logic_and_pohlmann_bridge
    {Ctx : Type*} [Nonempty Ctx] (P Q : Ctx → Prop) (count : Ctx → ℕ) (p : ℕ) :
    ((∀ c, P c) → ∃ c, P c) ∧
    ((∀ c, ¬ Q c) → ∃ c, ¬ Q c) ∧
    ((∀ c, count c = p) → ∀ c₁ c₂, count c₁ = count c₂) := by
  refine ⟨fun h => let ⟨c₀⟩ := ‹Nonempty Ctx›; ⟨c₀, h c₀⟩,
          fun h => let ⟨c₀⟩ := ‹Nonempty Ctx›; ⟨c₀, h c₀⟩,
          fun h c₁ c₂ => (h c₁).trans (h c₂).symm⟩

def G25 : List ℕ := [1, 2, 3, 4, 6, 7, 8, 9, 11, 12, 13, 14, 16, 17, 18, 19, 21, 22, 23, 24]
def G27 : List ℕ := [1, 2, 4, 5, 7, 8, 10, 11, 13, 14, 16, 17, 19, 20, 22, 23, 25, 26]
def H27 : List ℕ := [1, 2, 4, 5, 7, 8, 10, 11, 13]

def wallPhi (m : ℕ) (G : List ℕ) (a0 a1 a2 a3 a4 : ℕ) : List ℕ :=
  G.filter fun t =>
    ((t * a0) % m + (t * a1) % m + (t * a2) % m + (t * a3) % m + (t * a4) % m) / m == 2

def curvePhi (m : ℕ) (G : List ℕ) (c1 c2 c3 s : ℕ) : List ℕ :=
  let base := G.filter fun t => (t * c1) % m + (t * c2) % m + (t * c3) % m == m
  G.filter fun t => base.any fun u => (s * u) % m == t

def conjPhi (m : ℕ) (G Phi : List ℕ) : List ℕ :=
  G.filter fun t => Phi.contains (m - t)

def shiftPhi (m : ℕ) (G Phi : List ℕ) (s : ℕ) : List ℕ :=
  G.filter fun t => Phi.any fun u => (s * u) % m == t

def isSimple (m : ℕ) (G Phi : List ℕ) : Bool :=
  (G.filter fun s => shiftPhi m G Phi s == Phi) == [1]

def pohlmann4AllContexts (G P0 P1 P2 P3 : List ℕ) : Bool :=
  G.all fun t =>
    ((if P0.contains t then 1 else 0) + (if P1.contains t then 1 else 0) +
     (if P2.contains t then 1 else 0) + (if P3.contains t then 1 else 0)) == 2

def oddSign (Phi : List ℕ) (t : ℕ) : Int :=
  if Phi.contains t then 1 else -1

def Phi_X25_W1 : List ℕ := wallPhi 25 G25 1 1 11 16 21
def Phi_X27_W1 : List ℕ := wallPhi 27 G27 1 1 9 20 23
def Phi_X27_W2 : List ℕ := wallPhi 27 G27 1 1 10 20 22
def Phi_X27_W3 : List ℕ := wallPhi 27 G27 1 1 13 16 23
def Phi_X27_W4 : List ℕ := wallPhi 27 G27 1 2 8 20 23

def countMod (P0 P1 P2 P3 : List ℕ) (d r : ℕ) : ℕ :=
  (P0.filter fun t => t % d == r).length + (P1.filter fun t => t % d == r).length +
  (P2.filter fun t => t % d == r).length + (P3.filter fun t => t % d == r).length

theorem all_5_surviving_walls_exact_CM_collapse_hypercube_and_weil_balance :
    (isSimple 25 G25 Phi_X25_W1 = true ∧
     isSimple 27 G27 Phi_X27_W1 = true ∧ isSimple 27 G27 Phi_X27_W2 = true ∧
     isSimple 27 G27 Phi_X27_W3 = true ∧ isSimple 27 G27 Phi_X27_W4 = true) ∧
    (Phi_X25_W1 = curvePhi 25 G25 1 5 19 1 ∧
     let P0 := conjPhi 25 G25 Phi_X25_W1
     let P1 := curvePhi 25 G25 1 1 23 1
     let P2 := curvePhi 25 G25 2 11 12 1
     let P3 := curvePhi 25 G25 4 9 12 24
     pohlmann4AllContexts G25 P0 P1 P2 P3 = true ∧
     countMod P0 P1 P2 P3 5 1 = 10 ∧ countMod P0 P1 P2 P3 5 2 = 10 ∧
     countMod P0 P1 P2 P3 5 3 = 10 ∧ countMod P0 P1 P2 P3 5 4 = 10) ∧
    (H27.all (fun t =>
      oddSign Phi_X27_W1 t + oddSign Phi_X27_W4 t ==
      oddSign Phi_X27_W2 t + oddSign Phi_X27_W3 t) = true) ∧
    ((let P0 := conjPhi 27 G27 Phi_X27_W1; let P1 := curvePhi 27 G27 1 1 25 1
      let P2 := curvePhi 27 G27 1 1 25 14; let P3 := curvePhi 27 G27 1 8 18 23
      pohlmann4AllContexts G27 P0 P1 P2 P3 = true ∧
      countMod P0 P1 P2 P3 3 1 = 18 ∧ countMod P0 P1 P2 P3 3 2 = 18) ∧
     (let P0 := conjPhi 27 G27 Phi_X27_W2; let P1 := curvePhi 27 G27 1 1 25 1
      let P2 := curvePhi 27 G27 1 1 25 16; let P3 := curvePhi 27 G27 1 2 24 22
      pohlmann4AllContexts G27 P0 P1 P2 P3 = true ∧
      countMod P0 P1 P2 P3 3 1 = 18 ∧ countMod P0 P1 P2 P3 3 2 = 18) ∧
     (let P0 := conjPhi 27 G27 Phi_X27_W3; let P1 := curvePhi 27 G27 1 1 25 1
      let P2 := curvePhi 27 G27 1 1 25 14; let P3 := curvePhi 27 G27 1 2 24 23
      pohlmann4AllContexts G27 P0 P1 P2 P3 = true ∧
      countMod P0 P1 P2 P3 3 1 = 18 ∧ countMod P0 P1 P2 P3 3 2 = 18) ∧
     (let P0 := conjPhi 27 G27 Phi_X27_W4; let P1 := curvePhi 27 G27 1 1 25 1
      let P2 := curvePhi 27 G27 1 1 25 14; let P3 := curvePhi 27 G27 1 2 24 19
      pohlmann4AllContexts G27 P0 P1 P2 P3 = true ∧
      countMod P0 P1 P2 P3 3 1 = 18 ∧ countMod P0 P1 P2 P3 3 2 = 18)) := by
  refine ⟨⟨by decide, by decide, by decide, by decide, by decide⟩,
          ⟨by decide, by decide, by decide, by decide, by decide, by decide⟩,
          by decide,
          ⟨⟨by decide, by decide, by decide⟩, ⟨by decide, by decide, by decide⟩,
           ⟨by decide, by decide, by decide⟩, ⟨by decide, by decide, by decide⟩⟩⟩

def G25_ord : List ℕ := [1, 2, 4, 8, 16, 7, 14, 3, 6, 12, 24]
def G27_ord : List ℕ := [1, 2, 4, 8, 16, 5, 10, 20, 13, 26]

def checkRightInverse (m : ℕ) (G_ord Phi : List ℕ) (Q : List (List Int)) (d : Int) : Bool :=
  let n := G_ord.length
  (List.range n).all fun i =>
    let gi := G_ord.getD i 1
    (List.range n).all fun j =>
      let dot := (List.range n).foldl (fun acc k =>
        let gk := G_ord.getD k 1
        let mij : Int := if Phi.contains ((gi * gk) % m) then 1 else 0
        acc + mij * ((Q.getD k []).getD j 0)) 0
      dot == (if i == j then d else 0)

def Q_X25_W1 : List (List Int) :=
  [[-3, -8, 4, -2, 1, 12, -6, 3, 11, 7, 6], [-8, 12, -6, 3, 11, -18, 9, 8, -4, 2, -9],
   [4, -6, 3, 11, -18, 9, 8, -4, 2, -1, -8], [-2, 3, 11, -18, 9, 8, -4, 2, -1, -12, 4],
   [1, 11, -18, 9, 8, -4, 2, -1, -12, 6, -2], [12, -18, 9, 8, -4, 2, -1, -12, 6, -3, 1],
   [-6, 9, 8, -4, 2, -1, -12, 6, -3, -11, 12], [3, 8, -4, 2, -1, -12, 6, -3, -11, 18, -6],
   [11, -4, 2, -1, -12, 6, -3, -11, 18, -9, 3], [7, 2, -1, -12, 6, -3, -11, 18, -9, -8, 11],
   [6, -9, -8, 4, -2, 1, 12, -6, 3, 11, 13]]

def Q_X27_W1 : List (List Int) :=
  [[-61, 2, 13, 17, 16, 23, 28, 20, 22, -53], [2, 11, 4, -1, 7, 5, -8, 2, -14, -8],
   [13, 4, -1, 7, 5, -8, 2, -14, -10, 2], [17, -1, 7, 5, -8, 2, -14, -10, -11, 13],
   [16, 7, 5, -8, 2, -14, -10, -11, -4, 17], [23, 5, -8, 2, -14, -10, -11, -4, 1, 16],
   [28, -8, 2, -14, -10, -11, -4, 1, -7, 23], [20, 2, -14, -10, -11, -4, 1, -7, -5, 28],
   [22, -14, -10, -11, -4, 1, -7, -5, 8, 20], [-53, -8, 2, 13, 17, 16, 23, 28, 20, -31]]

def Q_X27_W2 : List (List Int) :=
  [[-1, 0, 1, 1, 0, 1, 1, 0, 1, -2], [0, 1, 0, -1, 1, 0, -1, 1, -2, 1],
   [1, 0, -1, 1, 0, -1, 1, -2, 1, 0], [1, -1, 1, 0, -1, 1, -2, 1, -1, 1],
   [0, 1, 0, -1, 1, -2, 1, -1, 0, 1], [1, 0, -1, 1, -2, 1, -1, 0, 1, 0],
   [1, -1, 1, -2, 1, -1, 0, 1, -1, 1], [0, 1, -2, 1, -1, 0, 1, -1, 0, 1],
   [1, -2, 1, -1, 0, 1, -1, 0, 1, 0], [-2, 1, 0, 1, 1, 0, 1, 1, 0, -1]]

def Q_X27_W3 : List (List Int) :=
  [[-14, 8, 17, 10, 7, 3, 4, -1, 5, -20], [8, 9, -7, -3, -4, 1, -5, 6, -11, 6],
   [17, -7, -3, -4, 1, -5, 6, -11, -2, 8], [10, -3, -4, 1, -5, 6, -11, -2, -9, 17],
   [7, -4, 1, -5, 6, -11, -2, -9, 7, 10], [3, 1, -5, 6, -11, -2, -9, 7, 3, 7],
   [4, -5, 6, -11, -2, -9, 7, 3, 4, 3], [-1, 6, -11, -2, -9, 7, 3, 4, -1, 4],
   [5, -11, -2, -9, 7, 3, 4, -1, 5, -1], [-20, 6, 8, 17, 10, 7, 3, 4, -1, -15]]

def Q_X27_W4 : List (List Int) :=
  [[-5, 9, 8, 5, -4, 7, 2, 6, -1, -8], [9, -1, -3, -9, 11, -5, 4, -7, -2, 3],
   [8, -3, -9, 11, -5, 4, -7, -2, -6, 9], [5, -9, 11, -5, 4, -7, -2, -6, 1, 8],
   [-4, 11, -5, 4, -7, -2, -6, 1, 3, 5], [7, -5, 4, -7, -2, -6, 1, 3, 9, -4],
   [2, 4, -7, -2, -6, 1, 3, 9, -11, 7], [6, -7, -2, -6, 1, 3, 9, -11, 5, 2],
   [-1, -2, -6, 1, 3, 9, -11, 5, -4, 6], [-8, 3, 9, 8, 5, -4, 7, 2, 6, -9]]

theorem all_5_walls_nondegenerate_MT_rank_via_exact_inverse_witnesses :
    checkRightInverse 25 G25_ord Phi_X25_W1 Q_X25_W1 25 = true ∧
    checkRightInverse 27 G27_ord Phi_X27_W1 Q_X27_W1 27 = true ∧
    checkRightInverse 27 G27_ord Phi_X27_W2 Q_X27_W2 2 = true ∧
    checkRightInverse 27 G27_ord Phi_X27_W3 Q_X27_W3 19 = true ∧
    checkRightInverse 27 G27_ord Phi_X27_W4 Q_X27_W4 19 = true := by
  exact ⟨by decide, by decide, by decide, by decide, by decide⟩

end All5WallsCMHodgeCollapseAndPohlmannContextInvariance

#print axioms All5WallsCMHodgeCollapseAndPohlmannContextInvariance.context_invariance_logic_and_pohlmann_bridge
#print axioms All5WallsCMHodgeCollapseAndPohlmannContextInvariance.all_5_surviving_walls_exact_CM_collapse_hypercube_and_weil_balance
#print axioms All5WallsCMHodgeCollapseAndPohlmannContextInvariance.all_5_walls_nondegenerate_MT_rank_via_exact_inverse_witnesses
