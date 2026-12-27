import Mathlib.Tactic.Ring
namespace WST.Hodge.Projectors
section
variable {R : Type} [CommRing R]

-- Coordinates of the diagonalized finite representation; no assumed cycle-class theorem.
def coordinateProject {ι : Type} (s : ι → Bool) (v : ι → R) : ι → R :=
  fun i => if s i then v i else 0

theorem project_idempotent {ι : Type} (s : ι → Bool) (v : ι → R) :
    coordinateProject s (coordinateProject s v) = coordinateProject s v := by
  funext i
  cases hs : s i <;> simp [coordinateProject,hs]

theorem project_orthogonal {ι : Type} (s t : ι → Bool) (v : ι → R)
    (disjoint : ∀ i, s i = true → t i = false) :
    coordinateProject s (coordinateProject t v) = (fun _ => 0) := by
  funext i
  cases hs : s i
  · simp [coordinateProject,hs]
  · have ht := disjoint i hs
    simp [coordinateProject,hs,ht]

theorem project_partition {ι : Type} (s : ι → Bool) (v : ι → R) :
    (fun i => coordinateProject s v i + coordinateProject (fun j => !s j) v i) = v := by
  funext i
  cases hs : s i <;> simp [coordinateProject,hs]

theorem orbit_gram_det (q t : R) (ht : t*t = 1) :
    (2*q)*(2*q)-(t*q)*(t*q) = 3*q^2 := by
  calc
    _ = 4*q^2-(t*t)*q^2 := by ring
    _ = _ := by rw [ht]<;> ring

-- An explicit inverse for 3q discharges independence of both projected vectors.
theorem orbit_block_independent (q t a b inv : R)
    (ht : t*t = 1) (hInv : inv*(3*q)=1)
    (h1 : 2*q*a+t*q*b=0) (h2 : t*q*a+2*q*b=0) :
    a=0 ∧ b=0 := by
  have ha : 3*q*a=0 := by
    calc
      3*q*a = 4*q*a-(t*t)*q*a := by rw [ht]<;> ring
      _ = 2*(2*q*a+t*q*b)-t*(t*q*a+2*q*b) := by ring
      _ = 0 := by rw [h1,h2]<;> ring
  have hb : 3*q*b=0 := by
    calc
      3*q*b = 4*q*b-(t*t)*q*b := by rw [ht]<;> ring
      _ = 2*(t*q*a+2*q*b)-t*(2*q*a+t*q*b) := by ring
      _ = 0 := by rw [h1,h2]<;> ring
  constructor
  · calc
      a = 1*a := by ring
      _ = (inv*(3*q))*a := by rw [hInv]
      _ = inv*(3*q*a) := by ring
      _ = 0 := by rw [ha]<;> ring
  · calc
      b = 1*b := by ring
      _ = (inv*(3*q))*b := by rw [hInv]
      _ = inv*(3*q*b) := by ring
      _ = 0 := by rw [hb]<;> ring

theorem singleton_block_independent (q a inv : R) (hInv : inv*q=1)
    (h : q*a=0) : a=0 := by
  calc
    a = 1*a := by ring
    _ = (inv*q)*a := by rw [hInv]
    _ = inv*(q*a) := by ring
    _ = 0 := by rw [h]<;> ring

end
#print axioms project_idempotent
#print axioms project_orthogonal
#print axioms project_partition
#print axioms orbit_gram_det
#print axioms orbit_block_independent
#print axioms singleton_block_independent
end WST.Hodge.Projectors
