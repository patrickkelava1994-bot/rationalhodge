import Mathlib.Tactic.Ring

namespace WST.Hodge.Geometry
section Ring
variable {R : Type} [CommRing R]

def fermat (a b c d e f : R) : R :=
  a^6 + b^6 + c^6 + d^6 + e^6 + f^6

def lineF (u v m : R) : R := u - m*v
def lineG (u v m : R) : R :=
  u^5 + u^4*(m*v) + u^3*(m*v)^2 + u^2*(m*v)^3 + u*(m*v)^4 + (m*v)^5
def quadF (u v w r : R) : R := u^2 - r*v*w
def quadG (u v w r : R) : R := u^4 + u^2*(r*v*w) + (r*v*w)^2

theorem linear_factor (u v m : R) (hm : m^6 = -1) :
    lineF u v m * lineG u v m = u^6 + v^6 := by
  unfold lineF lineG
  calc
    _ = u^6 - m^6*v^6 := by ring
    _ = _ := by rw [hm]<;> ring

theorem quadratic_factor (u v w r : R) (hr : r^3 = 2) :
    quadF u v w r * quadG u v w r = u^6 - 2*v^3*w^3 := by
  unfold quadF quadG
  calc
    _ = u^6 - r^3*v^3*w^3 := by ring
    _ = _ := by rw [hr]

theorem aoki_cubic_factor (b c d i : R) (hi : i^2 = -1) :
    (b^3+c^3+i*d^3)*(b^3+c^3-i*d^3) =
      b^6+c^6+d^6+2*b^3*c^3 := by
  calc
    _ = b^6+c^6-i^2*d^6+2*b^3*c^3 := by ring
    _ = _ := by rw [hi]<;> ring

theorem type3_cubic_factor (b c e f i : R) (hi : i^2 = -1) :
    (b^3+c^3+i*(e^3+f^3))*(b^3+c^3-i*(e^3+f^3)) =
      b^6+c^6+e^6+f^6+2*b^3*c^3+2*e^3*f^3 := by
  calc
    _ = b^6+c^6-i^2*(e^3+f^3)^2+2*b^3*c^3 := by ring
    _ = _ := by rw [hi]<;> ring

-- The following identities prove membership of the Fermat equation in each
-- three-generator ideal, by an explicit polynomial combination. Applied in
-- the polynomial ring they give scheme-theoretic ideal containment.
theorem linear_ideal_certificate (a b c d e f m : R) (hm : m^6 = -1) :
    fermat a b c d e f =
      lineF a b m * lineG a b m +
      lineF c d m * lineG c d m +
      lineF e f m * lineG e f m := by
  rw [linear_factor a b m hm, linear_factor c d m hm, linear_factor e f m hm]
  unfold fermat
  ring

theorem aoki_ideal_certificate (a b c d e f m r i : R)
    (hm : m^6 = -1) (hr : r^3 = 2) (hi : i^2 = -1) :
    fermat a b c d e f =
      quadF a b c r * quadG a b c r +
      (b^3+c^3+i*d^3)*(b^3+c^3-i*d^3) +
      lineF e f m * lineG e f m := by
  rw [quadratic_factor a b c r hr, aoki_cubic_factor b c d i hi,
      linear_factor e f m hm]
  unfold fermat
  ring

theorem type3_ideal_certificate (a b c d e f r i : R)
    (hr : r^3 = 2) (hi : i^2 = -1) :
    fermat a b c d e f =
      quadF a b c r * quadG a b c r +
      quadF d e f r * quadG d e f r +
      (b^3+c^3+i*(e^3+f^3))*(b^3+c^3-i*(e^3+f^3)) := by
  rw [quadratic_factor a b c r hr, quadratic_factor d e f r hr,
      type3_cubic_factor b c e f i hi]
  unfold fermat
  ring

theorem linear_containment (a b c d e f m : R) (hm : m^6 = -1)
    (h1 : lineF a b m = 0) (h2 : lineF c d m = 0)
    (h3 : lineF e f m = 0) : fermat a b c d e f = 0 := by
  rw [linear_ideal_certificate a b c d e f m hm, h1,h2,h3]
  ring

theorem aoki_containment (a b c d e f m r i : R)
    (hm : m^6 = -1) (hr : r^3 = 2) (hi : i^2 = -1)
    (h1 : quadF a b c r = 0) (h2 : b^3+c^3+i*d^3 = 0)
    (h3 : lineF e f m = 0) : fermat a b c d e f = 0 := by
  rw [aoki_ideal_certificate a b c d e f m r i hm hr hi, h1,h2,h3]
  ring

theorem type3_containment (a b c d e f r i : R)
    (hr : r^3 = 2) (hi : i^2 = -1)
    (h1 : quadF a b c r = 0) (h2 : quadF d e f r = 0)
    (h3 : b^3+c^3+i*(e^3+f^3) = 0) : fermat a b c d e f = 0 := by
  rw [type3_ideal_certificate a b c d e f r i hr hi, h1,h2,h3]
  ring

-- Primitive diagonal action preserves the hypersurface, not yet its Betti realization.
theorem diagonal_preserves (a b c d e f s0 s1 s2 s3 s4 s5 : R)
    (h0 : s0^6 = 1) (h1 : s1^6 = 1) (h2 : s2^6 = 1)
    (h3 : s3^6 = 1) (h4 : s4^6 = 1) (h5 : s5^6 = 1) :
    fermat (s0*a) (s1*b) (s2*c) (s3*d) (s4*e) (s5*f) =
      fermat a b c d e f := by
  unfold fermat
  calc
    _ = s0^6*a^6+s1^6*b^6+s2^6*c^6+s3^6*d^6+s4^6*e^6+s5^6*f^6 := by ring
    _ = _ := by rw [h0,h1,h2,h3,h4,h5]<;> ring

-- Smoothness arithmetic: under the explicit field/domain hypotheses on the
-- coefficient and powers, the homogeneous gradient cannot vanish at a nonzero point.
theorem gradient_zero (a b c d e f inv6 : R)
    (h6 : inv6 * 6 = 1) (nil : ∀ x : R, x^5 = 0 → x = 0)
    (h0 : 6*a^5 = 0) (h1 : 6*b^5 = 0) (h2 : 6*c^5 = 0)
    (h3 : 6*d^5 = 0) (h4 : 6*e^5 = 0) (h5 : 6*f^5 = 0) :
    a=0 ∧ b=0 ∧ c=0 ∧ d=0 ∧ e=0 ∧ f=0 := by
  have kill (x : R) (hx : 6*x^5 = 0) : x=0 := by
    apply nil
    calc
      x^5 = 1*x^5 := by ring
      _ = (inv6*6)*x^5 := by rw [h6]
      _ = inv6 * (6*x^5) := by ring
      _ = 0 := by rw [hx]<;> ring
  exact ⟨kill a h0,kill b h1,kill c h2,kill d h3,kill e h4,kill f h5⟩

end Ring
#print axioms linear_ideal_certificate
#print axioms aoki_ideal_certificate
#print axioms type3_ideal_certificate
#print axioms linear_containment
#print axioms aoki_containment
#print axioms type3_containment
#print axioms diagonal_preserves
#print axioms gradient_zero
end WST.Hodge.Geometry
