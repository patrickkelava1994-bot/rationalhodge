import Mathlib

set_option autoImplicit false

namespace ThreeQPythagoreanProbe

/-- Exact dyadic resolution after `n` halvings. -/
def zoomResolution (n : ℕ) : ℝ := 1 / (8 : ℝ) ^ n

/-- A fixed error measured in units of the cubed resolution. -/
def zoomedError (ε : ℝ) (n : ℕ) : ℝ := ε / zoomResolution n

theorem zoomResolution_ne_zero (n : ℕ) : zoomResolution n ≠ 0 := by
  unfold zoomResolution
  exact div_ne_zero one_ne_zero (pow_ne_zero _ (by norm_num))

/-- Symbolically, a fixed error is multiplied by exactly `8` at each zoom depth. -/
theorem zoomedError_succ (ε : ℝ) (n : ℕ) :
    zoomedError ε (n + 1) = 8 * zoomedError ε n := by
  unfold zoomedError zoomResolution
  rw [pow_succ]
  field_simp
  ring

/-- For positive fixed error, the symbolic zoomed error grows strictly at every depth. -/
theorem zoomedError_strictMono (ε : ℝ) (hε : 0 < ε) (n : ℕ) :
    zoomedError ε n < zoomedError ε (n + 1) := by
  rw [zoomedError_succ]
  have hres : 0 < zoomedError ε n :=
    div_pos hε (by
      unfold zoomResolution
      positivity)
  nlinarith

end ThreeQPythagoreanProbe
