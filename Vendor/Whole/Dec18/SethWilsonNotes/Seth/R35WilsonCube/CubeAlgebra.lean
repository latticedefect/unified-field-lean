import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 500000

noncomputable section
namespace R35.Cube

def D (a b c : ℝ) : ℝ :=
  2 + 2*a*b*c / ((a+b)*(b+c)*(c+a))

def step (a b c x y z : ℝ) : ℝ :=
  b/(a+b)*(x-y) + c/(a+c)*(x-z)

def trial (a b c x y z : ℝ) : ℝ :=
  (3*x - step a b c x y z) / D a b c

def mean (a b c x y z : ℝ) : ℝ :=
  (a*x + b*y + c*z) / (a+b+c)

theorem D_pos {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) : 0 < D a b c := by
  unfold D
  positivity

theorem mean_cycle (a b c x y z : ℝ) : mean b c a y z x = mean a b c x y z := by
  unfold mean
  rw [show b*y+c*z+a*x = a*x+b*y+c*z by ring, show b+c+a = a+b+c by ring]

/-- A single trial subtracts the weighted mean on a three-element orbit.
The argument also works if the three test values coincide. -/
theorem recover {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (x y z : ℝ) :
    step a b c (trial a b c x y z) (trial b c a y z x) (trial c a b z x y) =
      x - mean a b c x y z := by
  have rot (p q r : ℝ) : D q r p = D p q r := by
    unfold D
    rw [show 2*q*r*p = 2*p*q*r by ring, show (q+r)*(r+p)*(p+q) = (p+q)*(q+r)*(r+p) by ring]
  have scale (u v w d : ℝ) :
      step a b c (u/d) (v/d) (w/d) = step a b c u v w / d := by
    unfold step
    ring
  have hd : D a b c ≠ 0 := by unfold D; positivity
  unfold trial
  rw [rot b c a, rot a b c, scale, div_eq_iff hd]
  unfold step D mean
  field_simp
  ring

end R35.Cube
