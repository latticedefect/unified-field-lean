import Mathlib

set_option autoImplicit false

namespace R35.Cut

def orbitSquareLaw : Prop := ∀ (r x y : ℝ),
    (((1+r)*x + (1-r)*y) / 2)^2 + (1-r^2)*(x-y)^2 / 4 =
      ((1+r)*x^2 + (1-r)*y^2) / 2

/-- The weights (1+r)/2 and (1-r)/2 have sum one. Their product
multiplies the squared difference in the second moment. -/
theorem orbit_second_moment : orbitSquareLaw := by
  intro r x y
  ring

end R35.Cut
