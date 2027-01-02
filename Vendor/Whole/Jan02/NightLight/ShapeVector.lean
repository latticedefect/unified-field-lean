import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic

/-!
# The shape of a torus is a point on the mass shell, and to scale and shift it is a boost and a shear

A shape `z = x + iy` of a torus, `y > 0`, and the vector `vec x y = (x/y, −(x² + y²)/y, 1/y)` with the form `2 X₁ Y₁ + X₂ Y₃ + X₃ Y₂`, that of `A₁ ⊕ U`.

**What the tree had**, cited and not imported. For every half space the same map and the same two motions: `RH.PlaneJoins.RealPlane.hs`, `hs_norm`, `bo_hs`, `shE_hs` (`Dec24/PlaneJoins/HalfSpacePlane.lean`). This is its plane case, written again with Mathlib alone so that it can stand beside the cover of a universe; `ShapePlane.lean` proves that they are one.

* **`on_shell`**: the vector of every shape has the square `−2`.
* **`moved`**: the vector of `a z + b`, `a > 0`, is the vector of `z` with a boost by `1/a` and then a shear by `b`. `boost_keeps`, `shear_keeps`: both keep the form.
* **`boost_rapidity`**: the boost by `c` is a boost of rapidity `log c` of the vector's time and its one direction in `U`. **`rest_moved`**: it moves the shape `i` by that much: the product of the two vectors is `−2 cosh (log c)`.

**Triviality check.** One line of algebra each.
-/

set_option autoImplicit false

noncomputable section

namespace RH.NightLight.ShapeVector

/-- The vector of a shape. -/
def vec (x y : ℝ) : ℝ × ℝ × ℝ := (x / y, -((x ^ 2 + y ^ 2) / y), 1 / y)

/-- The form of `A₁ ⊕ U`. -/
def form (X Y : ℝ × ℝ × ℝ) : ℝ := 2 * (X.1 * Y.1) + (X.2.1 * Y.2.2 + X.2.2 * Y.2.1)

/-- The boost by `c`. -/
def boost (c : ℝ) (X : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ := (X.1, X.2.1 / c, c * X.2.2)

/-- The shear by `w`. -/
def shear (w : ℝ) (X : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ := (X.1 + w * X.2.2, X.2.1 - 2 * w * X.1 - w ^ 2 * X.2.2, X.2.2)

/-- **Every shape is on the shell.** -/
theorem on_shell (x : ℝ) {y : ℝ} (hy : y ≠ 0) : form (vec x y) (vec x y) = -2 := by
  simp only [form, vec]; field_simp; ring

theorem boost_keeps {c : ℝ} (hc : c ≠ 0) (X Y : ℝ × ℝ × ℝ) : form (boost c X) (boost c Y) = form X Y := by
  simp only [form, boost]; field_simp

theorem shear_keeps (w : ℝ) (X Y : ℝ × ℝ × ℝ) : form (shear w X) (shear w Y) = form X Y := by
  simp only [form, shear]; ring

/-- **To scale and shift the shape is a boost and a shear.** -/
theorem moved {a y : ℝ} (ha : a ≠ 0) (hy : y ≠ 0) (x b : ℝ) : vec (a * x + b) (a * y) = shear b (boost a⁻¹ (vec x y)) := by
  simp only [vec, shear, boost]
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · show (a * x + b) / (a * y) = x / y + b * (a⁻¹ * (1 / y)); field_simp
  · show -(((a * x + b) ^ 2 + (a * y) ^ 2) / (a * y)) = -((x ^ 2 + y ^ 2) / y) / a⁻¹ - 2 * b * (x / y) - b ^ 2 * (a⁻¹ * (1 / y)); field_simp; ring
  · show 1 / (a * y) = a⁻¹ * (1 / y); field_simp

/-- **The boost by `c` has the rapidity `log c`**, in the time `X₃ − X₂` and the direction `X₃ + X₂`; the third direction does not move. -/
theorem boost_rapidity {c : ℝ} (hc : 0 < c) (X : ℝ × ℝ × ℝ) :
    (boost c X).2.2 - (boost c X).2.1 = Real.cosh (Real.log c) * (X.2.2 - X.2.1) + Real.sinh (Real.log c) * (X.2.2 + X.2.1) ∧
      (boost c X).2.2 + (boost c X).2.1 = Real.sinh (Real.log c) * (X.2.2 - X.2.1) + Real.cosh (Real.log c) * (X.2.2 + X.2.1) ∧ (boost c X).1 = X.1 := by
  rw [Real.cosh_log hc, Real.sinh_log hc]
  refine ⟨?_, ?_, rfl⟩ <;> simp only [boost] <;> field_simp <;> ring

/-- The shape `i` and its boost. -/
theorem rest_moved {c : ℝ} (hc : 0 < c) : form (vec 0 1) (boost c (vec 0 1)) = -2 * Real.cosh (Real.log c) := by
  rw [Real.cosh_log hc]; simp only [form, vec, boost]; field_simp; ring

end RH.NightLight.ShapeVector

#print axioms RH.NightLight.ShapeVector.on_shell
#print axioms RH.NightLight.ShapeVector.moved
#print axioms RH.NightLight.ShapeVector.boost_rapidity
#print axioms RH.NightLight.ShapeVector.rest_moved
