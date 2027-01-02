import Vendor.Whole.Jan02.NightLight.ShapeVector
import Vendor.Whole.Jan02.NightLight.CrystalMotion
import Vendor.Whole.Dec24.PlaneJoins.HalfSpacePlane

/-!
# The vector of a shape is the tree's half-space point, and Hecke's matrices move it as they move the crystal

Two links for `ShapeVector.lean`.

* **`vec_is_hs`**, `boost_is_bo`, `shear_is_shE`: the vector of a shape, the boost and the shear are the plane case of `RH.PlaneJoins.RealPlane.hs`, `bo`, `shE`, with the form `B(x, y) = 2xy`.
* **`disp_form`**: a displacement `x` of the crystal of light has the real vector `((x₀ − x₁ − x₂)/2, −x₁, x₂)`, whose square is `−½` of the crystal's interval. So the shell `−2` of the shapes is the interval 4.
* **`lor_is_step`**: a whole matrix with the columns `(a, b)` and `(0, d)`, `a`, `d` not 0, acts on the crystal (`RH.NightLight.CrystalMotion.lor`) as `ad` times the boost by `d/a` and the shear by `b/d`: the two motions that make the cover `(a, b, d)` of a universe in `CoverBoost.lean`.

**What it teaches.** The crystal's displacements and the shapes of a universe's tori live in one space, and one matrix of Hecke moves both.

**Triviality check.** Algebra in three numbers.
-/

set_option autoImplicit false

noncomputable section

namespace RH.NightLight.ShapePlane

open RH.NightLight.ShapeVector RH.NightLight.CrystalMotion RH.ColourStack

/-- The form `B(x, y) = 2xy` of the line. -/
def B : LinearMap.BilinForm ℝ ℝ := (2 : ℝ) • LinearMap.mul ℝ ℝ

theorem B_apply (x y : ℝ) : B x y = 2 * (x * y) := rfl

/-- **The vector of a shape is the tree's point of the half space.** -/
theorem vec_is_hs (x y : ℝ) : vec x y = RH.PlaneJoins.RealPlane.hs B x y := by
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · show x / y = y⁻¹ * x; rw [div_eq_inv_mul]
  · show -((x ^ 2 + y ^ 2) / y) = -(y⁻¹ * (2 * (x * x) / 2 + y ^ 2)); rw [div_eq_inv_mul]; ring
  · show 1 / y = y⁻¹; rw [one_div]

theorem boost_is_bo (c : ℝ) (X : ℝ × ℝ × ℝ) : boost c X = RH.PlaneJoins.RealPlane.bo c X := rfl

theorem shear_is_shE (w : ℝ) (X : ℝ × ℝ × ℝ) : shear w X = RH.PlaneJoins.RealPlane.shE B w X := by
  refine Prod.ext ?_ (Prod.ext ?_ rfl)
  · show X.1 + w * X.2.2 = X.1 + X.2.2 * w; ring
  · show X.2.1 - 2 * w * X.1 - w ^ 2 * X.2.2 = X.2.1 - 2 * (X.1 * w) - X.2.2 * (2 * (w * w) / 2); ring

/-- The real vector of a displacement of the crystal. -/
def real (x : Disp) : ℝ × ℝ × ℝ := (((x 0 : ℝ) - x 1 - x 2) / 2, -(x 1 : ℝ), (x 2 : ℝ))

/-- **Its square is the crystal's interval, times `−½`.** -/
theorem disp_form (x : Disp) : form (real x) (real x) = -(((interval x : ℤ) : ℝ) / 2) := by
  simp only [form, real, interval]; push_cast; ring

/-- **Hecke's matrix on the crystal is the boost and the shear of a cover.** -/
theorem lor_is_step {a d : ℤ} (ha : a ≠ 0) (hd : d ≠ 0) (b : ℤ) (x : Disp) :
    real (lor !![a, 0; b, d] x) = ((a : ℝ) * d) • shear ((b : ℝ) / d) (boost ((d : ℝ) / a) (real x)) := by
  have a0 : (a : ℝ) ≠ 0 := by exact_mod_cast ha
  have d0 : (d : ℝ) ≠ 0 := by exact_mod_cast hd
  have l0 : lor !![a, 0; b, d] x 0 = worth x (a + 0) (b + d) := rfl
  have l1 : lor !![a, 0; b, d] x 1 = worth x a b := rfl
  have l2 : lor !![a, 0; b, d] x 2 = worth x 0 d := rfl
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · show ((lor !![a, 0; b, d] x 0 : ℝ) - lor !![a, 0; b, d] x 1 - lor !![a, 0; b, d] x 2) / 2 = (a : ℝ) * d * (((x 0 : ℝ) - x 1 - x 2) / 2 + (b : ℝ) / d * ((d : ℝ) / a * x 2))
    rw [l0, l1, l2]; simp only [worth]; push_cast; field_simp; ring
  · show -(lor !![a, 0; b, d] x 1 : ℝ) = (a : ℝ) * d * (-(x 1 : ℝ) / ((d : ℝ) / a) - 2 * ((b : ℝ) / d) * (((x 0 : ℝ) - x 1 - x 2) / 2) - ((b : ℝ) / d) ^ 2 * ((d : ℝ) / a * x 2))
    rw [l1]; simp only [worth]; push_cast; field_simp; ring
  · show (lor !![a, 0; b, d] x 2 : ℝ) = (a : ℝ) * d * ((d : ℝ) / a * x 2)
    rw [l2]; simp only [worth]; push_cast; field_simp; ring

end RH.NightLight.ShapePlane

#print axioms RH.NightLight.ShapePlane.vec_is_hs
#print axioms RH.NightLight.ShapePlane.shear_is_shE
#print axioms RH.NightLight.ShapePlane.disp_form
#print axioms RH.NightLight.ShapePlane.lor_is_step
