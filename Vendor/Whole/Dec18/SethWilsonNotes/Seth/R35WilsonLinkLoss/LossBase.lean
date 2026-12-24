import Vendor.Whole.Dec18.SethWilsonNotes.Seth.YMCentre.Toy2D.HaarJunction

set_option autoImplicit false

open StatementsV3 MeasureTheory YMCentre.Toy2D
open YMCentre.Compactified (halfReTr)

noncomputable section
namespace R35.Loss

/-- Unnormalized moment in the actual one-link tilt. -/
def radial (r : ℝ) (f : ℝ → ℝ) : ℝ :=
  ∫ U, f (halfReTr U) * plaqWeight r U ∂sunHaar 2

variable (r : ℝ) {f g : ℝ → ℝ}

theorem radial_integrable (hf : Continuous f) :
    Integrable (fun U => f (halfReTr U) * plaqWeight r U) (sunHaar 2) :=
  integrable_sunHaar ((hf.comp continuous_halfReTr).mul (continuous_plaqWeight r))

theorem radial_mono (hf : Continuous f) (hg : Continuous g) (h : ∀ z, |z| ≤ 1 → f z ≤ g z) :
    radial r f ≤ radial r g :=
  integral_mono (radial_integrable r hf) (radial_integrable r hg) fun U =>
    mul_le_mul_of_nonneg_right (h _ (abs_halfReTr_le U)) (plaqWeight_pos r U).le

theorem radial_add (hf : Continuous f) (hg : Continuous g) :
    radial r (fun z => f z + g z) = radial r f + radial r g := by
  simp only [radial, add_mul, integral_add (radial_integrable r hf) (radial_integrable r hg)]

theorem radial_sub (hf : Continuous f) (hg : Continuous g) :
    radial r (fun z => f z - g z) = radial r f - radial r g := by
  simp only [radial, sub_mul, integral_sub (radial_integrable r hf) (radial_integrable r hg)]

theorem radial_scale (c : ℝ) (f : ℝ → ℝ) :
    radial r (fun z => c * f z) = c * radial r f := by
  simp only [radial, mul_assoc, integral_const_mul]

theorem radial_const (c : ℝ) : radial r (fun _ => c) = c * Zβ r :=
  integral_const_mul _ _

end R35.Loss
