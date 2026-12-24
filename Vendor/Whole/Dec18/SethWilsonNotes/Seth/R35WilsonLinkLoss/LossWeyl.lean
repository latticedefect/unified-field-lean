import Vendor.Whole.Dec18.SethWilsonNotes.Seth.R35WilsonLinkLoss.LossBase
import Vendor.Whole.Dec18.SethWilsonNotes.Seth.YMCentre.Toy2D.WeylClass

set_option autoImplicit false

open StatementsV3 MeasureTheory YMCentre.Toy2D

noncomputable section
namespace R35.Loss

def score (r z : ℝ) : ℝ := 3 * z - r * (1 - z ^ 2)

/-- One integration by parts, valid also at zero and negative tilt.
The primitive vanishes at both endpoints of the native Weyl integral. -/
theorem radial_ibp (r m : ℝ) :
    radial r (fun z => (z - m) * score r z - (1 - z ^ 2)) = 0 := by
  let f := fun z : ℝ => ((z - m) * score r z - (1 - z ^ 2)) * Real.exp (r * z)
  have hf : Continuous f := by unfold f score; fun_prop
  have hd : ∀ θ ∈ Set.uIcc (0 : ℝ) Real.pi,
      HasDerivAt (fun t => (Real.cos t - m) * Real.exp (r * Real.cos t) * Real.sin t ^ 3)
        (f (Real.cos θ) * Real.sin θ ^ 2) θ := by
    intro θ _
    have h := Real.hasDerivAt_cos θ
    refine (((h.sub_const m).mul (h.const_mul r).exp).mul
      ((Real.hasDerivAt_sin θ).pow 3)).congr_deriv ?_
    unfold f score
    rw [show 1 - Real.cos θ ^ 2 = Real.sin θ ^ 2 by linarith [Real.sin_sq_add_cos_sq θ]]
    norm_num
    ring
  have hc : Continuous (fun θ => f (Real.cos θ) * Real.sin θ ^ 2) :=
    (hf.comp Real.continuous_cos).mul (Real.continuous_sin.pow 2)
  have ht := intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hc.intervalIntegrable _ _)
  unfold radial plaqWeight
  rw [weyl_class_native f hf, ht]
  simp

end R35.Loss
