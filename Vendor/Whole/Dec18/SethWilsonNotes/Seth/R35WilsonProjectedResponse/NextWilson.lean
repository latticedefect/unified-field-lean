import Vendor.Whole.Dec18.SethWilsonNotes.Seth.R35WilsonProjectedResponse.NextResponse
import Vendor.Whole.Dec18.SethWilsonNotes.Seth.R35WilsonProjectedResponse.NextTilt

set_option autoImplicit false

open StatementsV3 YMCentre.Toy2D
open YMCentre.Compactified (halfReTr)

namespace R35.Next

/-- A positive change in the six-staple coefficient has a signed
response bounded below by the conditional variance estimate. -/
theorem tilt_response (β : ℝ) (T S : Fin 6 → SUN 2) (V : SUN 2)
    {d : ℝ} (hd : 0 ≤ d)
    (h : ∀ g, tilt β S g = tilt β T g * Real.exp (d * halfReTr (g * V))) :
    3 * d / ((1 + 2*d) * ((4 + 6*|β|) * (3 + 2*(6*|β|)))) ≤
      mean V (tilt β S) - mean V (tilt β T) := by
  let Δ := mean V (tilt β S) - mean V (tilt β T)
  let D := (4 + 6*|β|) * (3 + 2*(6*|β|))
  let Z := mass (tilt β S)
  have hz : 0 < Z := mass_pos (continuous_tilt β S) (tilt_pos β S)
  have hD : 0 < D := by unfold D; positivity
  have hr := mean_response V _ _ hd (continuous_tilt β T) (continuous_tilt β S)
    (tilt_pos β T) (tilt_pos β S) h
  have ha := tilt_loss β (mean V (tilt β T)) S V
  change 3 * Z ≤ D * _ at ha
  change _ ≤ (1 + 2*d) * Δ * Z at hr
  change 3 * d / ((1 + 2*d) * D) ≤ Δ
  apply (div_le_iff₀ (by positivity)).mpr
  apply le_of_mul_le_mul_right _ hz
  linear_combination d * ha + D * hr

theorem tilt_response_strict (β : ℝ) (T S : Fin 6 → SUN 2) (V : SUN 2)
    {d : ℝ} (hd : 0 < d)
    (h : ∀ g, tilt β S g = tilt β T g * Real.exp (d * halfReTr (g * V))) :
    mean V (tilt β T) < mean V (tilt β S) :=
  sub_pos.mp (lt_of_lt_of_le (by positivity) (tilt_response β T S V hd.le h))

end R35.Next
