import Vendor.Whole.Dec30.LightTravel.MeanLight
import Vendor.Whole.Dec24.GravityLaw.ClassicalLimit.Kernels

/-!
# The averaged light of an era and the count of the table's waves are one function

Tom, 2026-12-30: "most unlocks is recognitzing hey that is the same thing".

In plain words:  add up, over every direction a universe can come in from, how far light gets in one era; as a function of the distance of the two
                 nearly equal sides this is the wave whose tones are counted by `tanh (πr)`.
Shape:           a sum over states, and its transform.
Searched:        `@billiard`, `@horizon`, `1 / Real.sinh`, `π / Real.sinh`, `(Real.sinh x)⁻¹`, `Real.tanh (π * r)`.
Same as:         `RH.GravityLaw.ClassicalLimit.KA` (`ClassicalLimit/Kernels.lean`): `∫₀^∞ sin(rt)/sinh(t/2) dt = π tanh(πr)`, the area term of the trace
                 formula of the modular table; by `RH.QUE.kinv_zero_spec` `r tanh(πr)/4π` is the density of the table's waves at a point.
                 `RH.LightTravel.uncut_integral`: the averaged light of a pass is `π/sinh(Δ/2)`, the same kernel.

* **`mean_light_sine`**: `∫₀^∞ (averaged light at the distance Δ) sin(rΔ) dΔ = π² tanh(πr)`.

**Triviality check.** Two lines from `KA` once the average is known; the content is that both sides come from the same billiard, the left from the classical
universe near Taub's, the right from its waves. No reason why is given.
-/

set_option autoImplicit false

noncomputable section

namespace RH.LightTravel

open Set MeasureTheory

/-- **The sine transform of the averaged light of a pass is `π² tanh (πr)`**, the function that counts the waves of the table. -/
theorem mean_light_sine (σ r : ℝ) :
    ∫ Δ in Ioi (0 : ℝ), (∫⁻ w, ENNReal.ofReal (passLight (σ, Δ, w))).toReal * Real.sin (r * Δ) =
      Real.pi ^ 2 * Real.tanh (Real.pi * r) := by
  have h := RH.GravityLaw.ClassicalLimit.KA.2 r
  have e : ∀ Δ ∈ Ioi (0 : ℝ), (∫⁻ w, ENNReal.ofReal (passLight (σ, Δ, w))).toReal * Real.sin (r * Δ) =
      Real.pi * (1 / Real.sinh (Δ / 2) * Real.sin (r * Δ)) := fun Δ hΔ => by
    have hΔ0 : 0 < Δ := hΔ
    have hS := gapS_pos hΔ0.ne'
    rw [uncut_integral hΔ0.ne' σ, ENNReal.toReal_ofReal (by positivity), gapS, abs_of_pos hΔ0]
    ring
  rw [setIntegral_congr_fun measurableSet_Ioi e, integral_const_mul, h]
  ring

end RH.LightTravel

end
