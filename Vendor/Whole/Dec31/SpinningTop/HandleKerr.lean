import Vendor.Whole.Dec31.SpinningTop.HandleGap
import Vendor.Whole.Nov21.KerrDoubling.KerrDoubling

/-!
# The handle is the Kerr hole of the prime

Tom, 2026-12-31: "okay forget ym for the moment we're deep in number theory.. gravity here", "Yes, prove it".

The tree reads the Euler term of a prime `ℓ` as the Kerr hole of mass `M = (ℓ + 1)/4` and spin `a = √ℓ/2`, with horizons `r₊ = ℓ/2`, `r₋ = ½` (`RH.Bootstrap.Kerr.rung_horizons`), in the ratio `ℓ`
(`RH.KerrDoubling.rung_horizon_ratio`), and with the Euler term's Poisson denominator `M − a cos θ` (`RH.Bootstrap.Kerr.euler_term_kerr`).

* **`handle_is_kerr`**: at an odd prime `ℓ` where a whole top is on the level of no axis:
  - the handle's pair `(1, ℓ)` is the hole's two horizons up to the factor `½`: `r₊ = ℓ/2`, `r₋ = ½`, `r₊/r₋ = ℓ`;
  - the flip's rapidity `½ log ℓ` is `½ log(r₊/r₋)`, the `y` of `RH.LightTravel.omega_div_kappa`, where `Ω/κ = 1/sinh y` at both horizons;
  - the moving body's trace is `2√ℓ cos θ`, and its gap to the handle is `4(M − a cos θ)`, four times the Poisson denominator at the body's angle;
  - that gap is at least `4(M − a) = (√ℓ − 1)²`, four times the hole's mass above extremality, which is positive.

**What it teaches.** The racket at a prime is one Kerr hole. The handle is its horizons and the flip is the boost between them. The moving body is a direction `θ` on the hole with no horizon of its own (its pair `α, ᾱ` is complex). The
distance from the body to the handle is never below the hole's distance from extremality.

**Not here.** That a body's angle `θ` is a polar angle of the hole's geometry; it is the angle in the Euler term's Poisson kernel.
-/

set_option autoImplicit false
set_option linter.unusedVariables false

noncomputable section

namespace RH.SpinningTop

open Polynomial ComplexConjugate Real
open RH.BoostRotation (rapidity)
open RH.KerrComplexTime (rp rm)

/-- **The handle is the Kerr hole of the prime.** -/
theorem handle_is_kerr {a b c x y z : ℤ} {ℓ : ℕ} [hℓ : Fact ℓ.Prime] (hℓ2 : ℓ ≠ 2)
    (hfree : ¬ (ℓ : ℤ) ∣ legA a b c x y z * legB a b c x y z * (legA a b c x y z + legB a b c x y z)) :
    rp (((ℓ : ℝ) + 1) / 4) (√(ℓ : ℝ) / 2) = (ℓ : ℝ) / 2 ∧ rm (((ℓ : ℝ) + 1) / 4) (√(ℓ : ℝ) / 2) = 1 / 2 ∧
      rp (((ℓ : ℝ) + 1) / 4) (√(ℓ : ℝ) / 2) / rm (((ℓ : ℝ) + 1) / 4) (√(ℓ : ℝ) / 2) = ℓ ∧
      rapidity ℓ = Real.log (rp (((ℓ : ℝ) + 1) / 4) (√(ℓ : ℝ) / 2) / rm (((ℓ : ℝ) + 1) / 4) (√(ℓ : ℝ) / 2)) / 2 ∧
      ∃ (α : ℂ) (θ : ℝ), ‖α‖ = √(ℓ : ℝ) ∧
        (∀ T : ℂ, (factor (topQ a b c x y z) ℓ).eval₂ (Int.castRingHom ℂ) T = (1 - α * T) * (1 - conj α * T)) ∧
        2 * α.re = 2 * √(ℓ : ℝ) * cos θ ∧
        ((ℓ : ℝ) + 1) - 2 * α.re = 4 * (((ℓ : ℝ) + 1) / 4 - √(ℓ : ℝ) / 2 * cos θ) ∧
        4 * (((ℓ : ℝ) + 1) / 4 - √(ℓ : ℝ) / 2) ≤ ((ℓ : ℝ) + 1) - 2 * α.re ∧
        4 * (((ℓ : ℝ) + 1) / 4 - √(ℓ : ℝ) / 2) = (√(ℓ : ℝ) - 1) ^ 2 ∧
        0 < ((ℓ : ℝ) + 1) / 4 - √(ℓ : ℝ) / 2 := by
  have hp : (1 : ℝ) < ℓ := by exact_mod_cast hℓ.out.one_lt
  obtain ⟨hr1, hr2⟩ := RH.Bootstrap.Kerr.rung_horizons hp
  have hratio := RH.KerrDoubling.rung_horizon_ratio hp
  obtain ⟨α, hα, hf, -, ⟨θ, hθ, -⟩, -, -, hge, hpos⟩ := handle_gap hℓ2 hfree
  have hs : √(ℓ : ℝ) ^ 2 = ℓ := Real.sq_sqrt (by linarith)
  have hfloor : 4 * (((ℓ : ℝ) + 1) / 4 - √(ℓ : ℝ) / 2) = (√(ℓ : ℝ) - 1) ^ 2 := by linear_combination -hs
  refine ⟨hr1, hr2, hratio, by rw [hratio]; rfl, α, θ, hα, hf, hθ, by rw [hθ]; ring, by rw [hfloor]; exact hge, hfloor, ?_⟩
  have h1 : √(ℓ : ℝ) ≠ 1 := fun e => by rw [e, one_pow] at hs; linarith
  have : 0 < (√(ℓ : ℝ) - 1) ^ 2 := by positivity
  linarith
end RH.SpinningTop
