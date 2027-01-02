import Vendor.Whole.Jan02.NightLight.CurveBody
import Vendor.Whole.Dec13.BoostRotation.BoostRotation

/-!
# The angle of a wave is a speed below light's, and the constant wave has a rapidity in place of an angle

Tom's §5.3.6c, "The velocity angle IS the Hashimoto phase": `E² = (pc)² + (mc²)²` is `sin² + cos² = 1`, with `cos θ = λ/(2√q)`.

**What the tree had**, used by name. A wave under Ramanujan's bound is a rotation, `λ = 2√q cos θ`, and the constant wave `λ = q + 1` is a boost at the rapidity `½ log q` (`RH.BoostRotation.angle_of_ramanujan`, `vacuum_eq`, `gap_eq`, `tanh_rapidity`). A curve over `𝔽_p` is a displacement with the interval `4p − a²` (`RH.NightLight.CurveBody.curve_body`).

* **`curve_shares`**: for a curve, `cos²θ = a²/4p` and `sin²θ = interval/4p`: the energy squared is `4p`, the momentum `a` and the mass squared `4p − a²`. **`curve_speed`**: the speed `v = a/(2√p)` is below light's, strictly, and the time of the curve runs slower by `√(1 − v²) = √(interval/4p)`.
* **`wave_speed`**: for a wave of a network, `v = λ/(2√q)` is at most the speed of light if and only if `|λ| ≤ 2√q`, Ramanujan's bound; **`edge`**: it is the speed of light just at the edge `λ² = 4q`, at the angles `0` and `π`.
* **`constant_wave`**: the constant wave has `λ/(2√q) = cosh(½ log q)`, above `1`. It is on no circle and has no angle; it has the rapidity `½ log q`, a boost with the speed `(q − 1)/(q + 1)`. **`one_formula`**: both are `λ = 2√q cos ϑ`, with `ϑ` real for a wave of the circle and `ϑ = i ½ log q` for the constant wave.

**What it teaches.** The bound of Ramanujan and the bound of light's speed are one inequality. A curve with `a = 0` is at rest; one with `a²` near `4p` is near the speed of light and has little mass.

**Tom's two angles.** The text puts the photon at `θ = 0` on the circle and, as massless, at the velocity angle `90°`. They cannot both be angles on the circle. What is massless on the circle is its edge, `θ = 0` or `π`, where `sin²θ`, the share of the mass, is zero; so `θ` there is counted from light, and the velocity angle is `90° − θ`. The constant wave is past the edge: its number is a boost.
And the share of the mass is `sin²θ`, as in his sentence that the displacement from the photon is the rest mass; his table has `cos²θ` in the column for the mass, which in the crystal is the share of the momentum.
That `λ = 3` is light's rate of flips (`RH.NightLight.FlipRate`) is another statement and is not touched.

**Triviality check.** `curve_shares` is `curve_body` divided by `4p`; the rest is `cos² + sin² = 1` and `cosh > 1`. Hasse's bound is what makes `v` a speed.

**What it is not.** The speed is one in the crystal's interval, not of a thing that moves in our space.
-/

set_option autoImplicit false

noncomputable section

namespace RH.NightLight.CurveSpeed

open RH.NightLight.CurveBody RH.BoostRotation RH.ColourStack

section Curve

variable {p : ℕ} [hp : Fact p.Prime] (W : WeierstrassCurve (ZMod p)) [W.IsElliptic]

/-- The speed of a curve. -/
def speed : ℝ := (W.traceOfFrobenius : ℝ) / (2 * √(p : ℝ))

theorem speed_sq : speed W ^ 2 = (W.traceOfFrobenius : ℝ) ^ 2 / (4 * p) := by
  rw [speed, div_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg p)]; norm_num

/-- **The mass's share of the energy squared is the interval over `4p`.** -/
theorem curve_shares : 1 - speed W ^ 2 = ((interval (curveVec W) : ℤ) : ℝ) / (4 * p) ∧
    (4 * p : ℝ) = (W.traceOfFrobenius : ℝ) ^ 2 + ((interval (curveVec W) : ℤ) : ℝ) := by
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.out.pos
  have h : ((interval (curveVec W) : ℤ) : ℝ) = 4 * p - (W.traceOfFrobenius : ℝ) ^ 2 := by rw [(curve_body W).1]; push_cast; ring
  rw [speed_sq, h]
  constructor
  · field_simp
  · ring

/-- **A curve is slower than light**, and its clock runs at the rate `√(interval/4p)`. -/
theorem curve_speed : |speed W| < 1 ∧ √(1 - speed W ^ 2) = √(((interval (curveVec W) : ℤ) : ℝ) / (4 * p)) ∧ 0 < √(1 - speed W ^ 2) := by
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.out.pos
  have hi : (0 : ℝ) < ((interval (curveVec W) : ℤ) : ℝ) := by exact_mod_cast (curve_body W).2
  have h := (curve_shares W).1
  have h1 : 0 < 1 - speed W ^ 2 := by rw [h]; positivity
  exact ⟨by rw [← sq_lt_one_iff_abs_lt_one]; linarith, by rw [h], Real.sqrt_pos.2 h1⟩

end Curve

/-- **Ramanujan's bound is the bound by light's speed**, and then the speed is the cosine of an angle. -/
theorem wave_speed {q lam : ℝ} (hq : 0 < q) : (|lam / (2 * √q)| ≤ 1 ↔ |lam| ≤ 2 * √q) ∧ (|lam| ≤ 2 * √q → ∃ θ : ℝ, lam / (2 * √q) = Real.cos θ) := by
  have h : 0 < 2 * √q := by have := Real.sqrt_pos.2 hq; positivity
  refine ⟨by rw [abs_div, abs_of_pos h, div_le_one h], fun hR => ?_⟩
  obtain ⟨θ, hθ⟩ := angle_of_ramanujan hq hR
  exact ⟨θ, by rw [hθ, mul_div_cancel_left₀ _ h.ne']⟩

/-- **The speed of light is the edge.** -/
theorem edge {q lam : ℝ} (hq : 0 < q) : (lam / (2 * √q)) ^ 2 = 1 ↔ lam ^ 2 = 4 * q := by
  rw [div_pow, mul_pow, Real.sq_sqrt hq.le, div_eq_one_iff_eq (by positivity)]; norm_num

/-- **The constant wave has a rapidity**: its number is `cosh(½ log q) > 1`, no cosine of an angle; the boost has the speed `(q − 1)/(q + 1)`. -/
theorem constant_wave {q : ℝ} (hq : 0 < q) (h1 : q ≠ 1) :
    (q + 1) / (2 * √q) = Real.cosh (Real.log q / 2) ∧ 1 < (q + 1) / (2 * √q) ∧ (∀ θ : ℝ, q + 1 ≠ 2 * √q * Real.cos θ) ∧ Real.tanh (Real.log q / 2) = (q - 1) / (q + 1) := by
  have h := one_lt_cosh_rapidity hq h1
  have e : (q + 1) / (2 * √q) = Real.cosh (Real.log q / 2) := (cosh_rapidity hq).symm
  refine ⟨e, by rw [e]; exact h, fun θ hθ => ?_, tanh_rapidity hq⟩
  have hs : 0 < 2 * √q := by have := Real.sqrt_pos.2 hq; positivity
  have h2 : (q + 1) / (2 * √q) = Real.cos θ := by rw [hθ, mul_div_cancel_left₀ _ hs.ne']
  have h3 : 1 < Real.cosh (Real.log q / 2) := h
  rw [← e, h2] at h3
  exact absurd (Real.cos_le_one θ) (not_le.2 h3)

/-- **One formula for both**: the constant wave is at the angle `i ½ log q`. -/
theorem one_formula {q : ℝ} (hq : 0 < q) : ((q + 1 : ℝ) : ℂ) = ((2 * √q : ℝ) : ℂ) * Complex.cos (((Real.log q / 2 : ℝ) : ℂ) * Complex.I) := by
  rw [Complex.cos_mul_I, ← Complex.ofReal_cosh, ← Complex.ofReal_mul]
  exact congrArg _ (vacuum_eq hq)

end RH.NightLight.CurveSpeed

#print axioms RH.NightLight.CurveSpeed.curve_shares
#print axioms RH.NightLight.CurveSpeed.curve_speed
#print axioms RH.NightLight.CurveSpeed.wave_speed
#print axioms RH.NightLight.CurveSpeed.edge
#print axioms RH.NightLight.CurveSpeed.constant_wave
#print axioms RH.NightLight.CurveSpeed.one_formula
