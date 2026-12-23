import Vendor.Whole.Dec22.HartnollAdelic.GaussMeasure
import Vendor.Whole.Dec22.HartnollAdelic.WaveCoeff
import Vendor.Whole.Nov16.TouchStep
import Vendor.Whole.Dec14.ProofStitch.ProofStitch

/-!
# The bounce map's strip on the touch

`RH.TouchStep.touch D = ½ log(D − 1)` is the imaginary polar angle at which the two ergosurfaces of rung `D`'s Kerr hole meet,
and `RH.ErgoBand` reads the critical strip at a prime `q` as the band of angles `(σ − ½) log q` inside it. Here the same
reading at every real norm `N > 1`, the norm of a closed geodesic, and the points of the bounce map on it.

* `touch_sq_add_one`: for `μ > 1`, `touch (μ² + 1) = log μ`.
* `cycle_trace_touch`: the trace `a + 2` of a periodic universe's cycle matrix (`cycleMatrix`, `bkl_cycle`) is
  `2 cosh(touch(μ² + 1))`, `μ = x + 1` its multiplier.
* `stripAngle N σ = (σ − ½) log N`.
  - `stripAngle_eq_imAngle`: at a natural `q` it is `RH.ErgoBand`'s angle.
  - `strip_iff_inside_touch_real`: `0 < σ < 1` exactly when `|stripAngle N σ| < touch (N + 1)`.
  - `stripAngle_eq_zero_iff`, `stripAngle_one`, `stripAngle_quarter`: `σ = ½` is angle `0`, `σ = 1` the touch, and `σ = ¼` minus
    half the touch.
* `bounce_strip`: at every `N > 1`,
  - the Gauss density's point `s = 1` (`mayer_one_gauss`) is at the touch;
  - every odd Hecke wave (`HeckeWave.half`) is at angle `0`;
  - every nontrivial zero `ρ` of `ζ` gives `s = ρ/2`, the poles of the table's scattering, at minus half the touch
    (`RH.ProofStitch.riemannHypothesis_openai`).

Why it is here: it joins the bounce map of Hartnoll–Zhiboedov's interior (`bkl`, `mayer`) and Hartnoll–Yang's waves to the
touch of `RH.TouchStep` and the ergoregion of `RH.ErgoBand`, with the proved Riemann hypothesis. No route uses it.
-/

set_option autoImplicit false

namespace RH.BilliardBound

open RH.TouchStep

/-- **The touch of rung `μ² + 1` is `log μ`** for `μ > 1`. -/
theorem touch_sq_add_one {μ : ℝ} (hμ : 1 < μ) : touch (μ ^ 2 + 1) = Real.log μ := by
  rw [touch_eq (by nlinarith), add_sub_cancel_right, Real.log_pow]
  push_cast
  ring

/-- **A periodic universe is a photon at the touch**: for `x² = a x + a`, `a ≥ 1`, `x > 0`, the trace `a + 2` of the cycle
matrix is `2 cosh(touch((x + 1)² + 1))`. -/
theorem cycle_trace_touch {a : ℕ} {x : ℝ} (hx : 0 < x) (h : x ^ 2 = a * x + a) :
    (((cycleMatrix a).trace : ℤ) : ℝ) = 2 * Real.cosh (touch ((x + 1) ^ 2 + 1)) := by
  have hμ : 1 < x + 1 := by linarith
  have hμ0 : (0 : ℝ) < x + 1 := by linarith
  rw [cycleMatrix_trace, touch_sq_add_one hμ, Real.cosh_eq, Real.exp_neg, Real.exp_log hμ0]
  push_cast
  field_simp
  linear_combination -h

/-- The angle of the point `σ` at the norm `N`: `(σ − ½) log N`. -/
noncomputable def stripAngle (N σ : ℝ) : ℝ := (σ - 1 / 2) * Real.log N

/-- At a natural `q` it is `RH.ErgoBand`'s angle. -/
theorem stripAngle_eq_imAngle (q : ℕ) (σ : ℝ) : stripAngle q σ = RH.ErgoBand.imAngle q σ := rfl

theorem touch_add_one {N : ℝ} (hN : 1 < N) : touch (N + 1) = Real.log N / 2 := by
  rw [touch_eq (by linarith), add_sub_cancel_right]

/-- **The strip is the band inside the touch**, at every real norm `N > 1`. -/
theorem strip_iff_inside_touch_real {N : ℝ} (hN : 1 < N) (σ : ℝ) :
    (0 < σ ∧ σ < 1) ↔ |stripAngle N σ| < touch (N + 1) := by
  have hl : 0 < Real.log N := Real.log_pos hN
  rw [touch_add_one hN, stripAngle, abs_mul, abs_of_pos hl]
  have e : |σ - 1 / 2| * Real.log N < Real.log N / 2 ↔ |σ - 1 / 2| < 1 / 2 := by
    constructor <;> intro h <;> nlinarith
  rw [e, abs_lt]
  constructor <;> rintro ⟨h0, h1⟩ <;> constructor <;> linarith

/-- **The line is angle `0`.** -/
theorem stripAngle_eq_zero_iff {N : ℝ} (hN : 1 < N) (σ : ℝ) : stripAngle N σ = 0 ↔ σ = 1 / 2 := by
  have hl : Real.log N ≠ 0 := (Real.log_pos hN).ne'
  rw [stripAngle, mul_eq_zero, or_iff_left hl, sub_eq_zero]

/-- **`σ = 1` is the touch.** -/
theorem stripAngle_one {N : ℝ} (hN : 1 < N) : stripAngle N 1 = touch (N + 1) := by
  rw [touch_add_one hN, stripAngle]
  ring

/-- **`σ = ¼` is minus half the touch.** -/
theorem stripAngle_quarter {N : ℝ} (hN : 1 < N) : stripAngle N (1 / 4) = -(touch (N + 1) / 2) := by
  rw [touch_add_one hN, stripAngle]
  ring

/-- **The bounce map's points on the touch**, at every norm `N > 1`: the point `s = 1` of the Gauss density is at the touch;
every odd Hecke wave is at angle `0`; every nontrivial zero `ρ` of `ζ` puts `s = ρ/2` at minus half the touch. -/
theorem bounce_strip {N : ℝ} (hN : 1 < N) :
    (stripAngle N 1 = touch (N + 1) ∧
      ∀ z : ℂ, 0 ≤ z.re → mayer 1 (fun w => 1 / (1 + w)) z = 1 / (1 + z)) ∧
    (∀ (ψ : ℂ → ℂ) (s : ℂ) (lam : ℕ → ℂ), HeckeWave ψ s lam → stripAngle N s.re = 0) ∧
    (∀ ρ : ℂ, riemannZeta ρ = 0 → (¬∃ n : ℕ, ρ = -2 * (n + 1)) → ρ ≠ 1 →
      stripAngle N (ρ / 2).re = -(touch (N + 1) / 2)) := by
  refine ⟨⟨stripAngle_one hN, fun z hz => mayer_one_gauss hz⟩, fun ψ s lam h => ?_, fun ρ h0 htriv h1 => ?_⟩
  · rw [stripAngle_eq_zero_iff hN]
    exact h.half
  · have hρ := RH.ProofStitch.riemannHypothesis_openai ρ h0 htriv h1
    have e : (ρ / 2).re = 1 / 4 := by
      rw [Complex.div_re]
      simp [hρ]
      norm_num
    rw [e, stripAngle_quarter hN]

end RH.BilliardBound
