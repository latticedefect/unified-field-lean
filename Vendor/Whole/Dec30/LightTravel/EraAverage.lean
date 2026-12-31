import Vendor.Whole.Nov22.HeckeTouch.HawkingRungs
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# The light of one era, averaged over the directions of approach, is `π / sinh |b₀ − b₁|`

Tom, 2026-12-30: "pi would be triangles around a circle", "euleur", "Put the averaged era formula in Lean and join it to the tree's Gamma theorem".

An era starts with two nearly equal sides `e^p`, `e^q`, the third side shrinking at the rate `c`, and a difference `w` of the velocities of the
first two: the direction in which the universe comes in. With the third wall absent the constraint `gapE_eq` fixes the sum `A` of the two
velocities, `A (½ A + 2c) = ½ w² + ½ (e^(2p) − e^(2q))²`, and light covers the angle `e^(p + q)/A` along the third axis (`EraLimit.lean`: this is
the light of vacuum universes, in the limit of a far third wall).

* `eraSum`, **`eraSum_spec`**, `eraSum_unique`: the sum `A`. `eraLight`: the angle.
* `average_bounds`: the average over `|w| ≤ W` between two arctangents.
* **`era_average`**: as the era gets deeper, `p, q → −∞` with `p − q = x` fixed, `(1/2c) ∫_{−W}^{W} eraLight dw → π / sinh |x|`, for every `W > 0`.
* **`pi_div_sinh_eq_gamma`**: that number is `y |Γ(iy)|²`, `y = |x|/π`, by the tree's `RH.HawkingRungs.gamma_planck`, Euler's reflection formula at
  an imaginary argument. **`era_average_gamma`**: the two together. `pi_div_sinh_eq_planck`: it is `2π e^{|x|}/(e^{2|x|} − 1)`, Planck's factor at
  `2|x|`, the logarithm of the ratio of the squares of the two sides, times `2π e^{|x|}`.

**Triviality check.** The average is the integral of a Lorentzian once the constraint is solved; the content is that the exact angle, which is
not a Lorentzian, has this limit, and that the width `|e^(2p) − e^(2q)|` over the height `e^(p + q)` is `2 sinh |p − q|`. The equality with the
Gamma value is an equality of functions: no radiation of the universe is claimed.

What was put in: the directions are weighed evenly in the difference `w` of the two velocities. What is not here: the average of the light of
universes with a third wall. `EraLimit.lean` gives their light for each direction `w` by itself, and the average is taken of that limit; that the
limit and the average may be exchanged is not proved.
-/

set_option autoImplicit false

noncomputable section

namespace RH.LightTravel

open Real (exp arctan sinh)
open Filter Set MeasureTheory
open scoped Topology

/-! ## 1. The sum of the two velocities -/

/-- The positive solution `A` of `A (½ A + 2c) = ½ w² + ½ D²`. -/
def eraSum (D c w : ℝ) : ℝ := √(4 * c ^ 2 + w ^ 2 + D ^ 2) - 2 * c

/-- The angle light covers in an era: the rate `e^(p + q)` over the sum of the two velocities. -/
def eraLight (p q c w : ℝ) : ℝ := exp (p + q) / eraSum (exp (2 * p) - exp (2 * q)) c w

theorem eraSum_spec (D c w : ℝ) :
    eraSum D c w * (1 / 2 * eraSum D c w + 2 * c) = 1 / 2 * w ^ 2 + 1 / 2 * D ^ 2 := by
  have hs : √(4 * c ^ 2 + w ^ 2 + D ^ 2) ^ 2 = 4 * c ^ 2 + w ^ 2 + D ^ 2 := Real.sq_sqrt (by positivity)
  unfold eraSum
  linear_combination (1 / 2) * hs

theorem eraSum_unique {D c w A : ℝ} (hA : -(2 * c) < A) (h : A * (1 / 2 * A + 2 * c) = 1 / 2 * w ^ 2 + 1 / 2 * D ^ 2) :
    A = eraSum D c w := by
  have e : 4 * c ^ 2 + w ^ 2 + D ^ 2 = (A + 2 * c) ^ 2 := by linear_combination (-2) * h
  rw [eraSum, e, Real.sqrt_sq (by linarith)]
  ring

theorem eraSum_pos {D c w : ℝ} (hc : 0 ≤ c) (hD : D ≠ 0) : 0 < eraSum D c w := by
  have h1 : 0 < D ^ 2 := by positivity
  have h2 : 2 * c < √(4 * c ^ 2 + w ^ 2 + D ^ 2) :=
    (Real.lt_sqrt (by linarith)).2 (by nlinarith [sq_nonneg w])
  unfold eraSum
  linarith

theorem eraSum_abs (D c w : ℝ) : eraSum |D| c w = eraSum D c w := by rw [eraSum, eraSum, sq_abs]

theorem continuous_eraSum (D c : ℝ) : Continuous (eraSum D c) := by unfold eraSum; fun_prop

theorem continuous_inv_eraSum {D c : ℝ} (hc : 0 ≤ c) (hD : D ≠ 0) : Continuous fun w => 1 / eraSum D c w :=
  continuous_const.div (continuous_eraSum D c) fun _ => (eraSum_pos hc hD).ne'

/-- Above and below, `1/A` is a Lorentzian up to a small part. -/
theorem inv_eraSum_bounds {D c w η : ℝ} (hc : 0 ≤ c) (hD : D ≠ 0) (hη : 0 < η) :
    4 * c * (1 / (w ^ 2 + D ^ 2)) ≤ 1 / eraSum D c w ∧
      1 / eraSum D c w ≤ (4 * c + η / 2) * (1 / (w ^ 2 + D ^ 2)) + 1 / (2 * η) := by
  have hr : 0 < w ^ 2 + D ^ 2 := by positivity
  have hA := eraSum_pos (w := w) hc hD
  have hs : √(4 * c ^ 2 + w ^ 2 + D ^ 2) ^ 2 = 4 * c ^ 2 + w ^ 2 + D ^ 2 := Real.sq_sqrt (by positivity)
  set s := √(4 * c ^ 2 + w ^ 2 + D ^ 2) with hsdef
  have hAs : eraSum D c w = s - 2 * c := rfl
  rw [hAs] at hA ⊢
  have hinv : 1 / (s - 2 * c) = (s + 2 * c) * (1 / (w ^ 2 + D ^ 2)) := by
    rw [mul_one_div, div_eq_div_iff hA.ne' hr.ne']
    linear_combination -hs
  have hu : 0 < 1 / (w ^ 2 + D ^ 2) := by positivity
  rw [hinv]
  refine ⟨mul_le_mul_of_nonneg_right (by linarith) hu.le, ?_⟩
  set R := w ^ 2 + D ^ 2 with hR
  have h1 : s ≤ 2 * c + (η / 2 + R / (2 * η)) := by
    refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
    have h2 : (η / 2 + R / (2 * η)) ^ 2 - R = (η / 2 - R / (2 * η)) ^ 2 := by field_simp; ring
    have h3 : 0 ≤ c * (η / 2 + R / (2 * η)) := by positivity
    nlinarith [sq_nonneg (η / 2 - R / (2 * η))]
  have h4 : (s + 2 * c) * (1 / R) ≤ (4 * c + η / 2 + R / (2 * η)) * (1 / R) :=
    mul_le_mul_of_nonneg_right (by linarith) hu.le
  refine h4.trans (le_of_eq ?_)
  field_simp

/-! ## 2. The average -/

theorem integral_lorentz {D : ℝ} (hD : 0 < D) (W : ℝ) :
    ∫ w in (-W)..W, 1 / (w ^ 2 + D ^ 2) = 2 / D * arctan (W / D) := by
  have hd : ∀ w ∈ uIcc (-W) W, HasDerivAt (fun w => 1 / D * arctan (w / D)) (1 / (w ^ 2 + D ^ 2)) w := fun w _ => by
    have h1 := (((hasDerivAt_id' w).div_const D).arctan).const_mul (1 / D)
    refine h1.congr_deriv ?_
    field_simp
    ring
  have hc : Continuous fun w : ℝ => 1 / (w ^ 2 + D ^ 2) :=
    continuous_const.div (by fun_prop) fun w => by positivity
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hc.intervalIntegrable _ _), neg_div, Real.arctan_neg]
  ring

theorem average_bounds {D c W η : ℝ} (hc : 0 ≤ c) (hD : 0 < D) (hW : 0 < W) (hη : 0 < η) :
    4 * c * (2 / D * arctan (W / D)) ≤ ∫ w in (-W)..W, 1 / eraSum D c w ∧
      ∫ w in (-W)..W, 1 / eraSum D c w ≤ (4 * c + η / 2) * (2 / D * arctan (W / D)) + W / η := by
  have hle : -W ≤ W := by linarith
  have i0 : IntervalIntegrable (fun w => 1 / eraSum D c w) volume (-W) W := (continuous_inv_eraSum hc hD.ne').intervalIntegrable _ _
  have hcont : Continuous fun w : ℝ => 1 / (w ^ 2 + D ^ 2) := continuous_const.div (by fun_prop) fun w => by positivity
  have i1 : ∀ k : ℝ, IntervalIntegrable (fun w : ℝ => k * (1 / (w ^ 2 + D ^ 2))) volume (-W) W := fun k =>
    (hcont.const_mul k).intervalIntegrable _ _
  constructor
  · rw [← integral_lorentz hD W, ← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_mono_on hle (i1 _) i0 fun w _ => (inv_eraSum_bounds hc hD.ne' hη).1
  · have h1 := intervalIntegral.integral_mono_on hle i0 ((i1 (4 * c + η / 2)).add (intervalIntegrable_const (c := 1 / (2 * η))))
      fun w _ => (inv_eraSum_bounds (w := w) hc hD.ne' hη).2
    refine h1.trans (le_of_eq ?_)
    rw [intervalIntegral.integral_add (i1 _) intervalIntegrable_const, intervalIntegral.integral_const_mul, integral_lorentz hD W,
      intervalIntegral.integral_const, smul_eq_mul]
    field_simp
    ring

/-- The average of `1/A` over the directions, times the width, tends to `4πc` as the width tends to `0`. -/
theorem width_average {c W : ℝ} (hc : 0 ≤ c) (hW : 0 < W) :
    Tendsto (fun d => d * ∫ w in (-W)..W, 1 / eraSum d c w) (𝓝[>] 0) (𝓝 (4 * Real.pi * c)) := by
  have hat : Tendsto (fun d : ℝ => arctan (W / d)) (𝓝[>] 0) (𝓝 (Real.pi / 2)) := by
    have h1 : Tendsto (fun d : ℝ => W / d) (𝓝[>] 0) atTop := by
      simpa [div_eq_mul_inv] using tendsto_inv_nhdsGT_zero.const_mul_atTop hW
    exact (Real.tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds).comp h1
  have hsq : Tendsto (fun d : ℝ => √d) (𝓝[>] 0) (𝓝 0) := by
    have := (Real.continuous_sqrt.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
    rwa [Real.sqrt_zero] at this
  have lo : Tendsto (fun d : ℝ => 8 * c * arctan (W / d)) (𝓝[>] 0) (𝓝 (4 * Real.pi * c)) := by
    have := hat.const_mul (8 * c)
    rwa [show 8 * c * (Real.pi / 2) = 4 * Real.pi * c by ring] at this
  have hi : Tendsto (fun d : ℝ => (4 * c + √d / 2) * (2 * arctan (W / d)) + W * √d) (𝓝[>] 0) (𝓝 (4 * Real.pi * c)) := by
    have := ((tendsto_const_nhds (x := 4 * c)).add (hsq.div_const 2)).mul (hat.const_mul 2) |>.add (hsq.const_mul W)
    rwa [show (4 * c + 0 / 2) * (2 * (Real.pi / 2)) + W * 0 = 4 * Real.pi * c by ring] at this
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' lo hi ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with d hd
    have hd : 0 < d := hd
    have h1 := mul_le_mul_of_nonneg_left (average_bounds (η := 1) hc hd hW one_pos).1 hd.le
    refine le_trans (le_of_eq ?_) h1
    field_simp
    ring
  · filter_upwards [self_mem_nhdsWithin] with d hd
    have hd : 0 < d := hd
    have hs : 0 < √d := Real.sqrt_pos.2 hd
    have h1 := mul_le_mul_of_nonneg_left (average_bounds (η := √d) hc hd hW hs).2 hd.le
    refine h1.trans (le_of_eq ?_)
    have h2 : d * (W / √d) = W * √d := by
      rw [mul_div_assoc', div_eq_iff hs.ne']
      linear_combination (-W) * Real.mul_self_sqrt hd.le
    rw [mul_add, h2]
    field_simp

/-- **The light of one era, averaged over the directions of approach.** With the logarithms `p, q` of the two sides at the fixed distance `x ≠ 0`
and both tending to `−∞`, `(1/2c) ∫_{−W}^{W} eraLight dw` tends to `π / sinh |x|`, for every range `W > 0` of directions. -/
theorem era_average {x c W : ℝ} (hx : x ≠ 0) (hc : 0 < c) (hW : 0 < W) :
    Tendsto (fun L => 1 / (2 * c) * ∫ w in (-W)..W, eraLight (-L + x / 2) (-L - x / 2) c w) atTop (𝓝 (Real.pi / sinh |x|)) := by
  have hk : 0 < sinh |x| := Real.sinh_pos_iff.2 (abs_pos.2 hx)
  set k := sinh |x| with hkdef
  have hd : Tendsto (fun L : ℝ => 2 * k * exp (-(2 * L))) atTop (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall fun L => mem_Ioi.2 (by positivity)⟩
    have h1 : Tendsto (fun L : ℝ => -(2 * L)) atTop atBot :=
      tendsto_neg_atTop_atBot.comp (tendsto_id.const_mul_atTop (by norm_num : (0 : ℝ) < 2))
    have := (Real.tendsto_exp_atBot.comp h1).const_mul (2 * k)
    rwa [mul_zero] at this
  have h2 := ((width_average hc.le hW).comp hd).const_mul (1 / (2 * c) * (1 / (2 * k)))
  rw [show 1 / (2 * c) * (1 / (2 * k)) * (4 * Real.pi * c) = Real.pi / k by field_simp; ring] at h2
  refine h2.congr fun L => ?_
  have e1 : |exp (2 * (-L + x / 2)) - exp (2 * (-L - x / 2))| = 2 * k * exp (-(2 * L)) := by
    have : exp (2 * (-L + x / 2)) - exp (2 * (-L - x / 2)) = 2 * sinh x * exp (-(2 * L)) := by
      rw [show 2 * (-L + x / 2) = x + -(2 * L) by ring, show 2 * (-L - x / 2) = -x + -(2 * L) by ring, Real.exp_add, Real.exp_add,
        Real.sinh_eq]
      ring
    rw [this, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _), abs_two, hkdef, Real.abs_sinh]
  have e2 : ∀ w, eraLight (-L + x / 2) (-L - x / 2) c w = exp (-(2 * L)) * (1 / eraSum (2 * k * exp (-(2 * L))) c w) := fun w => by
    rw [eraLight, ← e1, eraSum_abs, show -L + x / 2 + (-L - x / 2) = -(2 * L) by ring]; ring
  simp only [Function.comp, e2, intervalIntegral.integral_const_mul]
  field_simp

/-! ## 3. Euler's Gamma function at an imaginary number -/

/-- **`π / sinh |x| = y |Γ(iy)|²`, `y = |x|/π`**: Euler's reflection formula at an imaginary argument, from the tree's `gamma_planck`. -/
theorem pi_div_sinh_eq_gamma {x : ℝ} (hx : x ≠ 0) :
    Real.pi / sinh |x| = |x| / Real.pi * ‖Complex.Gamma (((|x| / Real.pi : ℝ) : ℂ) * Complex.I)‖ ^ 2 := by
  have hx' : 0 < |x| := abs_pos.2 hx
  have hy : 0 < |x| / Real.pi := by positivity
  have hk : 0 < sinh |x| := Real.sinh_pos_iff.2 hx'
  rw [RH.HawkingRungs.gamma_planck hy, show Real.pi * (|x| / Real.pi) = |x| by field_simp]
  field_simp

/-- The same number is `2π e^{|x|}` times Planck's factor `1/(e^{2|x|} − 1)`. -/
theorem pi_div_sinh_eq_planck {x : ℝ} (hx : x ≠ 0) :
    Real.pi / sinh |x| = 2 * Real.pi * exp |x| * (1 / (exp (2 * |x|) - 1)) := by
  have hx' : 0 < |x| := abs_pos.2 hx
  have h1 : 1 < exp |x| := Real.one_lt_exp_iff.2 hx'
  have e2 : exp (2 * |x|) = exp |x| ^ 2 := by rw [← Real.exp_nat_mul]; norm_num
  have h3 : exp |x| ^ 2 - 1 ≠ 0 := by nlinarith
  have e4 : sinh |x| = (exp |x| ^ 2 - 1) / (2 * exp |x|) := by
    rw [Real.sinh_eq, Real.exp_neg]; field_simp
  rw [e4, e2]
  field_simp

/-- **The light of one era, averaged over the directions of approach, is `y |Γ(iy)|²`**, `πy = |x|` the distance of the logarithms of the two
sides. -/
theorem era_average_gamma {x c W : ℝ} (hx : x ≠ 0) (hc : 0 < c) (hW : 0 < W) :
    Tendsto (fun L => 1 / (2 * c) * ∫ w in (-W)..W, eraLight (-L + x / 2) (-L - x / 2) c w) atTop
      (𝓝 (|x| / Real.pi * ‖Complex.Gamma (((|x| / Real.pi : ℝ) : ℂ) * Complex.I)‖ ^ 2)) := by
  rw [← pi_div_sinh_eq_gamma hx]
  exact era_average hx hc hW

end RH.LightTravel

end
