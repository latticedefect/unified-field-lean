import Vendor.Whole.Dec29.SpinSlip.PhotonCount

/-!
# The running of `α` is fixed by the light a kick gives off and by one speed

**Status: speculative and exploratory** as far as `α` goes (Tom, 2026-12-29, on all the `α` work). The theorems are proved mathematics; the value of `α` at rest is put in. The loop that makes `α` run is taken here as the tree has it; it is proved from Dirac's matrices in `SeaRunning.lean`.

Tom, 2026-12-29: "you're get a hint from the running of alpha", "and likely a relativisitic component will pop up".

**What the tree had**, used here by name: `1/α` after a kick `η`, `invAlpha a η = a − (2/π) loop(η/2)` with the one-loop vacuum polarisation `loop` put in, its closed form and its line (`loop_eq`, `loop_linear`, `runs`); the momentum of a
kick (`RH.RunningElectron.kick`); the light given off, `bend η = η coth η − 1` (`given_eq`); the weak-field limits `cosh_ratio`, `sinh_ratio`, `sinh_third`. The running takes half the kick, the light the whole of it.

* **`half_frame`**: half the kick is the electron's rapidity in the frame where it only turns round: there it goes from `−η/2` to `η/2` and its energy does not change. `speed η = tanh(η/2)` is its speed there.
* `bend_speed`: in that speed the light given off is `(η/2)(v + 1/v) − 1`.
* **`running_from_light`**: `a − 1/α(η) = (1/π) [ ((bend η + 1)/(1 + v²) − 1)(1 − 1/(3v²)) + 1/9 ]`: the light given off and the speed `v` fix how far `1/α` has run. The mass, the value at rest and `α` are not in it.
* `ratio η`: the photons given off for each e-fold and unit of `α`, over how far `1/α` has run. **`ratio_soft`**: `10` as the kick goes to nothing. **`ratio_hard`**: `6` as the electron goes to the speed of light.

**What it teaches.** The running and the light given off are one function of the kick, read in two frames, and what stands between them is relativistic: the factor `1 + v²`. At low speed the light is ten times the running, near the speed of light six times. Both numbers are
pure: they do not see `α`, so the running is no more a source for its value than the chance of giving off light.

**Triviality check.** `bend_speed` is the double angle of the hyperbolic cotangent, and `running_from_light` is `loop_eq` with the rapidity taken out by it. The two limits are of one-loop functions put in; `10` is `(1/3)/(1/30)` and `6` is `1/∫ x(1 − x)`.
A caution on the physics: the coupling that runs with the kick is that of the light that delivers it. Soft light is given off with the strength at rest, so the running `α` is not put into `given` here.

What is not here: a reason for the value at rest; the muon's, the tau's and the quarks' loops.
-/

set_option autoImplicit false

noncomputable section

namespace RH.SpinSlip

open Real Set Filter Topology MeasureTheory RH.RunningElectron

/-! ## The frame where the electron only turns round -/

/-- The electron's speed in the frame where the kick only turns it round. -/
def speed (η : ℝ) : ℝ := tanh (η / 2)

/-- **Half the kick is the rapidity in the frame where the electron only turns round**: from `−η/2` to `η/2` its energy is the same and its momentum changes by `2m sinh(η/2)`, which is what light sees of the kick. -/
theorem half_frame (m η : ℝ) : m * cosh (η / 2) = m * cosh (-(η / 2)) ∧
    (m * sinh (η / 2) - m * sinh (-(η / 2))) ^ 2 = (2 * m * sinh ((η - 0) / 2)) ^ 2 ∧
    (m * sinh η - m * sinh 0) ^ 2 - (m * cosh η - m * cosh 0) ^ 2 = (m * sinh (η / 2) - m * sinh (-(η / 2))) ^ 2 := by
  have h : (m * sinh (η / 2) - m * sinh (-(η / 2))) ^ 2 = (2 * m * sinh ((η - 0) / 2)) ^ 2 := by rw [sinh_neg, sub_zero]; ring
  exact ⟨by rw [cosh_neg], h, by rw [h]; exact RH.RunningElectron.kick m 0 η⟩

theorem speed_mem {η : ℝ} (hη : 0 < η) : 0 < speed η ∧ speed η < 1 := by
  refine ⟨?_, tanh_lt_one _⟩
  rw [speed, tanh_eq_sinh_div_cosh]; exact div_pos (sinh_pos_iff.2 (by linarith)) (cosh_pos _)

/-- **The light given off, in that speed**: `(η/2)(v + 1/v) − 1`. -/
theorem bend_speed {η : ℝ} (hη : 0 < η) : bend η = η / 2 * (speed η + 1 / speed η) - 1 := by
  have hs := (sinh_pos_iff.2 (show 0 < η / 2 by linarith)).ne'
  have hc := (cosh_pos (η / 2)).ne'
  have h1 : sinh η = 2 * sinh (η / 2) * cosh (η / 2) := by rw [← sinh_two_mul]; congr 1; ring
  have h2 : cosh η = cosh (η / 2) ^ 2 + sinh (η / 2) ^ 2 := by rw [← cosh_two_mul]; congr 1; ring
  rw [bend, coth, speed, tanh_eq_sinh_div_cosh, h1, h2]
  field_simp; ring

/-- **The running, from the light given off and one speed.** -/
theorem running_from_light (a : ℝ) {η : ℝ} (hη : 0 < η) :
    a - invAlpha a η = 1 / π * (((bend η + 1) / (1 + speed η ^ 2) - 1) * (1 - 1 / (3 * speed η ^ 2)) + 1 / 9) := by
  have hv := (speed_mem hη).1
  have h1 : (bend η + 1) / (1 + speed η ^ 2) = η / 2 * coth (η / 2) := by
    have hs := (sinh_pos_iff.2 (show 0 < η / 2 by linarith)).ne'
    have hc := (cosh_pos (η / 2)).ne'
    have e : coth (η / 2) = 1 / speed η := by rw [coth, speed, tanh_eq_sinh_div_cosh, one_div_div]
    rw [bend_speed hη, e]
    have := hv.ne'
    field_simp; ring
  have h2 : 1 / (3 * speed η ^ 2) = coth (η / 2) ^ 2 / 3 := by
    rw [coth, speed, tanh_eq_sinh_div_cosh]
    have hs := (sinh_pos_iff.2 (show 0 < η / 2 by linarith)).ne'
    have hc := (cosh_pos (η / 2)).ne'
    field_simp
  rw [invAlpha, loop_eq (show 0 < η / 2 by linarith), h1, h2]
  have := pi_pos.ne'
  field_simp; ring

/-! ## Ten at rest, six at the speed of light -/

/-- The photons given off for each e-fold of frequency and unit of `α`, over how far `1/α` has run. -/
def ratio (a η : ℝ) : ℝ := (2 / π * bend η) / (a - invAlpha a η)

theorem ratio_eq (a η : ℝ) : ratio a η = bend η / loop (η / 2) := by
  have hp : 2 / π ≠ 0 := by positivity
  rw [ratio, invAlpha, sub_sub_cancel, mul_div_mul_left _ _ hp]

/-- It is the light given off, with any `α`, over `α` times the running. -/
theorem ratio_given {α : ℝ} (hα : α ≠ 0) (a : ℝ) {η : ℝ} (hη : 0 < η) : ratio a η = given α η / α / (a - invAlpha a η) := by
  rw [ratio, given_eq α hη]; congr 1; field_simp

theorem coth_top : Tendsto coth atTop (𝓝 1) := by
  have h1 : Tendsto (fun x : ℝ => exp (-(2 * x))) atTop (𝓝 0) := tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.const_mul_atTop two_pos)
  have h2 := (h1.const_add 1).div (h1.const_sub 1) (by norm_num)
  rw [add_zero, sub_zero, div_one] at h2
  refine h2.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with x hx
  have hs := (sinh_pos_iff.2 hx).ne'
  have he := (exp_pos x).ne'
  have e : exp (-(2 * x)) * exp x = exp (-x) := by rw [← exp_add]; congr 1; ring
  have e1 : (1 + exp (-(2 * x))) * exp x = 2 * cosh x := by rw [add_mul, e, cosh_eq]; ring
  have e2 : (1 - exp (-(2 * x))) * exp x = 2 * sinh x := by rw [sub_mul, e, sinh_eq]; ring
  show (1 + exp (-(2 * x))) / (1 - exp (-(2 * x))) = coth x
  rw [← mul_div_mul_right _ _ he, e1, e2, coth, mul_div_mul_left _ _ two_ne_zero]

/-- **For a hard kick the light given off is six times the running.** -/
theorem ratio_hard (a : ℝ) : Tendsto (ratio a) atTop (𝓝 6) := by
  have hi : Tendsto (fun x : ℝ => x⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero
  have h1 : Tendsto (fun η => bend η / η) atTop (𝓝 1) := by
    have h := coth_top.sub hi
    rw [sub_zero] at h
    refine h.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with x hx
    rw [bend]; field_simp
  have h2 : Tendsto (fun η => loop (η / 2) / η) atTop (𝓝 (1 / 6)) := by
    have h := ((loop_linear.comp (tendsto_id.atTop_div_const two_pos)).mul hi).add_const (1 / 6 : ℝ)
    rw [mul_zero, zero_add] at h
    refine h.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with x hx
    simp only [Function.comp, id]
    field_simp; ring
  have h := h1.div h2 (by norm_num)
  rw [show (1 : ℝ) / (1 / 6) = 6 by norm_num] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with x hx
  rw [Pi.div_apply, ratio_eq, div_div_div_cancel_right₀ hx.ne']

theorem bend_soft : Tendsto (fun η => bend η / η ^ 2) (𝓝[>] 0) (𝓝 (1 / 3)) := by
  have h := ((cosh_ratio 1).sub sinh_third).mul back_rest
  rw [show ((1 : ℝ) ^ 2 / 2 - 1 / 6) * 1 = 1 / 3 by norm_num] at h
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with x hx
  have hx : (0 : ℝ) < x := hx
  have hs := (sinh_pos_iff.2 hx).ne'
  rw [bend, back, coth, one_mul]; field_simp; ring

/-- The loop for a weak kick lies between two polynomials in `sinh² φ`. -/
theorem loop_between (φ : ℝ) : 2 / 15 * sinh φ ^ 2 - 2 / 35 * (sinh φ ^ 2) ^ 2 ≤ loop φ ∧ loop φ ≤ 2 / 15 * sinh φ ^ 2 := by
  set s := sinh φ ^ 2 with hs
  have h01 : (0 : ℝ) ≤ 1 := zero_le_one
  have hc : IntervalIntegrable (fun x : ℝ => x * (1 - x) * log (1 + 4 * (x * (1 - x)) * s)) volume 0 1 :=
    ((uIcc_of_le h01).symm ▸ loop_cont φ : ContinuousOn _ (uIcc (0 : ℝ) 1)).intervalIntegrable
  have i1 : ∫ x in (0 : ℝ)..1, x * (1 - x) * (4 * (x * (1 - x)) * s) = 2 / 15 * s := by
    have hd : ∀ x ∈ uIcc (0 : ℝ) 1, HasDerivAt (fun x : ℝ => 4 * s * (x ^ 3 / 3 - x ^ 4 / 2 + x ^ 5 / 5)) (x * (1 - x) * (4 * (x * (1 - x)) * s)) x := fun x _ => by
      refine ((((hasDerivAt_pow 3 x).div_const 3).sub ((hasDerivAt_pow 4 x).div_const 2)).add ((hasDerivAt_pow 5 x).div_const 5) |>.const_mul (4 * s)).congr_deriv ?_
      push_cast; ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (by apply Continuous.intervalIntegrable; fun_prop)]; ring
  have i2 : ∫ x in (0 : ℝ)..1, x * (1 - x) * (4 * (x * (1 - x)) * s - (4 * (x * (1 - x)) * s) ^ 2 / 2) = 2 / 15 * s - 2 / 35 * s ^ 2 := by
    have hd : ∀ x ∈ uIcc (0 : ℝ) 1, HasDerivAt (fun x : ℝ => 4 * s * (x ^ 3 / 3 - x ^ 4 / 2 + x ^ 5 / 5) - 8 * s ^ 2 * (x ^ 4 / 4 - 3 * x ^ 5 / 5 + x ^ 6 / 2 - x ^ 7 / 7))
        (x * (1 - x) * (4 * (x * (1 - x)) * s - (4 * (x * (1 - x)) * s) ^ 2 / 2)) x := fun x _ => by
      have h1 := (((hasDerivAt_pow 3 x).div_const 3).sub ((hasDerivAt_pow 4 x).div_const 2)).add ((hasDerivAt_pow 5 x).div_const 5) |>.const_mul (4 * s)
      have h2 := ((((hasDerivAt_pow 4 x).div_const 4).sub (((hasDerivAt_pow 5 x).const_mul 3).div_const 5)).add ((hasDerivAt_pow 6 x).div_const 2)).sub ((hasDerivAt_pow 7 x).div_const 7) |>.const_mul (8 * s ^ 2)
      refine (h1.sub h2).congr_deriv ?_
      push_cast; ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (by apply Continuous.intervalIntegrable; fun_prop)]; ring
  have hx0 : ∀ x ∈ Icc (0 : ℝ) 1, 0 ≤ x * (1 - x) := fun x hx => mul_nonneg hx.1 (by linarith [hx.2])
  have ht : ∀ x ∈ Icc (0 : ℝ) 1, 0 ≤ 4 * (x * (1 - x)) * s := fun x hx => by have := hx0 x hx; positivity
  constructor
  · rw [← i2]
    refine intervalIntegral.integral_mono_on h01 (by apply Continuous.intervalIntegrable; fun_prop) hc fun x hx => mul_le_mul_of_nonneg_left ?_ (hx0 x hx)
    have h := ht x hx
    generalize 4 * (x * (1 - x)) * s = u at h ⊢
    refine le_trans ?_ (Real.le_log_one_add_of_nonneg h)
    rw [le_div_iff₀ (by linarith)]; nlinarith [mul_nonneg h (sq_nonneg u)]
  · rw [← i1]
    refine intervalIntegral.integral_mono_on h01 hc (by apply Continuous.intervalIntegrable; fun_prop) fun x hx => mul_le_mul_of_nonneg_left ?_ (hx0 x hx)
    have h := log_le_sub_one_of_pos (show 0 < 1 + 4 * (x * (1 - x)) * s by linarith [ht x hx])
    linarith

theorem loop_soft : Tendsto (fun η => loop (η / 2) / η ^ 2) (𝓝[>] 0) (𝓝 (1 / 30)) := by
  have hs : Tendsto (fun η : ℝ => sinh (η / 2) ^ 2 / η ^ 2) (𝓝[>] 0) (𝓝 (1 / 4)) := by
    have h := (sinh_ratio (1 / 2)).pow 2
    rw [show ((1 : ℝ) / 2) ^ 2 = 1 / 4 by norm_num] at h
    refine h.congr fun x => ?_
    rw [div_pow]; congr 3; ring
  have h0 : Tendsto (fun η : ℝ => sinh (η / 2) ^ 2) (𝓝[>] 0) (𝓝 0) := by
    have hc : Continuous fun η : ℝ => sinh (η / 2) ^ 2 := by fun_prop
    have := (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
    simpa using this
  have hu := hs.const_mul (2 / 15 : ℝ)
  have hl := hu.sub ((hs.mul h0).const_mul (2 / 35 : ℝ))
  rw [show (2 / 15 : ℝ) * (1 / 4) = 1 / 30 by norm_num] at hu hl
  rw [mul_zero, mul_zero, sub_zero] at hl
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hl hu ?_ ?_ <;> filter_upwards [self_mem_nhdsWithin] with x hx
  · have hx2 : 0 < x ^ 2 := pow_pos hx 2
    have hx0 : x ≠ 0 := ne_of_gt hx
    rw [le_div_iff₀ hx2]
    refine le_trans (le_of_eq ?_) (loop_between (x / 2)).1
    field_simp
  · have hx2 : 0 < x ^ 2 := pow_pos hx 2
    have hx0 : x ≠ 0 := ne_of_gt hx
    rw [div_le_iff₀ hx2]
    refine (loop_between (x / 2)).2.trans (le_of_eq ?_)
    field_simp

/-- **For a weak kick the light given off is ten times the running.** -/
theorem ratio_soft (a : ℝ) : Tendsto (ratio a) (𝓝[>] 0) (𝓝 10) := by
  have h := bend_soft.div loop_soft (by norm_num)
  rw [show (1 / 3 : ℝ) / (1 / 30) = 10 by norm_num] at h
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with x hx
  have hx2 : x ^ 2 ≠ 0 := (pow_pos hx 2).ne'
  rw [Pi.div_apply, ratio_eq, div_div_div_cancel_right₀ hx2]

end RH.SpinSlip

end
