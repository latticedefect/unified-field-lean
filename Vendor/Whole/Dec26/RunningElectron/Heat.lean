import Vendor.Whole.Dec26.RunningElectron.WilsonZeta
import Vendor.Whole.Dec24.GravityLaw.Bogoliubov.Rindler

/-!
# `α` runs in the heat of the electron's own acceleration

Tom, 2026-12-26: "shouldn't the running be relativistic like we see relativistic thermalization".

The running was already relativistic: it depends only on the change of the electron's rapidity (`kick`, `loop_eq`). What was missed is that it is thermal. The function in it is `coth`, and `coth` is Planck's.

* **`coth_heat`**: `coth φ = 1 + 2n(2φ)`, `n(η) = 1/(e^η − 1)` Planck's number (`quanta`): the vacuum, and the heat.
* **`run_is_heat`**: the running is a straight line, `η/6 − 5/18`, and a heat, made of `n` and its fluctuation `n(n + 1)`. **`heat_settles`**: the heat dies as `⅔ e^{−η}`.
* **`wobble_is_heat`**: the wobble's `η/sinh η` is heat alone, `2ηn(η) − 2ηn(2η)`.

An electron with a steady acceleration `κ` has the rapidity `κs` at its own time `s`, and the vacuum around it has the temperature `T = κ/2π` (`feels`; `same_heat`, which is the tree's `RH.GravityLaw.Bogoliubov.unruh`).
* **`falls_with_heat`**: for each unit of its own time `1/α` falls by `⅔ T`.
* **`settles_at_heat`**: and it settles on that line at the rate `2πT`: what is left over dies as `e^{−2πTs}`.

**What it teaches.** The rate `1/(3π)` for each unit of rapidity is two thirds of a temperature for each unit of time. The electron that is pushed feels heat, and its coupling runs in proportion to that heat and settles at the rate the heat sets. The line is the
vacuum's part and the approach to it is the heat's; the wobble has no vacuum part, so it is gone when the heat is.

**Triviality check.** `coth_heat` is one line of algebra, and `T = κ/2π` turns `η = κs` into `2πTs`. What is found is that the loop of quantum electrodynamics, a polynomial in `coth`, splits into the vacuum and Planck's number and its fluctuation, with
the leading heat `⅔ e^{−η}`: the terms with `η e^{−η}` cancel. `loop` is the loop for a sudden change of rapidity; read here as the comparison of the electron's velocity at time `0` with that at time `s`. That a pushed electron's loop is this one at every
moment is not proved.

What is not here: the loop computed along the accelerated path; an electron in a hot bath, where the bath and not the acceleration has the temperature.
-/

set_option autoImplicit false

noncomputable section

namespace RH.RunningElectron

open Real Set Filter Topology MeasureTheory

/-- Planck's number of quanta at the energy `η`, in units of the temperature. -/
def quanta (η : ℝ) : ℝ := 1 / (exp η - 1)

theorem exp_sub_pos {η : ℝ} (hη : 0 < η) : 0 < exp η - 1 := by have := add_one_lt_exp hη.ne'; linarith

/-- **`coth` is the vacuum and the heat**: one, and two times Planck's number. -/
theorem coth_heat {φ : ℝ} (hφ : 0 < φ) : coth φ = 1 + 2 * quanta (2 * φ) := by
  have h := exp_sub_pos (show 0 < 2 * φ by linarith)
  have hs := (sinh_pos_iff.2 hφ).ne'
  have e : exp (2 * φ) = exp φ * exp φ := by rw [← exp_add]; congr 1; ring
  have e1 : exp φ * exp (-φ) = 1 := by rw [← exp_add, add_neg_cancel, exp_zero]
  rw [coth, quanta, div_eq_iff hs]
  have h' := h.ne'
  field_simp
  rw [cosh_eq, sinh_eq, e]
  linear_combination exp φ * e1

/-- The heat in the running. -/
def heat (η : ℝ) : ℝ := 2 / 3 * (η / 2 * quanta η - quanta η * (quanta η + 1) * (η / 2 * (1 + 2 * quanta η) - 1))

/-- **The running is a line and a heat**: `η/6 − 5/18` from the vacuum, the rest made of Planck's number `n` and its fluctuation `n(n + 1)`. -/
theorem run_is_heat {η : ℝ} (hη : 0 < η) : loop (η / 2) = η / 6 - 5 / 18 + heat η := by
  rw [loop_eq (by linarith), coth_heat (by linarith), mul_div_cancel₀ η two_ne_zero, heat]; ring

theorem exp_quanta : Tendsto (fun η => exp η * quanta η) atTop (𝓝 1) := by
  have h : Tendsto (fun η : ℝ => (1 - exp (-η))⁻¹) atTop (𝓝 1) := by simpa using (tendsto_exp_neg_atTop_nhds_zero.const_sub 1).inv₀ (by norm_num)
  refine h.congr' ((eventually_gt_atTop 0).mono fun η hη => ?_)
  have h1 := (exp_sub_pos hη).ne'
  have h2 := (exp_pos η).ne'
  have h3 : 1 - exp (-η) = (exp η - 1) / exp η := by rw [exp_neg]; field_simp
  show (1 - exp (-η))⁻¹ = exp η * (1 / (exp η - 1))
  rw [h3, inv_div]; ring

/-- **It settles like a hot body**: the heat dies away as `⅔ e^{−η}`. -/
theorem heat_settles : Tendsto (fun η => exp η * heat η) atTop (𝓝 (2 / 3)) := by
  have h1 := exp_quanta
  have h0 : Tendsto quanta atTop (𝓝 0) := by
    have h := h1.mul tendsto_exp_neg_atTop_nhds_zero
    rw [mul_zero] at h
    refine h.congr fun η => ?_
    rw [mul_right_comm, ← exp_add, add_neg_cancel, exp_zero, one_mul]
  have hq : Tendsto (fun η => η * quanta η) atTop (𝓝 0) := by
    have h := h1.mul (tendsto_pow_mul_exp_neg_atTop_nhds_zero 1)
    rw [mul_zero] at h
    refine h.congr fun η => ?_
    have : exp η * exp (-η) = 1 := by rw [← exp_add, add_neg_cancel, exp_zero]
    rw [pow_one]; linear_combination (η * quanta η) * this
  have h := ((h1.mul (h0.add_const 1)).sub (((h1.mul hq).mul ((h0.const_mul 2).add_const 3)).div_const 2)).const_mul (2 / 3)
  refine (h.congr fun η => ?_).trans (by norm_num)
  rw [heat]; ring

/-- **The wobble is heat alone**: `η/sinh η` is `2ηn(η) − 2ηn(2η)`, with no part from the vacuum. -/
theorem wobble_is_heat {η : ℝ} (hη : 0 < η) : η / sinh η = 2 * (η * quanta η) - 2 * (η * quanta (2 * η)) := by
  have h1 := (exp_sub_pos hη).ne'
  have h2 := (exp_sub_pos (show 0 < 2 * η by linarith)).ne'
  have hs := (sinh_pos_iff.2 hη).ne'
  have e : exp (2 * η) = exp η * exp η := by rw [← exp_add]; congr 1; ring
  have e1 : exp η * exp (-η) = 1 := by rw [← exp_add, add_neg_cancel, exp_zero]
  have e2 : exp (2 * η) - 1 = 2 * exp η * sinh η := by rw [e, sinh_eq]; linear_combination e1
  have e3 : exp (2 * η) - 1 = (exp η - 1) * (exp η + 1) := by rw [e]; ring
  have h3 : exp η + 1 ≠ 0 := by positivity
  have h4 := (exp_pos η).ne'
  have e4 : quanta η - quanta (2 * η) = exp η / (exp (2 * η) - 1) := by rw [quanta, quanta, e3]; field_simp; ring
  rw [show 2 * (η * quanta η) - 2 * (η * quanta (2 * η)) = 2 * η * (quanta η - quanta (2 * η)) by ring, e4, e2]
  field_simp

/-! ## The accelerated electron -/

/-- The temperature that the acceleration `κ` has: Unruh's. -/
def feels (κ : ℝ) : ℝ := κ / (2 * π)

/-- **For an electron with the steady acceleration `κ`, `1/α` falls by two thirds of the temperature it feels, for each unit of its own time.** -/
theorem falls_with_heat (a : ℝ) {κ : ℝ} (hκ : 0 < κ) : Tendsto (fun s => invAlpha a (κ * s) + 2 / 3 * feels κ * s) atTop (𝓝 (a + 5 / (9 * π))) := by
  have h := (rate a).comp (tendsto_id.const_mul_atTop hκ)
  refine h.congr fun s => ?_
  simp only [Function.comp, id, feels]; field_simp

/-- **And it settles on that line at the rate `2πT`**: what is left over dies as `e^{−2πTs}`. -/
theorem settles_at_heat (a : ℝ) {κ : ℝ} (hκ : 0 < κ) :
    Tendsto (fun s => exp (2 * π * feels κ * s) * (a + 5 / (9 * π) - 2 / 3 * feels κ * s - invAlpha a (κ * s))) atTop (𝓝 (4 / (3 * π))) := by
  have h := (heat_settles.comp (tendsto_id.const_mul_atTop hκ)).const_mul (2 / π)
  refine (h.congr' ((eventually_gt_atTop 0).mono fun s hs => ?_)).trans (by rw [show 2 / π * (2 / 3) = 4 / (3 * π) by field_simp; norm_num])
  have e : 2 * π * feels κ * s = κ * s := by rw [feels]; field_simp
  simp only [Function.comp, id]
  rw [e, invAlpha, run_is_heat (mul_pos hκ hs), feels]
  field_simp
  ring

/-- **The same temperature**: the tree's accelerated observer has the acceleration `κ` and moves with the rapidity `κs` at its own time `s`, and in the vacuum sees Planck's number at the temperature `feels κ`. -/
theorem same_heat {κ : ℝ} (hκ : 0 < κ) (s : ℝ) : deriv (fun s => RH.GravityLaw.Bogoliubov.rindlerMap κ ![s, 0] 0) s = cosh (κ * s) ∧ deriv (fun s => RH.GravityLaw.Bogoliubov.rindlerMap κ ![s, 0] 1) s = sinh (κ * s) ∧
    ∀ {om : ℝ}, 0 < om → ∀ {φ : ℝ → ℂ}, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) φ → HasCompactSupport φ → φ ≠ 0 →
      Tendsto (fun δ => RH.GravityLaw.Bogoliubov.occupation (RH.GravityLaw.Bogoliubov.toMinkowski κ (RH.GravityLaw.Bogoliubov.packet φ om δ))) (𝓝[>] 0) (𝓝 ((quanta (om / feels κ) : ℝ) : ℂ)) := by
  have hl : HasDerivAt (fun s : ℝ => κ * s) κ s := by simpa using (hasDerivAt_id' s).const_mul κ
  refine ⟨?_, ?_, fun hom => fun hφ hc h0 => RH.GravityLaw.Bogoliubov.unruh hκ hom hφ hc h0⟩
  · have e : (fun s => RH.GravityLaw.Bogoliubov.rindlerMap κ ![s, 0] 0) = fun s => sinh (κ * s) / κ := by funext s; simp [RH.GravityLaw.Bogoliubov.rindlerMap]
    rw [e, (hl.sinh.div_const κ).deriv]; field_simp
  · have e : (fun s => RH.GravityLaw.Bogoliubov.rindlerMap κ ![s, 0] 1) = fun s => cosh (κ * s) / κ := by funext s; simp [RH.GravityLaw.Bogoliubov.rindlerMap]
    rw [e, (hl.cosh.div_const κ).deriv]; field_simp

end RH.RunningElectron
