import Vendor.Whole.Jan01.LightVortex.EnergySpin
import Vendor.Whole.Dec31.SpinningTop.Joins

/-!
# The racket that keeps flipping is a wave on a Möbius loop

Tom, 2027-01-01: "so if light is the blow up, and we have the tennis racket, is an electron a blow down?", "Join them".

**What the tree had**, used by name: a body that spins near its middle axis turns over again and again (`RH.SpinningTop.half_period`), and one turning over is a half-turn of the sky whose square on a spinor is `−1` (`flip_is_half_turn`); on the level of the middle axis itself it turns over once (`flip_path`). The Möbius loop (`Mobius.lean`), and Frobenius of trace 0 as half a round of it (`frobenius_is_half_round`). The electron's step at 197 (`RH.ThesisDirac.electron_at_rest`).

**1. Up and down in one flip.** **`flip_up_and_down`**: on its way over the wobble grows as `e^{σt}` from the one steady spin and dies as `e^{−σt}` into the other, with the same rate and the same size.

**2. The flip that repeats.**
* **`racket_is_mobius`**: off the level of the middle axis the spin about that axis is a function on a loop of the length `T`, the time of one flip, with half a twist: it comes back reversed after `T` and itself after `2T`. So does one of the two other spins; the third closes as light does.
* **`no_light_in_it`**: such a function has no part in any wave that closes on the loop. In particular it has none that stands still: its mean is zero.

**3. By Frobenius.** **`frobenius_is_stretch_and_flip`**: with the trace 0 the return of a prime is light's stretch by `log p` and the half-turn of one flip, the same matrix.

**4. Neither up nor down.** **`electron_is_between`**: in a step of time light on the network changes by 1, by ½ or by 2; the electron's size squared is `1 · ½`, half way between, and after four steps its sign is reversed. **`no_blow_down`**: the Möbius loop cannot shrink to a point: its energy passes every bound.

**What it teaches.** To grow and to shrink are the two sides of one stretch, and light has both. What turns has neither alone. A racket thrown exactly about its middle axis goes up and down once; thrown a little beside it, it does so for ever, and then it is a wave that needs two rounds to close.

**What does not come out.** That the electron is a racket. The loop of part 2 is a loop of time, and the loop of `Mobius.lean` is a direction beside space: they have the same waves, and nothing here makes them one loop. The racket is a body with three different moments, and no such moments are known for the electron.

**Triviality check.** `no_light_in_it` is that a function which changes its sign after half its period has only odd waves. The content is which functions do: a body's spins, by `half_period`.
-/

set_option autoImplicit false

noncomputable section

namespace RH.LightVortex

open Real Filter Topology RH.SpinningTop

/-! ## 1. Up and down in one flip -/

/-- **The wobble of the flip grows and dies at one rate**: `X/cosh(σt)` is `2X e^{σt}` long before and `2X e^{−σt}` long after. -/
theorem flip_up_and_down (X : ℝ) {σ : ℝ} (hσ : 0 < σ) : Tendsto (fun t => exp (-(σ * t)) * (X * (1 / cosh (σ * t)))) atBot (𝓝 (2 * X)) ∧ Tendsto (fun t => exp (σ * t) * (X * (1 / cosh (σ * t)))) atTop (𝓝 (2 * X)) := by
  have up : Tendsto (fun t => exp (σ * t) * (X * (1 / cosh (σ * t)))) atTop (𝓝 (2 * X)) := by
    have e : ∀ t, 2 * X / (1 + exp (-(2 * σ * t))) = exp (σ * t) * (X * (1 / cosh (σ * t))) := fun t => by
      have h1 : exp (-(2 * σ * t)) = exp (-(σ * t)) * exp (-(σ * t)) := by rw [← exp_add]; congr 1; ring
      have h2 : exp (σ * t) * exp (-(σ * t)) = 1 := by rw [← exp_add, add_neg_cancel, exp_zero]
      have p := exp_pos (σ * t)
      have q := exp_pos (-(σ * t))
      rw [cosh_eq, h1]
      rw [div_eq_iff (by positivity)]
      field_simp
      linear_combination (-(X * exp (-(σ * t)))) * h2
    have l : Tendsto (fun t => exp (-(2 * σ * t))) atTop (𝓝 0) := tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.const_mul_atTop (by positivity))
    have h := (tendsto_const_nhds (x := 2 * X)).div ((tendsto_const_nhds (x := (1 : ℝ))).add l) (by norm_num)
    rw [add_zero, div_one] at h
    exact h.congr e
  refine ⟨?_, up⟩
  refine (up.comp tendsto_neg_atBot_atTop).congr fun t => ?_
  simp only [Function.comp, mul_neg, cosh_neg]

/-! ## 2. The flip that repeats -/

/-- **A function that comes back reversed has no part in the waves that close.** -/
theorem no_light_in_it {f : ℝ → ℝ} (hf : Continuous f) {T : ℝ} (h : ∀ t, f (t + T) = -f t) {k : ℝ} (hk : Closes (T / (2 * π)) 0 k) : ∫ s in (0 : ℝ)..(2 * T), (f s : ℂ) * loopWave k s = 0 := by
  have hp := pi_pos
  have hc : Continuous fun s => (f s : ℂ) * loopWave k s := by unfold loopWave; fun_prop
  have g : ∀ s, (f (s + T) : ℂ) * loopWave k (s + T) = -((f s : ℂ) * loopWave k s) := fun s => by
    have e := hk s
    rw [show 2 * π * (T / (2 * π)) = T by field_simp] at e
    rw [h, e]; push_cast; simp
  have a := intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable 0 T) (hc.intervalIntegrable T (2 * T)) (μ := MeasureTheory.volume)
  have b : ∫ s in T..(2 * T), (f s : ℂ) * loopWave k s = -∫ s in (0 : ℝ)..T, (f s : ℂ) * loopWave k s := by
    have c := intervalIntegral.integral_comp_add_right (a := 0) (b := T) (fun s => (f s : ℂ) * loopWave k s) T
    rw [zero_add, ← two_mul] at c
    rw [← c, ← intervalIntegral.integral_neg]
    exact intervalIntegral.integral_congr fun s _ => g s
  rw [← a, b, add_neg_cancel]

/-- **The racket that keeps flipping is a wave on a Möbius loop.** For a body with the moments `0 < a < b < c`, off the level of its middle axis: after the time `T` of one flip the spin about the middle axis is reversed, and with it exactly one of the two others; so it is a function on the loop of length `T` with half a twist, and it has no part in any wave that closes there. And one flip is a half-turn of the sky whose square on a spinor is `−1`. -/
theorem racket_is_mobius {a b c : ℝ} {x y z : ℝ → ℝ} (ha : 0 < a) (hab : a < b) (hbc : b < c) (h : Motion a b c x y z) (hD : off a b c (x 0) (y 0) (z 0) b ≠ 0) :
    ∃ T > 0, (∀ t, y (t + T) = -y t ∧ y (t + 2 * T) = y t) ∧ ((∀ t, x (t + T) = x t ∧ z (t + T) = -z t) ∨ ∀ t, x (t + T) = -x t ∧ z (t + T) = z t) ∧
      ∀ k, Closes (T / (2 * π)) 0 k → ∫ s in (0 : ℝ)..(2 * T), (y s : ℂ) * loopWave k s = 0 := by
  have hc : Continuous y := continuous_iff_continuousAt.2 fun t => (h.second t).continuousAt
  have two : ∀ {T : ℝ}, (∀ t, y (t + T) = -y t) → ∀ t, y (t + T) = -y t ∧ y (t + 2 * T) = y t := fun k t => ⟨k t, by rw [two_mul, ← add_assoc, k, k, neg_neg]⟩
  rcases lt_or_gt_of_ne hD with hD | hD
  · obtain ⟨T, hT, k⟩ := (half_period ha hab hbc h).2 hD
    exact ⟨T, hT, two fun t => (k t).2.1, Or.inr fun t => ⟨(k t).1, (k t).2.2⟩, fun _ hk => no_light_in_it hc (fun t => (k t).2.1) hk⟩
  · obtain ⟨T, hT, k⟩ := (half_period ha hab hbc h).1 hD
    exact ⟨T, hT, two fun t => (k t).2.1, Or.inl fun t => ⟨(k t).1, (k t).2.2⟩, fun _ hk => no_light_in_it hc (fun t => (k t).2.1) hk⟩

/-! ## 3. By Frobenius -/

/-- **With nothing that runs, a prime's return is light's stretch and one flip of the racket.** -/
theorem frobenius_is_stretch_and_flip (p : ℕ) : RH.PenroseSky.boost (step p (π / 2)) = RH.PenroseSky.boost (Real.log p : ℝ) * RH.PenroseSky.boost (Complex.I * (π : ℝ)) ∧
    RH.PenroseSky.boost (Complex.I * (π : ℝ)) = RH.HalfTurns.sheetM ∧ RH.HalfTurns.sheetM * RH.HalfTurns.sheetM = -1 := by
  refine ⟨?_, ?_, by ext i j; fin_cases i <;> fin_cases j <;> simp [RH.HalfTurns.sheetM, Matrix.mul_apply, Fin.sum_univ_two]⟩
  · rw [boost_mul, step]; congr 3; ring_nf
  · have e : Complex.exp (Complex.I * (π : ℝ) / 2) = Complex.I := by
      rw [show Complex.I * ((π : ℝ) : ℂ) / 2 = π / 2 * Complex.I by ring]; exact Complex.exp_pi_div_two_mul_I
    rw [RH.PenroseSky.boost, Complex.exp_neg, e, Complex.inv_I]
    ext i j; fin_cases i <;> fin_cases j <;> simp [RH.HalfTurns.sheetM]

/-! ## 4. Neither up nor down -/

/-- **The electron is half way between light's two sizes**: its square is `1 · ½`, and after four steps its sign is reversed. -/
theorem electron_is_between : Complex.normSq RH.ThesisDirac.eStep = 1 * (1 / 2) ∧ RH.ThesisDirac.eStep ^ 4 = -((1 * (1 / 2) : ℝ) : ℂ) ^ 2 := by
  refine ⟨?_, by rw [RH.ThesisDirac.electron_turns.2.1]; push_cast; norm_num⟩
  rw [RH.ThesisDirac.eStep, Complex.normSq_apply]; simp; norm_num

/-- **The Möbius loop cannot be blown down to a point**: for every bound all its waves pass it once the loop is small enough. -/
theorem no_blow_down (E : ℝ) : ∃ R₀ > 0, ∀ R, 0 < R → R < R₀ → ∀ k, Closes R (1 / 2) k → E < |k| := by
  refine ⟨1 / (2 * (|E| + 1)), by positivity, fun R hR h k hk => ?_⟩
  refine lt_of_lt_of_le ?_ (mobius_mass hR hk).1
  have h0 : 0 < |E| + 1 := by positivity
  have h1 : R * (2 * (|E| + 1)) < 1 := (lt_div_iff₀ (by positivity)).1 h
  rw [lt_div_iff₀ (by positivity)]
  nlinarith [le_abs_self E]

end RH.LightVortex

end

#print axioms RH.LightVortex.flip_up_and_down
#print axioms RH.LightVortex.no_light_in_it
#print axioms RH.LightVortex.racket_is_mobius
#print axioms RH.LightVortex.frobenius_is_stretch_and_flip
#print axioms RH.LightVortex.electron_is_between
#print axioms RH.LightVortex.no_blow_down
