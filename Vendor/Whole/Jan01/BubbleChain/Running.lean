import Vendor.Whole.Jan01.BubbleChain.Chains
import Vendor.Whole.Dec29.SpinSlip.SeaRunning

/-!
# The bubble chain is the running of `α`: the graphs grow like `n!/6ⁿ`, and the family has no sum

Tom, 2027-01-01: "keep going, wire and connect more".

**The same object.** The tree's running of `α` is `invAlpha a η = a − (2/π) loop(η/2)` (`RH.RunningElectron.invAlpha`), and
`RH.SpinSlip.running_proved` derives it from Dirac's sea: with the strength without the sea chosen so that the one seen at rest is
`a`, the strength seen after the kick `η` goes to `invAlpha a η` as the cut is taken away. The loop of the bubble chain is how far
`1/α` has run, times `π`:
* **`chain_running`**: `chain n = ∫₀^∞ e^{−2η} (π (a − 1/α(η)))ⁿ dη`, for every value `a` at rest. One bubble is one power of the
  running.
* **`chain_sea`**: the same with `1/α(η)` the limit of what Dirac's sea lets be seen, the cut taken away. So `chain 1, …, chain 6`
  (`Chains.lean`) are theorems on the sea's screening.
* **`chain_light`**: the same in the light the kick gives off and the electron's speed (`RH.SpinSlip.running_from_light`).

**The growth.** The running is a straight line for hard kicks, `loop φ − φ/3 → −5/18` (`RH.RunningElectron.loop_linear`), the
line on which `1/α` reaches zero at a finite kick (`RH.RunningElectron.ends`). The loop lies between `φ/3 − 5/18` and `φ/3` at every
`φ ≥ 0` (**`loop_above`**, with `loop_le`), so:
* **`chain_le`**, **`chain_ge`**: `e^{−10/3} n!/(2·6ⁿ) ≤ chain n ≤ n!/(2·6ⁿ)`. The `6` is the weight `e^{−2η}` times the rate `1/3`
  of the running in the rapidity (`RH.RunningElectron.rate`), which the tree's `RH.RunningElectron.rate_is_zeta` writes as
  `2ζ(2)/π³` in `1/α`, the Wilson torus summed over every area.
* **`family_diverges`**, **`family_in_alpha`**: so `Σ chain n xⁿ` converges for no `x ≠ 0`, and the family's contribution to the
  electron's moment, `Σ chain n (α/π)ⁿ⁺¹`, has no sum for any `α ≠ 0`. Each graph is finite; their series is not.

**What it teaches.** The `n!` comes from large kicks, where the running is linear: the same line that takes `1/α` to zero. Every
member of the family is a finite combination of zeta values, and the family as a whole only has a meaning as an asymptotic series.

**Triviality.** `chain_running` is the definition of `invAlpha` read backward; the work is in `running_proved` (the sea) and in
`loop_above`, which needs `e^x` to its cubic Taylor polynomial.
-/

set_option autoImplicit false

noncomputable section

namespace RH.BubbleChain

open Real Set MeasureTheory Filter Topology
open scoped Nat
open RH.RunningElectron (invAlpha loop loop_eq coth)

/-! ## The loop is the running -/

theorem two_loop_running (a η : ℝ) : 2 * loop (η / 2) = π * (a - invAlpha a η) := by
  rw [invAlpha]
  field_simp
  ring

/-- **The graph with `n` bubbles is the `n`-th power of how far `1/α` has run**, averaged over the kick with `e^{−2η}`. -/
theorem chain_running (a : ℝ) (n : ℕ) :
    chain n = ∫ η in Ioi (0 : ℝ), exp (-2 * η) * (π * (a - invAlpha a η)) ^ n := by
  unfold chain chainF
  simp_rw [two_loop_running a]

/-- **The same through Dirac's sea**: `1/α(η)` is the limit, as the cut is taken away, of the strength the sea lets be seen at the
momentum `2m sinh(η/2)` of the kick, the strength without the sea chosen so that the one at rest is `a`. -/
theorem chain_sea {m : ℝ} (hm : 0 < m) (a : ℝ) (n : ℕ) :
    chain n = ∫ η in Ioi (0 : ℝ), exp (-2 * η) * (π * (a - limUnder atTop fun P =>
      RH.SpinSlip.seen (a - RH.SpinSlip.restShift m P) m P (2 * m * sinh (η / 2)))) ^ n := by
  rw [chain_running a n]
  refine setIntegral_congr_fun measurableSet_Ioi fun η hη => ?_
  rw [((RH.SpinSlip.running_proved hm a hη).2).limUnder_eq]

/-- **The same in the light the kick gives off** (`RH.SpinSlip.running_from_light`): with `bend η = η coth η − 1` the light and
`v = tanh(η/2)` the electron's speed in the frame where the kick only turns it, each bubble is
`((bend η + 1)/(1 + v²) − 1)(1 − 1/(3v²)) + 1/9`. -/
theorem chain_light (n : ℕ) :
    chain n = ∫ η in Ioi (0 : ℝ), exp (-2 * η) * (((RH.RunningElectron.bend η + 1) / (1 + RH.SpinSlip.speed η ^ 2) - 1) *
      (1 - 1 / (3 * RH.SpinSlip.speed η ^ 2)) + 1 / 9) ^ n := by
  rw [chain_running 0 n]
  refine setIntegral_congr_fun measurableSet_Ioi fun η hη => ?_
  rw [RH.SpinSlip.running_from_light 0 hη]
  have := pi_pos.ne'
  field_simp

/-! ## The line below the loop -/

theorem exp_cubic {x : ℝ} (hx : 0 ≤ x) : 1 + x + x ^ 2 / 2 + x ^ 3 / 6 ≤ exp x := by
  have h := Real.sum_le_exp_of_nonneg hx 4
  norm_num [Finset.sum_range_succ, Nat.factorial] at h
  linarith

/-- **The loop lies above its asymptote**: `φ/3 − 5/18 ≤ loop φ` for `φ ≥ 0` (the line of `loop_linear`). -/
theorem loop_above {w : ℝ} (hw : 0 ≤ w) : w / 3 - 5 / 18 ≤ loop w := by
  rcases hw.eq_or_lt with rfl | hw
  · rw [RH.RunningElectron.loop_zero]
    norm_num
  set z := exp w with hz
  have hz1 : 1 < z := one_lt_exp_iff.2 hw
  have hz2 : 0 < z ^ 2 - 1 := by nlinarith
  have hc : coth w = (z ^ 2 + 1) / (z ^ 2 - 1) := by
    have he : exp (-w) = z⁻¹ := by rw [exp_neg]
    rw [coth, cosh_eq, sinh_eq, he, ← hz]
    have : z ≠ 0 := by positivity
    have : z ^ 2 - 1 ≠ 0 := hz2.ne'
    field_simp
  have hy : 1 + 2 * w + (2 * w) ^ 2 / 2 + (2 * w) ^ 3 / 6 ≤ z ^ 2 := by
    have h := exp_cubic (show 0 ≤ 2 * w by linarith)
    rwa [show exp (2 * w) = z ^ 2 by rw [hz, ← exp_nat_mul]; norm_num] at h
  rw [loop_eq hw, hc, ← sub_nonneg]
  have key : ((w * ((z ^ 2 + 1) / (z ^ 2 - 1)) - 1) * (1 - ((z ^ 2 + 1) / (z ^ 2 - 1)) ^ 2 / 3) + 1 / 9) / 2 -
      (w / 3 - 5 / 18) = (2 * z ^ 4 - 2 * z ^ 2 - 6 * w * z ^ 2 + 2 * w) / (3 * (z ^ 2 - 1) ^ 3) := by
    field_simp
    ring
  rw [key]
  refine div_nonneg ?_ (by positivity)
  set p := 1 + 2 * w + (2 * w) ^ 2 / 2 + (2 * w) ^ 3 / 6 with hp
  have hp1 : 1 + 2 * w ≤ p := by rw [hp]; nlinarith [pow_pos hw 2, pow_pos hw 3]
  have h2 : 0 ≤ 2 * z ^ 2 + 2 * p - 2 - 6 * w := by linarith
  have hF : 0 ≤ 20 / 3 * w ^ 3 + 32 / 3 * w ^ 4 + 32 / 3 * w ^ 5 + 32 / 9 * w ^ 6 := by positivity
  nlinarith [mul_nonneg (sub_nonneg.2 hy) h2]

/-! ## `e^{−10/3} n!/(2·6ⁿ) ≤ chain n ≤ n!/(2·6ⁿ)` -/

theorem six_pow (n : ℕ) : (6 : ℝ) ^ n = 2 ^ n * 3 ^ n := by rw [← mul_pow]; norm_num

/-- **`chain n ≤ n!/(2·6ⁿ)`**, from `loop φ ≤ φ/3`. -/
theorem chain_le (n : ℕ) : chain n ≤ n ! / (2 * 6 ^ n) := by
  have hm := moment n (m := 2) two_pos
  have hi := moment_integrable n (m := 2) two_pos
  calc chain n ≤ ∫ η in Ioi (0 : ℝ), (1 / 3) ^ n * (η ^ n * exp (-(2 * η))) := by
        refine setIntegral_mono_on (chainF_integrable n) (hi.const_mul _) measurableSet_Ioi fun η hη => ?_
        have hη : (0 : ℝ) < η := hη
        have h0 : 0 ≤ 2 * loop (η / 2) := by have := loop_nonneg (η / 2); linarith
        have h1 : 2 * loop (η / 2) ≤ η / 3 := by have := loop_le (show 0 ≤ η / 2 by linarith); linarith
        have h := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h0 h1 n) (exp_pos (-2 * η)).le
        refine h.trans (le_of_eq ?_)
        rw [div_pow, show -(2 * η) = -2 * η by ring, one_div, inv_pow]
        ring
    _ = n ! / (2 * 6 ^ n) := by
        rw [integral_const_mul, hm, six_pow, one_div, inv_pow]
        field_simp
        ring

/-- **`e^{−10/3} n!/(2·6ⁿ) ≤ chain n`**, from `φ/3 − 5/18 ≤ loop φ`. -/
theorem chain_ge (n : ℕ) : exp (-(10 / 3)) * (n ! / (2 * 6 ^ n)) ≤ chain n := by
  set f : ℝ → ℝ := fun η => exp (-2 * η) * ((η - 5 / 3) / 3) ^ n with hf
  have himg : (fun t : ℝ => t + 5 / 3) '' Ioi 0 = Ioi (5 / 3) := by
    rw [image_add_const_Ioi, zero_add]
  have hder : ∀ t ∈ Ioi (0 : ℝ), HasDerivWithinAt (fun t : ℝ => t + 5 / 3) 1 (Ioi 0) t :=
    fun t _ => ((hasDerivAt_id' t).add_const _).hasDerivWithinAt
  have hinj : InjOn (fun t : ℝ => t + 5 / 3) (Ioi 0) := fun a _ b _ h => by simpa using h
  have hshift : ∀ t : ℝ, |(1 : ℝ)| • f (t + 5 / 3) = exp (-(10 / 3)) * (1 / 3) ^ n * (t ^ n * exp (-(2 * t))) := by
    intro t
    simp only [hf, abs_one, one_smul]
    rw [show t + 5 / 3 - 5 / 3 = t by ring, div_pow, show -2 * (t + 5 / 3) = -(10 / 3) + -(2 * t) by ring, exp_add,
      one_div, inv_pow]
    ring
  have hfint : IntegrableOn f (Ioi (5 / 3)) := by
    rw [← himg, integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioi hder hinj]
    exact IntegrableOn.congr_fun ((moment_integrable n (m := 2) two_pos).const_mul _) (fun t _ => (hshift t).symm)
      measurableSet_Ioi
  have hfval : ∫ η in Ioi (5 / 3 : ℝ), f η = exp (-(10 / 3)) * (n ! / (2 * 6 ^ n)) := by
    rw [← himg, integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi hder hinj]
    rw [setIntegral_congr_fun measurableSet_Ioi fun t _ => hshift t, integral_const_mul, moment n two_pos, six_pow,
      one_div, inv_pow]
    field_simp
    ring
  have hnn : ∀ η, 0 ≤ chainF n η ∨ η ≤ 0 := fun η => by
    rcases le_or_gt η 0 with h | h
    · exact Or.inr h
    · left
      unfold chainF
      have := loop_nonneg (η / 2)
      positivity
  calc exp (-(10 / 3)) * (n ! / (2 * 6 ^ n)) = ∫ η in Ioi (5 / 3 : ℝ), f η := hfval.symm
    _ ≤ ∫ η in Ioi (5 / 3 : ℝ), chainF n η := by
        refine setIntegral_mono_on hfint ((chainF_integrable n).mono_set (Ioi_subset_Ioi (by norm_num)))
          measurableSet_Ioi fun η hη => ?_
        have hη : (5 / 3 : ℝ) < η := hη
        have h0 : 0 ≤ (η - 5 / 3) / 3 := by linarith
        have h1 : (η - 5 / 3) / 3 ≤ 2 * loop (η / 2) := by
          have := loop_above (show 0 ≤ η / 2 by linarith); linarith
        simp only [hf, chainF]
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h0 h1 n) (exp_pos _).le
    _ ≤ ∫ η in Ioi (0 : ℝ), chainF n η := by
        refine setIntegral_mono_set (chainF_integrable n) ?_ (Eventually.of_forall (Ioi_subset_Ioi (by norm_num)))
        refine (ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun η hη => ?_)
        rcases hnn η with h | h
        · exact h
        · exact absurd hη (not_lt.2 h)
    _ = chain n := rfl

theorem chain_nonneg (n : ℕ) : 0 ≤ chain n := le_trans (by positivity) (chain_ge n)

/-! ## The family has no sum -/

/-- **`Σ chain n xⁿ` converges for no `x ≠ 0`.** -/
theorem family_diverges {x : ℝ} (hx : x ≠ 0) : ¬ Summable fun n => chain n * x ^ n := by
  intro hs
  set c : ℝ := exp (-(10 / 3)) / 2 with hc
  have hc0 : 0 < c := by positivity
  have hax : 0 < |x| := abs_pos.2 hx
  have h1 : Tendsto (fun n => |chain n * x ^ n|) atTop (𝓝 0) := by simpa using hs.tendsto_atTop_zero.abs
  have hf : Tendsto (fun n : ℕ => (6 / |x|) ^ n / n !) atTop (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨FloorSemiring.tendsto_pow_div_factorial_atTop _, Eventually.of_forall fun n => ?_⟩
    show 0 < (6 / |x|) ^ n / (n ! : ℝ)
    positivity
  have hinf := hf.inv_tendsto_nhdsGT_zero
  obtain ⟨n, hn1, hn2⟩ := ((h1.eventually (gt_mem_nhds hc0)).and (hinf.eventually_ge_atTop 1)).exists
  have hlow : c * ((6 / |x|) ^ n / n !)⁻¹ ≤ |chain n * x ^ n| := by
    rw [abs_mul, abs_of_nonneg (chain_nonneg n), abs_pow, inv_div, div_pow]
    have h := mul_le_mul_of_nonneg_right (chain_ge n) (pow_nonneg hax.le n)
    refine le_trans (le_of_eq ?_) h
    rw [hc, six_pow]
    have : (|x| : ℝ) ≠ 0 := hax.ne'
    field_simp
  have : c ≤ c * ((6 / |x|) ^ n / n !)⁻¹ := le_mul_of_one_le_right hc0.le hn2
  linarith

/-- **The family's part of the electron's moment has no sum**: `Σ chain n (α/π)ⁿ⁺¹` diverges for every `α ≠ 0`. -/
theorem family_in_alpha {α : ℝ} (hα : α ≠ 0) : ¬ Summable fun n => chain n * (α / π) ^ (n + 1) := by
  have hx : α / π ≠ 0 := div_ne_zero hα pi_pos.ne'
  intro hs
  refine family_diverges hx ((summable_mul_left_iff hx).1 ?_)
  refine hs.congr fun n => ?_
  ring

end RH.BubbleChain

end
