import Vendor.Whole.Dec24.PrimeLayer.PrimeLayer
import Vendor.Whole.Dec24.GravityLaw.CoverClock
import Vendor.Whole.Dec14.TensorPhysics.TensorPhysics
import Mathlib.NumberTheory.EulerProduct.DirichletLSeries

/-!
# The two clocks of a prime are one boost, and the lag between them is `log ζ`

Tom, 2026-12-24: "Go for the join", "Prove the two log p clocks are one, building on CoverClock without editing it".

**Two clocks.** The covers of degree `n` of a Gowdy universe live `log n` apart in area time `τ` (`RH.GravityLaw.CoverClock`). The kernels of
the rungs move along one Kuramoto orbit (`RH.PrimeLayer.orbit_kuramoto`), whose time `T` has steps that tend to `log p` between the layers
of a prime. The area time `τ` is read on the rungs by `D = e^τ + 1`: degree `n` is the rung `n + 1`, the hole with horizon ratio `n`.

* `weight_is_synchrony`: the weight `1/√n` of a cover of degree `n` is the order parameter of the rung `n + 1`; `shrink_area`: at area time `τ`
  the synchrony is `e^{−τ/2}`.

**One boost.** `one_boost`: for a prime `p`, in the time `log p` Kuramoto's flow divides `D − 2` by `p`, area time divides the horizon ratio
`D − 1` by `p`, and the boost between the horizons (`RH.GravityLaw.CoverClock.horizonBoost`) divides `(r − r₋)/(r − r₊)` by `p`. `translate`:
the first two are carried to one another by the unit translation, for every time.

**Two readings.** They are not equal: Kuramoto's boost is about the extremal hole, ratio `1`, and area time's about ratio `0`.
* `clock_reads_orbit`: Kuramoto's clock at area time `τ` reads `T = log (e^τ − 1)`.
* `lag_eq`, `lag_pos`, `lag_tendsto`: it lags area time by `−log (1 − e^{−τ})`, more than zero at every `τ`, and tending to `0`.
* `clock_rate`: `dT/dτ = 1 + 1/(e^τ − 1)`, one more than Planck's occupation number at energy `τ` and temperature `1`.
* `rate_is_gravity`: `dτ/dT` is the surface gravity of the rung's hole over that of the hole of the same mass without spin.

**The lag is `ζ`.** `lag_is_potential`: at the area time `s log p` the lag is the Bose potential at energy `log p` and temperature `1/s` that OpenAI's
proof of ERH computes with (`RH.TensorPhysics.potential_primon`).
* **`lag_product`**: for `s > 1` the product over the primes of `e^{lag}` at the area times `s log p` is `ζ(s)`.
* **`lag_sum`**: the sum over the primes of the lags is a logarithm of `ζ(s)`.

`two_clocks` puts these together.

What is a reading and what is not. The Euler product is Euler's. What is proved here is that its factor at `p` is the lag between these two clocks:
the flow is Kuramoto's equation, the other clock is the area time of the covers. The coupling is `1`, which makes the deep steps `log p`. That
the phases of a prime's kernel are physical oscillators is a reading. Not here: `s` with real part at most `1`, where the product does not
converge, so nothing is said of the zeros.
-/

set_option autoImplicit false

noncomputable section

namespace RH.PrimeLayer

open Real Filter Topology RH.OpenAIERH.Tensor RH.GravityLaw.HoleLattice RH.GravityLaw.CoverClock

/-! ## 1. Area time on the rungs -/

/-- At the area time `τ` the synchrony of the rung `e^τ + 1` is `e^{−τ/2}`. -/
theorem shrink_area {τ : ℝ} (hτ : 0 ≤ τ) : shrink (exp τ + 1) = exp (-(τ / 2)) := by
  rw [shrink_prime (one_le_exp hτ), ← exp_half, exp_neg, one_div]

/-- **The weight of a cover is a synchrony**: at `u = 0` a cover of degree `n` weighs the order parameter of the rung `n + 1`. -/
theorem weight_is_synchrony {n : ℕ} (hn : 0 < n) : coverWeight 0 n = ((shrink ((n : ℝ) + 1) : ℝ) : ℂ) := by
  have h : (1 : ℝ) ≤ n := by exact_mod_cast hn
  rw [shrink_prime h, coverWeight, neg_zero, Complex.cpow_zero]
  push_cast; rfl

/-! ## 2. One boost -/

/-- Kuramoto's flow for the time `t` is the boost by `e^{−t}` about the horizon ratio `1`; area time is the boost by `e^{−t}` about the ratio `0`. The
unit translation carries one to the other. -/
theorem translate (R t : ℝ) : rungAt 1 ((R + 1) + 1) t - 1 = exp (-t) * R + 1 := by
  unfold rungAt; rw [one_mul]; ring

/-- **One boost.** In the time `log p` Kuramoto's flow divides `D − 2` by `p`, area time divides `e^τ = D − 1` by `p`, and the boost between the
horizons of the hole of `p` divides `(r − r₋)/(r − r₊)` by `p`. -/
theorem one_boost {p : ℝ} (hp : 1 < p) :
    (∀ D, rungAt 1 D (log p) - 2 = (D - 2) / p) ∧ (∀ τ, exp (τ - log p) = exp τ / p) ∧
      ∀ r : ℝ, 2 * ((p + 1) / 4) - r ≠ 0 → r ≠ p / 2 →
        (horizonBoost ((p + 1) / 4) (√p / 2) r - 1 / 2) / (horizonBoost ((p + 1) / 4) (√p / 2) r - p / 2) =
          (r - 1 / 2) / (r - p / 2) / p := by
  have hp0 : 0 < p := by linarith
  refine ⟨fun D => ?_, fun τ => by rw [exp_sub, exp_log hp0], fun r hr hr2 => ?_⟩
  · unfold rungAt
    rw [one_mul, exp_neg, exp_log hp0]; ring
  · have hs : √p ^ 2 = p := sq_sqrt hp0.le
    have k1 : RH.HeckeHoles.kerrDelta ((p + 1) / 4) (√p / 2) (1 / 2) = 0 := by
      unfold RH.HeckeHoles.kerrDelta; linear_combination (1 / 4 : ℝ) * hs
    have k2 : RH.HeckeHoles.kerrDelta ((p + 1) / 4) (√p / 2) (p / 2) = 0 := by
      unfold RH.HeckeHoles.kerrDelta; linear_combination (1 / 4 : ℝ) * hs
    obtain ⟨h1, h2, -⟩ := horizonBoost_multiplier k1 k2 (by intro h; linarith) hr
    have h3 : r - p / 2 ≠ 0 := sub_ne_zero.2 hr2
    rw [h1, h2, div_div_div_cancel_right₀ hr]
    field_simp

/-! ## 3. Two readings -/

/-- Kuramoto's clock at the area time `τ`, with its zero at the rung of the prime 2. -/
def kuramotoClock (τ : ℝ) : ℝ := log (exp τ - 1)

/-- **It is the time of the Kuramoto orbit**: from the rung of the area time `τ` to that of `σ` the flow takes the difference of its readings. -/
theorem clock_reads_orbit {τ σ : ℝ} (hτ : 0 < τ) (hσ : 0 < σ) :
    rungAt 1 (exp τ + 1) (kuramotoClock τ - kuramotoClock σ) = exp σ + 1 := by
  have h1 : 0 < exp τ - 1 := by linarith [one_lt_exp_iff.2 hτ]
  have h2 : 0 < exp σ - 1 := by linarith [one_lt_exp_iff.2 hσ]
  have h := one_orbit (K := 1) (D₀ := exp τ + 1) (D₁ := exp σ + 1) one_ne_zero (by linarith) (by linarith)
  rw [div_one, show exp τ + 1 - 2 = exp τ - 1 by ring, show exp σ + 1 - 2 = exp σ - 1 by ring, log_div h1.ne' h2.ne'] at h
  exact h

/-- How far Kuramoto's clock is behind area time. -/
def lag (τ : ℝ) : ℝ := τ - kuramotoClock τ

/-- **The lag is `−log (1 − e^{−τ})`.** -/
theorem lag_eq {τ : ℝ} (hτ : 0 < τ) : lag τ = -log (1 - exp (-τ)) := by
  have h1 : 0 < exp τ - 1 := by linarith [one_lt_exp_iff.2 hτ]
  have e : 1 - exp (-τ) = (exp τ - 1) / exp τ := by
    rw [sub_div, div_self (exp_pos τ).ne', exp_neg, one_div]
  rw [e, log_div h1.ne' (exp_pos τ).ne', log_exp, lag, kuramotoClock]; ring

/-- **The clocks never agree**: Kuramoto's is behind at every area time. -/
theorem lag_pos {τ : ℝ} (hτ : 0 < τ) : 0 < lag τ := by
  have h1 : exp (-τ) < 1 := by rw [exp_lt_one_iff]; linarith
  rw [lag_eq hτ]
  exact neg_pos.2 (log_neg (by linarith) (by linarith [exp_pos (-τ)]))

/-- Deep in the layers they agree in the limit. -/
theorem lag_tendsto : Tendsto lag atTop (𝓝 0) := by
  have h : Tendsto (fun τ : ℝ => -log (1 - exp (-τ))) atTop (𝓝 0) := by
    have h1 : Tendsto (fun τ : ℝ => 1 - exp (-τ)) atTop (𝓝 1) := by
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub tendsto_exp_neg_atTop_nhds_zero
    have h2 := ((continuousAt_log one_ne_zero).tendsto.comp h1).neg
    rw [log_one, neg_zero] at h2
    exact h2
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with τ hτ using (lag_eq hτ).symm

/-- **The rate of the clocks**: `dT/dτ = 1 + 1/(e^τ − 1)`, one more than Planck's occupation number. -/
theorem clock_rate {τ : ℝ} (hτ : 0 < τ) : HasDerivAt kuramotoClock (1 + 1 / (exp τ - 1)) τ := by
  have h1 : 0 < exp τ - 1 := by linarith [one_lt_exp_iff.2 hτ]
  have h := ((hasDerivAt_exp τ).sub_const 1).log h1.ne'
  refine h.congr_deriv ?_
  field_simp
  ring

/-- **The rate is the hole's gravity**: `dτ/dT` is the surface gravity of the hole of the rung `e^τ + 1` over that of the hole of the same mass
without spin. -/
theorem rate_is_gravity {τ : ℝ} (hτ : 0 < τ) :
    RH.KerrComplexTime.kp (rungMass (exp τ + 1)) (rungSpin (exp τ + 1)) / RH.KerrComplexTime.kp (rungMass (exp τ + 1)) 0 =
      (1 + 1 / (exp τ - 1))⁻¹ := by
  have h1 : 1 < exp τ := one_lt_exp_iff.2 hτ
  have h0 := exp_pos τ
  obtain ⟨a, b⟩ := rung_horizons (D := exp τ + 1) (by linarith)
  rw [RH.InversionPath.kerrRm_eq_rm] at a
  rw [RH.InversionPath.kerrRp_eq_rp, add_sub_cancel_right] at b
  have hsp : rungSpin (exp τ + 1) ^ 2 = exp τ / 4 := by
    unfold rungSpin; rw [add_sub_cancel_right, div_pow, sq_sqrt h0.le]; norm_num
  have hM : 0 < rungMass (exp τ + 1) := by unfold rungMass; linarith
  have hD : RH.KerrComplexTime.D (rungMass (exp τ + 1)) 0 = rungMass (exp τ + 1) := by
    unfold RH.KerrComplexTime.D
    rw [zero_pow two_ne_zero, sub_zero, sqrt_sq hM.le]
  have hS : RH.KerrComplexTime.kp (rungMass (exp τ + 1)) 0 = 1 / (exp τ + 1) := by
    unfold RH.KerrComplexTime.kp RH.KerrComplexTime.rp RH.KerrComplexTime.rm
    rw [hD]
    unfold rungMass
    field_simp
    ring
  have hK : RH.KerrComplexTime.kp (rungMass (exp τ + 1)) (rungSpin (exp τ + 1)) = (exp τ - 1) / (exp τ * (exp τ + 1)) := by
    unfold RH.KerrComplexTime.kp
    rw [a, b, hsp]
    field_simp
    ring
  have h2 : exp τ - 1 ≠ 0 := by linarith
  rw [hK, hS]
  field_simp
  ring

/-! ## 4. The lag is `ζ` -/

/-- At the area time `s log p` the lag is `−log (1 − p^{−s})`. -/
theorem lag_prime {p s : ℝ} (hp : 1 < p) (hs : 0 < s) : lag (s * log p) = -log (1 - p ^ (-s)) := by
  rw [lag_eq (mul_pos hs (log_pos hp)), rpow_def_of_pos (by linarith), show log p * -s = -(s * log p) by ring]

/-- **The lag is the Bose potential** of OpenAI's pressure measure at energy `log p` and temperature `1/s`. -/
theorem lag_is_potential {p s : ℝ} (hp : 1 < p) (hs : 0 < s) :
    lag (s * log p) = OAI.NumberTheory.ExtendedRiemannHypothesis.BoseMeasure.potential (1 / s) (log p) := by
  rw [lag_prime hp hs, RH.TensorPhysics.potential_primon hp s]

theorem cast_lag (p : Nat.Primes) {s : ℝ} (hs : 0 < s) :
    ((lag (s * log (p : ℕ)) : ℝ) : ℂ) = -Complex.log (1 - ((p : ℕ) : ℂ) ^ (-(s : ℂ))) := by
  have hp1 : (1 : ℝ) < (p : ℕ) := by exact_mod_cast p.2.one_lt
  have h1 : ((p : ℕ) : ℝ) ^ (-s) < 1 := rpow_lt_one_of_one_lt_of_neg hp1 (by linarith)
  have h2 : (((p : ℕ) : ℝ) ^ (-s) : ℝ) = (((p : ℕ) : ℂ) ^ (-(s : ℂ))) := by
    rw [Complex.ofReal_cpow (by linarith)]; push_cast; rfl
  rw [lag_prime hp1 hs, ← h2, Complex.ofReal_neg, Complex.ofReal_log (by linarith)]
  push_cast; rfl

/-- **The lags of all the primes add up to `log ζ(s)`**, for `s > 1`: the exponential of their sum at the area times `s log p` is `ζ(s)`. -/
theorem lag_sum {s : ℝ} (hs : 1 < s) : Complex.exp (∑' p : Nat.Primes, ((lag (s * log (p : ℕ)) : ℝ) : ℂ)) = riemannZeta s := by
  rw [← riemannZeta_eulerProduct_exp_log (s := (s : ℂ)) (by simpa using hs)]
  congr 1
  exact tsum_congr fun p => cast_lag p (by linarith)

/-- **The product over the primes of `e^{lag}` is `ζ(s)`**, for `s > 1`. -/
theorem lag_product {s : ℝ} (hs : 1 < s) :
    HasProd (fun p : Nat.Primes => ((exp (lag (s * log (p : ℕ))) : ℝ) : ℂ)) (riemannZeta s) := by
  have h := riemannZeta_eulerProduct_hasProd (s := (s : ℂ)) (by simpa using hs)
  refine h.congr_fun fun p => ?_
  have hp1 : (1 : ℝ) < (p : ℕ) := by exact_mod_cast p.2.one_lt
  have h1 : ((p : ℕ) : ℝ) ^ (-s) < 1 := rpow_lt_one_of_one_lt_of_neg hp1 (by linarith)
  have h2 : (((p : ℕ) : ℝ) ^ (-s) : ℝ) = (((p : ℕ) : ℂ) ^ (-(s : ℂ))) := by
    rw [Complex.ofReal_cpow (by linarith)]; push_cast; rfl
  rw [lag_prime hp1 (by linarith), exp_neg, exp_log (by linarith), ← h2]
  push_cast; rfl

/-- **The two clocks of the primes.** For a prime `p`, area time and Kuramoto's time are the boost by the same factor `p` in the time `log p`; at every
area time Kuramoto's reads less, at the rate `1 + 1/(e^τ − 1)`, and in the limit of deep layers they agree; and for `s > 1` what they differ by at
the area times `s log p`, over all the primes, is `log ζ(s)`. -/
theorem two_clocks {p : ℕ} (hp : p.Prime) {s : ℝ} (hs : 1 < s) :
    ((∀ D, rungAt 1 D (log p) - 2 = (D - 2) / p) ∧ ∀ τ, exp (τ - log p) = exp τ / p) ∧
      (∀ τ, 0 < τ → kuramotoClock τ < τ ∧ HasDerivAt kuramotoClock (1 + 1 / (exp τ - 1)) τ) ∧
      Tendsto (fun τ => τ - kuramotoClock τ) atTop (𝓝 0) ∧
      Complex.exp (∑' q : Nat.Primes, (((s * log (q : ℕ)) - kuramotoClock (s * log (q : ℕ)) : ℝ) : ℂ)) = riemannZeta s := by
  have h1 : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
  exact ⟨⟨(one_boost h1).1, (one_boost h1).2.1⟩, fun τ hτ => ⟨sub_pos.1 (lag_pos hτ), clock_rate hτ⟩, lag_tendsto, lag_sum hs⟩

end RH.PrimeLayer
