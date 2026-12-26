import Vendor.Whole.Dec25.RootIILimit.HeatLattice
import Vendor.Whole.Dec25.RootIILimit.HeatWave
import Vendor.Whole.Nov17.YmGapNewer.WickAngle
import Vendor.Whole.Dec25.RapidityPause.OwnClock
import Vendor.Whole.Nov21.ModeClock.ModeClock
import Vendor.Whole.Nov19.BoundGivesHeat

/-!
# Over the time `t` no wave of the Gowdy lattice is squeezed by more than the Wick distance `t/2` of the Hecke step at `q = e^t`, and the long waves come as close as you like

The mode of `SpeedFree.lean`, `u'' = −(ω e^{−t})² u`, in its lowest state at the time `0`, and Bogoliubov's pair of `HeatMode.lean`: `‖α‖² − occ = 1`. **Linear lattice only; statements about the solutions of
this ordinary differential equation.** `sqD = 2(kinetic − potential)/W`, `sqC = 2 Re(ū u')`, `W = ω e^{−t}`.

## The theorems about the mode

* **`squeeze_invariant`**: `(1 + 2 occ)² − D² − C² = 1`. `hasDerivAt_pump`, `hasDerivAt_sqD`, `hasDerivAt_sqC`: `(1 + 2 occ)' = D`, `D' = (1 + 2 occ) − 2W C`, `C' = 2W D`.
* **`pump_le_cosh`, `occ_le_sinh`, `al_le_cosh`**: for every frequency and every `t ≥ 0`, `1 + 2 occ ≤ cosh t`, `occ ≤ sinh²(t/2)`, `‖α‖ ≤ cosh (t/2)`. The bound `occ_le` of `HeatMode.lean` is `e^{3t}/(2ω²)`:
  good for fast modes, without limit for slow ones. This one does not see the frequency.
* **`pump_ge`**: `1 + 2 occ ≥ cosh t − (ω²/4)(e^t + (2t² − 2t − 1)e^{−t})`. From it `occ_ge_sinh`: `occ ≥ sinh²(t/2) − ω² t sinh t`; and **`pump_ge_uniform`, `al_ge_cosh`**:
  `(1 − ω²) cosh t ≤ 1 + 2 occ` and `√(1 − ω²) cosh (t/2) ≤ ‖α‖` (for `ω ≤ 1`), with the same factor at every time: a wave with `ω` small is a long wave for ever, because its frequency falls.
* **`occ_isLUB`**: `sinh²(t/2)` is the least upper bound of the flip numbers over all frequencies. So the bound is the best one with no frequency in it.
* **`heat_le_long`**: `heat ≤ (ω/4)(1 − e^{−t})²`, small for slow modes.
* **`lattice_flips`, `lattice_flips_number`**: the two sides for the modes of the linear Gowdy lattice, for every number of points; for the mode `k` the error is `(2πk/L)² t sinh t`.

## The readings with the Hecke step, `Q = e^t`

* **`survival_ge_wick`, `survival_le_wick`**: `cos (wickAngle Q) ≤ 1/‖α‖`, and `1/‖α‖ ≤ cos (wickAngle Q)/√(1 − ω²)` for `ω < 1`. `cos (wickAngle Q) = 2√Q/(Q + 1)` is the contraction of the Hecke step off the vacuum.
  `probability_ge_wick`: the same for the wave function of `HeatWave.lean`. **`1/‖α‖` is a probability for one real oscillator (`psi_survival`) and the size of an amplitude for a pair `k`, `−k` (`geo_zero`: the
  probability of the pair is its square).**
* `occ_le_hecke`: `occ ≤ (Q − 1)²/(4Q)`. **`flip_ratio_le`**, `boltzmann_le_wick`: `occ/(1 + occ)`, the detailed-balance factor of `temp`, is at most `sin² (wickAngle Q)`.
* `al_le_perron`: `2√Q ‖α‖ ≤ Q + 1`. **`al_le_heckePair`**: at the time `2(ρ − ½) log Q`, for a natural `Q ≥ 1` and a real `ρ ≥ ½`, `2√Q ‖α‖ ≤ ‖Q^ρ + Q^{1−ρ}‖`; `al_le_photon`: `ρ = 1`.
* `flip_le_rotation`: the bounds as a rotation by `½ ownTime ½ t` on the clock of `OwnClock.lean`. `al_le_flow`: with the photon's flow of `ModeClock.lean`, `2‖α‖ ≤ ‖flow‖ + ‖flow‖⁻¹` at the time `log Q`.

## How thin each is

The invariant is the conservation of `Im(ū u')` (`wronskian`), squared. What is about the mode is the comparison `|(1 + 2 occ)'| ≤ √((1 + 2 occ)² − 1)`, which uses of the frequency only that `W' = −W`, and the lower
bound, which uses `W = ω e^{−t}` itself (`|C| ≤ ω t`). **All the readings are identities of hyperbolic functions put on top of these two**: `Q` is the name given to `e^t`, and no Hecke operator acts on a mode. What
they add is that the number is the same one: `1/cosh (½ log Q)`. At `t = 0` the upper bounds are the equalities `0 = 0` and `1 = 1`.

## The reading, which is not a theorem

The time `t` of the Gowdy lattice stands where `log q` stands in the Hecke step. A wave so long that it does not turn during the time `t` is squeezed by the Wick distance `t/2 = ½ log q`, and no mode is squeezed more. A
fast mode turns and hardly flips. In `BoundGivesHeat.lean` the same functions measure a zero: `normSq_heckePair` is `4q (sinh²((Re ρ − ½) log q) + cos²(Im ρ log q))`, so the real part of `(ρ − ½) log q` is its heat and
the imaginary part its turn (`pairWithin_iff`; `HeatStep.heat` and `cold` are the same split for a window). `HorizonHecke.temp_ratio` has the same number as the ratio of a hole's two temperatures.

**Not claimed**: that a mode of the lattice is a zero or an eigenfunction of a Hecke operator; that the Hecke operator comes from the lattice; anything about the table, the interacting lattice; that `e^t` is a prime (it is a real
number, and `al_le_heckePair` only evaluates at the time `2(ρ − ½) log Q`). No input of Root II is discharged.

Used by name: `Mode`, `freq`, `en`, `wronskian`, `hasDerivAt_freq` (`SpeedFree.lean`); `al`, `occ`, `heat`, `temp`, `bogoliubov`, `heat_eq_occ`, `occ_eq`, `occ_zero`, `occ_nonneg`, `freq_pos`, `hasDerivAt_occ`,
`detailed_balance` (`HeatMode.lean`); `ground`, `psi`, `psi_survival` (`HeatWave.lean`); `exists_mode`, `LatModes`, `latFreq`, `latFreq_le`, `latFreq_pos` (`HeatLattice.lean`); `wickAngle`, `cos_gd`, `sin_gd`,
`cosh_half_log`, `sinh_half_log`, `cos_wickAngle` (`WickAngle.lean`); `ownTime`, `boost_is_rotation` (`OwnClock.lean`); `flow`, `photon_at_prime` (`ModeClock.lean`); `heckePair`, `normSq_heckePair`
(`BoundGivesHeat.lean`). New: the statements above.
-/

set_option autoImplicit false

noncomputable section

namespace RH.GravityLaw.RootIILimit.Heat

open Set Filter Topology RH.GravityLaw.RootIILimit.Free

/-! ## 1. The invariant and the three derivatives -/

/-- Twice the kinetic energy less twice the potential energy, over the frequency. -/
def sqD (ω : ℝ) (a b p q : ℝ → ℝ) (t : ℝ) : ℝ := (p t ^ 2 + q t ^ 2 - freq ω t ^ 2 * (a t ^ 2 + b t ^ 2)) / freq ω t

/-- `2 Re(ū u')`. -/
def sqC (a b p q : ℝ → ℝ) (t : ℝ) : ℝ := 2 * (a t * p t + b t * q t)

/-- A function that starts lower and whose slope is never larger on `[0, t]` ends lower. -/
theorem le_of_slope_le {f g f' g' : ℝ → ℝ} (hf : ∀ s, HasDerivAt f (f' s) s) (hg : ∀ s, HasDerivAt g (g' s) s) (h0 : f 0 ≤ g 0) (h : ∀ s, 0 ≤ s → f' s ≤ g' s) {t : ℝ}
    (ht : 0 ≤ t) : f t ≤ g t :=
  image_le_of_deriv_right_le_deriv_boundary (fun s _ => (hf s).continuousAt.continuousWithinAt) (fun s _ => (hf s).hasDerivWithinAt) h0
    (fun s _ => (hg s).continuousAt.continuousWithinAt) (fun s _ => (hg s).hasDerivWithinAt) (fun s hs => h s hs.1) (right_mem_Icc.2 ht)

theorem sinh_half_sq (t : ℝ) : Real.sinh (t / 2) ^ 2 = (Real.cosh t - 1) / 2 := by
  have h1 := Real.cosh_two_mul (t / 2)
  have h2 := Real.cosh_sq (t / 2)
  rw [mul_div_cancel₀ _ two_ne_zero] at h1
  linarith

theorem cosh_half_sq (t : ℝ) : Real.cosh (t / 2) ^ 2 = (Real.cosh t + 1) / 2 := by
  rw [Real.cosh_sq, sinh_half_sq]; ring

section mode

variable {ω : ℝ} (hω : 0 < ω) {a b p q : ℝ → ℝ} (H : Mode ω a b p q)
include hω H

theorem pump_eq (t : ℝ) : 1 + 2 * occ ω a b p q t = (p t ^ 2 + q t ^ 2 + freq ω t ^ 2 * (a t ^ 2 + b t ^ 2)) / freq ω t := by
  rw [occ_eq hω H, en]; ring

/-- **The invariant**: `(1 + 2 occ)² − D² − C² = 1`. It is the conservation of `Im(ū u')`, squared. -/
theorem squeeze_invariant (t : ℝ) : (1 + 2 * occ ω a b p q t) ^ 2 - sqD ω a b p q t ^ 2 - sqC a b p q t ^ 2 = 1 := by
  have hW := (freq_pos hω t).ne'
  have w := wronskian hω H t
  rw [pump_eq hω H, sqD, sqC]
  field_simp
  linear_combination 4 * freq ω t ^ 2 * (a t * q t - b t * p t - 1 / 2) * w

theorem hasDerivAt_pump (t : ℝ) : HasDerivAt (fun s => 1 + 2 * occ ω a b p q s) (sqD ω a b p q t) t :=
  (((hasDerivAt_occ hω H t).const_mul 2).const_add 1).congr_deriv (by rw [sqD]; ring)

theorem hasDerivAt_sqD (t : ℝ) : HasDerivAt (sqD ω a b p q) (1 + 2 * occ ω a b p q t - 2 * freq ω t * sqC a b p q t) t := by
  have hW := (freq_pos hω t).ne'
  have h := ((((H.dp t).pow 2).add ((H.dq t).pow 2)).sub (((hasDerivAt_freq ω t).pow 2).mul (((H.da t).pow 2).add ((H.db t).pow 2)))).div (hasDerivAt_freq ω t) hW
  refine h.congr_deriv ?_
  rw [pump_eq hω H, sqC]
  simp only [Pi.add_apply, Pi.pow_apply, Pi.sub_apply, Pi.mul_apply]
  field_simp
  push_cast
  ring

theorem hasDerivAt_sqC (t : ℝ) : HasDerivAt (sqC a b p q) (2 * freq ω t * sqD ω a b p q t) t := by
  have hW := (freq_pos hω t).ne'
  refine ((((H.da t).mul (H.dp t)).add ((H.db t).mul (H.dq t))).const_mul 2).congr_deriv ?_
  rw [sqD]; field_simp; ring

theorem pump_zero : 1 + 2 * occ ω a b p q 0 = 1 := by rw [occ_zero hω H]; ring

omit hω in
theorem sqC_zero : sqC a b p q 0 = 0 := by rw [sqC, H.p0, H.b0]; ring

theorem sqD_zero : sqD ω a b p q 0 = 0 := by
  have h := squeeze_invariant hω H 0
  rw [pump_zero hω H, sqC_zero H] at h
  exact pow_eq_zero_iff two_ne_zero |>.1 (by linarith)

/-! ## 2. No mode is squeezed more than the Wick distance `t/2` -/

/-- **`1 + 2 occ ≤ cosh t`**, for every frequency. -/
theorem pump_le_cosh {t : ℝ} (ht : 0 ≤ t) : 1 + 2 * occ ω a b p q t ≤ Real.cosh t := by
  have key : ∀ ε : ℝ, 0 < ε → 1 + 2 * occ ω a b p q t ≤ Real.cosh ((1 + ε) * t + ε) := fun ε hε => by
    have hB : ∀ s, HasDerivAt (fun s => Real.cosh ((1 + ε) * s + ε)) (Real.sinh ((1 + ε) * s + ε) * (1 + ε)) s := fun s => by
      have k : HasDerivAt (fun s => (1 + ε) * s + ε) (1 + ε) s := by simpa using ((hasDerivAt_id s).const_mul (1 + ε)).add_const ε
      exact k.cosh
    refine image_le_of_deriv_right_lt_deriv_boundary (f := fun s => 1 + 2 * occ ω a b p q s) (f' := sqD ω a b p q) (a := 0) (b := t)
      (fun s _ => (hasDerivAt_pump hω H s).continuousAt.continuousWithinAt) (fun s _ => (hasDerivAt_pump hω H s).hasDerivWithinAt) ?_ hB ?_ (right_mem_Icc.2 ht)
    · rw [pump_zero hω H]; exact Real.one_le_cosh _
    · intro s hs e
      beta_reduce at e
      have i := squeeze_invariant hω H s
      rw [e, Real.cosh_sq] at i
      have hs0 : 0 ≤ s := hs.1
      have pos : 0 < Real.sinh ((1 + ε) * s + ε) := Real.sinh_pos_iff.2 (by positivity)
      have d : sqD ω a b p q s ≤ Real.sinh ((1 + ε) * s + ε) := le_of_sq_le_sq (by nlinarith [sq_nonneg (sqC a b p q s)]) pos.le
      nlinarith
  have lim : Tendsto (fun ε : ℝ => Real.cosh ((1 + ε) * t + ε)) (𝓝[>] 0) (𝓝 (Real.cosh t)) := by
    have c : Continuous fun ε : ℝ => Real.cosh ((1 + ε) * t + ε) := by fun_prop
    have := c.tendsto 0
    simp only [add_zero, one_mul] at this
    exact this.mono_left nhdsWithin_le_nhds
  exact ge_of_tendsto lim (eventually_nhdsWithin_of_forall fun ε hε => key ε hε)

/-- **The flip number of a mode at the time `t` is at most `sinh²(t/2)`**, for every frequency and every `t ≥ 0`. -/
theorem occ_le_sinh {t : ℝ} (ht : 0 ≤ t) : occ ω a b p q t ≤ Real.sinh (t / 2) ^ 2 := by
  have := pump_le_cosh hω H ht
  rw [sinh_half_sq]; linarith

theorem al_sq (t : ℝ) : ‖al ω a b p q t‖ ^ 2 = 1 + occ ω a b p q t := by linarith [bogoliubov hω H t]

theorem al_pos (t : ℝ) : 0 < ‖al ω a b p q t‖ := by
  have h := al_sq hω H t
  have h0 := occ_nonneg ω a b p q t
  refine (norm_nonneg _).lt_of_ne fun e => ?_
  rw [← e] at h; linarith

/-- **`‖α‖ ≤ cosh (t/2)`.** -/
theorem al_le_cosh {t : ℝ} (ht : 0 ≤ t) : ‖al ω a b p q t‖ ≤ Real.cosh (t / 2) := by
  refine le_of_sq_le_sq ?_ (Real.cosh_pos _).le
  rw [al_sq hω H, Real.cosh_sq]
  linarith [occ_le_sinh hω H ht]

/-! ## 3. The long waves come as close to it as you like (no mode reaches it for `t > 0`) -/

theorem abs_sqD_le {t : ℝ} (ht : 0 ≤ t) : |sqD ω a b p q t| ≤ Real.sinh t := by
  have h1 := pump_le_cosh hω H ht
  have h2 := occ_nonneg ω a b p q t
  have h3 := squeeze_invariant hω H t
  have h4 := Real.cosh_sq t
  exact abs_le_of_sq_le_sq (by nlinarith [sq_nonneg (sqC a b p q t)]) (Real.sinh_nonneg_iff.2 ht)

/-- `|2 Re(ū u')| ≤ ω t`. -/
theorem abs_sqC_le {t : ℝ} (ht : 0 ≤ t) : |sqC a b p q t| ≤ ω * t := by
  have b1 : ∀ s, 0 ≤ s → |2 * freq ω s * sqD ω a b p q s| ≤ ω := fun s hs => by
    have hW := freq_pos hω s
    rw [abs_mul, abs_of_pos (by positivity)]
    calc 2 * freq ω s * |sqD ω a b p q s| ≤ 2 * freq ω s * Real.sinh s := by gcongr; exact abs_sqD_le hω H hs
      _ = ω * (1 - Real.exp (-s) ^ 2) := by
        have e : Real.exp (-s) * Real.exp s = 1 := by rw [← Real.exp_add]; simp
        rw [freq, Real.sinh_eq]; linear_combination ω * e
      _ ≤ ω := by nlinarith [sq_nonneg (Real.exp (-s))]
  have lin : ∀ c s : ℝ, HasDerivAt (fun s => c * s) c s := fun c s => by simpa using (hasDerivAt_id s).const_mul c
  rw [abs_le]
  constructor
  · have := le_of_slope_le (lin (-ω)) (hasDerivAt_sqC hω H) (by rw [sqC_zero H]; simp) (fun s hs => (abs_le.1 (b1 s hs)).1) ht
    linarith
  · exact le_of_slope_le (hasDerivAt_sqC hω H) (lin ω) (by rw [sqC_zero H]; simp) (fun s hs => (abs_le.1 (b1 s hs)).2) ht

/-- **The long-wave side, in closed form**: `1 + 2 occ` is below `cosh t` by at most `(ω²/4)(e^t + (2t² − 2t − 1)e^{−t})`. -/
theorem pump_ge {t : ℝ} (ht : 0 ≤ t) :
    Real.cosh t - ω ^ 2 / 4 * (Real.exp t + (2 * t ^ 2 - 2 * t - 1) * Real.exp (-t)) ≤ 1 + 2 * occ ω a b p q t := by
  have ee : ∀ s : ℝ, Real.exp (-s) * Real.exp s = 1 := fun s => by rw [← Real.exp_add]; simp
  have dn : ∀ s : ℝ, HasDerivAt (fun s => Real.exp (-s)) (-Real.exp (-s)) s := fun s => by simpa using (hasDerivAt_id s).neg.exp
  -- the growing part
  have h1 := le_of_slope_le (f := fun s => 1 - ω ^ 2 * ((1 - (1 + 2 * s) * Real.exp (-s) ^ 2) / 2)) (g := fun s => Real.exp (-s) * (1 + 2 * occ ω a b p q s + sqD ω a b p q s))
    (f' := fun s => -(2 * ω ^ 2 * s * Real.exp (-s) ^ 2)) (g' := fun s => -(2 * Real.exp (-s) * freq ω s * sqC a b p q s))
    (fun s => by
      have k : HasDerivAt (fun s : ℝ => 1 + 2 * s) 2 s := by simpa using ((hasDerivAt_id s).const_mul 2).const_add 1
      refine ((((k.mul ((dn s).pow 2)).const_sub 1).div_const 2).const_mul (ω ^ 2)).const_sub 1 |>.congr_deriv ?_
      simp only [Pi.pow_apply]; push_cast; ring)
    (fun s => ((dn s).mul ((hasDerivAt_pump hω H s).add (hasDerivAt_sqD hω H s))).congr_deriv (by simp only [Pi.add_apply]; ring))
    (by rw [pump_zero hω H, sqD_zero hω H]; simp)
    (fun s hs => by
      have c := (abs_le.1 (abs_sqC_le hω H hs)).2
      have hx := Real.exp_pos (-s)
      have := mul_le_mul_of_nonneg_left c (show 0 ≤ 2 * Real.exp (-s) * freq ω s by have := freq_pos hω s; positivity)
      have e : 2 * Real.exp (-s) * freq ω s * (ω * s) = 2 * ω ^ 2 * s * Real.exp (-s) ^ 2 := by rw [freq]; ring
      linarith) ht
  -- the falling part
  have h2 := le_of_slope_le (f := fun s => 1 - ω ^ 2 * s ^ 2) (g := fun s => Real.exp s * (1 + 2 * occ ω a b p q s - sqD ω a b p q s))
    (f' := fun s => -(2 * ω ^ 2 * s)) (g' := fun s => 2 * ω * sqC a b p q s)
    (fun s => ((((hasDerivAt_id s).pow 2).const_mul (ω ^ 2)).const_sub 1).congr_deriv (by simp; ring))
    (fun s => ((Real.hasDerivAt_exp s).mul ((hasDerivAt_pump hω H s).sub (hasDerivAt_sqD hω H s))).congr_deriv (by
      simp only [Pi.sub_apply]; rw [freq]; linear_combination 2 * ω * sqC a b p q s * ee s))
    (by rw [pump_zero hω H, sqD_zero hω H]; simp)
    (fun s hs => by
      have c := (abs_le.1 (abs_sqC_le hω H hs)).1
      nlinarith) ht
  beta_reduce at h1 h2
  have e := ee t
  have hx := Real.exp_pos t
  have hy := Real.exp_pos (-t)
  rw [Real.cosh_eq]
  set x := Real.exp t
  set y := Real.exp (-t)
  set X := 1 + 2 * occ ω a b p q t
  set D := sqD ω a b p q t
  have k1 := mul_le_mul_of_nonneg_left h1 hx.le
  have k2 := mul_le_mul_of_nonneg_left h2 hy.le
  have l1 : x * (y * (X + D)) = X + D := by linear_combination (X + D) * e
  have l2 : y * (x * (X - D)) = X - D := by linear_combination (X - D) * e
  have l3 : x * (1 - ω ^ 2 * ((1 - (1 + 2 * t) * y ^ 2) / 2)) = x - ω ^ 2 * ((x - (1 + 2 * t) * y) / 2) := by
    linear_combination ω ^ 2 * (1 + 2 * t) / 2 * y * e
  rw [l1, l3] at k1
  rw [l2] at k2
  linarith

/-- **The long-wave side, uniform in the time**: `(1 − ω²) cosh t ≤ 1 + 2 occ` for every `t ≥ 0`. It says nothing for `ω ≥ 1`. -/
theorem pump_ge_uniform {t : ℝ} (ht : 0 ≤ t) : (1 - ω ^ 2) * Real.cosh t ≤ 1 + 2 * occ ω a b p q t := by
  refine le_trans ?_ (pump_ge hω H ht)
  have e : Real.exp (-t) * Real.exp t = 1 := by rw [← Real.exp_add]; simp
  have h := Real.quadratic_le_exp_of_nonneg (show 0 ≤ 2 * t by positivity)
  rw [two_mul, Real.exp_add] at h
  have hy := Real.exp_pos (-t)
  rw [Real.cosh_eq]
  set x := Real.exp t
  set y := Real.exp (-t)
  have k : (2 * t ^ 2 - 2 * t - 3) * y ≤ x := by
    have := mul_le_mul_of_nonneg_left (show 2 * t ^ 2 - 2 * t - 3 ≤ x * x by nlinarith) hy.le
    calc _ = y * (2 * t ^ 2 - 2 * t - 3) := by ring
      _ ≤ y * (x * x) := this
      _ = x := by linear_combination x * e
  nlinarith [mul_le_mul_of_nonneg_left k (sq_nonneg ω)]

/-- **The flip number of a long wave is `sinh²(t/2)` up to `ω² t sinh t`.** It says nothing once `ω² t sinh t ≥ sinh²(t/2)`. -/
theorem occ_ge_sinh {t : ℝ} (ht : 0 ≤ t) : Real.sinh (t / 2) ^ 2 - ω ^ 2 * t * Real.sinh t ≤ occ ω a b p q t := by
  have h := pump_ge hω H ht
  have e : Real.exp (-t) * Real.exp t = 1 := by rw [← Real.exp_add]; simp
  have hx := Real.exp_pos t
  have hy := Real.exp_pos (-t)
  have u1 := Real.quadratic_le_exp_of_nonneg (show 0 ≤ 2 * t by positivity)
  have u2 := Real.add_one_le_exp (-(2 * t))
  rw [show -(2 * t) = -t + -t by ring, Real.exp_add] at u2
  rw [two_mul, Real.exp_add] at u1
  have k : Real.exp t + (2 * t ^ 2 - 2 * t - 1) * Real.exp (-t) ≤ 4 * t * (Real.exp t - Real.exp (-t)) := by
    set x := Real.exp t
    set y := Real.exp (-t)
    rcases le_total 1 (4 * t) with c | c
    · have m : (1 - 4 * t) * (x * x) + (2 * t ^ 2 + 2 * t - 1) ≤ 0 := by
        have := mul_le_mul_of_nonneg_left u1 (show 0 ≤ 4 * t - 1 by linarith)
        nlinarith [pow_nonneg ht 3, sq_nonneg t]
      have := mul_nonpos_of_nonneg_of_nonpos hy.le m
      have r : y * ((1 - 4 * t) * (x * x) + (2 * t ^ 2 + 2 * t - 1)) = (1 - 4 * t) * x + (2 * t ^ 2 + 2 * t - 1) * y := by linear_combination (1 - 4 * t) * x * e
      linarith
    · have m : (1 - 4 * t) + (2 * t ^ 2 + 2 * t - 1) * (y * y) ≤ 0 := by
        have := mul_le_mul_of_nonneg_left u2 (show 0 ≤ 1 - 2 * t - 2 * t ^ 2 by nlinarith)
        nlinarith [pow_nonneg ht 3, sq_nonneg t]
      have := mul_nonpos_of_nonneg_of_nonpos hx.le m
      have r : x * ((1 - 4 * t) + (2 * t ^ 2 + 2 * t - 1) * (y * y)) = (1 - 4 * t) * x + (2 * t ^ 2 + 2 * t - 1) * y := by linear_combination (2 * t ^ 2 + 2 * t - 1) * y * e
      linarith
  have k' := mul_le_mul_of_nonneg_left k (sq_nonneg ω)
  rw [sinh_half_sq, Real.sinh_eq]
  linarith

/-- **The two sides for a wave with `ω < 1`, at every time**: `√(1 − ω²) cosh (t/2) ≤ ‖α‖`. -/
theorem al_ge_cosh {t : ℝ} (ht : 0 ≤ t) (h1 : ω ≤ 1) : √(1 - ω ^ 2) * Real.cosh (t / 2) ≤ ‖al ω a b p q t‖ := by
  have h0 : 0 ≤ 1 - ω ^ 2 := by nlinarith
  refine le_of_sq_le_sq ?_ (norm_nonneg _)
  rw [mul_pow, Real.sq_sqrt h0, al_sq hω H, cosh_half_sq]
  nlinarith [pump_ge_uniform hω H ht]

end mode

/-- **`sinh²(t/2)` is the best bound**: it is the least upper bound of the flip numbers at the time `t` over all frequencies. -/
theorem occ_isLUB {t : ℝ} (ht : 0 ≤ t) : IsLUB {N | ∃ ω a b p q, 0 < ω ∧ Mode ω a b p q ∧ occ ω a b p q t = N} (Real.sinh (t / 2) ^ 2) := by
  constructor
  · rintro N ⟨ω, a, b, p, q, hω, H, rfl⟩
    exact occ_le_sinh hω H ht
  · intro B hB
    refine le_of_forall_pos_le_add fun ε hε => ?_
    set c := t * Real.sinh t with hc
    have c0 : 0 ≤ c := mul_nonneg ht (Real.sinh_nonneg_iff.2 ht)
    have hω : 0 < √(ε / (c + 1)) := Real.sqrt_pos.2 (by positivity)
    obtain ⟨a, b, p, q, H⟩ := exists_mode hω
    have h1 := occ_ge_sinh hω H ht
    have h2 := hB ⟨_, a, b, p, q, hω, H, rfl⟩
    rw [Real.sq_sqrt (by positivity), mul_assoc, ← hc] at h1
    have h3 : ε / (c + 1) * c ≤ ε := by rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]; nlinarith
    linarith

/-! ## 4. The Hecke step at `q = e^t` -/

/-- The contraction of the Hecke step at `q = e^t` off the vacuum is `1/cosh (t/2)`. -/
theorem cos_wick_exp (t : ℝ) : Real.cos (WickAngle.wickAngle (Real.exp t)) = 1 / Real.cosh (t / 2) := by
  rw [WickAngle.wickAngle, Real.log_exp, WickAngle.cos_gd]

theorem sin_wick_exp (t : ℝ) : Real.sin (WickAngle.wickAngle (Real.exp t)) = Real.tanh (t / 2) := by
  rw [WickAngle.wickAngle, Real.log_exp, WickAngle.sin_gd]

section hecke

variable {ω : ℝ} (hω : 0 < ω) {a b p q : ℝ → ℝ} (H : Mode ω a b p q)
include hω H

/-- The bound on the flips at `Q = e^t`: `occ ≤ (Q − 1)²/(4Q)`. -/
theorem occ_le_hecke {t : ℝ} (ht : 0 ≤ t) : occ ω a b p q t ≤ (Real.exp t - 1) ^ 2 / (4 * Real.exp t) := by
  refine (occ_le_sinh hω H ht).trans (le_of_eq ?_)
  have h := WickAngle.sinh_half_log (Real.exp_pos t)
  rw [Real.log_exp] at h
  rw [h, div_pow, mul_pow, Real.sq_sqrt (Real.exp_pos t).le]
  norm_num

/-- **`1/‖α‖` is at least the contraction of the Hecke step at `q = e^t` off the vacuum**, for every mode. (`1/‖α‖` is the probability that one real oscillator is still in its lowest state, and the
size of the amplitude for a pair `k`, `−k`.) -/
theorem survival_ge_wick {t : ℝ} (ht : 0 ≤ t) : Real.cos (WickAngle.wickAngle (Real.exp t)) ≤ 1 / ‖al ω a b p q t‖ := by
  rw [cos_wick_exp]
  exact one_div_le_one_div_of_le (al_pos hω H t) (al_le_cosh hω H ht)

/-- **For a slow mode it is at most that contraction over `√(1 − ω²)`**, at every time. -/
theorem survival_le_wick {t : ℝ} (ht : 0 ≤ t) (h1 : ω < 1) : 1 / ‖al ω a b p q t‖ ≤ Real.cos (WickAngle.wickAngle (Real.exp t)) / √(1 - ω ^ 2) := by
  have h0 : 0 < √(1 - ω ^ 2) := Real.sqrt_pos.2 (by nlinarith)
  have hc := Real.cosh_pos (t / 2)
  rw [cos_wick_exp, div_div, mul_comm]
  exact one_div_le_one_div_of_le (by positivity) (al_ge_cosh hω H ht h1.le)

/-- **The probability itself** (`psi_survival`): the wave function of the mode is in the lowest state of the time `t` with probability at least the contraction `2√Q/(Q + 1)`, `Q = e^t`. -/
theorem probability_ge_wick {t : ℝ} (ht : 0 ≤ t) :
    2 * √(Real.exp t) / (Real.exp t + 1) ≤ ‖∫ x, (ground (freq ω t) x : ℂ) * psi a b p q t x‖ ^ 2 := by
  rw [psi_survival hω H, ← WickAngle.cos_wickAngle (Real.exp_pos t)]
  exact survival_ge_wick hω H ht

/-- **The detailed-balance factor of a mode is at most `sin²` of the Wick angle.** -/
theorem flip_ratio_le {t : ℝ} (ht : 0 ≤ t) : occ ω a b p q t / (1 + occ ω a b p q t) ≤ Real.sin (WickAngle.wickAngle (Real.exp t)) ^ 2 := by
  have h0 := occ_nonneg ω a b p q t
  have h1 := occ_le_sinh hω H ht
  rw [sin_wick_exp, Real.tanh_eq_sinh_div_cosh, div_pow, Real.cosh_sq, div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith

/-- The same with the temperature of `HeatMode.lean`: the Boltzmann factor of a mode that has flipped. -/
theorem boltzmann_le_wick {t : ℝ} (ht : 0 ≤ t) (h : 0 < occ ω a b p q t) :
    Real.exp (-(freq ω t / temp (freq ω t) (occ ω a b p q t))) ≤ Real.sin (WickAngle.wickAngle (Real.exp t)) ^ 2 := by
  rw [← (detailed_balance (freq_pos hω t) h).1 rfl]
  exact flip_ratio_le hω H ht

/-- `2√Q ‖α‖ ≤ Q + 1` at `Q = e^t`. -/
theorem al_le_perron {t : ℝ} (ht : 0 ≤ t) : 2 * √(Real.exp t) * ‖al ω a b p q t‖ ≤ Real.exp t + 1 := by
  have h := al_le_cosh hω H ht
  have k := WickAngle.cosh_half_log (Real.exp_pos t)
  rw [Real.log_exp] at k
  have hs : 0 < √(Real.exp t) := Real.sqrt_pos.2 (Real.exp_pos t)
  rw [k, le_div_iff₀ (by positivity)] at h
  linarith

/-- **`2√Q ‖α‖` at the time `2(ρ − ½) log Q` is at most the Hecke pair `Q^ρ + Q^{1−ρ}`**, for a natural `Q ≥ 1` and a real `ρ ≥ ½`. Such a `ρ` is not a nontrivial zero: `heckePair` is used here as a function of `ρ`, not as the
eigenvalue at a zero. -/
theorem al_le_heckePair {Q : ℕ} (hQ : 1 ≤ Q) {ρ : ℝ} (hρ : 1 / 2 ≤ ρ) :
    2 * √(Q : ℝ) * ‖al ω a b p q (2 * ((ρ - 1 / 2) * Real.log Q))‖ ≤ ‖RH.BoundGivesHeat.heckePair Q (ρ : ℂ)‖ := by
  have hl : 0 ≤ Real.log Q := Real.log_nonneg (by exact_mod_cast hQ)
  have h := al_le_cosh hω H (show 0 ≤ 2 * ((ρ - 1 / 2) * Real.log Q) from mul_nonneg two_pos.le (mul_nonneg (by linarith) hl))
  rw [mul_div_cancel_left₀ _ two_ne_zero] at h
  refine le_of_sq_le_sq ?_ (norm_nonneg _)
  rw [← Complex.normSq_eq_norm_sq, RH.BoundGivesHeat.normSq_heckePair (by omega), Complex.ofReal_re, Complex.ofReal_im, zero_mul, Real.cos_zero, one_pow, ← Real.cosh_sq,
    mul_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg Q)]
  have h2 := pow_le_pow_left₀ (norm_nonneg _) h 2
  have h3 : (0 : ℝ) ≤ 2 ^ 2 * Q := by positivity
  linarith [mul_le_mul_of_nonneg_left h2 h3]

/-- **At the photon `ρ = 1`**: over the time `log Q` of a natural `Q ≥ 1`, `2√Q ‖α‖ ≤ ‖heckePair Q 1‖ = Q + 1`. -/
theorem al_le_photon {Q : ℕ} (hQ : 1 ≤ Q) :
    2 * √(Q : ℝ) * ‖al ω a b p q (Real.log Q)‖ ≤ ‖RH.BoundGivesHeat.heckePair Q 1‖ ∧ RH.BoundGivesHeat.heckePair Q 1 = (Q : ℂ) + 1 := by
  constructor
  · have h := al_le_heckePair hω H hQ (ρ := 1) (by norm_num)
    rwa [show 2 * (((1 : ℝ) - 1 / 2) * Real.log Q) = Real.log Q by ring, Complex.ofReal_one] at h
  · simp [RH.BoundGivesHeat.heckePair]

/-- **A bound on the heat that is small for slow modes**: `heat ≤ (ω/4)(1 − e^{−t})²`. -/
theorem heat_le_long {t : ℝ} (ht : 0 ≤ t) : heat ω a b p q t ≤ ω / 4 * (1 - Real.exp (-t)) ^ 2 := by
  rw [heat_eq_occ hω H]
  refine (mul_le_mul_of_nonneg_left (occ_le_sinh hω H ht) (freq_pos hω t).le).trans (le_of_eq ?_)
  have e : Real.exp (-t) * Real.exp t = 1 := by rw [← Real.exp_add]; simp
  rw [sinh_half_sq, Real.cosh_eq, freq]
  linear_combination ω / 4 * e

/-- **On the other clock**: with `τ = ownTime ½ t`, the flips are at most those of a rotation by `τ/2` (two inequalities, not an identity). -/
theorem flip_le_rotation {t : ℝ} (ht : 0 ≤ t) :
    Real.cos (1 / 2 * RH.RapidityPause.ownTime (1 / 2) t) ≤ 1 / ‖al ω a b p q t‖ ∧
    occ ω a b p q t / (1 + occ ω a b p q t) ≤ Real.sin (1 / 2 * RH.RapidityPause.ownTime (1 / 2) t) ^ 2 := by
  obtain ⟨h1, h2⟩ := RH.RapidityPause.boost_is_rotation (κ := 1 / 2) (by norm_num) t
  rw [← h1, ← h2, show 1 / 2 * t = t / 2 by ring, ← cos_wick_exp, ← sin_wick_exp]
  exact ⟨survival_ge_wick hω H ht, flip_ratio_le hω H ht⟩

/-- **The photon's flow bounds `α`**: at the time `log Q`, `2‖α‖ ≤ ‖flow 1 (log Q)‖ + ‖flow 1 (log Q)‖⁻¹`, and the flow there is `√Q`. -/
theorem al_le_flow {Q : ℝ} (hQ : 1 ≤ Q) :
    2 * ‖al ω a b p q (Real.log Q)‖ ≤ ‖RH.ModeClock.flow 1 (Real.log Q)‖ + ‖RH.ModeClock.flow 1 (Real.log Q)‖⁻¹ ∧ RH.ModeClock.flow 1 (Real.log Q) = (√Q : ℂ) := by
  have hQ0 : 0 < Q := by linarith
  refine ⟨?_, RH.ModeClock.photon_at_prime hQ0⟩
  have h := al_le_cosh hω H (Real.log_nonneg hQ)
  rw [RH.ModeClock.photon_at_prime hQ0, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  rw [show Real.log Q / 2 = Real.log √Q by rw [Real.log_sqrt hQ0.le], Real.cosh_log (Real.sqrt_pos.2 hQ0)] at h
  linarith

end hecke

/-! ## 5. The lattice -/

/-- **On the linear lattice**: each mode `k` has at most `sinh²(t/2)` flips, and at least that less `Ω² t sinh t` when its frequency is at most `Ω`. -/
theorem lattice_flips {L : ℝ} (hL : 0 < L) {n : ℕ} {a b p q : ℕ → ℝ → ℝ} (H : LatModes L n a b p q) {t : ℝ} (ht : 0 ≤ t) {k : ℕ} (hk : k ∈ Finset.Icc 1 n) {Ω : ℝ}
    (hΩ : latFreq L n k ≤ Ω) :
    Real.sinh (t / 2) ^ 2 - Ω ^ 2 * t * Real.sinh t ≤ occ (latFreq L n k) (a k) (b k) (p k) (q k) t ∧
    occ (latFreq L n k) (a k) (b k) (p k) (q k) t ≤ Real.sinh (t / 2) ^ 2 := by
  have hω := latFreq_pos hL (Finset.mem_Icc.1 hk).1 (Finset.mem_Icc.1 hk).2
  have hs := Real.sinh_nonneg_iff.2 ht
  refine ⟨le_trans ?_ (occ_ge_sinh hω (H k hk) ht), occ_le_sinh hω (H k hk) ht⟩
  gcongr

/-- The same with the mode's number, for every number of points: the error is `(2πk/L)² t sinh t`. -/
theorem lattice_flips_number {L : ℝ} (hL : 0 < L) {n : ℕ} {a b p q : ℕ → ℝ → ℝ} (H : LatModes L n a b p q) {t : ℝ} (ht : 0 ≤ t) {k : ℕ} (hk : k ∈ Finset.Icc 1 n) :
    Real.sinh (t / 2) ^ 2 - (2 * Real.pi * k / L) ^ 2 * t * Real.sinh t ≤ occ (latFreq L n k) (a k) (b k) (p k) (q k) t ∧
    occ (latFreq L n k) (a k) (b k) (p k) (q k) t ≤ Real.sinh (t / 2) ^ 2 :=
  lattice_flips hL H ht hk (latFreq_le hL)

end RH.GravityLaw.RootIILimit.Heat

#print axioms RH.GravityLaw.RootIILimit.Heat.squeeze_invariant
#print axioms RH.GravityLaw.RootIILimit.Heat.hasDerivAt_pump
#print axioms RH.GravityLaw.RootIILimit.Heat.hasDerivAt_sqD
#print axioms RH.GravityLaw.RootIILimit.Heat.hasDerivAt_sqC
#print axioms RH.GravityLaw.RootIILimit.Heat.pump_le_cosh
#print axioms RH.GravityLaw.RootIILimit.Heat.occ_le_sinh
#print axioms RH.GravityLaw.RootIILimit.Heat.al_le_cosh
#print axioms RH.GravityLaw.RootIILimit.Heat.pump_ge
#print axioms RH.GravityLaw.RootIILimit.Heat.pump_ge_uniform
#print axioms RH.GravityLaw.RootIILimit.Heat.occ_ge_sinh
#print axioms RH.GravityLaw.RootIILimit.Heat.al_ge_cosh
#print axioms RH.GravityLaw.RootIILimit.Heat.occ_isLUB
#print axioms RH.GravityLaw.RootIILimit.Heat.occ_le_hecke
#print axioms RH.GravityLaw.RootIILimit.Heat.survival_ge_wick
#print axioms RH.GravityLaw.RootIILimit.Heat.survival_le_wick
#print axioms RH.GravityLaw.RootIILimit.Heat.probability_ge_wick
#print axioms RH.GravityLaw.RootIILimit.Heat.flip_ratio_le
#print axioms RH.GravityLaw.RootIILimit.Heat.boltzmann_le_wick
#print axioms RH.GravityLaw.RootIILimit.Heat.al_le_perron
#print axioms RH.GravityLaw.RootIILimit.Heat.al_le_heckePair
#print axioms RH.GravityLaw.RootIILimit.Heat.al_le_photon
#print axioms RH.GravityLaw.RootIILimit.Heat.heat_le_long
#print axioms RH.GravityLaw.RootIILimit.Heat.flip_le_rotation
#print axioms RH.GravityLaw.RootIILimit.Heat.al_le_flow
#print axioms RH.GravityLaw.RootIILimit.Heat.lattice_flips
#print axioms RH.GravityLaw.RootIILimit.Heat.lattice_flips_number
