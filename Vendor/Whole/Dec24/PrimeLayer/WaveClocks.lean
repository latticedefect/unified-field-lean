import Vendor.Whole.Dec24.PrimeLayer.DecayCone
import Vendor.Whole.Dec24.GravityLaw.CoverEuler
import Vendor.Whole.Dec22.HartnollAdelic.WaveLOne
import Vendor.Whole.Dec14.PrimonAverage.PrimonAverage
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

/-!
# The clocks of the Big Bang waves: one clock per horizon, matter rotates, and the lags make the wave's `L`-function

Tom, 2026-12-24: "go for it all fo it shoot for the star just makes usre you serach the repo for stuff you need", "don't we have hartnofl
balckholes end of time or turok". `RH.PrimeLayer.TwoClocks` found that, for `ζ`, the Kuramoto clock of a prime lags area time by
`−log(1 − p^{−s})`, and that the lags of all the primes add up to `log ζ(s)`. Here the same for every hole of a prime, and for the Big Bang
waves of Hartnoll and Yang.

**One clock per horizon.** The hole of a prime at a Hecke value `λ` has two horizons; doubled, they are the roots `α + β = λ`, `αβ = p`
(`RH.OpenAIERH.Tensor.rung_frobenius`, `RH.HeckeHoles.kerrDelta_hole_eq_zero_iff`). `rootLag α β x = −log(1 − αx) − log(1 − βx)`.
* `exp_rootLag`: `e^{lag} = 1/(1 − λx + px²)`, the hole's Euler factor.
* `rootLag_series`: `lag = Σ_n (αⁿ + βⁿ) xⁿ/n`, a sum over the closed orbits of the prime, `n` layers each.
* **`lag_is_covers`**: for a Big Bang wave, `e^{lag}` times the wave is the sum of the wave over all the covers of `p`-power degree of a
  universe (`RH.GravityLaw.HoleLattice.cover_euler`).

**Light is boosted.** The photon's horizons are `½` and `p/2`, roots `1` and `p`: two real clocks.
* `photon_lag`: its lag is the Kuramoto lag of `RH.PrimeLayer.TwoClocks` at `w` plus the one at `w − 1`.
* **`photon_lag_sum`**: for `w > 2` the lags of all the primes add up to `log (ζ(w) ζ(w − 1))`, the sum over the covers of the constant
  (`RH.GravityLaw.HoleLattice.vacuum_cover_sum`).

**Mass is rotated.** Inside the light cone the doubled horizons are `√p e^{±iθ}` (`RH.GravityLaw.CoverClock.matter_rotation`); normalised,
`e^{±iθ}`, and the lag is real: `matterLag c x = −log(1 − c x + x²)`, `c = 2 cos θ`.
* `abs_matterLag_le`: it is at most twice the vacuum's, `2 · (−log(1 − x))`.
* `matterLag_poisson`: it is the logarithm of the prime's Kuramoto density at the angle `θ`, `log P_x(θ)`, plus the vacuum's lag at twice the
  time, `−log(1 − x²)`.
* `matterLag_witten`: it is minus the logarithm of Hartnoll and Yang's one-prime Witten index `1 − 2√q cos θ ρ + qρ²`
  (`RH.PrimonAverage.witten`), at `ρ = x/√q`.
* **`average_lag`**: averaged over the angles with Kesten and McKay's law, it is Hartnoll and Yang's closed form (their (91),
  `RH.PrimonAverage.primonAverage_inside`): `((q − 1)/2) log(1 − x²/q)`.
* `tempered_euler`: for real coefficients with `|c_p| ≤ 2` the lags are summable for `σ > 1` and add up to the logarithm of the Euler product.

**The Big Bang waves.** For an odd Hecke wave inside the light cone at every prime (`RamanujanPetersson` for this wave, which
`RH.PrimeLayer.rp_iff_balanced` reads as the balance of decay and covers):
* **`wave_lag_sum`**: the lags of all the primes add up to `log L(ψ, σ)` for `σ > 1`.
* **`wave_poisson`**: `L(ψ, σ) = ζ(2σ) · ∏_p P_{p^{−σ}}(θ_p)`: the wave's `L`-function is `ζ(2σ)` times the product over the primes of each
  prime's Kuramoto density read at its Satake angle.

**The rotating orbit.** `KuramotoFreq K ω ρ`: Kuramoto's equation with natural frequency `ω`. `drift_shift`: the drift of a turned kernel is
the drift turned. **`rotating_kuramoto`**: `P_{r(t)}(θ − ωt)` solves it: the photon's orbit (`ω = 0`, `RH.PrimeLayer.orbit_kuramoto`) is a
boost, a matter prime's turns by its angle `θ_p` in each time `log p` (`matter_orbit`).

`wave_clocks` puts these together.

What is not here. `RamanujanPetersson` is a hypothesis of the wave theorems, not proved. The products converge only for `σ > 1`, so nothing is
said of the zeros of `L(ψ, ·)`. That the phases are physical oscillators is a reading, as in `RH.PrimeLayer`.
-/

set_option autoImplicit false

noncomputable section

namespace RH.PrimeLayer

open Real Filter Topology Finset RH.GravityLaw.HoleLattice

/-! ## 1. One clock per horizon -/

/-- The lag of the hole whose doubled horizons are `α` and `β`, at `x`: one Kuramoto clock per horizon. -/
def rootLag (α β x : ℂ) : ℂ := -Complex.log (1 - α * x) - Complex.log (1 - β * x)

theorem one_sub_ne {z : ℂ} (hz : ‖z‖ < 1) : 1 - z ≠ 0 := by
  rw [sub_ne_zero]
  intro h
  rw [← h, norm_one] at hz
  exact lt_irrefl _ hz

/-- **The lag is the logarithm of the hole's Euler factor.** -/
theorem exp_rootLag {α β x : ℂ} (h1 : 1 - α * x ≠ 0) (h2 : 1 - β * x ≠ 0) :
    Complex.exp (rootLag α β x) = (1 - (α + β) * x + α * β * x ^ 2)⁻¹ := by
  rw [rootLag, sub_eq_add_neg, Complex.exp_add, Complex.exp_neg, Complex.exp_neg, Complex.exp_log h1, Complex.exp_log h2, ← mul_inv]
  congr 1
  ring

/-- **The lag is a sum over the closed orbits**: `Σ_n (αⁿ + βⁿ) xⁿ/n`. -/
theorem rootLag_series {α β x : ℂ} (hα : ‖α * x‖ < 1) (hβ : ‖β * x‖ < 1) :
    HasSum (fun n : ℕ => (α ^ n + β ^ n) * x ^ n / n) (rootLag α β x) := by
  have h := (Complex.hasSum_taylorSeries_neg_log hα).add (Complex.hasSum_taylorSeries_neg_log hβ)
  rw [rootLag, sub_eq_add_neg]
  refine h.congr_fun fun n => ?_
  rw [mul_pow, mul_pow]
  ring

/-- **The lag is the covers**: for a Big Bang wave and a prime `p`, `e^{lag}` times the wave is the sum of the wave over the covers of degree
`pᵏ` of a universe, weighted by `xᵏ`. -/
theorem lag_is_covers {ψ : ℂ → ℂ} {s₀ : ℂ} {lam : ℕ → ℂ} (h : RH.BilliardBound.HeckeWave ψ s₀ lam) {p : ℕ} (hp : p.Prime) {α β : ℂ}
    (hs : α + β = lam p) (hm : α * β = (p : ℂ)) {x : ℂ} (hα : ‖α * x‖ < 1) (hβ : ‖β * x‖ < 1) {z : ℂ} (hz : 0 < z.im) :
    HasSum (fun k : ℕ => coverSum p k ψ z * x ^ k) (Complex.exp (rootLag α β x) * ψ z) := by
  have h1 := cover_euler h hp hs hm hα hβ hz
  convert h1 using 1
  rw [exp_rootLag (one_sub_ne hα) (one_sub_ne hβ), hs, hm, div_eq_mul_inv, mul_comm]

/-! ## 2. Light is boosted: the photon -/

/-- The lag of `ζ` at a prime is at most `2 p^{−s}`. -/
theorem lag_le {p s : ℝ} (hp : 2 ≤ p) (hs : 1 ≤ s) : lag (s * log p) ≤ 2 * p ^ (-s) := by
  have hp1 : 1 < p := by linarith
  rw [lag_prime hp1 (by linarith)]
  have hy0 : 0 < p ^ (-s) := rpow_pos_of_pos (by linarith) _
  have hy : p ^ (-s) ≤ 1 / 2 := by
    calc p ^ (-s) ≤ p ^ (-1 : ℝ) := rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
      _ = 1 / p := by rw [rpow_neg_one, one_div]
      _ ≤ 1 / 2 := one_div_le_one_div_of_le two_pos hp
  have h1 := one_sub_inv_le_log_of_pos (show 0 < 1 - p ^ (-s) by linarith)
  have h2 : (1 - p ^ (-s))⁻¹ - 1 ≤ 2 * p ^ (-s) := by
    have hd : 0 < 1 - p ^ (-s) := by linarith
    rw [inv_eq_one_div, div_sub_one hd.ne', div_le_iff₀ hd]
    nlinarith
  linarith

/-- The lags of `ζ` are summable over the primes for `s > 1`. -/
theorem summable_lag {s : ℝ} (hs : 1 < s) : Summable fun p : Nat.Primes => lag (s * log (p : ℕ)) := by
  have hsum : Summable fun p : Nat.Primes => 2 * ((p : ℕ) : ℝ) ^ (-s) :=
    ((Real.summable_nat_rpow.2 (by linarith : -s < -1)).comp_injective Subtype.val_injective).mul_left 2
  refine Summable.of_nonneg_of_le (fun p => (lag_pos (mul_pos (by linarith) (log_pos ?_))).le) (fun p => lag_le ?_ hs.le) hsum
  · exact_mod_cast p.2.one_lt
  · exact_mod_cast p.2.two_le

/-- **The photon's two clocks**: its lag at a prime is the Kuramoto lag of `ζ` at `w` plus the one at `w − 1`, one for each horizon. -/
theorem photon_lag (p : Nat.Primes) {w : ℝ} (hw : 1 < w) :
    rootLag 1 (p : ℕ) (((p : ℕ) : ℂ) ^ (-(w : ℂ))) = ((lag (w * log (p : ℕ)) : ℝ) : ℂ) + ((lag ((w - 1) * log (p : ℕ)) : ℝ) : ℂ) := by
  have hp0 : ((p : ℕ) : ℂ) ≠ 0 := by exact_mod_cast p.2.ne_zero
  have e : ((p : ℕ) : ℂ) * ((p : ℕ) : ℂ) ^ (-(w : ℂ)) = ((p : ℕ) : ℂ) ^ (-(((w - 1 : ℝ)) : ℂ)) := by
    rw [show -(((w - 1 : ℝ)) : ℂ) = 1 + -(w : ℂ) by push_cast; ring, Complex.cpow_add _ _ hp0, Complex.cpow_one]
  rw [rootLag, one_mul, e, cast_lag p (by linarith), cast_lag p (by linarith : (0 : ℝ) < w - 1)]
  ring

/-- **Light is boosted, and its lags add up to `log (ζ(w) ζ(w − 1))`**, for `w > 2`. -/
theorem photon_lag_sum {w : ℝ} (hw : 2 < w) :
    Complex.exp (∑' p : Nat.Primes, rootLag 1 (p : ℕ) (((p : ℕ) : ℂ) ^ (-(w : ℂ)))) = riemannZeta w * riemannZeta (w - 1) := by
  have h1 : Summable fun p : Nat.Primes => ((lag (w * log (p : ℕ)) : ℝ) : ℂ) := Complex.summable_ofReal.2 (summable_lag (by linarith))
  have h2 : Summable fun p : Nat.Primes => ((lag ((w - 1) * log (p : ℕ)) : ℝ) : ℂ) :=
    Complex.summable_ofReal.2 (summable_lag (by linarith))
  rw [tsum_congr fun p => photon_lag p (by linarith), h1.tsum_add h2, Complex.exp_add, lag_sum (by linarith), lag_sum (by linarith)]
  push_cast; rfl

/-! ## 3. Mass is rotated -/

/-- The lag of a tempered prime: `−log(1 − c x + x²)`, `c = 2 cos θ`. -/
def matterLag (c x : ℝ) : ℝ := -Real.log (1 - c * x + x ^ 2)

theorem den_bounds {c x : ℝ} (hc : |c| ≤ 2) (hx0 : 0 ≤ x) : (1 - x) ^ 2 ≤ 1 - c * x + x ^ 2 ∧ 1 - c * x + x ^ 2 ≤ (1 + x) ^ 2 := by
  obtain ⟨h1, h2⟩ := abs_le.1 hc
  constructor <;> nlinarith

theorem den_pos {c x : ℝ} (hc : |c| ≤ 2) (hx0 : 0 ≤ x) (hx1 : x < 1) : 0 < 1 - c * x + x ^ 2 :=
  lt_of_lt_of_le (pow_pos (by linarith) 2) (den_bounds hc hx0).1

theorem abs_two_cos (θ : ℝ) : |2 * cos θ| ≤ 2 := by
  rw [abs_mul, abs_two]; nlinarith [abs_cos_le_one θ]

/-- **A tempered prime lags no more than twice the vacuum.** -/
theorem abs_matterLag_le {c x : ℝ} (hc : |c| ≤ 2) (hx0 : 0 ≤ x) (hx1 : x < 1) : |matterLag c x| ≤ -2 * Real.log (1 - x) := by
  obtain ⟨h1, h2⟩ := den_bounds hc hx0
  have hp := den_pos hc hx0 hx1
  have a := Real.log_le_log (pow_pos (by linarith : (0 : ℝ) < 1 - x) 2) h1
  have b := Real.log_le_log hp h2
  rw [Real.log_pow] at a b
  have c' : Real.log (1 + x) ≤ -Real.log (1 - x) := by
    have : 1 + x ≤ 1 / (1 - x) := by rw [le_div_iff₀ (by linarith)]; nlinarith
    calc Real.log (1 + x) ≤ Real.log (1 / (1 - x)) := Real.log_le_log (by linarith) this
      _ = -Real.log (1 - x) := by rw [one_div, Real.log_inv]
  unfold matterLag
  push_cast at a b
  rw [abs_le]
  constructor <;> linarith

/-- **The lag of a tempered prime is its Kuramoto density at its angle, plus the vacuum's lag at twice the time.** -/
theorem matterLag_poisson {x θ : ℝ} (hx0 : 0 ≤ x) (hx1 : x < 1) :
    matterLag (2 * cos θ) x = Real.log (RH.Hammer.WeilCohnElkies.poissonK x θ) - Real.log (1 - x ^ 2) := by
  have hd := den_pos (abs_two_cos θ) hx0 hx1
  have h2 : 0 < 1 - x ^ 2 := by nlinarith
  have e : 1 - 2 * x * cos θ + x ^ 2 = 1 - 2 * cos θ * x + x ^ 2 := by ring
  unfold matterLag RH.Hammer.WeilCohnElkies.poissonK
  rw [e, Real.log_div h2.ne' hd.ne']
  ring

/-- **The lag of a tempered prime is Hartnoll and Yang's one-prime Witten index**, at `ρ = x/√q`. -/
theorem matterLag_witten {q x θ : ℝ} (hq : 0 < q) : matterLag (2 * cos θ) x = -Real.log (RH.PrimonAverage.witten q (x / √q) θ) := by
  have hs := sqrt_pos.2 hq
  have hss := sq_sqrt hq.le
  unfold matterLag RH.PrimonAverage.witten
  congr 2
  field_simp
  rw [hss]
  ring

/-- **Hartnoll and Yang's (91) is the average lag**: over the angles, with Kesten and McKay's law at `q`, the lag of a tempered prime averages
to `((q − 1)/2) log(1 − x²/q)`. -/
theorem average_lag {q x : ℝ} (hq : 1 < q) (hx : x ^ 2 < 1) :
    ∫ θ in (0 : ℝ)..π, matterLag (2 * cos θ) x * RH.HeckeAngleLaw.plancherel q θ = (q - 1) / 2 * Real.log (1 - x ^ 2 / q) := by
  have hq0 : 0 < q := by linarith
  have hρ : q * (x / √q) ^ 2 = x ^ 2 := by rw [div_pow, sq_sqrt hq0.le]; field_simp
  have h := RH.PrimonAverage.primonAverage_inside hq (by rw [hρ]; exact hx)
  have e : ∀ θ, matterLag (2 * cos θ) x * RH.HeckeAngleLaw.plancherel q θ =
      -(Real.log (RH.PrimonAverage.witten q (x / √q) θ) * RH.HeckeAngleLaw.plancherel q θ) := fun θ => by
    rw [matterLag_witten hq0]; ring
  simp only [e, intervalIntegral.integral_neg]
  have h' : ∫ θ in (0 : ℝ)..π, Real.log (RH.PrimonAverage.witten q (x / √q) θ) * RH.HeckeAngleLaw.plancherel q θ =
      RH.PrimonAverage.insideForm q (x / √q) := h
  rw [h', RH.PrimonAverage.insideForm, div_pow, sq_sqrt hq0.le]
  ring

/-- **Tempered Euler products are sums of lags**: with real `|c_p| ≤ 2`, `σ > 1`, the lags are summable and add up to the logarithm of the Euler
product. -/
theorem tempered_euler {c : Nat.Primes → ℝ} (hc : ∀ p, |c p| ≤ 2) {σ : ℝ} (hσ : 1 < σ) {L : ℂ}
    (hL : HasProd (fun p : Nat.Primes => (1 - (c p : ℂ) * ((p : ℕ) : ℂ) ^ (-(σ : ℂ)) + (((p : ℕ) : ℂ) ^ (-(σ : ℂ))) ^ 2)⁻¹) L) :
    Summable (fun p : Nat.Primes => matterLag (c p) (((p : ℕ) : ℝ) ^ (-σ))) ∧
      Complex.exp (∑' p : Nat.Primes, ((matterLag (c p) (((p : ℕ) : ℝ) ^ (-σ)) : ℝ) : ℂ)) = L := by
  have hx0 : ∀ p : Nat.Primes, 0 ≤ ((p : ℕ) : ℝ) ^ (-σ) := fun p => rpow_nonneg (Nat.cast_nonneg _) _
  have hx1 : ∀ p : Nat.Primes, ((p : ℕ) : ℝ) ^ (-σ) < 1 := fun p =>
    rpow_lt_one_of_one_lt_of_neg (by exact_mod_cast p.2.one_lt) (by linarith)
  have hsum : Summable (fun p : Nat.Primes => matterLag (c p) (((p : ℕ) : ℝ) ^ (-σ))) := by
    refine Summable.of_norm_bounded ((summable_lag hσ).mul_left 2) fun p => ?_
    rw [Real.norm_eq_abs]
    refine (abs_matterLag_le (hc p) (hx0 p) (hx1 p)).trans (le_of_eq ?_)
    rw [lag_prime (by exact_mod_cast p.2.one_lt) (by linarith)]
    ring
  refine ⟨hsum, ?_⟩
  have h2 := (Complex.hasSum_ofReal.2 hsum.hasSum).cexp
  have e : (Complex.exp ∘ fun p : Nat.Primes => ((matterLag (c p) (((p : ℕ) : ℝ) ^ (-σ)) : ℝ) : ℂ)) =
      fun p : Nat.Primes => (1 - (c p : ℂ) * ((p : ℕ) : ℂ) ^ (-(σ : ℂ)) + (((p : ℕ) : ℂ) ^ (-(σ : ℂ))) ^ 2)⁻¹ := by
    funext p
    have hd := den_pos (hc p) (hx0 p) (hx1 p)
    have hxc : ((p : ℕ) : ℂ) ^ (-(σ : ℂ)) = ((((p : ℕ) : ℝ) ^ (-σ) : ℝ) : ℂ) := by
      rw [Complex.ofReal_cpow (Nat.cast_nonneg _)]; push_cast; rfl
    simp only [Function.comp, matterLag]
    rw [← Complex.ofReal_exp, Real.exp_neg, Real.exp_log hd, hxc]
    push_cast; rfl
  rw [e] at h2
  rw [← Complex.ofReal_tsum]
  exact h2.unique hL

/-! ## 4. The Big Bang waves -/

theorem coeff_le_two {a p : ℝ} (hp : 0 < p) (h : a ^ 2 ≤ 4 * p) : |a / √p| ≤ 2 := by
  have hs := sqrt_pos.2 hp
  rw [abs_div, abs_of_pos hs, div_le_iff₀ hs]
  have h1 : |a| ≤ √(4 * p) := Real.abs_le_sqrt h
  rw [Real.sqrt_mul (by norm_num), show √(4 : ℝ) = 2 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, sqrt_sq (by norm_num)]] at h1
  exact h1

/-- The wave's Euler factors, written with the real coefficient `c_p = Re λ_p/√p`. -/
theorem wave_euler {ψ : ℂ → ℂ} {s₀ : ℂ} {lam : ℕ → ℂ} (h : RH.BilliardBound.HeckeWave ψ s₀ lam) {σ : ℝ} (hσ : 1 < σ) :
    ∃ b : ℕ → ℂ, (∀ p : ℕ, p.Prime → b p = lam p / (√(p : ℝ) : ℂ)) ∧
      HasProd (fun p : Nat.Primes => (1 - (((lam (p : ℕ)).re / √((p : ℕ) : ℝ) : ℝ) : ℂ) * ((p : ℕ) : ℂ) ^ (-(σ : ℂ)) +
        (((p : ℕ) : ℂ) ^ (-(σ : ℂ))) ^ 2)⁻¹) (∑' n : ℕ, b n * (n : ℂ) ^ (-(σ : ℂ))) := by
  obtain ⟨-, b, -, -, -, -, hbp, -, hprod, -⟩ := h.euler_one
  refine ⟨b, hbp, (hprod σ (by simpa using hσ)).congr_fun fun p => ?_⟩
  have hl : (((lam (p : ℕ)).re : ℝ) : ℂ) = lam (p : ℕ) := Complex.ext rfl (by simp [h.lam_real p.2])
  rw [hbp p p.2, ← hl]
  push_cast; rfl

/-- **The lags of a Big Bang wave add up to `log L(ψ, σ)`**, for `σ > 1`, when the wave is inside the light cone at every prime. -/
theorem wave_lag_sum {ψ : ℂ → ℂ} {s₀ : ℂ} {lam : ℕ → ℂ} (h : RH.BilliardBound.HeckeWave ψ s₀ lam)
    (hcone : ∀ p : ℕ, p.Prime → (lam p).re ^ 2 ≤ 4 * p) {σ : ℝ} (hσ : 1 < σ) :
    ∃ b : ℕ → ℂ, (∀ p : ℕ, p.Prime → b p = lam p / (√(p : ℝ) : ℂ)) ∧
      Summable (fun p : Nat.Primes => matterLag ((lam (p : ℕ)).re / √((p : ℕ) : ℝ)) (((p : ℕ) : ℝ) ^ (-σ))) ∧
      Complex.exp (∑' p : Nat.Primes, ((matterLag ((lam (p : ℕ)).re / √((p : ℕ) : ℝ)) (((p : ℕ) : ℝ) ^ (-σ)) : ℝ) : ℂ)) =
        ∑' n : ℕ, b n * (n : ℂ) ^ (-(σ : ℂ)) := by
  obtain ⟨b, hbp, hprod⟩ := wave_euler h hσ
  have hc : ∀ p : Nat.Primes, |(lam (p : ℕ)).re / √((p : ℕ) : ℝ)| ≤ 2 := fun p =>
    coeff_le_two (by exact_mod_cast p.2.pos) (hcone p p.2)
  obtain ⟨hs, he⟩ := tempered_euler hc hσ hprod
  exact ⟨b, hbp, hs, he⟩

/-- The Poisson product from the wave's Euler product. -/
theorem poisson_of {lam : ℕ → ℂ} (hcone : ∀ p : ℕ, p.Prime → (lam p).re ^ 2 ≤ 4 * p) {σ : ℝ} (hσ : 1 < σ) {L : ℂ}
    (hprod : HasProd (fun p : Nat.Primes => (1 - (((lam (p : ℕ)).re / √((p : ℕ) : ℝ) : ℝ) : ℂ) * ((p : ℕ) : ℂ) ^ (-(σ : ℂ)) +
        (((p : ℕ) : ℂ) ^ (-(σ : ℂ))) ^ 2)⁻¹) L) :
    HasProd (fun p : Nat.Primes => ((RH.Hammer.WeilCohnElkies.poissonK (((p : ℕ) : ℝ) ^ (-σ))
        (arccos ((lam (p : ℕ)).re / √((p : ℕ) : ℝ) / 2)) : ℝ) : ℂ)) (L / riemannZeta (2 * σ)) := by
  have h2σ : 1 < ((2 * σ : ℝ) : ℂ).re := by simp; linarith
  have hz := riemannZeta_eulerProduct_hasProd h2σ
  have hz0 : riemannZeta ((2 * σ : ℝ) : ℂ) ≠ 0 := riemannZeta_ne_zero_of_one_le_re h2σ.le
  have hzi := hz.inv₀ hz0
  have hm := hprod.mul hzi
  rw [div_eq_mul_inv, show (2 : ℂ) * (σ : ℂ) = ((2 * σ : ℝ) : ℂ) by push_cast; ring]
  refine hm.congr_fun fun p => ?_
  set x : ℝ := ((p : ℕ) : ℝ) ^ (-σ) with hxdef
  set c : ℝ := (lam (p : ℕ)).re / √((p : ℕ) : ℝ) with hcdef
  have hc : |c| ≤ 2 := coeff_le_two (by exact_mod_cast p.2.pos) (hcone p p.2)
  have hx0 : 0 ≤ x := rpow_nonneg (Nat.cast_nonneg _) _
  have hx1 : x < 1 := rpow_lt_one_of_one_lt_of_neg (by exact_mod_cast p.2.one_lt) (by linarith)
  have hcos : 2 * cos (arccos (c / 2)) = c := by
    obtain ⟨a1, a2⟩ := abs_le.1 hc
    rw [cos_arccos (by linarith) (by linarith)]; ring
  have hd := den_pos hc hx0 hx1
  have hxc : ((p : ℕ) : ℂ) ^ (-(σ : ℂ)) = ((x : ℝ) : ℂ) := by
    rw [hxdef, Complex.ofReal_cpow (Nat.cast_nonneg _)]; push_cast; rfl
  have hx2 : ((p : ℕ) : ℂ) ^ (-(((2 * σ : ℝ)) : ℂ)) = ((x ^ 2 : ℝ) : ℂ) := by
    rw [hxdef, ← rpow_natCast, ← rpow_mul (Nat.cast_nonneg _), Complex.ofReal_cpow (Nat.cast_nonneg _)]
    push_cast; ring_nf
  have hP : RH.Hammer.WeilCohnElkies.poissonK x (arccos (c / 2)) = (1 - c * x + x ^ 2)⁻¹ * (1 - x ^ 2) := by
    unfold RH.Hammer.WeilCohnElkies.poissonK
    rw [show 1 - 2 * x * cos (arccos (c / 2)) + x ^ 2 = 1 - c * x + x ^ 2 by
      rw [show 2 * x * cos (arccos (c / 2)) = x * (2 * cos (arccos (c / 2))) by ring, hcos]; ring]
    field_simp
  rw [hxc, hx2, inv_inv, hP]
  push_cast; ring

/-- **The wave's `L`-function is `ζ(2σ)` times the product of the primes' Kuramoto densities at their Satake angles**, for `σ > 1`, inside the
light cone at every prime: `L(ψ, σ) / ζ(2σ) = ∏_p P_{p^{−σ}}(θ_p)`, `2 cos θ_p = Re λ_p/√p`. -/
theorem wave_poisson {ψ : ℂ → ℂ} {s₀ : ℂ} {lam : ℕ → ℂ} (h : RH.BilliardBound.HeckeWave ψ s₀ lam)
    (hcone : ∀ p : ℕ, p.Prime → (lam p).re ^ 2 ≤ 4 * p) {σ : ℝ} (hσ : 1 < σ) :
    ∃ b : ℕ → ℂ, (∀ p : ℕ, p.Prime → b p = lam p / (√(p : ℝ) : ℂ)) ∧
      HasProd (fun p : Nat.Primes => ((RH.Hammer.WeilCohnElkies.poissonK (((p : ℕ) : ℝ) ^ (-σ))
          (arccos ((lam (p : ℕ)).re / √((p : ℕ) : ℝ) / 2)) : ℝ) : ℂ))
        ((∑' n : ℕ, b n * (n : ℂ) ^ (-(σ : ℂ))) / riemannZeta (2 * σ)) := by
  obtain ⟨b, hbp, hprod⟩ := wave_euler h hσ
  exact ⟨b, hbp, poisson_of hcone hσ hprod⟩

/-! ## 5. The rotating orbit -/

/-- **Kuramoto's equation with natural frequency `ω`**: `∂ₜρ = −∂_θ(ρ (ω + v))`, `v` Kuramoto's drift. -/
def KuramotoFreq (K ω : ℝ) (ρ : ℝ → ℝ → ℝ) : Prop :=
  ∀ t θ, ∃ d, HasDerivAt (fun x => ρ t x * (ω + drift K (ρ t) x)) d θ ∧ HasDerivAt (fun s => ρ s θ) (-d) t

/-- **The drift of a turned kernel is the drift turned.** -/
theorem drift_shift (K : ℝ) {r : ℝ} (h0 : 0 < r) (h1 : r < 1) (c θ : ℝ) :
    drift K (fun φ => RH.Hammer.WeilCohnElkies.poissonK r (φ - c)) θ = -(K * r * sin (θ - c)) := by
  rw [← drift_poissonK K h0 h1 (θ - c)]
  unfold drift
  congr 2
  have hper : Function.Periodic (fun ψ => sin (ψ - (θ - c)) * RH.Hammer.WeilCohnElkies.poissonK r ψ) (2 * π) := fun ψ => by
    simp only [RH.Hammer.WeilCohnElkies.poissonK]
    rw [show ψ + 2 * π - (θ - c) = ψ - (θ - c) + 2 * π by ring, sin_add_two_pi, cos_add_two_pi]
  have h2 := intervalIntegral.integral_comp_sub_right (a := 0) (b := 2 * π)
    (fun ψ => sin (ψ - (θ - c)) * RH.Hammer.WeilCohnElkies.poissonK r ψ) c
  have h3 := hper.intervalIntegral_add_eq (-c) 0
  rw [show (0 : ℝ) - c = -c by ring, show 2 * π - c = -c + 2 * π by ring, h3, zero_add] at h2
  rw [← h2]
  refine intervalIntegral.integral_congr fun φ _ => ?_
  simp only
  rw [show φ - c - (θ - c) = φ - θ by ring]

/-- **The rotating orbit**: `P_{r(t)}(θ − ωt)`, with `r' = (K/2) r (1 − r²)`, solves Kuramoto's equation with natural frequency `ω`. -/
theorem rotating_kuramoto {K ω : ℝ} {r : ℝ → ℝ} (h0 : ∀ t, 0 < r t) (h1 : ∀ t, r t < 1)
    (hr : ∀ t, HasDerivAt r (K / 2 * (r t * (1 - r t ^ 2))) t) :
    KuramotoFreq K ω fun t θ => RH.Hammer.WeilCohnElkies.poissonK (r t) (θ - ω * t) := by
  intro t θ
  set R := r t with hR
  set φ₀ := θ - ω * t with hφ
  have hq := denom_pos (h0 t).le (h1 t) φ₀
  rw [← hR] at hq
  have hc : HasDerivAt (fun x => cos (x - ω * t)) (-sin φ₀) θ :=
    (((hasDerivAt_id' θ).sub_const (ω * t)).cos).congr_deriv (by rw [hφ]; ring)
  have hs : HasDerivAt (fun x => sin (x - ω * t)) (cos φ₀) θ :=
    (((hasDerivAt_id' θ).sub_const (ω * t)).sin).congr_deriv (by rw [hφ]; ring)
  have hQ : HasDerivAt (fun x => 1 - 2 * R * cos (x - ω * t) + R ^ 2) (2 * R * sin φ₀) θ := by
    have h := ((hc.const_mul (2 * R)).const_sub 1).add_const (R ^ 2)
    exact h.congr_deriv (by ring)
  have hP : HasDerivAt (fun x => RH.Hammer.WeilCohnElkies.poissonK R (x - ω * t))
      (-((1 - R ^ 2) * (2 * R * sin φ₀)) / (1 - 2 * R * cos φ₀ + R ^ 2) ^ 2) θ := by
    have h := (hasDerivAt_const θ (1 - R ^ 2)).div hQ hq.ne'
    exact h.congr_deriv (by ring)
  have hv : HasDerivAt (fun x => ω + -(K * R * sin (x - ω * t))) (-(K * R * cos φ₀)) θ := by
    have h := ((hs.const_mul (K * R)).neg).const_add ω
    exact h.congr_deriv (by ring)
  refine ⟨-((1 - R ^ 2) * (2 * R * sin φ₀)) / (1 - 2 * R * cos φ₀ + R ^ 2) ^ 2 * (ω + -(K * R * sin φ₀)) +
    RH.Hammer.WeilCohnElkies.poissonK R φ₀ * -(K * R * cos φ₀), ?_, ?_⟩
  · have e : (fun x => RH.Hammer.WeilCohnElkies.poissonK (r t) (x - ω * t) *
        (ω + drift K (fun y => RH.Hammer.WeilCohnElkies.poissonK (r t) (y - ω * t)) x)) =
        fun x => RH.Hammer.WeilCohnElkies.poissonK R (x - ω * t) * (ω + -(K * R * sin (x - ω * t))) := by
      funext x; rw [drift_shift K (h0 t) (h1 t)]
    rw [e]
    exact hP.mul hv
  · have hct : HasDerivAt (fun s => cos (θ - ω * s)) (sin φ₀ * ω) t :=
      ((((hasDerivAt_id' t).const_mul ω).const_sub θ).cos).congr_deriv (by rw [hφ]; ring)
    have hn : HasDerivAt (fun s => 1 - r s ^ 2) (-(2 * R * (K / 2 * (R * (1 - R ^ 2))))) t := by
      have h := ((hr t).pow 2).const_sub 1
      exact h.congr_deriv (by rw [← hR]; push_cast; ring)
    have hd : HasDerivAt (fun s => 1 - 2 * r s * cos (θ - ω * s) + r s ^ 2)
        (-(2 * (K / 2 * (R * (1 - R ^ 2))) * cos φ₀ + 2 * R * (sin φ₀ * ω)) + 2 * R * (K / 2 * (R * (1 - R ^ 2)))) t := by
      have h := ((((hr t).const_mul 2).mul hct).const_sub 1).add ((hr t).pow 2)
      exact h.congr_deriv (by rw [← hR]; push_cast; ring)
    have h := hn.div hd (by rw [← hR]; exact hq.ne')
    refine h.congr_deriv ?_
    simp only [← hR, ← hφ]
    unfold RH.Hammer.WeilCohnElkies.poissonK
    have hss := sin_sq_add_cos_sq φ₀
    have hs' : sin φ₀ ^ 2 = 1 - cos φ₀ ^ 2 := by linarith
    field_simp
    ring_nf
    rw [hs']
    ring

/-- **A matter prime's orbit turns by its angle in each layer**: with `ω = θ/log p` the centre of the kernel is at `kθ` after `k` layers, and the
orbit solves Kuramoto's equation with that frequency. -/
theorem matter_orbit {K : ℝ} (hK : 0 < K) {D₀ : ℝ} (hD : 2 < D₀) {p : ℝ} (hp : 1 < p) (θ : ℝ) :
    KuramotoFreq K (θ / log p) (fun t φ => RH.Hammer.WeilCohnElkies.poissonK (shrink (rungAt K D₀ t)) (φ - θ / log p * t)) ∧
      ∀ k : ℕ, θ / log p * (k * log p) = k * θ := by
  have hDt := two_lt_rungAt K hD
  refine ⟨rotating_kuramoto (fun t => shrink_pos (hDt t).le) (fun t => ?_) fun t => ?_, fun k => ?_⟩
  · rw [shrink_eq (hDt t).le, div_lt_one (sqrt_pos.2 (by linarith [hDt t])), lt_sqrt zero_le_one]; linarith [hDt t]
  · have hx : 0 < rungAt K D₀ t - 1 := by linarith [hDt t]
    have hs := sqrt_pos.2 hx
    have hsq := sq_sqrt hx.le
    have h1 : HasDerivAt (fun s => rungAt K D₀ s - 1) (-(K * (rungAt K D₀ t - 2))) t := by
      have he : HasDerivAt (fun s => exp (-(K * s))) (exp (-(K * t)) * -(K * 1)) t := (((hasDerivAt_id t).const_mul K).neg).exp
      have h := ((he.const_mul (D₀ - 2)).const_add 2).sub_const 1
      exact h.congr_deriv (by unfold rungAt; ring)
    have h2 := (h1.sqrt hx.ne').inv hs.ne'
    have e : (fun s => shrink (rungAt K D₀ s)) = (fun s => √(rungAt K D₀ s - 1))⁻¹ := by
      funext s; rw [shrink_eq (hDt s).le, one_div]; rfl
    rw [e]
    refine h2.congr_deriv ?_
    rw [shrink_eq (hDt t).le, one_div, inv_pow, hsq]
    field_simp
    ring
  · have hl := (log_pos hp).ne'
    field_simp

/-! ## 6. All of it -/

/-- **The clocks of the Big Bang waves.** For a prime's hole with doubled horizons `α, β`: its lag is a sum over closed orbits and, for a wave,
the logarithm of its sum over the covers; the photon's lags make `ζ(w) ζ(w − 1)`; a tempered prime lags at most twice the vacuum, by the
logarithm of its Kuramoto density at its angle plus the vacuum's lag at twice the time, which averages to Hartnoll and Yang's (91); and for a wave
inside the light cone at every prime the lags make `log L(ψ, σ)`, and `L(ψ, σ)` is `ζ(2σ)` times the product of the densities at the Satake
angles. -/
theorem wave_clocks {ψ : ℂ → ℂ} {s₀ : ℂ} {lam : ℕ → ℂ} (h : RH.BilliardBound.HeckeWave ψ s₀ lam)
    (hcone : ∀ p : ℕ, p.Prime → (lam p).re ^ 2 ≤ 4 * p) {σ : ℝ} (hσ : 1 < σ) :
    (∀ {w : ℝ}, 2 < w → Complex.exp (∑' p : Nat.Primes, rootLag 1 (p : ℕ) (((p : ℕ) : ℂ) ^ (-(w : ℂ)))) =
      riemannZeta w * riemannZeta (w - 1)) ∧
    (∀ {c x : ℝ}, |c| ≤ 2 → 0 ≤ x → x < 1 → |matterLag c x| ≤ -2 * Real.log (1 - x)) ∧
    (∀ {q x : ℝ}, 1 < q → x ^ 2 < 1 →
      ∫ θ in (0 : ℝ)..π, matterLag (2 * cos θ) x * RH.HeckeAngleLaw.plancherel q θ = (q - 1) / 2 * Real.log (1 - x ^ 2 / q)) ∧
    (∃ b : ℕ → ℂ, (∀ p : ℕ, p.Prime → b p = lam p / (√(p : ℝ) : ℂ)) ∧
      Complex.exp (∑' p : Nat.Primes, ((matterLag ((lam (p : ℕ)).re / √((p : ℕ) : ℝ)) (((p : ℕ) : ℝ) ^ (-σ)) : ℝ) : ℂ)) =
        ∑' n : ℕ, b n * (n : ℂ) ^ (-(σ : ℂ)) ∧
      HasProd (fun p : Nat.Primes => ((RH.Hammer.WeilCohnElkies.poissonK (((p : ℕ) : ℝ) ^ (-σ))
          (arccos ((lam (p : ℕ)).re / √((p : ℕ) : ℝ) / 2)) : ℝ) : ℂ))
        ((∑' n : ℕ, b n * (n : ℂ) ^ (-(σ : ℂ))) / riemannZeta (2 * σ))) := by
  obtain ⟨b, hbp, hprod⟩ := wave_euler h hσ
  have hc : ∀ p : Nat.Primes, |(lam (p : ℕ)).re / √((p : ℕ) : ℝ)| ≤ 2 := fun p =>
    coeff_le_two (by exact_mod_cast p.2.pos) (hcone p p.2)
  exact ⟨fun hw => photon_lag_sum hw, fun hc hx0 hx1 => abs_matterLag_le hc hx0 hx1, fun hq hx => average_lag hq hx,
    b, hbp, (tempered_euler hc hσ hprod).2, poisson_of hcone hσ hprod⟩

end RH.PrimeLayer
