import Mathlib

/-!
# An echo: a ray that ends in finite length, with curvature `d^(−b) P(log d)`

Mined from OpenAI's release of 31 December 2026, *Vacuum gravitational collapse III*, Theorem B and its proof in §1.4. An echo of length `L` is a change of scale that repeats the metric: `E*ĝ = e^(−2L) ĝ`. Along the marked ray one period shrinks the affine time by `e^(−(2 − κ)L)` and multiplies the curvature by `e^(4L)`. From this alone:

* **`finite_length`**: the ray has a finite affine length still to run, `d(τ)`, and `d(τ + L) = e^(−kL) d(τ)`, `k = 2 − κ > 0`.
* **`curvature_is_periodic`**: `d^(c/k) K` is periodic in the clock: `K = d^(−b) P`, `b = c/k`, with `P` repeating once each time `log d` falls by `kL`. For Kretschmann `c = 4`, so `b = 4/(2 − κ)` (`kretschmann_exponent`).
* **`both_signs`**: if the curvature takes both signs on one period, it is unbounded above and below on the rest of the ray.

This is the one definition behind three things the mining list set side by side (item 12): the fluid's profile `W(s + D) = R·W(s)` (`RH.HiggsTorus.TurnedPeriod`, Alpöge and Buckmaster), the echo of collapse, and the scaling flow's loops of length `log p`: a quantity that comes back after one period multiplied by a fixed factor.

**Not here.** That such a vacuum metric exists (their Theorem 3.7). The ray's beams and the threshold for waves.
-/

set_option autoImplicit false

noncomputable section

namespace RH.EchoRay

open Real Filter Topology intervalIntegral MeasureTheory

variable {v : ℝ → ℝ} {k L : ℝ}

/-- One period of the echo multiplies `v` by `e^(−kL)`. -/
def Echo (k L : ℝ) (v : ℝ → ℝ) : Prop := ∀ τ, v (τ + L) = exp (-(k * L)) * v τ

theorem Echo.iter (h : Echo k L v) (n : ℕ) (τ : ℝ) : v (τ + n * L) = exp (-(k * L)) ^ n * v τ := by
  induction n generalizing τ with
  | zero => simp
  | succ n ih =>
    have e : τ + ((n + 1 : ℕ) : ℝ) * L = (τ + n * L) + L := by push_cast; ring
    rw [e, h, ih, pow_succ]; ring

/-- One period of affine time. -/
def period (v : ℝ → ℝ) (L τ : ℝ) : ℝ := ∫ u in τ..τ + L, v u

theorem period_shift (h : Echo k L v) (n : ℕ) (τ : ℝ) : period v L (τ + n * L) = exp (-(k * L)) ^ n * period v L τ := by
  rw [period, period, ← intervalIntegral.integral_const_mul]
  have e := intervalIntegral.integral_comp_add_right v (a := τ) (b := τ + L) (n * L)
  rw [show τ + L + n * L = τ + n * L + L by ring] at e
  rw [← e]
  exact intervalIntegral.integral_congr fun u _ => h.iter n u

/-- The affine time still to run after `τ`. -/
def remaining (v : ℝ → ℝ) (k L τ : ℝ) : ℝ := period v L τ / (1 - exp (-(k * L)))

/-- **The ray ends in finite affine time**: the time from `τ` to `τ + NL` tends to `remaining`. -/
theorem finite_length (h : Echo k L v) (hc : Continuous v) (hk : 0 < k) (hL : 0 < L) (τ : ℝ) :
    Tendsto (fun N : ℕ => ∫ u in τ..τ + N * L, v u) atTop (𝓝 (remaining v k L τ)) := by
  have hr : exp (-(k * L)) < 1 := Real.exp_lt_one_iff.2 (by nlinarith)
  have hr0 : 0 ≤ exp (-(k * L)) := (exp_pos _).le
  have e : ∀ N : ℕ, ∫ u in τ..τ + N * L, v u = ∑ n ∈ Finset.range N, exp (-(k * L)) ^ n * period v L τ := fun N => by
    have hs := intervalIntegral.sum_integral_adjacent_intervals (f := v) (a := fun n : ℕ => τ + n * L) (μ := volume) (n := N) (fun n _ => hc.intervalIntegrable _ _)
    simp only [Nat.cast_zero, zero_mul, add_zero] at hs
    rw [← hs]
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [← period_shift h n τ, period]; push_cast; ring_nf
  simp only [e, ← Finset.sum_mul]
  rw [remaining, div_eq_inv_mul]
  exact (hasSum_geometric_of_lt_one hr0 hr).tendsto_sum_nat.mul_const _

/-- The remaining time shrinks by the same factor each period. -/
theorem remaining_echo (h : Echo k L v) (τ : ℝ) : remaining v k L (τ + L) = exp (-(k * L)) * remaining v k L τ := by
  have := period_shift h 1 τ
  simp only [Nat.cast_one, one_mul, pow_one] at this
  rw [remaining, remaining, this, mul_div_assoc]

theorem remaining_pos (hv : ∀ τ, 0 < v τ) (hc : Continuous v) (hk : 0 < k) (hL : 0 < L) (τ : ℝ) : 0 < remaining v k L τ := by
  refine div_pos (intervalIntegral.intervalIntegral_pos_of_pos (hc.intervalIntegrable _ _) hv (by linarith)) (sub_pos.2 (Real.exp_lt_one_iff.2 (by nlinarith)))

/-- **The curvature is `d^(−b)` times a periodic function**: `d^(c/k) K` comes back after each period. -/
theorem curvature_is_periodic {K d : ℝ → ℝ} {c : ℝ} (hk : k ≠ 0) (hd : ∀ τ, 0 < d τ) (hdE : Echo k L d) (hK : ∀ τ, K (τ + L) = exp (c * L) * K τ) (τ : ℝ) :
    d (τ + L) ^ (c / k) * K (τ + L) = d τ ^ (c / k) * K τ ∧ log (d (τ + L)) = log (d τ) - k * L := by
  have hd1 : d (τ + L) = exp (-(k * L)) * d τ := hdE τ
  constructor
  · rw [hK, hd1, mul_rpow (exp_pos _).le (hd τ).le, ← exp_mul]
    have e : -(k * L) * (c / k) = -(c * L) := by field_simp
    rw [e]
    have e2 : exp (-(c * L)) * exp (c * L) = 1 := by rw [← exp_add]; simp
    calc exp (-(c * L)) * d τ ^ (c / k) * (exp (c * L) * K τ) = (exp (-(c * L)) * exp (c * L)) * (d τ ^ (c / k) * K τ) := by ring
      _ = _ := by rw [e2, one_mul]
  · rw [hd1, log_mul (exp_pos _).ne' (hd τ).ne', log_exp]; ring

/-- For Kretschmann's scalar, `c = 4` and `k = 2 − κ`: the exponent is `b = 4/(2 − κ)`. -/
theorem kretschmann_exponent {κ : ℝ} (h0 : 0 < κ) (h2 : κ < 2) : 2 < 4 / (2 - κ) ∧ 4 / (2 - κ) = 2 + 2 * κ / (2 - κ) := by
  have h : 0 < 2 - κ := by linarith
  refine ⟨(lt_div_iff₀ h).2 (by nlinarith), by field_simp; ring⟩

/-- **Both signs, without bound**: a curvature that grows by `e^(cL)` each period and takes both signs is unbounded above and below. -/
theorem both_signs {K : ℝ → ℝ} {c : ℝ} (hc : 0 < c) (hL : 0 < L) (hK : ∀ τ, K (τ + L) = exp (c * L) * K τ) {τ₀ τ₁ : ℝ} (h0 : 0 < K τ₀) (h1 : K τ₁ < 0) (B T : ℝ) :
    (∃ τ, T ≤ τ ∧ B < K τ) ∧ ∃ τ, T ≤ τ ∧ K τ < -B := by
  have it : ∀ (n : ℕ) (τ : ℝ), K (τ + n * L) = exp (c * L) ^ n * K τ := fun n => by
    induction n with
    | zero => intro τ; simp
    | succ n ih => intro τ; rw [show τ + ((n + 1 : ℕ) : ℝ) * L = (τ + n * L) + L by push_cast; ring, hK, ih, pow_succ]; ring
  have hg : Tendsto (fun n : ℕ => exp (c * L) ^ n) atTop atTop := tendsto_pow_atTop_atTop_of_one_lt (Real.one_lt_exp_iff.2 (by positivity))
  have hn : ∀ τ : ℝ, ∀ᶠ n : ℕ in atTop, T ≤ τ + n * L := fun τ =>
    (tendsto_atTop_add_const_left atTop τ (tendsto_natCast_atTop_atTop.atTop_mul_const hL)).eventually_ge_atTop T
  have a := ((hg.atTop_mul_const h0).eventually_gt_atTop B).and (hn τ₀)
  have b := ((hg.atTop_mul_const (neg_pos.2 h1)).eventually_gt_atTop B).and (hn τ₁)
  obtain ⟨n, hn1, hn2⟩ := a.exists
  obtain ⟨m, hm1, hm2⟩ := b.exists
  refine ⟨⟨_, hn2, by rw [it]; exact hn1⟩, _, hm2, ?_⟩
  rw [it]; linarith

end RH.EchoRay

#print axioms RH.EchoRay.finite_length
#print axioms RH.EchoRay.remaining_echo
#print axioms RH.EchoRay.curvature_is_periodic
#print axioms RH.EchoRay.kretschmann_exponent
#print axioms RH.EchoRay.both_signs
