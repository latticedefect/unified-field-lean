import Vendor.Whole.Dec29.FractalFabric.Words
import Vendor.Whole.Dec29.FractalFabric.ClogCost
import Mathlib.NumberTheory.LSeries.HurwitzZetaValues
import Mathlib.NumberTheory.ModularForms.JacobiTheta.OneVariable

/-!
# The jitter around a swap against the jitter around the vacuum: one doubling is worth `2^{11/3}`

Tom, 2026-12-30: "Attack fluctuations: Compare the jitter around a swap with the jitter around the vacuum in one step".

A swap is two crossed units of flux. On a cube of side `L` the steady one (`RH.Clog.both`) turns the faces of two crossed planes alike. The colour along the flux jitters there as in the vacuum. The other two colours make one charged field, which goes round in both
planes, and its levels are Landau's: in units of `2π/L²` a ghost has the level `2(n + m + 1)` and the four components of a gluon the levels `2(n + m + 1) ∓ 2`, each twice, one state for each `n, m ≥ 0`. In the vacuum the levels are `2π |k|²`, `k ∈ ℤ⁴`. The weight of
the jitter, gluons less ghosts, is `exp ∫ (Σ e^{−s·level}) ds/s` over the proper time `s`, cut below at the grid and above at the box.

* **`gluon_levels`**, `ghost_levels`, **`swap_heat`**: at `x = 2πs/L²` the sum over the levels of the swap is `2 + 1/(2 sinh² x)`. **`net_levels`**: beside the two levels at zero there are `2M` at each `2M`, `M ≥ 1`.
* `vac_heat`: for the vacuum it is `2 θ(x)⁴`, and by Poisson's sum that is `1/(2x²)` up to `e^{−π/2x}`.
* **`volume_cancels`**: so the difference tends to `11/6` as `x → 0`: the two volumes, `1/(2x²)` each, cancel, and a number is left. It is `2 − 1/6`: the two levels at zero, less the screening of all the others.
* **`jitter_gain`**: when the side doubles the jitter's weight for a swap against the vacuum is multiplied by a factor that tends to `2^{11/3}` as the grid gets fine, wherever the upper cut is put.
* **`gain_is_running`**: that is `e^{π² δ}` with `δ = 11 log 2/(3π²)`, the fall of the coupling at a doubling, and `π²` is the price of the swap (`RH.ClogLimit.clog_limit`). The tree had `δ` out of the lattice's own fluctuations before this: for the twist on the walls
  of a block, computed to one loop on 2026-12-25 (`LIVE_PROOF.md` §2: `0.283`, `0.279`, `0.270`, limit `0.2575`). Here it is the clog's own levels, added up in Lean.
* **`screening_zeta`**: `11/6 = 2 + 2 ζ(−1)`: the screening is the sum `Σ 2M`, read at its constant term.

**What it teaches.** Colour enters in one place. A colour that does not go round in the flux has the vacuum's levels and gives nothing, and light has no other. A colour that goes round has two levels at zero, by its spin, and they are worth `2⁴`; all its other levels together
take back `2^{1/3}`. These two are not the swap being moved about: the steady swap lies in one colour, so moving it moves that colour only, and the two are in the others. They change its shape.

**What it is not.** Not the growth step. It is the leading order at weak coupling, for the steady swap on a cube, in the continuum with a cut in the proper time. That the levels are these is Landau's, and is **not proved here**: the sums start from the list. It is tested on the
grid with Wilson's action (`compute/swap_jitter.py`): the determinants of the whole lattice give the power `4.59`, `3.98`, `3.82`, `3.73`, `3.70` of 2 for the doublings from `4, 6, 8, 12, 16`, that is `11/3 + 9/L²`, **with the two
lowest levels left out**. On the grid those two are not at zero but below it, at `−π²/L⁴` (computed: `−9.38`, `−9.75`, `−9.84`, `−9.86` over `L⁴` at `L = 4, 8, 16, 32`). So the steady swap is a saddle there and no resting place, the cheapest swap lies lower, and the
leading order around the cheapest one is not computed. Open is the same comparison for the full measure. The range `β ≤ 11/25` does not move.

**What it would be for.** Swaps that become common give the half of the one-box test that asks for confined flux (`φ < 1/320` in `RH.OneBox.smallBox_of_sectors`). The other half, a gap of the states without flux, is not touched by anything in this folder, and no theorem here
leads from the growth of swaps to the gap.

**Triviality check.** `11/3` is the known number, and that it comes from these levels is Nielsen's and 't Hooft's. `RH.FluxWords.steady_takes` has `11/6` from one plane as a limit of a small turn. What is added is the closed swap in two planes,
whose levels add up exactly, and the vacuum on the same cube, so that the volume cancels with nothing dropped.
-/

set_option autoImplicit false

noncomputable section

namespace RH.SwapGrowth

open Real Filter Topology RH.FluxWords RH.OffSheet

/-! ## The levels of the swap -/

/-- The level of a ghost, in units of `2π/L²`. -/
def ghost (p : ℕ × ℕ) : ℝ := 2 * (p.1 + p.2 + 1)

theorem ghost_levels {x : ℝ} (hx : 0 < x) : HasSum (fun p : ℕ × ℕ => exp (-(ghost p * x))) (1 / (4 * sinh x ^ 2)) := by
  have hs : 0 < sinh x := sinh_pos_iff.2 hx
  have h1 : HasSum (fun n : ℕ => exp (-((2 * n + 1) * x))) (1 / (2 * sinh x)) := by
    have h := (landau hx).mul_left (1 / (2 * x))
    refine (h.congr_fun fun n => ?_).trans_eq ?_
    · field_simp
    · field_simp
  have h2 := h1.mul h1 (h1.summable.mul_of_nonneg h1.summable (fun _ => (exp_pos _).le) fun _ => (exp_pos _).le)
  refine (h2.congr_fun fun p => ?_).trans_eq ?_
  · rw [← exp_add]; congr 1; unfold ghost; ring
  · ring

/-- **The gluons in the swap**: the spin takes the level of a state down by `2` for two components and up by `2` for two. -/
theorem gluon_levels {x : ℝ} (hx : 0 < x) : HasSum (fun p : ℕ × ℕ => 2 * exp (-((ghost p - 2) * x)) + 2 * exp (-((ghost p + 2) * x))) (cosh (2 * x) / sinh x ^ 2) := by
  have hs : 0 < sinh x := sinh_pos_iff.2 hx
  refine ((ghost_levels hx).mul_left (4 * cosh (2 * x)) |>.congr_fun fun p => ?_).trans_eq ?_
  · have e1 : exp (-((ghost p - 2) * x)) = exp (2 * x) * exp (-(ghost p * x)) := by rw [← exp_add]; congr 1; ring
    have e2 : exp (-((ghost p + 2) * x)) = exp (-(2 * x)) * exp (-(ghost p * x)) := by rw [← exp_add]; congr 1; ring
    rw [e1, e2, cosh_eq]; ring
  · field_simp

/-- What goes round in the swap: gluons less twice the ghosts. -/
def swapHeat (x : ℝ) : ℝ := cosh (2 * x) / sinh x ^ 2 - 2 * (1 / (4 * sinh x ^ 2))

/-- **The levels of the swap add up to `2 + 1/(2 sinh² x)`.** -/
theorem swap_heat {x : ℝ} (hx : 0 < x) : swapHeat x = 2 + 1 / (2 * sinh x ^ 2) := by
  have hs : sinh x ≠ 0 := (sinh_pos_iff.2 hx).ne'
  unfold swapHeat
  rw [cosh_two_mul, cosh_sq]; field_simp; ring

/-- **Two levels at zero, and `2M` at each `2M`.** -/
theorem net_levels {x : ℝ} (hx : 0 < x) : HasSum (fun M : ℕ => 2 * (M : ℝ) * exp (-(2 * M * x))) (swapHeat x - 2) := by
  have hr : ‖exp (-(2 * x))‖ < 1 := by rw [Real.norm_eq_abs, abs_of_pos (exp_pos _), exp_lt_one_iff]; linarith
  have h := (hasSum_coe_mul_geometric_of_norm_lt_one hr).mul_left 2
  have hs : sinh x ≠ 0 := (sinh_pos_iff.2 hx).ne'
  refine (h.congr_fun fun M => ?_).trans_eq ?_
  · rw [← exp_nat_mul, mul_assoc]; congr 3; ring
  · have e : 1 - exp (-(2 * x)) = 2 * exp (-x) * sinh x := by
      have h1 : exp (-(2 * x)) = exp (-x) * exp (-x) := by rw [← exp_add]; congr 1; ring
      have h2 : exp (-x) * exp x = 1 := by rw [← exp_add]; simp
      rw [h1, sinh_eq]; linear_combination -h2
    have h1 : exp (-(2 * x)) = exp (-x) ^ 2 := by rw [← exp_nat_mul]; congr 1; push_cast; ring
    have h3 := (exp_pos (-x)).ne'
    rw [swap_heat hx, e, h1]; field_simp; norm_num

/-! ## The levels of the vacuum -/

/-- `Σ e^{−πtn²}` over the whole numbers. -/
def th (t : ℝ) : ℝ := ∑' n : ℤ, exp (-π * t * (n : ℝ) ^ 2)

lemma th_eq (t : ℝ) : (th t : ℂ) = jacobiTheta (t * Complex.I) := by
  unfold th jacobiTheta
  rw [Complex.ofReal_tsum]
  refine tsum_congr fun n => ?_
  push_cast
  congr 1
  linear_combination (-(π : ℂ) * t * (n : ℂ) ^ 2) * Complex.I_mul_I

lemma th_near {t : ℝ} (ht : 0 < t) : |th t - 1| ≤ 2 / (1 - exp (-π * t)) * exp (-π * t) := by
  have him : (t * Complex.I : ℂ).im = t := by simp
  have h := norm_jacobiTheta_sub_one_le (τ := t * Complex.I) (by rw [him]; exact ht)
  rw [him, ← th_eq, ← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs] at h
  exact h

lemma th_cont {t : ℝ} (ht : 0 < t) : ContinuousAt th t := by
  have e : th = fun t : ℝ => (jacobiTheta (t * Complex.I)).re := by funext t; rw [← th_eq, Complex.ofReal_re]
  rw [e]
  have him : (t * Complex.I : ℂ).im = t := by simp
  have h1 : ContinuousAt (fun t : ℝ => jacobiTheta (t * Complex.I)) t :=
    ContinuousAt.comp (f := fun t : ℝ => (t * Complex.I : ℂ)) (continuousAt_jacobiTheta (by rw [him]; exact ht)) (by fun_prop)
  exact Complex.continuous_re.continuousAt.comp h1

/-- **What goes round in the vacuum**: the levels `2π|k|²`, `k ∈ ℤ⁴`, for four gluons less two ghosts. -/
def vacHeat (x : ℝ) : ℝ := 2 * (∑' n : ℤ, exp (-(2 * π * (n : ℝ) ^ 2 * x))) ^ 4

/-- By Poisson's sum: the volume `1/(2x²)`, up to a factor that is nearly 1. -/
theorem vac_heat {x : ℝ} (hx : 0 < x) : vacHeat x = 1 / (2 * x ^ 2) * th (1 / (2 * x)) ^ 4 := by
  have h2 : (0 : ℝ) < 2 * x := by positivity
  have e : ∑' n : ℤ, exp (-(2 * π * (n : ℝ) ^ 2 * x)) = 1 / (2 * x) ^ (1 / 2 : ℝ) * th (1 / (2 * x)) := by
    rw [show (∑' n : ℤ, exp (-(2 * π * (n : ℝ) ^ 2 * x))) = ∑' n : ℤ, exp (-π * (2 * x) * (n : ℝ) ^ 2) from tsum_congr fun n => by congr 1; ring, Real.tsum_exp_neg_mul_int_sq h2]
    congr 1
    exact tsum_congr fun n => by congr 1; ring
  have e2 : ((2 * x) ^ (1 / 2 : ℝ)) ^ 4 = (2 * x) ^ 2 := by rw [← rpow_natCast, ← rpow_mul h2.le]; norm_num
  unfold vacHeat
  rw [e, mul_pow, div_pow, e2]; field_simp

/-! ## The volume cancels -/

/-- The jitter of the swap less that of the vacuum, at the proper time `x`. -/
def jit (x : ℝ) : ℝ := swapHeat x - vacHeat x

lemma volume_off : Tendsto (fun x : ℝ => 1 / (2 * sinh x ^ 2) - 1 / (2 * x ^ 2)) (𝓝[>] 0) (𝓝 (-1 / 6)) := by
  have hr : Tendsto (fun x : ℝ => x / sinh x) (𝓝[>] 0) (𝓝 1) := by
    have := sinh_div.inv₀ one_ne_zero
    rw [inv_one] at this
    exact this.congr fun x => by rw [inv_div]
  have h := (back_limit.mul (hr.add_const 1)).mul_const (-1 / 2)
  rw [show (1 / 6 : ℝ) * (1 + 1) * (-1 / 2) = -1 / 6 by norm_num] at h
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with x hx
  have hx0 : (0 : ℝ) < x := hx
  have hs : sinh x ≠ 0 := (sinh_pos_iff.2 hx0).ne'
  unfold back
  field_simp; ring

lemma tail_off : Tendsto (fun x : ℝ => 1 / (2 * x ^ 2) * (th (1 / (2 * x)) ^ 4 - 1)) (𝓝[>] 0) (𝓝 0) := by
  have h0 : Tendsto (fun y : ℝ => 30 * (y ^ 2 * exp (-y))) atTop (𝓝 0) := by simpa using (tendsto_pow_mul_exp_neg_atTop_nhds_zero 2).const_mul 30
  have h1 := h0.comp (tendsto_inv_nhdsGT_zero (𝕜 := ℝ))
  refine squeeze_zero_norm' ?_ h1
  filter_upwards [self_mem_nhdsWithin, Ioo_mem_nhdsGT (show (0 : ℝ) < 1 / 2 by norm_num)] with x hx hx2
  have hx0 : (0 : ℝ) < x := hx
  set y := x⁻¹ with hy
  have hy2 : 2 ≤ y := by rw [hy, le_inv_comm₀ two_pos hx0]; linarith [hx2.2]
  have ht : (0 : ℝ) < 1 / (2 * x) := by positivity
  have e1 : -π * (1 / (2 * x)) = -(π / 2 * y) := by rw [hy]; field_simp
  have a1 := th_near ht
  rw [e1] at a1
  have a2 : exp (-(π / 2 * y)) ≤ exp (-y) := exp_le_exp.2 (by nlinarith [pi_gt_three])
  have a3 : exp (-y) ≤ 1 / 3 := by
    have := add_one_le_exp y
    rw [exp_neg, one_div]; exact inv_anti₀ (by norm_num) (by linarith)
  have a4 : 2 / (1 - exp (-(π / 2 * y))) ≤ 3 := by rw [div_le_iff₀ (by linarith)]; linarith
  set r := th (1 / (2 * x)) - 1 with hr
  have a5 : |r| ≤ 3 * exp (-y) := a1.trans (mul_le_mul a4 a2 (exp_pos _).le (by norm_num))
  have a6 : |r| ≤ 1 := a5.trans (by linarith)
  have a7 : |th (1 / (2 * x)) ^ 4 - 1| ≤ 15 * |r| := by
    have e : th (1 / (2 * x)) ^ 4 - 1 = r * (4 + 6 * r + 4 * r ^ 2 + r ^ 3) := by rw [hr]; ring
    obtain ⟨b1, b2⟩ := abs_le.1 a6
    rw [e, abs_mul, mul_comm]
    refine mul_le_mul_of_nonneg_right (abs_le.2 ⟨?_, ?_⟩) (abs_nonneg _)
    · nlinarith [sq_nonneg r, sq_nonneg (r + 1), mul_nonneg (sq_nonneg r) (by linarith : (0 : ℝ) ≤ r + 1)]
    · nlinarith [sq_nonneg r, mul_nonneg (sq_nonneg r) (by linarith : (0 : ℝ) ≤ 1 - r), mul_nonneg (by linarith : (0 : ℝ) ≤ 1 - r) (by linarith : (0 : ℝ) ≤ r + 1)]
  have e2 : 1 / (2 * x ^ 2) = y ^ 2 / 2 := by rw [hy]; field_simp
  rw [Real.norm_eq_abs, abs_mul, e2, abs_of_nonneg (by positivity : 0 ≤ y ^ 2 / 2)]
  show _ ≤ 30 * (y ^ 2 * exp (-y))
  have a8 : |th (1 / (2 * x)) ^ 4 - 1| ≤ 45 * exp (-y) := by linarith
  have := mul_le_mul_of_nonneg_left a8 (by positivity : 0 ≤ y ^ 2 / 2)
  have h9 : 0 ≤ y ^ 2 * exp (-y) := by positivity
  linarith

/-- **The two volumes cancel, and `11/6` is left**: two levels at zero less the screening `1/6`. -/
theorem volume_cancels : Tendsto jit (𝓝[>] 0) (𝓝 (11 / 6)) := by
  have h := (volume_off.sub tail_off).const_add 2
  rw [show (2 : ℝ) + (-1 / 6 - 0) = 11 / 6 by norm_num] at h
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with x hx
  unfold jit
  rw [swap_heat hx, vac_heat hx]; ring

/-- **The screening is a value of `ζ`**: the levels `2M`, `2M` of them each, at their constant term. -/
theorem screening_zeta : ((11 / 6 : ℝ) : ℂ) = 2 + 2 * riemannZeta (-1) := by
  have h := riemannZeta_neg_nat_eq_bernoulli 1
  rw [show (1 : ℕ) + 1 = 2 from rfl, bernoulli_two] at h
  push_cast at h
  rw [h]; push_cast; norm_num

/-! ## One doubling -/

lemma jit_cont {x : ℝ} (hx : 0 < x) : ContinuousAt jit x := by
  have hs : sinh x ^ 2 ≠ 0 := pow_ne_zero 2 (sinh_pos_iff.2 hx).ne'
  have e : jit =ᶠ[𝓝 x] fun x => swapHeat x - 1 / (2 * x ^ 2) * th (1 / (2 * x)) ^ 4 := by
    filter_upwards [lt_mem_nhds hx] with y hy
    unfold jit; rw [vac_heat hy]
  refine ContinuousAt.congr ?_ e.symm
  have h1 : ContinuousAt (fun x : ℝ => th (1 / (2 * x))) x := ContinuousAt.comp (f := fun x : ℝ => 1 / (2 * x)) (th_cont (by positivity)) (by
    refine continuousAt_const.div (by fun_prop) (by positivity))
  have h2 : ContinuousAt swapHeat x := by
    unfold swapHeat
    refine ((continuous_cosh.comp (continuous_const.mul continuous_id)).continuousAt.div (continuous_sinh.pow 2).continuousAt hs).sub (continuousAt_const.mul (continuousAt_const.div (continuous_const.mul (continuous_sinh.pow 2)).continuousAt ?_))
    exact mul_ne_zero four_ne_zero hs
  exact h2.sub ((continuousAt_const.div (by fun_prop) (by positivity)).mul (h1.pow 4))

lemma jit_int {a b : ℝ} (ha : 0 < a) (hb : 0 < b) : IntervalIntegrable (fun u => jit u / u) MeasureTheory.volume a b := by
  refine ContinuousOn.intervalIntegrable fun u hu => ?_
  have h0 : 0 < u := lt_of_lt_of_le (lt_min ha hb) hu.1
  exact ((jit_cont h0).div continuousAt_id h0.ne').continuousWithinAt

/-- **The jitter's logarithm for a swap against the vacuum** on the side `L`: over the proper times from `ε`, the grid, to `X L²`, the box. -/
def jitLog (ε X L : ℝ) : ℝ := ∫ s in ε..X * L ^ 2, jit (2 * π / L ^ 2 * s) / s

lemma jitLog_eq (ε X : ℝ) {L : ℝ} (hL : 0 < L) : jitLog ε X L = ∫ u in 2 * π / L ^ 2 * ε..2 * π * X, jit u / u := by
  have hc : 2 * π / L ^ 2 ≠ 0 := by positivity
  have h := intervalIntegral.integral_comp_mul_left (a := ε) (b := X * L ^ 2) (fun u => jit u / u) hc
  have e : ∀ s : ℝ, jit (2 * π / L ^ 2 * s) / (2 * π / L ^ 2 * s) = (2 * π / L ^ 2)⁻¹ * (jit (2 * π / L ^ 2 * s) / s) := fun s => by
    by_cases hs : s = 0
    · subst hs; simp
    · field_simp
  simp only [e, intervalIntegral.integral_const_mul, smul_eq_mul] at h
  rw [show 2 * π / L ^ 2 * (X * L ^ 2) = 2 * π * X by field_simp] at h
  exact mul_left_cancel₀ (inv_ne_zero hc) h

/-- One doubling adds the proper times between a quarter of the grid's and the grid's own. -/
theorem one_doubling {ε X L : ℝ} (hε : 0 < ε) (hX : 0 < X) (hL : 0 < L) : jitLog ε X (2 * L) - jitLog ε X L = ∫ u in 2 * π / L ^ 2 * ε / 4..2 * π / L ^ 2 * ε, jit u / u := by
  rw [jitLog_eq ε X hL, jitLog_eq ε X (by positivity : 0 < 2 * L), show 2 * π / (2 * L) ^ 2 * ε = 2 * π / L ^ 2 * ε / 4 by field_simp; norm_num]
  have h1 : 0 < 2 * π / L ^ 2 * ε := by positivity
  have h2 : 0 < 2 * π * X := by positivity
  rw [← intervalIntegral.integral_add_adjacent_intervals (jit_int (by positivity) h1) (jit_int h1 h2)]; ring

lemma quarter_limit : Tendsto (fun x : ℝ => ∫ u in x / 4..x, jit u / u) (𝓝[>] 0) (𝓝 (11 / 3 * log 2)) := by
  rw [Metric.tendsto_nhdsWithin_nhds]
  intro δ hδ
  have hl : 0 < log 4 := log_pos (by norm_num)
  obtain ⟨r, hr, h⟩ := Metric.tendsto_nhdsWithin_nhds.1 volume_cancels (δ / (2 * log 4)) (by positivity)
  refine ⟨r, hr, fun {x} hx hxr => ?_⟩
  have hx0 : (0 : ℝ) < x := hx
  have h4 : 0 < x / 4 := by positivity
  have hle : x / 4 ≤ x := by linarith
  rw [Real.dist_eq, sub_zero, abs_of_pos hx0] at hxr
  have ec : ∫ u in x / 4..x, (11 / 6 : ℝ) / u = 11 / 3 * log 2 := by
    simp only [div_eq_mul_inv (11 / 6 : ℝ), intervalIntegral.integral_const_mul]
    rw [integral_inv_of_pos h4 hx0, show x / (x / 4) = 2 ^ 2 by field_simp; norm_num, log_pow]; push_cast; ring
  have ic : IntervalIntegrable (fun u : ℝ => (11 / 6 : ℝ) / u) MeasureTheory.volume (x / 4) x := ContinuousOn.intervalIntegrable fun u hu => by
    have h0 : 0 < u := lt_of_lt_of_le (lt_min h4 hx0) hu.1
    exact (continuousAt_const.div continuousAt_id h0.ne').continuousWithinAt
  have il : ∫ u in x / 4..x, δ / (2 * log 4) / u = δ / 2 := by
    simp only [div_eq_mul_inv (δ / (2 * log 4)), intervalIntegral.integral_const_mul]
    rw [integral_inv_of_pos h4 hx0, show x / (x / 4) = 4 by field_simp]; field_simp
  rw [Real.dist_eq, ← ec, ← intervalIntegral.integral_sub (jit_int h4 hx0) ic]
  have hb := intervalIntegral.norm_integral_le_of_norm_le (μ := MeasureTheory.volume) (a := x / 4) (b := x) (f := fun u => jit u / u - 11 / 6 / u) (g := fun u => δ / (2 * log 4) / u) hle (Eventually.of_forall fun u hu => by
    have h0 : 0 < u := h4.trans hu.1
    have h1 := h (show u ∈ Set.Ioi (0 : ℝ) from h0) (by rw [Real.dist_eq, sub_zero, abs_of_pos h0]; exact hu.2.trans_lt hxr)
    rw [Real.dist_eq] at h1
    rw [← sub_div, Real.norm_eq_abs, abs_div, abs_of_pos h0]
    exact div_le_div_of_nonneg_right h1.le h0.le) (ContinuousOn.intervalIntegrable fun u hu => by
      have h0 : 0 < u := lt_of_lt_of_le (lt_min h4 hx0) hu.1
      exact (continuousAt_const.div continuousAt_id h0.ne').continuousWithinAt)
  rw [il, Real.norm_eq_abs] at hb
  linarith

/-- **When the side doubles, the jitter multiplies the weight of a swap by `2^{11/3}`**, in the limit of a fine grid, wherever the upper cut `X` is put. -/
theorem jitter_gain {ε X : ℝ} (hε : 0 < ε) (hX : 0 < X) : Tendsto (fun L : ℝ => exp (jitLog ε X (2 * L) - jitLog ε X L)) atTop (𝓝 (2 ^ (11 / 3 : ℝ))) := by
  have h1 : Tendsto (fun L : ℝ => 2 * π / L ^ 2 * ε) atTop (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, (eventually_gt_atTop 0).mono fun L hL => Set.mem_Ioi.2 (by positivity)⟩
    have := (tendsto_pow_atTop (α := ℝ) two_ne_zero).inv_tendsto_atTop.const_mul (2 * π * ε)
    rw [mul_zero] at this
    exact this.congr fun L => by simp only [Pi.inv_apply]; ring
  have h2 := (continuous_exp.tendsto _).comp (quarter_limit.comp h1)
  rw [rpow_def_of_pos two_pos, mul_comm (log 2)]
  exact h2.congr' ((eventually_gt_atTop 0).mono fun L hL => by simp only [Function.comp_apply]; rw [one_doubling hε hX hL])

/-- **The gain is the price of a swap times the fall of the coupling**: `2^{11/3} = e^{π² δ}`, `δ = 11 log 2/(3π²)`. So the known running can be read off the jitter of a swap. -/
theorem gain_is_running : (2 : ℝ) ^ (11 / 3 : ℝ) = exp (π ^ 2 * (11 * log 2 / (3 * π ^ 2))) := by
  rw [rpow_def_of_pos two_pos]; congr 1; have : π ^ 2 ≠ 0 := by positivity
  field_simp

end RH.SwapGrowth

end

#print axioms RH.SwapGrowth.ghost_levels
#print axioms RH.SwapGrowth.gluon_levels
#print axioms RH.SwapGrowth.swap_heat
#print axioms RH.SwapGrowth.net_levels
#print axioms RH.SwapGrowth.vac_heat
#print axioms RH.SwapGrowth.volume_cancels
#print axioms RH.SwapGrowth.screening_zeta
#print axioms RH.SwapGrowth.one_doubling
#print axioms RH.SwapGrowth.jitter_gain
#print axioms RH.SwapGrowth.gain_is_running
