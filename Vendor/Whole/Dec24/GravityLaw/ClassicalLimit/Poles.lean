import Vendor.Whole.Dec24.GravityLaw.ClassicalLimit.Meromorphic
import Vendor.Whole.Dec24.GravityLaw.ClassicalLimit.FredholmKer
import Vendor.Whole.Dec24.GravityLaw.ClassicalLimit.GaussRigid
import Mathlib.Analysis.Analytic.OfScalars

/-!
# The poles of the two determinants

* `detE_neg_half_ne`: the entire factor of `det (1 − L_s)` is not zero at `s = ½`. A null vector would be a function with
  `a = L_½ a + C`, `a(0) = 0` on `[0, 1]`, and `gauss_rigid_half` excludes it.
* `detE_pos_zero_ne`: the entire factor of `det (1 + L_s)` is not zero at `s = 0`. A null vector has a derivative `g` with
  `g = L₁ g + C`, `g(0) = 0`, and `gauss_rigid_one` excludes it.
* `detMinus_pole`, `detPlus_pole`: so `det (1 − L_s)` has a simple pole at `s = ½`, and the continuation of `det (1 + L_s)` a simple
  pole at `s = 0`.
* `detMinus_not_entire`, `detPlus_not_entire`: no entire function extends either determinant.

On the proof path: it settles "the determinants are entire in `s`": neither is, and `Γ(2s − 1)` times an entire function is the
exact form.
-/

set_option autoImplicit false

noncomputable section

namespace RH.GravityLaw.ClassicalLimit

open scoped BigOperators Topology Real ENNReal
open Filter Metric Set RH.BilliardBound

/-! ## The function of a vector -/

theorem hasFPowerSeries_W (b : W) :
    HasFPowerSeriesOnBall (fun t : ℂ => ∑' j, b j * t ^ j) (FormalMultilinearSeries.ofScalars ℂ (fun j => b j)) 0 1 where
  r_le := by
    refine FormalMultilinearSeries.le_radius_of_bound _ ‖b‖ fun n => ?_
    simp only [NNReal.coe_one, one_pow, mul_one]
    rw [FormalMultilinearSeries.ofScalars_norm, norm_W]
    exact (summable_W b).le_tsum n fun _ _ => norm_nonneg _
  r_pos := one_pos
  hasSum := by
    intro y hy
    have hy1 : ‖y‖ < 1 := by
      have h1 : ‖y‖ₑ < 1 := by simpa using hy
      rwa [← ofReal_norm, ENNReal.ofReal_lt_one] at h1
    rw [zero_add]
    refine ((summable_pt b hy1.le).of_norm.hasSum).congr_fun fun n => ?_
    simp [mul_comm]

/-- A vector whose function vanishes on `[0, 1]` is zero. -/
theorem eq_zero_of_fn {b : W} (h : ∀ x ∈ Icc (0 : ℝ) 1, fn b x = 0) : b = 0 := by
  have h1 := hasFPowerSeries_W b
  have h2 : ∃ᶠ t in 𝓝[≠] (0 : ℂ), ∑' j, b j * t ^ j = 0 := by
    set u : ℕ → ℂ := fun n => ((-(1 / ((n : ℝ) + 2)) : ℝ) : ℂ) with hu
    have h3 : Tendsto u atTop (𝓝[≠] 0) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall fun n => ?_⟩
      · have h4 : Tendsto (fun n : ℕ => -(1 / ((n : ℝ) + 2))) atTop (𝓝 0) := by
          have := (tendsto_const_nhds (x := (1 : ℝ))).div_atTop
            (tendsto_atTop_add_const_right atTop (2 : ℝ) tendsto_natCast_atTop_atTop)
          simpa using this.neg
        exact (Complex.continuous_ofReal.tendsto' 0 0 Complex.ofReal_zero).comp h4
      · have : (0 : ℝ) < 1 / ((n : ℝ) + 2) := by positivity
        simp only [hu, mem_compl_iff, mem_singleton_iff, Complex.ofReal_eq_zero]
        linarith
    refine h3.frequently (Frequently.of_forall fun n => ?_)
    have h5 : (1 : ℝ) / ((n : ℝ) + 2) ≤ 1 / 2 := by
      apply one_div_le_one_div_of_le <;> linarith [(n.cast_nonneg : (0 : ℝ) ≤ n)]
    have h6 : (0 : ℝ) < 1 / ((n : ℝ) + 2) := by positivity
    have h7 := h (1 - 3 / 2 * (1 / ((n : ℝ) + 2))) ⟨by linarith, by linarith⟩
    rw [fn] at h7
    have e : tz (((1 - 3 / 2 * (1 / ((n : ℝ) + 2)) : ℝ)) : ℂ) = u n := by
      simp only [tz, hu]; push_cast; ring
    rw [e] at h7
    exact h7
  have h3 := (h1.hasFPowerSeriesAt.analyticAt.frequently_zero_iff_eventually_zero).1 h2
  have h4 := h1.hasFPowerSeriesAt.eq_zero_of_eventually h3
  ext j
  have h5 := congrArg (fun p : FormalMultilinearSeries ℂ ℂ ℂ => p j fun _ => 1) h4
  simpa [FormalMultilinearSeries.ofScalars_apply_eq] using h5

theorem differentiableOn_fn (b : W) : DifferentiableOn ℂ (fn b) (ball 1 (3 / 2)) := by
  have h1 := (hasFPowerSeries_W b).differentiableOn
  have h2 : DifferentiableOn ℂ tz (ball 1 (3 / 2)) := by unfold tz; fun_prop
  refine h1.comp h2 fun z hz => ?_
  have hz' : ‖z - 1‖ < 3 / 2 := by simpa [dist_eq_norm] using hz
  have h3 : ‖tz z‖ < 1 := by rw [norm_tz]; linarith
  have h4 : ‖tz z‖ₑ < 1 := by rwa [← ofReal_norm, ENNReal.ofReal_lt_one]
  simpa using h4

theorem unit_mem_ball {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) : (x : ℂ) ∈ ball (1 : ℂ) (3 / 2) := by
  rw [mem_ball, dist_eq_norm, ← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_lt]
  constructor <;> linarith [hx.1, hx.2]

theorem unit_mem_disc {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) : (x : ℂ) ∈ disc := ball_subset_closedBall (unit_mem_ball hx)

/-- `L₁` on the real interval, as a convergent series. -/
theorem hasSum_mayer_one (h : W) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    HasSum (fun n : ℕ => ((((x + (n + 1)) ^ 2)⁻¹ : ℝ) : ℂ) * fn h (((x + (n + 1))⁻¹ : ℝ) : ℂ)) (fn (mayerOp 1 h) x) := by
  have hs : (1 : ℝ) / 2 < (1 : ℂ).re := by norm_num
  have hz := unit_mem_disc hx
  have ht := norm_tz_le hz
  have h1 := (pt (tz (x : ℂ)) ht).hasSum ((ContinuousLinearMap.apply ℂ W h).hasSum (hasSum_branch hs))
  rw [fn_eq_pt _ ht]
  refine h1.congr_fun fun n => ?_
  have h2 := acts_branch (s := 1) (by norm_num) n h _ hz
  rw [fn_eq_pt _ ht] at h2
  show _ = pt (tz (x : ℂ)) ht (branch 1 n h)
  rw [h2]
  simp only [phi, psi, mul_one]
  rw [show (-2 : ℂ) = -((2 : ℕ) : ℂ) by norm_num, Complex.cpow_neg, Complex.cpow_natCast]
  push_cast; rfl

/-! ## The rows `i ≥ 1` of the regularised matrix -/

/-- One column entry of the tail of the series, given its values on the coefficients. -/
theorem hasSum_arr_of {s : ℂ} {i k : ℕ} (F : ℕ → ℂ)
    (hF : ∀ j ∈ Finset.range (k + 1), HasSum (fun m : ℕ => pc i (2 * s + j) * ((m : ℂ) + 5) ^ (-(2 * s + j + i))) (F j)) :
    HasSum (fun m => arr s m i k) (∑ m ∈ Finset.range 3, arr s m i k +
      ∑ j ∈ Finset.range (k + 1), ((k.choose j : ℂ) * c₀ ^ (k - j) * (2 / 3) ^ j) * ((-3 / 2) ^ i * F j)) := by
  rw [add_comm, ← hasSum_nat_add_iff 3]
  have h3 := hasSum_sum fun j hj =>
    ((hF j hj).mul_left ((-3 / 2 : ℂ) ^ i)).mul_left ((k.choose j : ℂ) * c₀ ^ (k - j) * (2 / 3) ^ j)
  refine h3.congr_fun fun m => ?_
  rw [arr_eq]
  refine Finset.sum_congr rfl fun j _ => ?_
  have e : ((m + 3 : ℕ) : ℂ) + 2 = (m : ℂ) + 5 := by push_cast; ring
  rw [e]; ring

theorem hasSum_arr_row {s : ℂ} {i : ℕ} (hs : 1 < 2 * s.re + i) (hi : i ≠ 0) (c : ℂ) (k : ℕ) :
    ∃ A : ℂ, HasSum (fun m => arr s m i k) A ∧ matE c s i k = c * A := by
  have hre : ∀ j : ℕ, 1 < (2 * s + j + i).re := fun j => by
    have e : (2 * s + j + i).re = 2 * s.re + j + i := by simp
    rw [e]
    linarith [(j.cast_nonneg : (0 : ℝ) ≤ j)]
  refine ⟨_, hasSum_arr_of (fun j => pc i (2 * s + j) * (riemannZeta (2 * s + j + i) - fs (2 * s + j + i))) fun j _ =>
    (hasSum_tail (hre j)).mul_left _, ?_⟩
  have h4 : ∀ j : ℕ, qz i j s = pc i (2 * s + j) * (riemannZeta (2 * s + j + i) - fs (2 * s + j + i)) := fun j => by
    rw [qz_eq fun h => by have := hre j; rw [h] at this; norm_num at this, ug, if_neg hi, one_mul]
  rw [matE, ug, if_neg hi]
  simp_rw [h4]
  ring

/-- The row `1` at `s = 0`: the pole of `ζ` leaves the term `−(3/2) c₀ᵏ`. -/
theorem hasSum_arr_row_one (c : ℂ) (k : ℕ) :
    ∃ A : ℂ, HasSum (fun m => arr 0 m 1 k) A ∧ matE c 0 1 k = c * (A + c₀ ^ k * (-3 / 2)) := by
  have hre : ∀ j : ℕ, j ≠ 0 → 1 < (2 * (0 : ℂ) + j + (1 : ℕ)).re := fun j hj => by
    have h1 : (1 : ℝ) ≤ j := by exact_mod_cast Nat.one_le_iff_ne_zero.2 hj
    simp; omega
  have hp0 : pc 1 (2 * (0 : ℂ) + ((0 : ℕ) : ℂ)) = 0 := by simp [pc]
  refine ⟨_, hasSum_arr_of (fun j => if j = 0 then 0 else
    pc 1 (2 * 0 + j) * (riemannZeta (2 * 0 + j + (1 : ℕ)) - fs (2 * 0 + j + (1 : ℕ)))) fun j _ => ?_, ?_⟩
  · rcases eq_or_ne j 0 with rfl | hj
    · rw [if_pos rfl, hp0]; simp
    · rw [if_neg hj]; exact (hasSum_tail (hre j hj)).mul_left _
  · have h4 : ∀ j : ℕ, qz 1 j 0 = (if j = 0 then 0 else
        pc 1 (2 * 0 + j) * (riemannZeta (2 * 0 + j + (1 : ℕ)) - fs (2 * 0 + j + (1 : ℕ)))) + if j = 0 then 1 else 0 := fun j => by
      rcases eq_or_ne j 0 with rfl | hj
      · rw [if_pos rfl, if_pos rfl, qz, if_neg one_ne_zero, hp0]
        simp [Ez_one]
      · rw [if_neg hj, if_neg hj, qz_eq fun h => by have := hre j hj; rw [h] at this; norm_num at this, ug,
          if_neg one_ne_zero, one_mul, add_zero]
    have h5 : ∑ j ∈ Finset.range (k + 1), ((k.choose j : ℂ) * c₀ ^ (k - j) * (2 / 3) ^ j) *
        ((-3 / 2) ^ 1 * if j = 0 then 1 else 0) = c₀ ^ k * (-3 / 2) := by
      rw [Finset.sum_eq_single 0 (fun j _ hj => by simp [hj]) (by simp)]; simp
    rw [matE, ug, if_neg one_ne_zero, ← h5]
    simp_rw [h4]
    have h6 : ∀ (f g : ℕ → ℂ) (w : ℕ → ℂ) (q : ℂ), ∑ j ∈ Finset.range (k + 1), w j * (q * (f j + g j)) =
        ∑ j ∈ Finset.range (k + 1), w j * (q * f j) + ∑ j ∈ Finset.range (k + 1), w j * (q * g j) := fun f g w q => by
      rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun j _ => by ring
    rw [h6]
    ring

/-! ## A null vector decays -/

theorem ker_decay {c s : ℂ} {v : W} (hv : ∀ i, v i + ∑' k, matE c s i k * v k = 0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ i, ‖v i‖ ≤ C * (27 / 28) ^ i := by
  obtain ⟨R, hR⟩ := exists_nat_gt ‖s‖
  obtain ⟨K, hK0, hK⟩ := exists_matE_bound c R
  refine ⟨K * ‖v‖, by positivity, fun i => ?_⟩
  rw [eq_neg_of_add_eq_zero_left (hv i), norm_neg]
  refine (tsum_of_norm_bounded ((summable_W v).hasSum.mul_left (K * (27 / 28) ^ i)) fun k => ?_).trans
    (le_of_eq (by rw [norm_W]; ring))
  rw [norm_mul]
  refine mul_le_mul_of_nonneg_right ((hK s hR.le i k).trans ?_) (norm_nonneg _)
  exact mul_le_of_le_one_right (by positivity) (pow_le_one₀ (by norm_num) (by norm_num))

theorem summable_matE_mul (c s : ℂ) (v : W) (i : ℕ) : Summable fun k => matE c s i k * v k := by
  obtain ⟨R, hR⟩ := exists_nat_gt ‖s‖
  obtain ⟨K, hK0, hK⟩ := exists_matE_bound c R
  refine Summable.of_norm_bounded ((summable_W v).mul_left (K * (27 / 28) ^ i)) fun k => ?_
  rw [norm_mul]
  refine mul_le_mul_of_nonneg_right ((hK s hR.le i k).trans ?_) (norm_nonneg _)
  exact mul_le_of_le_one_right (by positivity) (pow_le_one₀ (by norm_num) (by norm_num))

theorem hasSum_dl (v : W) (i : ℕ) : HasSum (fun k => dl i k * v k) (v i) := by
  have := hasSum_single (f := fun k => dl i k * v k) i fun k hk => by simp [dl, hk.symm]
  simpa [dl] using this

/-- The row of a null vector, with the identity put in. -/
theorem ker_row {c s : ℂ} {v : W} (hv : ∀ i, v i + ∑' k, matE c s i k * v k = 0) (i : ℕ) :
    HasSum (fun k => (dl i k + matE c s i k) * v k) 0 := by
  have h1 := (hasSum_dl v i).add (summable_matE_mul c s v i).hasSum
  rw [hv i] at h1
  exact h1.congr_fun fun k => by ring

/-- A bounded determinant with no null vector is not zero. -/
theorem detE_ne_zero_of_ker {c s : ℂ} (h : ∀ v : W, (∀ i, v i + ∑' k, matE c s i k * v k = 0) → v = 0) : detE c s ≠ 0 := by
  intro h0
  obtain ⟨R, hR⟩ := exists_nat_gt ‖s‖
  obtain ⟨K, hK0, hK⟩ := exists_matE_bound c R
  obtain ⟨v, hv0, hv⟩ := exists_ker_of_fdet_eq_zero (hasSum_geo.summable.mul_left K) summable_1415 (fun i => by positivity)
    (fun k => by positivity) (hK s hR.le) h0
  exact hv0 (h v hv)

/-! ## The point `s = ½` for `det (1 − L_s)` -/

theorem matE_half_zero' (c : ℂ) (k : ℕ) : dl 0 k + matE c (1 / 2) 0 k = c * c₀ ^ k := by
  have h1 : ug 0 (1 / 2) = 0 := by simp [ug, Complex.Gamma_zero]
  have h2 : ∀ j : ℕ, qz 0 j (1 / 2) = if j = 0 then 1 else 0 := fun j => by
    rcases j with _ | j
    · simp [qz, Ez_one, Complex.Gamma_zero]
    · have h3 : ∏ l ∈ Finset.range (j + 1), (2 * (1 / 2 : ℂ) - 1 + l) = 0 :=
        Finset.prod_eq_zero (Finset.mem_range.2 (Nat.succ_pos j)) (by norm_num)
      simp only [qz, if_true, h3, Nat.succ_ne_zero, if_false, zero_mul]
      norm_num [Complex.Gamma_zero]
  rw [matE, h1]
  simp_rw [h2]
  rw [zero_mul, zero_add, Finset.sum_eq_single 0 (fun j _ hj => by simp [hj]) (by simp)]
  simp

/-- **Division by `z`** of a vector whose function vanishes at `z = 0`. -/
theorem exists_div {v : W} {C : ℝ} (hC0 : 0 ≤ C) (hC : ∀ i, ‖v i‖ ≤ C * (27 / 28) ^ i) (h0 : ∑' k, v k * c₀ ^ k = 0) :
    ∃ h : W, v 0 = -(3 / 2 * (c₀ * h 0)) ∧ ∀ k, v (k + 1) = 3 / 2 * (h k - c₀ * h (k + 1)) := by
  have hc : ‖c₀‖ ≤ 1 := by rw [norm_c₀]; norm_num
  have hsm : ∀ l, Summable fun j => v (l + j) * c₀ ^ j := fun l => by
    refine Summable.of_norm_bounded (g := fun j => ‖v (l + j)‖) ?_ fun j => ?_
    · simpa only [add_comm l] using (summable_nat_add_iff l).2 (summable_W v)
    · rw [norm_mul, norm_pow]; exact mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hc)
  have hgeo : HasSum (fun j : ℕ => ((2 : ℝ) / 3) ^ j) 3 := by
    have := hasSum_geometric_of_lt_one (r := (2 : ℝ) / 3) (by norm_num) (by norm_num)
    norm_num at this ⊢; exact this
  set f : ℕ → ℂ := fun l => 2 / 3 * ∑' j, v (l + 1 + j) * c₀ ^ j with hf
  have hfs : Summable fun l => ‖f l‖ := by
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun l => ?_) (hasSum_geo.summable.mul_left (2 * C))
    have h1 : ‖∑' j, v (l + 1 + j) * c₀ ^ j‖ ≤ C * (27 / 28) ^ l * 3 := by
      refine tsum_of_norm_bounded (hgeo.mul_left _) fun j => ?_
      rw [norm_mul, norm_pow, norm_c₀]
      refine mul_le_mul_of_nonneg_right ((hC _).trans (mul_le_mul_of_nonneg_left ?_ hC0)) (by positivity)
      exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
    have h2 : ‖(2 / 3 : ℂ)‖ = 2 / 3 := by norm_num
    rw [hf, norm_mul, h2]
    linarith
  have hsplit : ∀ l, ∑' j, v (l + j) * c₀ ^ j = v l + c₀ * ∑' j, v (l + 1 + j) * c₀ ^ j := fun l => by
    rw [(hsm l).tsum_eq_zero_add, ← tsum_mul_left]
    congr 1
    · simp
    · refine tsum_congr fun j => ?_
      rw [show l + (j + 1) = l + 1 + j by omega]; ring
  refine ⟨mkW f hfs, ?_, fun k => ?_⟩
  · have h1 := hsplit 0
    simp only [zero_add] at h1
    rw [h0] at h1
    rw [mkW_apply, hf]
    simp only [zero_add]
    linear_combination -h1
  · rw [mkW_apply, mkW_apply, hf]
    simp only
    linear_combination -hsplit (k + 1)

theorem fn_div {v h : W} (h0 : v 0 = -(3 / 2 * (c₀ * h 0))) (hk : ∀ k, v (k + 1) = 3 / 2 * (h k - c₀ * h (k + 1))) {z : ℂ}
    (hz : z ∈ disc) : fn v z = z * fn h z := by
  have ht := norm_tz_le hz
  have h1 := (summable_pt h ht).of_norm
  have h2 := (summable_pt v ht).of_norm
  have h3 : fn h z = h 0 + ∑' k, h (k + 1) * tz z ^ (k + 1) := by rw [fn, h1.tsum_eq_zero_add]; simp
  have h4 : fn v z = v 0 + ∑' k, v (k + 1) * tz z ^ (k + 1) := by rw [fn, h2.tsum_eq_zero_add]; simp
  have h5 : ∑' k, v (k + 1) * tz z ^ (k + 1) = 3 / 2 * (tz z * fn h z - c₀ * ∑' k, h (k + 1) * tz z ^ (k + 1)) := by
    have h6 : HasSum (fun k => h k * tz z ^ k) (fn h z) := h1.hasSum
    have h7 := ((summable_nat_add_iff 1).2 h1).hasSum
    refine HasSum.tsum_eq ((((h6.mul_left (tz z)).sub (h7.mul_left c₀)).mul_left (3 / 2)).congr_fun fun k => ?_)
    rw [hk]; ring
  rw [h4, h5, h0]
  have h8 : z = 3 / 2 * (tz z - c₀) := by simp only [tz, c₀]; ring
  have h9 : ∑' k, h (k + 1) * tz z ^ (k + 1) = fn h z - h 0 := by rw [h3]; ring
  rw [h9]
  linear_combination (-(fn h z)) * h8

/-- `(3/2)(1/(z + m + 1)) (τ − c₀) = 1/(z + m + 1)²`, on the coefficients. -/
theorem arr_half_one (m i k : ℕ) : 3 / 2 * (arr (1 / 2) m i (k + 1) - c₀ * arr (1 / 2) m i k) = arr 1 m i k := by
  have h1 := taylor_sub_const_mul (r := 4 / 3) (by norm_num)
    ((differentiableOn_gphi (1 / 2) [m]).mul ((differentiableOn_gtau [m]).pow (k + 1)))
    ((differentiableOn_gphi (1 / 2) [m]).mul ((differentiableOn_gtau [m]).pow k)) c₀ i
  have h2 := taylor_finset_sum {()} (fun _ : Unit => (2 / 3 : ℂ)) (fun _ t => gphi 1 [m] t * gtau [m] t ^ k) (r := 4 / 3) (by norm_num)
    (fun _ => (differentiableOn_gphi 1 [m]).mul ((differentiableOn_gtau [m]).pow k)) i
  simp only [Finset.sum_singleton] at h2
  have h3 : taylor (fun t => gphi (1 / 2) [m] t * gtau [m] t ^ (k + 1) - c₀ * (gphi (1 / 2) [m] t * gtau [m] t ^ k)) i =
      taylor (fun t => 2 / 3 * (gphi 1 [m] t * gtau [m] t ^ k)) i := by
    congr 1
    funext t
    have e1 : gtau [m] t = 2 / 3 * (zt t + ((m : ℂ) + 1))⁻¹ + c₀ := by simp only [gtau, psi, c₀, tz]; ring
    have e2 : gphi (1 / 2) [m] t = (zt t + ((m : ℂ) + 1))⁻¹ := by
      simp only [gphi, phi, mul_one]
      rw [show -(2 * (1 / 2 : ℂ)) = -1 by norm_num, Complex.cpow_neg_one]
    have e3 : gphi 1 [m] t = ((zt t + ((m : ℂ) + 1))⁻¹) ^ 2 := by
      simp only [gphi, phi, mul_one]
      rw [show (-2 : ℂ) = -((2 : ℕ) : ℂ) by norm_num, Complex.cpow_neg, Complex.cpow_natCast, inv_pow]
    rw [pow_succ, e2, e3]
    linear_combination ((zt t + ((m : ℂ) + 1))⁻¹ * gtau [m] t ^ k) * e1
  have h4 : taylor (fun t => gphi (1 / 2) [m] t * gtau [m] t ^ (k + 1) - c₀ * (gphi (1 / 2) [m] t * gtau [m] t ^ k)) i =
      arr (1 / 2) m i (k + 1) - c₀ * arr (1 / 2) m i k := h1
  have h5 : taylor (fun t => 2 / 3 * (gphi 1 [m] t * gtau [m] t ^ k)) i = 2 / 3 * arr 1 m i k := h2
  rw [← h4, h3, h5]; ring

/-- The real or imaginary part of a function on `[0, 1]` with `a = L_½ a + C`, `a(0) = 0`, vanishes. -/
theorem half_part {v h : W} {C : ℂ} (h0 : fn v 0 = 0) (hvh : ∀ z ∈ disc, fn v z = z * fn h z)
    (heq : ∀ z ∈ disc, fn v z = fn (mayerOp 1 h) z + C) (L : ℂ →L[ℝ] ℝ) : ∀ x ∈ Icc (0 : ℝ) 1, L (fn v x) = 0 := by
  have hd := differentiableOn_fn v
  have hL : ∀ (r : ℝ) (z : ℂ), L ((r : ℂ) * z) = r * L z := fun r z => by
    rw [← Complex.real_smul, map_smul, smul_eq_mul]
  refine Rigid.gauss_rigid_half (a := fun x => L (fn v x)) (g := fun x => L (deriv (fn v) x)) (C := L C) (by simp [h0])
    (fun x hx => ?_) ?_ fun x hx => ?_
  · have h1 := (hd.differentiableAt (isOpen_ball.mem_nhds (unit_mem_ball hx))).hasDerivAt.comp_ofReal
    exact L.hasFDerivAt.comp_hasDerivAt x h1
  · have h1 : ContinuousOn (deriv (fn v)) (ball 1 (3 / 2)) := (hd.deriv isOpen_ball).continuousOn
    exact L.continuous.comp_continuousOn (h1.comp Complex.continuous_ofReal.continuousOn fun x hx => unit_mem_ball hx)
  · have h1 := L.hasSum (hasSum_mayer_one h hx)
    rw [heq _ (unit_mem_disc hx), map_add, ← h1.tsum_eq]
    congr 1
    refine tsum_congr fun n => ?_
    have h2 : (0 : ℝ) < x + ((n : ℝ) + 1) := by have := hx.1; positivity
    rw [hvh _ (unit_mem_disc (Rigid.arg_mem hx.1 n)), hL, hL]
    field_simp

theorem eq_zero_of_parts {z : ℂ} (h : ∀ L : ℂ →L[ℝ] ℝ, L z = 0) : z = 0 :=
  Complex.ext (h Complex.reCLM) (h Complex.imCLM)

theorem zero_mem_disc : (0 : ℂ) ∈ disc := by simp [disc]; norm_num

theorem eq_add_const {v w : W} (h : ∀ i, i ≠ 0 → v i = w i) {z : ℂ} (hz : z ∈ disc) : fn v z = fn w z + (v 0 - w 0) := by
  have h1 : v = w + (v 0 - w 0) • e 0 := by
    ext i
    show v i = w i + (v 0 - w 0) • (e 0) i
    rcases eq_or_ne i 0 with rfl | hi
    · simp [e_apply]
    · simp [e_apply, hi, h i hi]
  have ht := norm_tz_le hz
  have h2 := fn_e_zero z
  rw [fn_eq_pt _ ht] at h2 ⊢
  rw [fn_eq_pt _ ht]
  conv_lhs => rw [h1]
  rw [map_add, map_smul, h2, smul_eq_mul, mul_one]

/-- **`detE (−1) (½) ≠ 0`.** -/
theorem detE_neg_half_ne : detE (-1) (1 / 2) ≠ 0 := by
  refine detE_ne_zero_of_ker fun v hv => ?_
  have h0 : ∑' k, v k * c₀ ^ k = 0 := by
    have h1 := (ker_row hv 0).neg
    rw [neg_zero] at h1
    refine (h1.congr_fun fun k => ?_).tsum_eq
    rw [matE_half_zero']; ring
  obtain ⟨C, hC0, hC⟩ := ker_decay hv
  obtain ⟨h, hh0, hhk⟩ := exists_div hC0 hC h0
  have hrow : ∀ i, i ≠ 0 → v i = mayerOp 1 h i := fun i hi => by
    have hi1 : (1 : ℝ) ≤ i := by exact_mod_cast Nat.one_le_iff_ne_zero.2 hi
    choose A hA hA' using hasSum_arr_row (s := 1 / 2) (i := i) (by norm_num; omega) hi (-1)
    have h2 : ∀ k, 3 / 2 * (A (k + 1) - c₀ * A k) = entry (mayerOp 1) i k := fun k => by
      have h3 := (((hA (k + 1)).sub ((hA k).mul_left c₀)).mul_left (3 / 2)).congr_fun fun m => (arr_half_one m i k).symm
      exact h3.unique (hasSum_entry (by norm_num) i k)
    have hAs : ∀ w : W, Summable fun k => A k * w k := fun w =>
      (summable_matE_mul (-1) (1 / 2) w i).neg.congr fun k => by rw [hA']; ring
    have h4 : v i = ∑' k, A k * v k := by
      have h5 := hv i
      have h6 : ∑' k, matE (-1) (1 / 2) i k * v k = -∑' k, A k * v k := by
        rw [← tsum_neg]; exact tsum_congr fun k => by rw [hA']; ring
      rw [h6] at h5
      linear_combination h5
    have h7 : HasSum (fun k => A (k + 1) * h k) (∑' k, A (k + 1) * h k) := by
      refine Summable.hasSum ?_
      have h8 := (hAs h).mul_left c₀
      have h9 := (hasSum_apply (mayerOp 1) h i).summable.mul_left (2 / 3)
      exact (h9.add h8).congr fun k => by rw [← h2]; ring
    have h10 := (((h7.sub ((hAs h).hasSum.mul_left c₀)).mul_left (3 / 2)).congr_fun
      (fun k => show h k * entry (mayerOp 1) i k = _ by rw [← h2]; ring)).unique (hasSum_apply (mayerOp 1) h i)
    rw [← h10, h4, (hAs v).tsum_eq_zero_add, (hAs h).tsum_eq_zero_add, hh0]
    have h11 := (summable_nat_add_iff 1).2 (hAs h)
    have h12 : ∑' k, A (k + 1) * v (k + 1) = 3 / 2 * (∑' k, A (k + 1) * h k - c₀ * ∑' k, A (k + 1) * h (k + 1)) :=
      (((h7.sub (h11.hasSum.mul_left c₀)).mul_left (3 / 2)).congr_fun fun k => by rw [hhk]; ring).tsum_eq
    rw [h12]; ring
  have hfn0 : fn v 0 = 0 := h0
  refine eq_zero_of_fn fun x hx => eq_zero_of_parts fun L => ?_
  exact half_part hfn0 (fun z hz => fn_div hh0 hhk hz) (fun z hz => eq_add_const hrow hz) L x hx

/-! ## The point `s = 0` for `det (1 + L_s)` -/

theorem matE_zero_zero (k : ℕ) : dl 0 k + matE 1 0 0 k = -(2 / 3 * (k * c₀ ^ (k - 1))) := by
  have hG : Complex.Gamma (2 * 0 - 1) = 0 := by
    have := Complex.Gamma_neg_nat_eq_zero 1
    simpa using this
  have h1 : ug 0 0 = 0 := by rw [ug, if_pos rfl, hG, inv_zero]
  have h2 : ∀ j : ℕ, qz 0 j 0 = if j = 1 then -1 else 0 := fun j => by
    rw [qz, if_pos rfl, hG]
    rcases j with _ | _ | j
    · simp [Complex.Gamma_zero]
    · simp [Ez_one]
    · have h3 : ∏ l ∈ Finset.range (j + 1 + 1), (2 * (0 : ℂ) - 1 + l) = 0 :=
        Finset.prod_eq_zero (i := 1) (Finset.mem_range.2 (by omega)) (by norm_num)
      rw [h3]; simp
  rw [matE, h1]
  simp_rw [h2]
  rw [zero_mul, zero_add]
  rcases k with _ | k
  · simp
  · rw [Finset.sum_eq_single 1]
    · simp; ring
    · intro j _ hj; rw [if_neg hj]; ring
    · intro h; exact absurd (Finset.mem_range.2 (by omega)) h

/-- The derivative of `τᵏ` on the coefficients: `(i + 1) (arr 0)_{i+1,k+1} = −(k + 1) (arr 1)_{i,k}`. -/
theorem arr_zero_one (m i k : ℕ) : ((i : ℂ) + 1) * arr 0 m (i + 1) (k + 1) = -(((k : ℂ) + 1) * arr 1 m i k) := by
  have hball : ball (0 : ℂ) (4 / 3) ∈ 𝓝 (0 : ℂ) := isOpen_ball.mem_nhds (mem_ball_self (by norm_num))
  have hd : deriv (fun t => gphi 0 [m] t * gtau [m] t ^ (k + 1)) =ᶠ[𝓝 0]
      fun t => -((k : ℂ) + 1) * (gphi 1 [m] t * gtau [m] t ^ k) := by
    filter_upwards [hball] with t ht
    have hz := mapsTo_zt ht
    have hne := ne_zero_letter hz m
    have e0 : (fun t => gphi 0 [m] t * gtau [m] t ^ (k + 1)) = fun t => gtau [m] t ^ (k + 1) := by
      funext t; simp [gphi, phi]
    have h2 : HasDerivAt (fun u => zt u + ((m : ℂ) + 1)) (3 / 2) t := by
      unfold zt
      simpa using (((hasDerivAt_id t).const_mul (3 / 2 : ℂ)).const_add 1).add_const ((m : ℂ) + 1)
    have h3 : HasDerivAt (gtau [m]) (2 / 3 * (-(3 / 2) / (zt t + ((m : ℂ) + 1)) ^ 2)) t :=
      ((h2.inv hne).sub_const 1).const_mul (2 / 3)
    rw [e0, (show HasDerivAt (fun t => gtau [m] t ^ (k + 1)) _ t from h3.pow (k + 1)).deriv]
    simp only [gphi, phi, mul_one]
    rw [show (-2 : ℂ) = -((2 : ℕ) : ℂ) by norm_num, Complex.cpow_neg, Complex.cpow_natCast]
    push_cast
    ring
  have h1 : iteratedDeriv (i + 1) (fun t => gphi 0 [m] t * gtau [m] t ^ (k + 1)) 0 =
      -((k : ℂ) + 1) * iteratedDeriv i (fun t => gphi 1 [m] t * gtau [m] t ^ k) 0 := by
    rw [iteratedDeriv_succ', hd.iteratedDeriv_eq, iteratedDeriv_const_mul_field]
  have hf : (Nat.factorial i : ℂ) ≠ 0 := by exact_mod_cast i.factorial_ne_zero
  have hi : (i : ℂ) + 1 ≠ 0 := by exact_mod_cast i.succ_ne_zero
  rw [arr, arr, taylor, taylor, h1, Nat.factorial_succ]
  push_cast
  field_simp

theorem arr_zero_col (m i : ℕ) : arr 0 m (i + 1) 0 = 0 := by
  have e : (fun t => gphi 0 [m] t * gtau [m] t ^ 0) = fun _ => (1 : ℂ) := by funext t; simp [gphi, phi]
  rw [arr, e, taylor, iteratedDeriv_const, if_neg (Nat.succ_ne_zero i), mul_zero]

/-- The real or imaginary part of a function on `[0, 1]` with `g = L₁ g + C`, `g(0) = 0`, vanishes. -/
theorem one_part {b : W} {C : ℂ} (h0 : fn b 0 = 0) (heq : ∀ z ∈ disc, fn b z = fn (mayerOp 1 b) z + C) (L : ℂ →L[ℝ] ℝ) :
    ∀ x ∈ Icc (0 : ℝ) 1, L (fn b x) = 0 := by
  have hL : ∀ (r : ℝ) (z : ℂ), L ((r : ℂ) * z) = r * L z := fun r z => by
    rw [← Complex.real_smul, map_smul, smul_eq_mul]
  refine Rigid.gauss_rigid_one (g := fun x => L (fn b x)) (C := L C) ?_ (by simp [h0]) fun x hx => ?_
  · exact L.continuous.comp_continuousOn ((differentiableOn_fn b).continuousOn.comp Complex.continuous_ofReal.continuousOn
      fun x hx => unit_mem_ball hx)
  · have h1 := L.hasSum (hasSum_mayer_one b hx)
    rw [heq _ (unit_mem_disc hx), map_add, ← h1.tsum_eq]
    congr 1
    exact tsum_congr fun n => by rw [hL]

/-- **`detE 1 0 ≠ 0`.** -/
theorem detE_pos_zero_ne : detE 1 0 ≠ 0 := by
  refine detE_ne_zero_of_ker fun v hv => ?_
  obtain ⟨C, hC0, hC⟩ := ker_decay hv
  -- the derivative
  have hbs : Summable fun i : ℕ => ‖((i : ℂ) + 1) * v (i + 1)‖ := by
    have h1 := summable_pow_mul_geometric_of_norm_lt_one (R := ℝ) 1 (r := 27 / 28) (by norm_num)
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun i => ?_) (((summable_nat_add_iff 1).2 h1).mul_left C)
    have e : ‖(i : ℂ) + 1‖ = (i : ℝ) + 1 := by
      have : (i : ℂ) + 1 = ((i + 1 : ℕ) : ℂ) := by push_cast; rfl
      rw [this, Complex.norm_natCast]; push_cast; rfl
    rw [norm_mul, e]
    have := hC (i + 1)
    have hi : (0 : ℝ) ≤ (i : ℝ) + 1 := by positivity
    calc ((i : ℝ) + 1) * ‖v (i + 1)‖ ≤ ((i : ℝ) + 1) * (C * (27 / 28) ^ (i + 1)) := by gcongr
      _ = _ := by push_cast; ring
  set b : W := mkW _ hbs with hb
  have hbi : ∀ i, b i = ((i : ℂ) + 1) * v (i + 1) := fun i => rfl
  have hb0 : fn b 0 = 0 := by
    have h1 := ker_row hv 0
    have h2 := (hasSum_nat_add_iff' 1).2 h1
    simp only [Finset.range_one, Finset.sum_singleton, matE_zero_zero] at h2
    have h3 := h2.mul_left (-(3 / 2))
    rw [show -(3 / 2 : ℂ) * (0 - -(2 / 3 * (((0 : ℕ) : ℂ) * c₀ ^ (0 - 1))) * v 0) = 0 by simp] at h3
    refine (h3.congr_fun fun k => ?_).tsum_eq
    show b k * c₀ ^ k = _
    rw [hbi, Nat.add_sub_cancel]; push_cast; ring
  have hrow : ∀ i, b i = mayerOp 1 b i + if i = 0 then 3 / 2 * fn v 0 else 0 := fun i => by
    have hA : ∀ k, ∃ A : ℂ, HasSum (fun m => arr 0 m (i + 1) k) A ∧
        matE 1 0 (i + 1) k = A + if i = 0 then c₀ ^ k * (-3 / 2) else 0 := fun k => by
      rcases eq_or_ne i 0 with rfl | hi
      · obtain ⟨A, h1, h2⟩ := hasSum_arr_row_one 1 k
        exact ⟨A, h1, by rw [zero_add, h2, if_pos rfl, one_mul]⟩
      · have hi1 : (1 : ℝ) ≤ i := by exact_mod_cast Nat.one_le_iff_ne_zero.2 hi
        obtain ⟨A, h1, h2⟩ := hasSum_arr_row (s := 0) (i := i + 1) (by push_cast; simp; omega) (Nat.succ_ne_zero i) 1 k
        exact ⟨A, h1, by rw [h2, if_neg hi, one_mul, add_zero]⟩
    choose A hA1 hA2 using hA
    have hA0 : A 0 = 0 := (hA1 0).unique (by simp [arr_zero_col])
    have hAk : ∀ k : ℕ, ((i : ℂ) + 1) * A (k + 1) = -(((k : ℂ) + 1) * entry (mayerOp 1) i k) := fun k => by
      refine ((hA1 (k + 1)).mul_left _).unique ?_
      refine (((hasSum_entry (s := 1) (by norm_num) i k).mul_left ((k : ℂ) + 1)).neg).congr_fun fun m => arr_zero_one m i k
    have h1 := hasSum_apply (mayerOp 1) b i
    -- the row of `v`
    have h2 : HasSum (fun k => ((i : ℂ) + 1) * (A k * v k)) (-(mayerOp 1 b i)) := by
      rw [← hasSum_nat_add_iff' 1]
      simp only [Finset.range_one, Finset.sum_singleton, hA0, zero_mul, mul_zero, sub_zero]
      refine h1.neg.congr_fun fun k => ?_
      rw [hbi]
      linear_combination v (k + 1) * hAk k
    have hc₀ : ‖c₀‖ ≤ 1 := by rw [norm_c₀]; norm_num
    have h3 : HasSum (fun k => ((i : ℂ) + 1) * ((if i = 0 then c₀ ^ k * (-3 / 2) else 0) * v k))
        (if i = 0 then -(3 / 2 * fn v 0) else 0) := by
      split_ifs with hi
      · have h4 : HasSum (fun k => v k * c₀ ^ k) (fn v 0) := (summable_pt v hc₀).of_norm.hasSum
        have h5 := h4.mul_left (-(3 / 2))
        rw [neg_mul] at h5
        refine h5.congr_fun fun k => ?_
        rw [hi]; push_cast; ring
      · simp
    have h6 : ((i : ℂ) + 1) * ∑' k, matE 1 0 (i + 1) k * v k = -(mayerOp 1 b i) + if i = 0 then -(3 / 2 * fn v 0) else 0 := by
      rw [← tsum_mul_left]
      refine ((h2.add h3).congr_fun fun k => ?_).tsum_eq
      rw [hA2]; ring
    have h7 := hv (i + 1)
    rw [hbi]
    split_ifs at h6 ⊢ <;> linear_combination ((i : ℂ) + 1) * h7 - h6
  have hconst : ∀ z ∈ disc, fn b z = fn (mayerOp 1 b) z + (b 0 - mayerOp 1 b 0) := fun z hz =>
    eq_add_const (fun i hi => by rw [hrow i, if_neg hi, add_zero]) hz
  have hbz : b = 0 := eq_zero_of_fn fun x hx => eq_zero_of_parts fun L => one_part hb0 hconst L x hx
  have hv1 : ∀ i, v (i + 1) = 0 := fun i => by
    have h1 : b i = 0 := by rw [hbz]; rfl
    rw [hbi] at h1
    exact (mul_eq_zero.1 h1).resolve_left (by exact_mod_cast i.succ_ne_zero)
  have hv0 : v 0 = 0 := by
    have h1 := hrow 0
    rw [if_pos rfl, hbz, map_zero] at h1
    have h2 : fn v 0 = v 0 := by
      rw [fn, tsum_eq_single 0 fun j hj => by
        obtain ⟨i, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj
        rw [hv1, zero_mul]]
      simp
    rw [h2] at h1
    have h3 : (0 : ℂ) = 0 + 3 / 2 * v 0 := h1
    linear_combination -(2 / 3) * h3
  ext i
  rcases i with _ | i
  · exact hv0
  · exact hv1 i

/-! ## The poles -/

/-- The residue of `Γ(2s − 1)` at `s = ½`. -/
theorem tendsto_Gamma_half : Tendsto (fun s : ℂ => (s - 1 / 2) * Complex.Gamma (2 * s - 1)) (𝓝[≠] (1 / 2)) (𝓝 (1 / 2)) := by
  have h1 : ContinuousAt (fun s : ℂ => Complex.Gamma (2 * s) / 2) (1 / 2) := by
    refine ContinuousAt.div_const (ContinuousAt.comp (g := Complex.Gamma) ?_ (by fun_prop)) _
    refine (Complex.differentiableAt_Gamma _ fun m hm => ?_).continuousAt
    have := congrArg Complex.re hm
    norm_num at this
    linarith [(m.cast_nonneg : (0 : ℝ) ≤ m)]
  have h2 : Complex.Gamma (2 * (1 / 2)) / 2 = 1 / 2 := by norm_num [Complex.Gamma_one]
  have h3 := h1.tendsto
  rw [h2] at h3
  refine (h3.mono_left nhdsWithin_le_nhds).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with s hs
  have hs' : s ≠ 1 / 2 := hs
  have h4 : 2 * s - 1 ≠ 0 := fun h => hs' (by linear_combination h / 2)
  have h5 := Complex.Gamma_add_one _ h4
  rw [show 2 * s - 1 + 1 = 2 * s by ring] at h5
  rw [h5]; ring

/-- The residue of `Γ(2s − 1)` at `s = 0`. -/
theorem tendsto_Gamma_zero : Tendsto (fun s : ℂ => s * Complex.Gamma (2 * s - 1)) (𝓝[≠] 0) (𝓝 (-(1 / 2))) := by
  have h1 : ContinuousAt (fun s : ℂ => Complex.Gamma (2 * s + 1) / (2 * (2 * s - 1))) 0 := by
    refine ContinuousAt.div (ContinuousAt.comp (g := Complex.Gamma) ?_ (by fun_prop)) (by fun_prop) (by norm_num)
    refine (Complex.differentiableAt_Gamma _ fun m hm => ?_).continuousAt
    have := congrArg Complex.re hm
    norm_num at this
    linarith [(m.cast_nonneg : (0 : ℝ) ≤ m)]
  have h2 : Complex.Gamma (2 * 0 + 1) / (2 * (2 * 0 - 1)) = -(1 / 2) := by norm_num [Complex.Gamma_one]
  have h3 := h1.tendsto
  rw [h2] at h3
  refine (h3.mono_left nhdsWithin_le_nhds).congr' ?_
  have hne : ∀ᶠ s : ℂ in 𝓝[≠] 0, 2 * s - 1 ≠ 0 :=
    ((by fun_prop : ContinuousAt (fun s : ℂ => 2 * s - 1) 0).eventually_ne (by norm_num)).filter_mono nhdsWithin_le_nhds
  filter_upwards [self_mem_nhdsWithin, hne] with s hs h4
  have hs' : s ≠ 0 := hs
  have h5 := Complex.Gamma_add_one _ h4
  have h6 := Complex.Gamma_add_one (2 * s) (mul_ne_zero two_ne_zero hs')
  rw [show 2 * s - 1 + 1 = 2 * s by ring] at h5
  rw [h6, h5]
  field_simp

/-- **`det (1 − L_s)` has a simple pole at `s = ½`**: `(s − ½) det (1 − L_s)` tends to a number that is not zero. -/
theorem detMinus_pole : ∃ r : ℂ, r ≠ 0 ∧ Tendsto (fun s => (s - 1 / 2) * detMinus s) (𝓝[≠] (1 / 2)) (𝓝 r) := by
  refine ⟨1 / 2 * detE (-1) (1 / 2), mul_ne_zero (by norm_num) detE_neg_half_ne, ?_⟩
  have h1 := tendsto_Gamma_half.mul (((differentiable_detE (-1)).continuous.tendsto (1 / 2)).mono_left
    (nhdsWithin_le_nhds (s := {1 / 2}ᶜ)))
  refine h1.congr' ?_
  have hU : {s : ℂ | 0 < s.re} ∈ 𝓝 (1 / 2 : ℂ) :=
    (isOpen_lt continuous_const Complex.continuous_re).mem_nhds (show (0 : ℝ) < (1 / 2 : ℂ).re by norm_num)
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds hU] with s hs hs0
  rw [detMinus_eq_Gamma ⟨hs0, hs⟩]; ring

/-- **The continuation of `det (1 + L_s)` has a simple pole at `s = 0`.** -/
theorem detPlus_pole : ∃ r : ℂ, r ≠ 0 ∧ Tendsto (fun s => s * (Complex.Gamma (2 * s - 1) * detE 1 s)) (𝓝[≠] 0) (𝓝 r) := by
  refine ⟨-(1 / 2) * detE 1 0, mul_ne_zero (by norm_num) detE_pos_zero_ne, ?_⟩
  have h1 := tendsto_Gamma_zero.mul (((differentiable_detE 1).continuous.tendsto 0).mono_left
    (nhdsWithin_le_nhds (s := {0}ᶜ)))
  exact h1.congr fun s => by ring

/-- **`det (1 − L_s)` is not entire**: no entire function agrees with it, on `Re s > 1` already. -/
theorem detMinus_not_entire : ¬ ∃ D : ℂ → ℂ, Differentiable ℂ D ∧ ∀ s : ℂ, 1 < s.re → D s = Det (mayerOp s) := by
  rintro ⟨D, hD, h⟩
  have h1 : EqOn D (fun s => Complex.Gamma (2 * s - 1) * detE (-1) s) extU := by
    refine (hD.differentiableOn.analyticOnNhd isOpen_extU).eqOn_of_preconnected_of_eventuallyEq
      ((DifferentiableOn.mul (fun s hs => ?_) (differentiable_detE (-1)).differentiableOn).analyticOnNhd isOpen_extU)
      isPreconnected_extU (z₀ := 2) ⟨by simp, fun e => by
        have := congrArg Complex.re (show (2 : ℂ) = 1 / 2 from e); norm_num at this⟩ ?_
    · refine (DifferentiableAt.comp s (g := Complex.Gamma) (Complex.differentiableAt_Gamma _ fun m hm => ?_)
        (by fun_prop)).differentiableWithinAt
      exact Gamma_ne_zero_extU hs (by rw [hm]; exact Complex.Gamma_neg_nat_eq_zero m)
    · filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).mem_nhds (show (1 : ℝ) < (2 : ℂ).re by norm_num)] with s hs
      have hs' : (1 : ℝ) < s.re := hs
      rw [h s hs, ← detMinus_eq (by linarith)]
      exact detMinus_eq_Gamma ⟨show 0 < s.re by linarith, fun e => by
        rw [show s = 1 / 2 from e] at hs'; norm_num at hs'⟩
  obtain ⟨r, hr, h2⟩ := detMinus_pole
  have h3 : Tendsto (fun s : ℂ => (s - 1 / 2) * D s) (𝓝[≠] (1 / 2)) (𝓝 0) := by
    have h4 : ContinuousAt (fun s : ℂ => (s - 1 / 2) * D s) (1 / 2) := (by fun_prop : ContinuousAt (fun s : ℂ => s - 1 / 2) (1 / 2)).mul
      hD.continuous.continuousAt
    simpa using h4.tendsto.mono_left nhdsWithin_le_nhds
  refine hr (tendsto_nhds_unique (h2.congr' ?_) h3)
  have hU : {s : ℂ | 0 < s.re} ∈ 𝓝 (1 / 2 : ℂ) :=
    (isOpen_lt continuous_const Complex.continuous_re).mem_nhds (show (0 : ℝ) < (1 / 2 : ℂ).re by norm_num)
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds hU] with s hs hs0
  rw [h1 ⟨hs0, hs⟩, detMinus_eq_Gamma ⟨hs0, hs⟩]

/-- **`det (1 + L_s)` is not entire**: no entire function agrees with it, on `Re s > 1` already. -/
theorem detPlus_not_entire : ¬ ∃ D : ℂ → ℂ, Differentiable ℂ D ∧ ∀ s : ℂ, 1 < s.re → D s = Det (-mayerOp s) := by
  rintro ⟨D, hD, h⟩
  have h1 : (fun s => (Complex.Gamma (2 * s - 1))⁻¹ * D s) = detE 1 := by
    refine AnalyticOnNhd.eq_of_eventuallyEq (z₀ := 2) (fun s _ => ?_) (fun s _ => (differentiable_detE 1).analyticAt s) ?_
    · exact ((Complex.differentiable_one_div_Gamma.comp (by fun_prop : Differentiable ℂ fun s : ℂ => 2 * s - 1)).mul hD).analyticAt s
    · filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).mem_nhds (show (1 : ℝ) < (2 : ℂ).re by norm_num)] with s hs
      have hs' : (1 : ℝ) < s.re := hs
      rw [h s hs, ← detPlus_eq (by linarith)]
      exact inv_Gamma_mul_detPlus ⟨show 0 < s.re by linarith, fun e => by
        rw [show s = 1 / 2 from e] at hs'; norm_num at hs'⟩
  have h2 := congrFun h1 0
  have hG : Complex.Gamma (2 * 0 - 1) = 0 := by simpa using Complex.Gamma_neg_nat_eq_zero 1
  simp only [hG, inv_zero, zero_mul] at h2
  exact detE_pos_zero_ne h2.symm

end RH.GravityLaw.ClassicalLimit
