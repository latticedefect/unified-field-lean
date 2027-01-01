import Mathlib

/-!
# The Hurwitz zeta function at `s = 0`, from the exponential zeta function at `s = 1`

Tom, 2027-01-01: prove Lerch's formula (asked after OpenAI's release of 31 December 2026, paper XV, whose leading-term
determinant needs `∂_s ζ(0, a) = log Γ(a) − ½ log 2π`, and XV.A, whose signed values at `s = 0` of Artin L-functions need it).

## The plan (Mathlib at this pin)

Mathlib's `HurwitzZeta.hurwitzZeta a s` (`a` on the circle `ℝ/ℤ`) is `hurwitzZetaEven + hurwitzZetaOdd`, continued from the
Dirichlet series; `hurwitzZeta_neg_nat` gives `ζ(−k, a)` only for `k ≥ 1` (the case `k = 0` is a Mathlib TODO), and nothing
gives `∂_s ζ(0, a)` except `deriv_riemannZeta_zero` at `a = 0`. Both values at `0` are read off the exponential zeta function
`expZeta a` at `s = 1` through the functional equations, and `expZeta a 1` is the value at `1` of a Dirichlet series that
converges there only conditionally. So:

1. **Abel at `s = 1`** (`AbelOne`). For coefficients `c` with bounded partial sums `S(n)`, Abel summation
   (`tendsto_sum_mul_atTop_nhds_one_sub_integral₀`, Mathlib) gives `∑_{k ≤ n} c_k/k → V = ∫₁^∞ S(⌊t⌋) t⁻² dt`; the integral
   representation `LSeries c s = s ∫₁^∞ S(⌊t⌋) t^(−s−1) dt` for `s > 1` (`LSeries_eq_mul_integral`, Mathlib) and dominated
   convergence give `LSeries c s → V` as `s → 1⁺`. So a function continuous at `1` that agrees with `LSeries c` right of `1`
   takes the value `V` at `1` (`value_at_one`).
2. **`expZeta a 1 = −log(1 − e^{2πia})`** for `0 < a < 1` (`expZeta_one`). Take `c_n = e^{2πian}`: its partial sums are bounded
   (a geometric sum), `expZeta a` is entire for `a ≠ 0`, and Abel's theorem for power series
   (`Complex.tendsto_tsum_powerSeries_nhdsWithin_lt`, Mathlib) with `∑ zⁿ/n = −log(1 − z)` identifies `V`. With
   `1 − e^{2πia} = 2 sin(πa) · e^{iπ(a − ½)}` this is `−log(2 sin πa) − iπ(a − ½)`.
3. **`cosZeta a 1 = −log(2 sin πa)`, `sinZeta a 1 = π(½ − a)`** (`cosZeta_one`, `sinZeta_one`), by `cosZeta = (expZeta a + expZeta (−a))/2`
   and the same with `sin`.
4. **`ζ(0, a) = ½ − a`** for `0 < a ≤ 1` (`hurwitzZeta_zero`): the even part vanishes at `0` for `a ≠ 0` (Mathlib), and
   the odd part is `completedSinZeta a 1 = sinZeta a 1 / π` by the functional equation `completedHurwitzZetaOdd_one_sub`.

The derivative at `0` is in `EvenPart.lean`; what it proves and what it does not is stated there.
-/

set_option autoImplicit false

noncomputable section

open Complex Filter Topology Finset MeasureTheory HurwitzZeta Asymptotics
open scoped Real

namespace RH.Lerch

/-! ## 1. Abel summation at `s = 1` for bounded partial sums -/

section AbelOne

variable (c : ℕ → ℂ) {B M : ℝ}

theorem sum_Icc_zero_eq (hc : c 0 = 0) (n : ℕ) : ∑ k ∈ Icc 0 n, c k = ∑ k ∈ Icc 1 n, c k := by
  rw [← insert_Icc_add_one_left_eq_Icc n.zero_le, sum_insert (by simp), hc, zero_add, zero_add]

/-- **Abel summation**: `∑_{k ≤ n} c_k / k → ∫₁^∞ S(⌊t⌋) t⁻² dt` when the partial sums are bounded. -/
theorem tendsto_partial (hc : c 0 = 0) (hB : ∀ n, ‖∑ k ∈ Icc 1 n, c k‖ ≤ B) :
    Tendsto (fun n : ℕ ↦ ∑ k ∈ Icc 0 n, ((k : ℝ) : ℂ) ^ (-(1 : ℂ)) * c k) atTop
      (𝓝 (∫ t in Set.Ioi (1 : ℝ), (∑ k ∈ Icc 1 ⌊t⌋₊, c k) * (t : ℂ) ^ (-(2 : ℂ)))) := by
  have h₄ := sum_Icc_zero_eq c hc
  have hne : (-(1 : ℂ)) ≠ 0 := neg_ne_zero.mpr one_ne_zero
  have h₃ (t : ℝ) (ht : t ∈ Set.Ici 1) : DifferentiableAt ℝ (fun x : ℝ ↦ (x : ℂ) ^ (-(1 : ℂ))) t :=
    differentiableAt_id.ofReal_cpow_const (zero_lt_one.trans_le ht).ne' hne
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 0)
  have hint : LocallyIntegrableOn (deriv fun x : ℝ ↦ (x : ℂ) ^ (-(1 : ℂ))) (Set.Ici 1) :=
    ((integrableOn_Ici_iff_integrableOn_Ioi (hb := enorm_ne_top)).mpr
      (integrableOn_Ioi_deriv_ofReal_cpow zero_lt_one (by simp))).locallyIntegrableOn
  have hlim : Tendsto (fun n : ℕ ↦ ((n : ℝ) : ℂ) ^ (-(1 : ℂ)) * ∑ k ∈ Icc 0 n, c k) atTop (𝓝 0) := by
    refine squeeze_zero_norm (a := fun n : ℕ ↦ (n : ℝ)⁻¹ * B) (fun n ↦ ?_) ?_
    · rw [cpow_neg_one, norm_mul, norm_inv, Complex.norm_real, Real.norm_natCast, h₄]
      exact mul_le_mul_of_nonneg_left (hB n) (inv_nonneg.mpr (Nat.cast_nonneg _))
    · simpa using (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).mul_const B
  have hdom : (fun t : ℝ ↦ deriv (fun x : ℝ ↦ (x : ℂ) ^ (-(1 : ℂ))) t * ∑ k ∈ Icc 0 ⌊t⌋₊, c k) =O[atTop]
      fun t : ℝ ↦ t ^ (-2 : ℝ) := by
    refine IsBigO.of_bound B ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    rw [deriv_ofReal_cpow_const ht.ne' hne, h₄, norm_mul, norm_mul, norm_cpow_eq_rpow_re_of_pos ht,
      Real.norm_of_nonneg (Real.rpow_nonneg ht.le _)]
    have h2 : (-(1 : ℂ) - 1).re = -2 := by norm_num
    rw [h2]
    simp only [norm_neg, norm_one, one_mul]
    have := hB ⌊t⌋₊
    have hp : 0 ≤ t ^ (-2 : ℝ) := Real.rpow_nonneg ht.le _
    nlinarith
  have key := tendsto_sum_mul_atTop_nhds_one_sub_integral₀ (f := fun x ↦ (x : ℂ) ^ (-(1 : ℂ))) (l := 0)
      c hc h₃ hint hlim hdom (integrableAtFilter_rpow_atTop_iff.mpr (by norm_num))
  have hval : (0 : ℂ) - ∫ t in Set.Ioi (1 : ℝ), deriv (fun x : ℝ ↦ (x : ℂ) ^ (-(1 : ℂ))) t * ∑ k ∈ Icc 0 ⌊t⌋₊, c k =
      ∫ t in Set.Ioi (1 : ℝ), (∑ k ∈ Icc 1 ⌊t⌋₊, c k) * (t : ℂ) ^ (-(2 : ℂ)) := by
    rw [zero_sub, ← integral_neg]
    refine setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_
    rw [deriv_ofReal_cpow_const (zero_lt_one.trans ht).ne' hne, h₄]
    ring_nf
  rw [hval] at key
  exact key

/-- **The integral representation, continued to `s → 1⁺`**: `s ∫₁^∞ S(⌊t⌋) t^(−s−1) dt → ∫₁^∞ S(⌊t⌋) t⁻² dt`. -/
theorem tendsto_integral (hB : ∀ n, ‖∑ k ∈ Icc 1 n, c k‖ ≤ B) :
    Tendsto (fun x : ℝ ↦ (x : ℂ) * ∫ t in Set.Ioi (1 : ℝ), (∑ k ∈ Icc 1 ⌊t⌋₊, c k) * (t : ℂ) ^ (-((x : ℂ) + 1)))
      (𝓝[>] 1) (𝓝 (∫ t in Set.Ioi (1 : ℝ), (∑ k ∈ Icc 1 ⌊t⌋₊, c k) * (t : ℂ) ^ (-(2 : ℂ)))) := by
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 0)
  have hint : Tendsto (fun x : ℝ ↦ ∫ t in Set.Ioi (1 : ℝ), (∑ k ∈ Icc 1 ⌊t⌋₊, c k) * (t : ℂ) ^ (-((x : ℂ) + 1)))
      (𝓝[>] 1) (𝓝 (∫ t in Set.Ioi (1 : ℝ), (∑ k ∈ Icc 1 ⌊t⌋₊, c k) * (t : ℂ) ^ (-(2 : ℂ)))) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun t : ℝ ↦ B * t ^ (-2 : ℝ)) ?_ ?_ ?_ ?_
    · refine Eventually.of_forall fun x ↦ ?_
      have hS : Measurable fun t : ℝ ↦ ∑ k ∈ Icc 1 ⌊t⌋₊, c k :=
        (measurable_from_nat (f := fun n : ℕ ↦ ∑ k ∈ Icc 1 n, c k)).comp Nat.measurable_floor
      exact (hS.mul (measurable_ofReal.pow_const _)).aestronglyMeasurable
    · filter_upwards [self_mem_nhdsWithin] with x (hx : 1 < x)
      refine ae_restrict_of_forall_mem measurableSet_Ioi fun t (ht : 1 < t) ↦ ?_
      have ht0 : 0 < t := zero_lt_one.trans ht
      rw [norm_mul, norm_cpow_eq_rpow_re_of_pos ht0]
      have hre : (-((x : ℂ) + 1)).re = -(x + 1) := by simp
      rw [hre]
      have h1 : t ^ (-(x + 1)) ≤ t ^ (-2 : ℝ) := Real.rpow_le_rpow_of_exponent_le ht.le (by linarith)
      exact mul_le_mul (hB _) h1 (Real.rpow_nonneg ht0.le _) hB0
    · exact (integrableOn_Ioi_rpow_of_lt (by norm_num : (-2 : ℝ) < -1) zero_lt_one).const_mul B
    · refine ae_restrict_of_forall_mem measurableSet_Ioi fun t (ht : 1 < t) ↦ ?_
      have ht0 : (t : ℂ) ≠ 0 := ofReal_ne_zero.mpr (zero_lt_one.trans ht).ne'
      have hc : Continuous fun x : ℝ ↦ (t : ℂ) ^ (-((x : ℂ) + 1)) :=
        ((continuous_ofReal.add continuous_const).neg).const_cpow (Or.inl ht0)
      have h := ((hc.tendsto 1).mono_left (nhdsWithin_le_nhds (s := Set.Ioi (1 : ℝ)))).const_mul (∑ k ∈ Icc 1 ⌊t⌋₊, c k)
      convert h using 3
      push_cast
      norm_num
  have hx : Tendsto (fun x : ℝ ↦ (x : ℂ)) (𝓝[>] 1) (𝓝 1) := by
    simpa using (continuous_ofReal.tendsto (1 : ℝ)).mono_left nhdsWithin_le_nhds
  simpa using hx.mul hint

/-- **A function continuous at `1` that agrees with `LSeries c` right of `1` takes at `1` the value `∫₁^∞ S(⌊t⌋) t⁻² dt`.** -/
theorem value_at_one {F : ℂ → ℂ} (hF : ContinuousAt F 1) (hFL : ∀ x : ℝ, 1 < x → F x = LSeries c x)
    (hcb : ∀ n, ‖c n‖ ≤ M) (hB : ∀ n, ‖∑ k ∈ Icc 1 n, c k‖ ≤ B) :
    F 1 = ∫ t in Set.Ioi (1 : ℝ), (∑ k ∈ Icc 1 ⌊t⌋₊, c k) * (t : ℂ) ^ (-(2 : ℂ)) := by
  have h1 : Tendsto (fun x : ℝ ↦ F x) (𝓝[>] 1) (𝓝 (F 1)) := by
    have : Tendsto (fun x : ℝ ↦ (x : ℂ)) (𝓝[>] 1) (𝓝 1) := by
      simpa using (continuous_ofReal.tendsto (1 : ℝ)).mono_left nhdsWithin_le_nhds
    exact hF.tendsto.comp this
  have hO : (fun n ↦ ∑ k ∈ Icc 1 n, c k) =O[atTop] fun n ↦ (n : ℝ) ^ (0 : ℝ) :=
    IsBigO.of_bound B (Eventually.of_forall fun n ↦ by simpa using hB n)
  have h2 : Tendsto (fun x : ℝ ↦ F x) (𝓝[>] 1)
      (𝓝 (∫ t in Set.Ioi (1 : ℝ), (∑ k ∈ Icc 1 ⌊t⌋₊, c k) * (t : ℂ) ^ (-(2 : ℂ)))) := by
    refine (tendsto_integral c hB).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with x (hx : 1 < x)
    have hs : (0 : ℝ) < (x : ℂ).re := by simp; linarith
    rw [hFL x hx, LSeries_eq_mul_integral c le_rfl hs
      (LSeriesSummable_of_bounded_of_one_lt_re (fun n _ ↦ hcb n) (by simpa using hx)) hO]
  exact tendsto_nhds_unique h1 h2

end AbelOne

/-! ## 2. The exponential zeta function at `s = 1` -/

/-- `1 − e^{2πia} = 2 sin(πa) · (cos π(a − ½) + i sin π(a − ½))`. -/
theorem one_sub_exp (a : ℝ) :
    1 - cexp (2 * π * I * a) =
      ((2 * Real.sin (π * a) : ℝ) : ℂ) * (Complex.cos ↑(π * (a - 1 / 2)) + Complex.sin ↑(π * (a - 1 / 2)) * I) := by
  have hw : cexp (2 * π * I * a) = Complex.cos ↑(2 * π * a) + Complex.sin ↑(2 * π * a) * I := by
    rw [← Complex.exp_mul_I]; congr 1; push_cast; ring
  rw [hw]
  simp only [← Complex.ofReal_cos, ← Complex.ofReal_sin]
  have h1 : Real.cos (π * (a - 1 / 2)) = Real.sin (π * a) := by
    rw [show π * (a - 1 / 2) = π * a - π / 2 by ring, Real.cos_sub_pi_div_two]
  have h2 : Real.sin (π * (a - 1 / 2)) = -Real.cos (π * a) := by
    rw [show π * (a - 1 / 2) = π * a - π / 2 by ring, Real.sin_sub_pi_div_two]
  have h3 : Real.cos (2 * π * a) = 1 - 2 * Real.sin (π * a) ^ 2 := by
    rw [show 2 * π * a = 2 * (π * a) by ring, Real.cos_two_mul]
    linear_combination 2 * Real.sin_sq_add_cos_sq (π * a)
  have h4 : Real.sin (2 * π * a) = 2 * Real.sin (π * a) * Real.cos (π * a) := by
    rw [show 2 * π * a = 2 * (π * a) by ring, Real.sin_two_mul]
  rw [h1, h2, h3, h4]
  push_cast
  ring

theorem sin_pos_of_mem {a : ℝ} (ha : a ∈ Set.Ioo (0 : ℝ) 1) : 0 < Real.sin (π * a) :=
  Real.sin_pos_of_pos_of_lt_pi (by nlinarith [Real.pi_pos, ha.1]) (by nlinarith [Real.pi_pos, ha.2])

theorem angle_mem {a : ℝ} (ha : a ∈ Set.Ioo (0 : ℝ) 1) : π * (a - 1 / 2) ∈ Set.Ioc (-π) π :=
  ⟨by nlinarith [Real.pi_pos, ha.1], by nlinarith [Real.pi_pos, ha.2]⟩

/-- **`log(1 − e^{2πia}) = log(2 sin πa) + iπ(a − ½)`** for `0 < a < 1`. -/
theorem log_one_sub_exp {a : ℝ} (ha : a ∈ Set.Ioo (0 : ℝ) 1) :
    Complex.log (1 - cexp (2 * π * I * a)) = (Real.log (2 * Real.sin (π * a)) : ℂ) + ↑(π * (a - 1 / 2)) * I := by
  have hr : 0 < 2 * Real.sin (π * a) := by have := sin_pos_of_mem ha; positivity
  apply Complex.ext
  · rw [Complex.log_re, one_sub_exp, norm_mul, Complex.norm_real, Complex.norm_cos_add_sin_mul_I, mul_one,
      Real.norm_of_nonneg hr.le]
    simp
  · rw [Complex.log_im, one_sub_exp, Complex.arg_real_mul _ hr, Complex.arg_cos_add_sin_mul_I (angle_mem ha)]
    simp

theorem one_sub_exp_mem_slitPlane {a : ℝ} (ha : a ∈ Set.Ioo (0 : ℝ) 1) :
    1 - cexp (2 * π * I * a) ∈ slitPlane := by
  have hr : 0 < 2 * Real.sin (π * a) := by have := sin_pos_of_mem ha; positivity
  rw [mem_slitPlane_iff_arg, one_sub_exp, Complex.arg_real_mul _ hr, Complex.arg_cos_add_sin_mul_I (angle_mem ha)]
  refine ⟨by nlinarith [Real.pi_pos, ha.2], ?_⟩
  refine mul_ne_zero (ofReal_ne_zero.mpr hr.ne') ?_
  intro h
  have := congrArg (‖·‖) h
  simp only [Complex.norm_cos_add_sin_mul_I, norm_zero] at this
  exact one_ne_zero this

theorem coe_ne_zero {a : ℝ} (ha : a ∈ Set.Ioo (0 : ℝ) 1) : ((a : ℝ) : UnitAddCircle) ≠ 0 := by
  intro h
  obtain ⟨n, hn⟩ := (AddCircle.coe_eq_zero_iff (1 : ℝ)).mp h
  simp only [zsmul_eq_mul, mul_one] at hn
  have h1 : (0 : ℝ) < n := hn ▸ ha.1
  have h2 : (n : ℝ) < 1 := hn ▸ ha.2
  have h1' : (0 : ℤ) < n := by exact_mod_cast h1
  have h2' : n < (1 : ℤ) := by exact_mod_cast h2
  omega

/-- The power series `∑ (wr)ⁿ/n` at a radius `r < 1`. -/
theorem tsum_eq_neg_log {w : ℂ} (hw : ‖w‖ = 1) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    ∑' n : ℕ, (if n = 0 then 0 else w ^ n) / n * (r : ℂ) ^ n = -Complex.log (1 - w * r) := by
  have hz : ‖w * r‖ < 1 := by
    rw [norm_mul, hw, one_mul, Complex.norm_real, Real.norm_of_nonneg hr0]; exact hr1
  rw [← (hasSum_taylorSeries_neg_log hz).tsum_eq]
  congr 1
  funext n
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · rw [if_neg hn, mul_pow]; ring

/-- **`expZeta a 1 = −log(1 − e^{2πia}) = −log(2 sin πa) − iπ(a − ½)`** for `0 < a < 1`. -/
theorem expZeta_one {a : ℝ} (ha : a ∈ Set.Ioo (0 : ℝ) 1) :
    expZeta a 1 = -((Real.log (2 * Real.sin (π * a)) : ℂ) + ↑(π * (a - 1 / 2)) * I) := by
  set w : ℂ := cexp (2 * π * I * a) with hw_def
  have hw1 : ‖w‖ = 1 := by
    rw [hw_def, show 2 * π * I * (a : ℂ) = ((2 * π * a : ℝ) : ℂ) * I by push_cast; ring]
    exact Complex.norm_exp_ofReal_mul_I _
  have hslit := one_sub_exp_mem_slitPlane ha
  have hw : w ≠ 1 := by
    intro h; rw [← hw_def, h, sub_self] at hslit; exact slitPlane_ne_zero hslit rfl
  set c : ℕ → ℂ := fun n ↦ if n = 0 then 0 else w ^ n with hc_def
  have hc0 : c 0 = 0 := by simp [hc_def]
  have hcb : ∀ n, ‖c n‖ ≤ 1 := by
    intro n; rcases eq_or_ne n 0 with rfl | hn
    · simp [hc_def]
    · simp [hc_def, hn, norm_pow, hw1]
  have hgeom : ∀ n, (∑ k ∈ Icc 1 n, c k) * (w - 1) = w ^ (n + 1) - w := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [sum_Icc_succ_top (by omega), add_mul, ih]
      simp only [hc_def, if_neg (Nat.succ_ne_zero n)]
      ring
  have hwne : ‖w - 1‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr hw)
  have hB : ∀ n, ‖∑ k ∈ Icc 1 n, c k‖ ≤ 2 / ‖w - 1‖ := by
    intro n
    rw [le_div_iff₀ (lt_of_le_of_ne (norm_nonneg _) (Ne.symm hwne)), ← norm_mul, hgeom]
    calc ‖w ^ (n + 1) - w‖ ≤ ‖w ^ (n + 1)‖ + ‖w‖ := norm_sub_le _ _
      _ = 2 := by rw [norm_pow, hw1]; norm_num
  have hne : ((a : ℝ) : UnitAddCircle) ≠ 0 := coe_ne_zero ha
  have hF : ContinuousAt (expZeta a) 1 := (differentiableAt_expZeta a 1 (Or.inr hne)).continuousAt
  have hFL : ∀ x : ℝ, 1 < x → expZeta a x = LSeries c x := by
    intro x hx
    rw [← (LSeriesHasSum_exp a (by simpa using hx)).LSeries_eq]
    refine LSeries_congr (fun {n} hn ↦ ?_) _
    simp only [hc_def, if_neg hn, hw_def, ← Complex.exp_nat_mul]
    congr 1; ring
  have hV := value_at_one c hF hFL hcb hB
  have hpart := tendsto_partial c hc0 hB
  -- Abel's theorem for the power series `∑ (c n / n) zⁿ`
  have hrange : Tendsto (fun n ↦ ∑ i ∈ range n, c i / i) atTop
      (𝓝 (∫ t in Set.Ioi (1 : ℝ), (∑ k ∈ Icc 1 ⌊t⌋₊, c k) * (t : ℂ) ^ (-(2 : ℂ)))) := by
    rw [← tendsto_add_atTop_iff_nat 1]
    refine hpart.congr fun n ↦ ?_
    rw [← Nat.range_succ_eq_Icc_zero]
    refine sum_congr rfl fun k _ ↦ ?_
    rw [cpow_neg_one, div_eq_mul_inv, mul_comm, Complex.ofReal_natCast]
  have hA := Complex.tendsto_tsum_powerSeries_nhdsWithin_lt hrange
  have hL : Tendsto (fun z : ℂ ↦ -Complex.log (1 - w * z)) ((𝓝[<] (1 : ℝ)).map ofReal)
      (𝓝 (-Complex.log (1 - w))) := by
    have hc : ContinuousAt (fun z : ℂ ↦ -Complex.log (1 - w * z)) 1 := by
      refine ContinuousAt.neg (ContinuousAt.clog (by fun_prop) ?_)
      simpa using hslit
    have hle : (𝓝[<] (1 : ℝ)).map ofReal ≤ 𝓝 (1 : ℂ) := by
      have h : Tendsto ofReal (𝓝[<] (1 : ℝ)) (𝓝 (1 : ℂ)) := by
        simpa using (continuous_ofReal.tendsto (1 : ℝ)).mono_left (nhdsWithin_le_nhds (s := Set.Iio (1 : ℝ)))
      exact h
    have := hc.tendsto.mono_left hle
    rwa [mul_one] at this
  have heq : (fun z : ℂ ↦ -Complex.log (1 - w * z)) =ᶠ[(𝓝[<] (1 : ℝ)).map ofReal]
      fun z ↦ ∑' n, c n / n * z ^ n := by
    rw [Filter.EventuallyEq, Filter.eventually_map]
    filter_upwards [Ioo_mem_nhdsLT (show (0 : ℝ) < 1 by norm_num)] with r hr
    exact (tsum_eq_neg_log hw1 hr.1.le hr.2).symm
  have hlim := tendsto_nhds_unique hA (hL.congr' heq)
  rw [hV, hlim, hw_def, log_one_sub_exp ha]

/-! ## 3. The cosine and sine zeta functions at `1`, and `ζ(0, a) = ½ − a` -/

theorem neg_coe (a : ℝ) : -((a : ℝ) : UnitAddCircle) = ((1 - a : ℝ) : UnitAddCircle) := by
  rw [AddCircle.coe_sub, show ((1 : ℝ) : UnitAddCircle) = 0 from AddCircle.coe_period (1 : ℝ), zero_sub]

theorem one_sub_mem {a : ℝ} (ha : a ∈ Set.Ioo (0 : ℝ) 1) : 1 - a ∈ Set.Ioo (0 : ℝ) 1 :=
  ⟨by linarith [ha.2], by linarith [ha.1]⟩

theorem sin_one_sub (a : ℝ) : Real.sin (π * (1 - a)) = Real.sin (π * a) := by
  rw [show π * (1 - a) = π - π * a by ring, Real.sin_pi_sub]

/-- **`cosZeta a 1 = ∑ cos(2πan)/n = −log(2 sin πa)`** for `0 < a < 1`. -/
theorem cosZeta_one {a : ℝ} (ha : a ∈ Set.Ioo (0 : ℝ) 1) :
    cosZeta a 1 = -(Real.log (2 * Real.sin (π * a)) : ℂ) := by
  rw [cosZeta_eq, expZeta_one ha, neg_coe, expZeta_one (one_sub_mem ha), sin_one_sub]
  push_cast
  ring

/-- **`sinZeta a 1 = ∑ sin(2πan)/n = π(½ − a)`** for `0 < a < 1`: the sawtooth. -/
theorem sinZeta_one {a : ℝ} (ha : a ∈ Set.Ioo (0 : ℝ) 1) : sinZeta a 1 = ((π * (1 / 2 - a) : ℝ) : ℂ) := by
  rw [sinZeta_eq, expZeta_one ha, neg_coe, expZeta_one (one_sub_mem ha), sin_one_sub,
    div_eq_iff (mul_ne_zero two_ne_zero I_ne_zero)]
  push_cast
  ring

theorem Gammaℝ_two : Gammaℝ (1 + 1) = (π : ℂ)⁻¹ := by
  rw [Gammaℝ_def]
  norm_num [Complex.Gamma_one, Complex.cpow_neg_one]

/-- **`ζ(0, a) = ½ − a`** for `0 < a < 1`. -/
theorem hurwitzZeta_zero_of_mem {a : ℝ} (ha : a ∈ Set.Ioo (0 : ℝ) 1) :
    hurwitzZeta a 0 = 1 / 2 - a := by
  have hne : ((a : ℝ) : UnitAddCircle) ≠ 0 := coe_ne_zero ha
  have hodd : hurwitzZetaOdd a 0 = completedSinZeta a 1 := by
    rw [hurwitzZetaOdd, zero_add, Gammaℝ_one, div_one]
    simpa using completedHurwitzZetaOdd_one_sub (a : UnitAddCircle) 1
  have hsin : sinZeta a 1 = completedSinZeta a 1 * π := by
    rw [sinZeta, Gammaℝ_two, div_inv_eq_mul]
  have hpi : (π : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
  rw [hurwitzZeta, hurwitzZetaEven_apply_zero, if_neg hne, zero_add, hodd]
  have h := hsin.symm.trans (sinZeta_one ha)
  push_cast at h
  apply mul_right_cancel₀ hpi
  linear_combination h

/-- **`ζ(0, a) = ½ − a` for `0 < a ≤ 1`**; at `a = 1` it is `ζ(0) = −½`. -/
theorem hurwitzZeta_at_zero {a : ℝ} (ha : a ∈ Set.Ioc (0 : ℝ) 1) :
    hurwitzZeta a 0 = 1 / 2 - a := by
  rcases eq_or_lt_of_le ha.2 with h | h
  · subst h
    rw [show ((1 : ℝ) : UnitAddCircle) = 0 from AddCircle.coe_period (1 : ℝ), HurwitzZeta.hurwitzZeta_zero, riemannZeta_zero]
    norm_num
  · exact hurwitzZeta_zero_of_mem ⟨ha.1, h⟩

end RH.Lerch

end

#print axioms RH.Lerch.tendsto_partial
#print axioms RH.Lerch.tendsto_integral
#print axioms RH.Lerch.value_at_one
#print axioms RH.Lerch.log_one_sub_exp
#print axioms RH.Lerch.expZeta_one
#print axioms RH.Lerch.cosZeta_one
#print axioms RH.Lerch.sinZeta_one
#print axioms RH.Lerch.hurwitzZeta_at_zero
