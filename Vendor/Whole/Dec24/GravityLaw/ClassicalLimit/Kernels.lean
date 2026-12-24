import Vendor.Whole.Dec24.GravityLaw.ClassicalLimit.AbelInv
import Vendor.Whole.Nov03.TriangleGeometric.TriangleGeometric
import Definitions.Def_RH_Triangle_TriangleFamily

/-!
# The four Fourier integrals of the trace formula

* `KA`: `∫₀^∞ sin(rt)/sinh(t/2) dt = π tanh(πr)`;
* `KB`: `∫ cos(ru)/cosh(u/2) du = 2π/cosh(πr)`;
* `KC`: `∫ cos(ru) cosh(u/2)/(3 + 4 sinh²(u/2)) du = (π/√3) cosh(πr/3)/cosh(πr)`;
* `KD`: `r ∫₀^∞ sin(rt) log tanh(t/4) dt = −(Re ψ(½ + ir) + 2 log 2 + γ)`.

Each kernel is a series of exponentials, and the sums are the partial fractions of the cotangent and of the digamma function.

On the proof path: they turn the area, rotation and cusp terms into integrals against the test function `h`.
-/

set_option autoImplicit false

noncomputable section

namespace RH.GravityLaw.ClassicalLimit

open scoped Topology Real
open MeasureTheory Set Filter

/-! ## Exponentials -/

theorem lap_exp {a : ℝ} (ha : 0 < a) (r : ℝ) : IntegrableOn (fun t : ℝ => Complex.exp ((-(a : ℂ) + r * Complex.I) * t)) (Ioi 0) ∧
    ∫ t in Ioi (0 : ℝ), Complex.exp ((-(a : ℂ) + r * Complex.I) * t) = ((a / (a ^ 2 + r ^ 2) : ℝ) : ℂ) + ((r / (a ^ 2 + r ^ 2) : ℝ) : ℂ) * Complex.I := by
  have h0 : (-(a : ℂ) + r * Complex.I).re < 0 := by simp [ha]
  refine ⟨integrableOn_exp_mul_complex_Ioi h0 0, ?_⟩
  rw [integral_exp_mul_complex_Ioi h0]
  have h1 : (-(a : ℂ) + r * Complex.I) ≠ 0 := fun h => by rw [h] at h0; simp at h0
  have h2 : ((a : ℂ) ^ 2 + (r : ℂ) ^ 2) ≠ 0 := by
    have : a ^ 2 + r ^ 2 ≠ 0 := by positivity
    exact_mod_cast this
  push_cast
  rw [mul_zero, Complex.exp_zero, div_eq_iff h1]
  field_simp
  linear_combination -(r : ℂ) ^ 2 * Complex.I_sq

theorem exp_parts (a r t : ℝ) : Complex.exp ((-(a : ℂ) + r * Complex.I) * t) =
    ((Real.exp (-(a * t)) * Real.cos (r * t) : ℝ) : ℂ) + ((Real.exp (-(a * t)) * Real.sin (r * t) : ℝ) : ℂ) * Complex.I := by
  rw [show (-(a : ℂ) + r * Complex.I) * t = ((-(a * t) : ℝ) : ℂ) + ((r * t : ℝ) : ℂ) * Complex.I by push_cast; ring, Complex.exp_add,
    Complex.exp_mul_I]
  push_cast; ring

theorem pre (x y : ℝ) : ((x : ℂ) + (y : ℂ) * Complex.I).re = x := by simp
theorem pim (x y : ℝ) : ((x : ℂ) + (y : ℂ) * Complex.I).im = y := by simp

theorem lap_cos {a : ℝ} (ha : 0 < a) (r : ℝ) : IntegrableOn (fun t : ℝ => Real.exp (-(a * t)) * Real.cos (r * t)) (Ioi 0) ∧
    ∫ t in Ioi (0 : ℝ), Real.exp (-(a * t)) * Real.cos (r * t) = a / (a ^ 2 + r ^ 2) := by
  obtain ⟨h1, h2⟩ := lap_exp ha r
  have e : ∀ t : ℝ, (Complex.exp ((-(a : ℂ) + r * Complex.I) * t)).re = Real.exp (-(a * t)) * Real.cos (r * t) := fun t => by
    rw [exp_parts, pre]
  have h3 := h1.re
  simp only [RCLike.re_eq_complex_re, e] at h3
  refine ⟨h3, ?_⟩
  have h4 := Complex.reCLM.integral_comp_comm h1
  simp only [Complex.reCLM_apply, e] at h4
  rw [h4, h2, pre]

theorem lap_sin {a : ℝ} (ha : 0 < a) (r : ℝ) : IntegrableOn (fun t : ℝ => Real.exp (-(a * t)) * Real.sin (r * t)) (Ioi 0) ∧
    ∫ t in Ioi (0 : ℝ), Real.exp (-(a * t)) * Real.sin (r * t) = r / (a ^ 2 + r ^ 2) := by
  obtain ⟨h1, h2⟩ := lap_exp ha r
  have e : ∀ t : ℝ, (Complex.exp ((-(a : ℂ) + r * Complex.I) * t)).im = Real.exp (-(a * t)) * Real.sin (r * t) := fun t => by
    rw [exp_parts, pim]
  have h3 := h1.im
  simp only [RCLike.im_eq_complex_im, e] at h3
  refine ⟨h3, ?_⟩
  have h4 := Complex.imCLM.integral_comp_comm h1
  simp only [Complex.imCLM_apply, e] at h4
  rw [h4, h2, pim]

theorem lap_t {a : ℝ} (ha : 0 < a) : IntegrableOn (fun t : ℝ => t * Real.exp (-(a * t))) (Ioi 0) ∧
    ∫ t in Ioi (0 : ℝ), t * Real.exp (-(a * t)) = 1 / a ^ 2 := by
  have h1 := Real.integral_rpow_mul_exp_neg_mul_Ioi (a := 2) (r := a) two_pos ha
  have e : ∀ t : ℝ, t ^ ((2 : ℝ) - 1) * Real.exp (-(a * t)) = t * Real.exp (-(a * t)) := fun t => by norm_num
  simp_rw [e] at h1
  have hv : (1 / a) ^ (2 : ℝ) * Real.Gamma 2 = 1 / a ^ 2 := by
    rw [Real.Gamma_two, mul_one, Real.rpow_two, div_pow, one_pow]
  rw [hv] at h1
  refine ⟨?_, h1⟩
  by_contra hcon
  rw [integral_undef hcon] at h1
  have : 0 < 1 / a ^ 2 := by positivity
  linarith

/-! ## Series of exponentials against the sine -/

theorem integrable_tsumR {ι X : Type} [Countable ι] [MeasurableSpace X] {μ : Measure X} {f : ι → X → ℝ} (hm : ∀ i, Measurable (f i))
    (hi : ∀ i, Integrable (f i) μ) (hs : Summable fun i => ∫ x, ‖f i x‖ ∂μ) :
    Integrable (fun x => ∑' i, f i x) μ ∧ ∫ x, ∑' i, f i x ∂μ = ∑' i, ∫ x, f i x ∂μ := by
  refine ⟨⟨(Measurable.tsum hm).aestronglyMeasurable, ?_⟩, (hasSum_integral_of_summable_integral_norm hi hs).tsum_eq.symm⟩
  have h1 : ∑' i, ∫⁻ x, ‖f i x‖ₑ ∂μ ≠ ⊤ := by
    have h2 : ∀ i, ∫⁻ x, ‖f i x‖ₑ ∂μ = ENNReal.ofReal (∫ x, ‖f i x‖ ∂μ) := fun i => by
      rw [ofReal_integral_norm_eq_lintegral_enorm (hi i)]
    simp_rw [h2]
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun i => integral_nonneg fun _ => norm_nonneg _) hs]
    exact ENNReal.ofReal_ne_top
  rw [← lintegral_tsum fun i => (hm i).enorm.aemeasurable] at h1
  exact lt_of_le_of_lt (lintegral_mono fun x => enorm_tsum_le_tsum_enorm) h1.lt_top

theorem ser_sin {c a : ℕ → ℝ} (ha : ∀ n, 0 < a n) (hs : Summable fun n => |c n| / a n ^ 2) {m : ℝ → ℝ}
    (hm : ∀ t ∈ Ioi (0 : ℝ), HasSum (fun n => c n * Real.exp (-(a n * t))) (m t)) :
    IntegrableOn (fun t => t * m t) (Ioi 0) ∧ ∀ r, ∫ t in Ioi (0 : ℝ), m t * Real.sin (r * t) = ∑' n, c n * (r / (a n ^ 2 + r ^ 2)) := by
  constructor
  · have h1 : ∀ n, ∫ t in Ioi (0 : ℝ), ‖t * (c n * Real.exp (-(a n * t)))‖ = |c n| / a n ^ 2 := fun n => by
      have e : ∀ t ∈ Ioi (0 : ℝ), ‖t * (c n * Real.exp (-(a n * t)))‖ = |c n| * (t * Real.exp (-(a n * t))) := fun t ht => by
        rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _), abs_of_pos (show (0 : ℝ) < t from ht)]; ring
      rw [setIntegral_congr_fun measurableSet_Ioi e, integral_const_mul, (lap_t (ha n)).2]; ring
    obtain ⟨h2, -⟩ := integrable_tsumR (μ := volume.restrict (Ioi (0 : ℝ))) (f := fun n t => t * (c n * Real.exp (-(a n * t))))
      (fun n => by fun_prop) (fun n => by
        refine ((lap_t (ha n)).1.const_mul (c n)).congr (ae_of_all _ fun t => ?_)
        ring) (by simpa only [h1] using hs)
    refine IntegrableOn.congr_fun h2 (fun t ht => ?_) measurableSet_Ioi
    rw [tsum_mul_left, (hm t ht).tsum_eq]
  · intro r
    have hi : ∀ n, IntegrableOn (fun t => c n * (Real.exp (-(a n * t)) * Real.sin (r * t))) (Ioi 0) := fun n => (lap_sin (ha n) r).1.const_mul _
    have h1 : ∀ n, ∫ t in Ioi (0 : ℝ), ‖c n * (Real.exp (-(a n * t)) * Real.sin (r * t))‖ ≤ |r| * (|c n| / a n ^ 2) := fun n => by
      have h2 : ∫ t in Ioi (0 : ℝ), |r| * |c n| * (t * Real.exp (-(a n * t))) = |r| * (|c n| / a n ^ 2) := by
        rw [integral_const_mul, (lap_t (ha n)).2]; ring
      rw [← h2]
      refine setIntegral_mono_on (hi n).norm ((lap_t (ha n)).1.const_mul _) measurableSet_Ioi fun t ht => ?_
      have ht' : (0 : ℝ) < t := ht
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _)]
      have h3 : |Real.sin (r * t)| ≤ |r| * t := by
        have := Real.abs_sin_le_abs (x := r * t)
        rwa [abs_mul, abs_of_pos ht'] at this
      calc |c n| * (Real.exp (-(a n * t)) * |Real.sin (r * t)|) ≤ |c n| * (Real.exp (-(a n * t)) * (|r| * t)) := by gcongr
        _ = _ := by ring
    have h2 := (hasSum_integral_of_summable_integral_norm hi (Summable.of_nonneg_of_le (fun n => integral_nonneg fun _ => norm_nonneg _) h1
      (hs.mul_left _))).tsum_eq
    rw [setIntegral_congr_fun measurableSet_Ioi (g := fun t => ∑' n, c n * (Real.exp (-(a n * t)) * Real.sin (r * t))) fun t ht => ?_, ← h2]
    · refine tsum_congr fun n => ?_
      rw [integral_const_mul, (lap_sin (ha n) r).2]
    · simp only
      rw [← (hm t ht).tsum_eq, ← tsum_mul_right]
      exact tsum_congr fun n => by ring

/-- Pairs of exponentials against the cosine. -/
theorem ser_cos {a a' : ℕ → ℝ} (ha : ∀ n, 0 < a n) (haa : ∀ n, a n ≤ a' n) (hs : Summable fun n => 1 / a n - 1 / a' n) {m : ℝ → ℝ}
    (hm : ∀ t ∈ Ioi (0 : ℝ), HasSum (fun n => Real.exp (-(a n * t)) - Real.exp (-(a' n * t))) (m t)) :
    IntegrableOn m (Ioi 0) ∧ ∀ r, ∫ t in Ioi (0 : ℝ), m t * Real.cos (r * t) = ∑' n, (a n / (a n ^ 2 + r ^ 2) - a' n / (a' n ^ 2 + r ^ 2)) := by
  have ha' : ∀ n, 0 < a' n := fun n => (ha n).trans_le (haa n)
  have hone : ∀ {b : ℝ}, 0 < b → IntegrableOn (fun t : ℝ => Real.exp (-(b * t))) (Ioi 0) ∧ ∫ t in Ioi (0 : ℝ), Real.exp (-(b * t)) = 1 / b := fun {b} hb => by
    obtain ⟨h1, h2⟩ := lap_cos hb 0
    simp only [zero_mul, Real.cos_zero, mul_one] at h1 h2
    refine ⟨h1, h2.trans ?_⟩
    field_simp; ring
  have hnn : ∀ n, ∀ t ∈ Ioi (0 : ℝ), 0 ≤ Real.exp (-(a n * t)) - Real.exp (-(a' n * t)) := fun n t ht => by
    have : Real.exp (-(a' n * t)) ≤ Real.exp (-(a n * t)) := Real.exp_le_exp.2 (by have := mul_le_mul_of_nonneg_right (haa n) (le_of_lt ht); linarith)
    linarith
  have hd : ∀ n, IntegrableOn (fun t : ℝ => Real.exp (-(a n * t)) - Real.exp (-(a' n * t))) (Ioi 0) := fun n => (hone (ha n)).1.sub (hone (ha' n)).1
  have h1 : ∀ n, ∫ t in Ioi (0 : ℝ), ‖Real.exp (-(a n * t)) - Real.exp (-(a' n * t))‖ = 1 / a n - 1 / a' n := fun n => by
    rw [setIntegral_congr_fun measurableSet_Ioi fun t ht => Real.norm_of_nonneg (hnn n t ht), integral_sub (hone (ha n)).1 (hone (ha' n)).1,
      (hone (ha n)).2, (hone (ha' n)).2]
  constructor
  · obtain ⟨h2, -⟩ := integrable_tsumR (μ := volume.restrict (Ioi (0 : ℝ))) (f := fun n t => Real.exp (-(a n * t)) - Real.exp (-(a' n * t)))
      (fun n => by fun_prop) hd (by simpa only [h1] using hs)
    exact IntegrableOn.congr_fun h2 (fun t ht => (hm t ht).tsum_eq) measurableSet_Ioi
  · intro r
    have hi : ∀ n, IntegrableOn (fun t => (Real.exp (-(a n * t)) - Real.exp (-(a' n * t))) * Real.cos (r * t)) (Ioi 0) := fun n => by
      refine ((lap_cos (ha n) r).1.sub (lap_cos (ha' n) r).1).congr (ae_of_all _ fun t => ?_)
      simp only [Pi.sub_apply]; ring
    have h2 : ∀ n, ∫ t in Ioi (0 : ℝ), ‖(Real.exp (-(a n * t)) - Real.exp (-(a' n * t))) * Real.cos (r * t)‖ ≤ 1 / a n - 1 / a' n := fun n => by
      rw [← h1]
      refine integral_mono (hi n).norm (hd n).norm fun t => ?_
      simp only
      rw [norm_mul]
      exact mul_le_of_le_one_right (norm_nonneg _) (Real.abs_cos_le_one _)
    have h3 := (hasSum_integral_of_summable_integral_norm hi (Summable.of_nonneg_of_le (fun n => integral_nonneg fun _ => norm_nonneg _) h2 hs)).tsum_eq
    rw [setIntegral_congr_fun measurableSet_Ioi (g := fun t => ∑' n, (Real.exp (-(a n * t)) - Real.exp (-(a' n * t))) * Real.cos (r * t)) fun t ht => ?_, ← h3]
    · refine tsum_congr fun n => ?_
      have e : ∀ t : ℝ, (Real.exp (-(a n * t)) - Real.exp (-(a' n * t))) * Real.cos (r * t) =
          Real.exp (-(a n * t)) * Real.cos (r * t) - Real.exp (-(a' n * t)) * Real.cos (r * t) := fun t => by ring
      simp_rw [e]
      rw [integral_sub (lap_cos (ha n) r).1 (lap_cos (ha' n) r).1, (lap_cos (ha n) r).2, (lap_cos (ha' n) r).2]
    · simp only
      rw [← (hm t ht).tsum_eq, ← tsum_mul_right]

/-! ## The cotangent -/

/-- `∑_{n ≥ 0} (1/(z + n) − 1/(n + 1 − z)) = π cot(πz)` for `0 < Re z < 1`. -/
theorem cot_sum {z : ℂ} (h0 : 0 < z.re) (h1 : z.re < 1) : HasSum (fun n : ℕ => 1 / (z + n) - 1 / ((n : ℂ) + 1 - z)) (π * Complex.cot (π * z)) := by
  have hz : z ∈ Complex.integerComplement := by
    rintro ⟨n, hn⟩
    rw [← hn] at h0 h1
    simp at h0 h1
    have : 0 < n := by exact_mod_cast h0
    have : n < 1 := by exact_mod_cast h1
    omega
  have hne : ∀ n : ℕ, z + n ≠ 0 := fun n h => by
    have := congrArg Complex.re h
    simp at this
    have hn : (0 : ℝ) ≤ n := n.cast_nonneg
    linarith
  -- the telescoping part
  set u : ℕ → ℂ := fun n => 1 / (z + n) with hu
  have hc0 : 0 < min z.re 1 := lt_min h0 one_pos
  have hlow : ∀ n : ℕ, min z.re 1 * ((n : ℝ) + 1) ≤ ‖z + n‖ := fun n => by
    refine le_trans ?_ (Complex.re_le_norm _)
    have hn : (0 : ℝ) ≤ n := n.cast_nonneg
    have m1 := min_le_left z.re 1
    have m2 := min_le_right z.re 1
    simp
    nlinarith
  have hu0 : Tendsto u atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_) ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (1 / min z.re 1) |>.trans (by simp))
    rw [hu, norm_div, norm_one, div_mul_div_comm, one_mul]
    exact one_div_le_one_div_of_le (by positivity) (hlow n)
  have hsu : Summable fun n => u n - u (n + 1) := by
    refine Summable.of_norm_bounded (g := fun n : ℕ => (1 / min z.re 1) ^ 2 * (1 / ((n : ℝ) + 1) ^ 2)) ?_ fun n => ?_
    · refine Summable.mul_left _ ?_
      have := (summable_nat_add_iff 1).2 (Real.summable_one_div_nat_pow.2 one_lt_two)
      exact_mod_cast this
    · have h2 := hlow n
      have h3 := hlow (n + 1)
      have e : u n - u (n + 1) = 1 / ((z + n) * (z + (n + 1 : ℕ))) := by
        rw [hu]; simp only
        rw [div_sub_div _ _ (hne n) (hne (n + 1))]
        congr 1; push_cast; ring
      rw [e, norm_div, norm_one, norm_mul, div_pow, one_pow, div_mul_div_comm, one_mul, ← mul_pow, sq]
      refine one_div_le_one_div_of_le (by positivity) (mul_le_mul h2 (le_trans ?_ h3) (by positivity) (norm_nonneg _))
      push_cast; nlinarith
  have ht : HasSum (fun n => u n - u (n + 1)) (u 0) := by
    rw [hsu.hasSum_iff_tendsto_nat]
    have e : ∀ N, ∑ n ∈ Finset.range N, (u n - u (n + 1)) = u 0 - u N := fun N => Finset.sum_range_sub' u N
    simp_rw [e]
    simpa using hu0.const_sub (u 0)
  have h2 := (summable_cotTerm hz).hasSum
  have h3 : ∑' n, cotTerm z n = π * Complex.cot (π * z) - 1 / z := (cot_series_rep' hz).symm
  rw [h3] at h2
  have h4 := ht.add h2
  have e5 : u 0 + (π * Complex.cot (π * z) - 1 / z) = π * Complex.cot (π * z) := by simp [hu]
  rw [e5] at h4
  refine h4.congr_fun fun n => ?_
  simp only [hu, cotTerm]
  have e6 : (n : ℂ) + 1 - z = -(z - (n + 1)) := by ring
  rw [e6, one_div_neg_eq_neg_one_div]
  push_cast; ring

/-- The real part, with a period `T`. -/
theorem cot_sum_re {T b : ℝ} (hb : 0 < b) (hbT : b < T) (r : ℝ) :
    HasSum (fun n : ℕ => (T * n + b) / ((T * n + b) ^ 2 + r ^ 2) - (T * n + (T - b)) / ((T * n + (T - b)) ^ 2 + r ^ 2))
      (π / T * (Real.sin (π * b / T) * Real.cos (π * b / T) / (Real.sin (π * b / T) ^ 2 + Real.sinh (π * r / T) ^ 2))) ∧
    HasSum (fun n : ℕ => r / ((T * n + b) ^ 2 + r ^ 2) + r / ((T * n + (T - b)) ^ 2 + r ^ 2))
      (π / T * (Real.sinh (π * r / T) * Real.cosh (π * r / T) / (Real.sin (π * b / T) ^ 2 + Real.sinh (π * r / T) ^ 2))) := by
  have hT : 0 < T := hb.trans hbT
  have hTC : (T : ℂ) ≠ 0 := by exact_mod_cast hT.ne'
  set z : ℂ := ((b / T : ℝ) : ℂ) + ((r / T : ℝ) : ℂ) * Complex.I with hz
  have hzr : z.re = b / T := pre _ _
  have h := (cot_sum (z := z) (by rw [hzr]; positivity) (by rw [hzr, div_lt_one hT]; exact hbT)).mul_left ((1 / T : ℝ) : ℂ)
  have hterm : ∀ n : ℕ, ((1 / T : ℝ) : ℂ) * (1 / (z + n) - 1 / ((n : ℂ) + 1 - z)) =
      (((T * n + b) / ((T * n + b) ^ 2 + r ^ 2) - (T * n + (T - b)) / ((T * n + (T - b)) ^ 2 + r ^ 2) : ℝ) : ℂ) +
        ((-(r / ((T * n + b) ^ 2 + r ^ 2) + r / ((T * n + (T - b)) ^ 2 + r ^ 2)) : ℝ) : ℂ) * Complex.I := fun n => by
    have hn : (0 : ℝ) ≤ n := n.cast_nonneg
    have a1 : 0 < T * n + b := by positivity
    have a2 : 0 < T * n + (T - b) := by have : 0 < T - b := by linarith
                                        positivity
    have key : ∀ a s : ℝ, 0 < a → 1 / ((a : ℂ) + s * Complex.I) = ((a / (a ^ 2 + s ^ 2) : ℝ) : ℂ) - ((s / (a ^ 2 + s ^ 2) : ℝ) : ℂ) * Complex.I := fun a s ha => by
      have h1 : ((a : ℂ) + s * Complex.I) ≠ 0 := fun h => by have := congrArg Complex.re h; rw [pre] at this; simp at this; linarith
      have h2 : ((a : ℂ) ^ 2 + (s : ℂ) ^ 2) ≠ 0 := by
        have : a ^ 2 + s ^ 2 ≠ 0 := by positivity
        exact_mod_cast this
      push_cast
      field_simp
      linear_combination (s : ℂ) ^ 2 * Complex.I_sq
    have e1 : ((1 / T : ℝ) : ℂ) * (1 / (z + n)) = 1 / (((T * n + b : ℝ) : ℂ) + (r : ℂ) * Complex.I) := by
      rw [Complex.ofReal_div, div_mul_div_comm, Complex.ofReal_one, one_mul]; congr 1
      rw [hz]; push_cast; field_simp
      ring
    have e2 : ((1 / T : ℝ) : ℂ) * (1 / ((n : ℂ) + 1 - z)) = 1 / (((T * n + (T - b) : ℝ) : ℂ) + ((-r : ℝ) : ℂ) * Complex.I) := by
      rw [Complex.ofReal_div, div_mul_div_comm, Complex.ofReal_one, one_mul]; congr 1
      rw [hz]; push_cast; field_simp
      ring
    rw [mul_sub, e1, e2, key _ _ a1, key _ _ a2, neg_sq]
    push_cast; ring
  -- the value
  set x := π * b / T with hx
  set y := π * r / T with hy
  have hsx : 0 < Real.sin x := Real.sin_pos_of_pos_of_lt_pi (by positivity) (by rw [hx, div_lt_iff₀ hT]; nlinarith [Real.pi_pos])
  have hD : 0 < Real.sin x ^ 2 + Real.sinh y ^ 2 := by positivity
  have hval : ((1 / T : ℝ) : ℂ) * (π * Complex.cot (π * z)) =
      ((π / T * (Real.sin x * Real.cos x / (Real.sin x ^ 2 + Real.sinh y ^ 2)) : ℝ) : ℂ) +
        ((-(π / T * (Real.sinh y * Real.cosh y / (Real.sin x ^ 2 + Real.sinh y ^ 2))) : ℝ) : ℂ) * Complex.I := by
    have e1 : (π : ℂ) * z = (x : ℂ) + (y : ℂ) * Complex.I := by rw [hz, hx, hy]; push_cast; ring
    have e2 : Complex.cos ((x : ℂ) + (y : ℂ) * Complex.I) = ((Real.cos x * Real.cosh y : ℝ) : ℂ) - ((Real.sin x * Real.sinh y : ℝ) : ℂ) * Complex.I := by
      rw [Complex.cos_add_mul_I]; push_cast; ring
    have e3 : Complex.sin ((x : ℂ) + (y : ℂ) * Complex.I) = ((Real.sin x * Real.cosh y : ℝ) : ℂ) + ((Real.cos x * Real.sinh y : ℝ) : ℂ) * Complex.I := by
      rw [Complex.sin_add_mul_I]; push_cast; ring
    have hsc := Real.sin_sq_add_cos_sq x
    have hch := Real.cosh_sq y
    have hDC : ((Real.sin x ^ 2 + Real.sinh y ^ 2 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hD.ne'
    have hsin : ((Real.sin x * Real.cosh y : ℝ) : ℂ) + ((Real.cos x * Real.sinh y : ℝ) : ℂ) * Complex.I ≠ 0 := fun h => by
      have := congrArg Complex.re h
      rw [pre] at this
      have h5 := mul_pos hsx (Real.cosh_pos y)
      simp only [Complex.zero_re] at this
      linarith
    rw [e1, Complex.cot_eq_cos_div_sin, e2, e3]
    have e4 : (((Real.cos x * Real.cosh y : ℝ) : ℂ) - ((Real.sin x * Real.sinh y : ℝ) : ℂ) * Complex.I) /
        (((Real.sin x * Real.cosh y : ℝ) : ℂ) + ((Real.cos x * Real.sinh y : ℝ) : ℂ) * Complex.I) =
        ((Real.sin x * Real.cos x / (Real.sin x ^ 2 + Real.sinh y ^ 2) : ℝ) : ℂ) -
          ((Real.sinh y * Real.cosh y / (Real.sin x ^ 2 + Real.sinh y ^ 2) : ℝ) : ℂ) * Complex.I := by
      rw [div_eq_iff hsin, Complex.ofReal_div, Complex.ofReal_div]
      field_simp
      have hr1 : Real.cos x * Real.cosh y * (Real.sin x ^ 2 + Real.sinh y ^ 2) = Real.sin x * Real.cos x * (Real.sin x * Real.cosh y) +
          Real.sinh y * Real.cosh y * (Real.cos x * Real.sinh y) := by ring
      have hr2 : Real.sin x * Real.sinh y * (Real.sin x ^ 2 + Real.sinh y ^ 2) = Real.sinh y * Real.cosh y * (Real.sin x * Real.cosh y) -
          Real.sin x * Real.cos x * (Real.cos x * Real.sinh y) := by
        have h1 : Real.sin x ^ 2 = 1 - Real.cos x ^ 2 := by linarith
        have h2 : Real.sinh y ^ 2 = Real.cosh y ^ 2 - 1 := by linarith
        linear_combination (Real.sin x * Real.sinh y) * h1 + (Real.sin x * Real.sinh y) * h2
      have hr1' := congrArg (fun a : ℝ => (a : ℂ)) hr1
      have hr2' := congrArg (fun a : ℝ => (a : ℂ)) hr2
      push_cast at hr1' hr2' ⊢
      linear_combination hr1' - Complex.I * hr2' + (Complex.sinh y * Complex.cosh y * (Complex.cos x * Complex.sinh y)) * Complex.I_sq
    rw [e4]; push_cast; ring
  rw [hval] at h
  have h' := h.congr_fun fun n => (hterm n).symm
  constructor
  · have := h'.mapL Complex.reCLM
    simpa only [Complex.reCLM_apply, pre] using this
  · have := (h'.mapL Complex.imCLM).neg
    simpa only [Complex.imCLM_apply, pim, neg_neg] using this

/-! ## The four kernels -/

theorem exp_lt1 {x : ℝ} (h : x < 0) : Real.exp x < 1 := by rw [← Real.exp_zero]; exact Real.exp_lt_exp.2 h

theorem pair_summable {T b : ℝ} (hb : 0 < b) (hbT : b < T) : Summable fun n : ℕ => 1 / (T * n + b) - 1 / (T * n + (T - b)) := by
  refine (cot_sum_re hb hbT 0).1.summable.congr fun n => ?_
  have hT : 0 < T := hb.trans hbT
  have hn : (0 : ℝ) ≤ n := n.cast_nonneg
  have a1 : 0 < T * n + b := by positivity
  have a2 : 0 < T * n + (T - b) := by
    have : 0 < T - b := by linarith
    positivity
  field_simp; ring

theorem geo_exp {T : ℝ} (hT : 0 < T) (b : ℝ) {t : ℝ} (ht : 0 < t) :
    HasSum (fun n : ℕ => Real.exp (-((T * n + b) * t))) (Real.exp (-(b * t)) / (1 - Real.exp (-(T * t)))) := by
  have h1 : Real.exp (-(T * t)) < 1 := exp_lt1 (by have := mul_pos hT ht; linarith)
  have h := (hasSum_geometric_of_lt_one (Real.exp_pos _).le h1).mul_left (Real.exp (-(b * t)))
  rw [← div_eq_mul_inv] at h
  refine h.congr_fun fun n => ?_
  rw [← Real.exp_nat_mul, ← Real.exp_add]; congr 1; ring

theorem half_sq_summable : Summable fun n : ℕ => 1 / ((n : ℝ) + 1 / 2) ^ 2 := by
  have h := (summable_nat_add_iff 1).2 (Real.summable_one_div_nat_pow.2 one_lt_two)
  refine Summable.of_nonneg_of_le (fun n => by positivity) (fun n => ?_) (h.mul_left 4)
  have hn : (0 : ℝ) ≤ n := n.cast_nonneg
  push_cast
  rw [mul_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith

/-- `∫₀^∞ sin(rt)/sinh(t/2) dt = π tanh(πr)`. -/
theorem KA : IntegrableOn (fun t => t * (1 / Real.sinh (t / 2))) (Ioi 0) ∧
    ∀ r, ∫ t in Ioi (0 : ℝ), 1 / Real.sinh (t / 2) * Real.sin (r * t) = π * Real.tanh (π * r) := by
  have hm : ∀ t ∈ Ioi (0 : ℝ), HasSum (fun n : ℕ => 2 * Real.exp (-(((n : ℝ) + 1 / 2) * t))) (1 / Real.sinh (t / 2)) := fun t ht => by
    have ht' : (0 : ℝ) < t := ht
    have h := (geo_exp one_pos (1 / 2) ht').mul_left 2
    simp only [one_mul] at h
    have hs : 0 < Real.sinh (t / 2) := Real.sinh_pos_iff.2 (half_pos ht')
    have e : 2 * (Real.exp (-(1 / 2 * t)) / (1 - Real.exp (-t))) = 1 / Real.sinh (t / 2) := by
      have h1 : Real.exp (-t) = Real.exp (-(t / 2)) ^ 2 := by rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
      have h2 := Real.exp_pos (-(t / 2))
      have h3 : Real.exp (-t) < 1 := exp_lt1 (by linarith)
      have h4 : 0 < 1 - Real.exp (-(t / 2)) ^ 2 := by rw [← h1]; linarith
      have h5 : Real.sinh (t / 2) = (1 - Real.exp (-(t / 2)) ^ 2) / (2 * Real.exp (-(t / 2))) := by
        rw [Real.sinh_eq, show Real.exp (t / 2) = (Real.exp (-(t / 2)))⁻¹ by rw [Real.exp_neg, inv_inv]]; field_simp
      rw [show 1 / 2 * t = t / 2 by ring, h1, h5]; field_simp
    rwa [e] at h
  obtain ⟨h1, h2⟩ := ser_sin (c := fun _ => 2) (a := fun n : ℕ => (n : ℝ) + 1 / 2) (fun n => by positivity)
    ((half_sq_summable.mul_left 2).congr fun n => by rw [abs_of_pos two_pos]; ring) hm
  refine ⟨h1, fun r => (h2 r).trans ?_⟩
  have h3 := (cot_sum_re (T := 1) (b := 1 / 2) (by norm_num) (by norm_num) r).2.tsum_eq
  have e : ∀ n : ℕ, 2 * (r / (((n : ℝ) + 1 / 2) ^ 2 + r ^ 2)) = r / ((1 * (n : ℝ) + 1 / 2) ^ 2 + r ^ 2) + r / ((1 * (n : ℝ) + (1 - 1 / 2)) ^ 2 + r ^ 2) := fun n => by
    norm_num; ring
  rw [tsum_congr e, h3, show π * (1 / 2) / 1 = π / 2 by ring, Real.sin_pi_div_two, div_one, div_one, one_pow, ← Real.cosh_sq',
    Real.tanh_eq_sinh_div_cosh]
  have := (Real.cosh_pos (π * r)).ne'
  field_simp

theorem integrable_of_even {f : ℝ → ℝ} (hf : ∀ x, f (-x) = f x) (h : IntegrableOn f (Ioi 0)) : Integrable f := by
  have h1 : IntegrableOn f (Iio 0) := by
    have h2 := (Measure.measurePreserving_neg (volume : Measure ℝ)).integrableOn_comp_preimage (Homeomorph.neg ℝ).measurableEmbedding (f := f) (s := Ioi 0)
    have h3 := h2.2 h
    have e : (fun x : ℝ => -x) ⁻¹' Ioi 0 = Iio 0 := by ext x; simp
    refine IntegrableOn.congr_fun (s := Iio 0) (by simpa [e, Function.comp_def] using h3) (fun x _ => hf x) measurableSet_Iio
  rw [← integrableOn_univ, ← Iio_union_Ici (a := (0 : ℝ))]
  exact h1.union ((integrableOn_Ici_iff_integrableOn_Ioi (by simp)).2 h)

/-- `∫ cos(ru)/cosh(u/2) du = 2π/cosh(πr)`. -/
theorem KB : Integrable (fun u => 1 / Real.cosh (u / 2)) ∧ ∀ r, ∫ u : ℝ, 1 / Real.cosh (u / 2) * Real.cos (r * u) = 2 * π / Real.cosh (π * r) := by
  have hm : ∀ t ∈ Ioi (0 : ℝ), HasSum (fun n : ℕ => Real.exp (-((2 * (n : ℝ) + 1 / 2) * t)) - Real.exp (-((2 * (n : ℝ) + (2 - 1 / 2)) * t)))
      (1 / (2 * Real.cosh (t / 2))) := fun t ht => by
    have ht' : (0 : ℝ) < t := ht
    have h := (geo_exp two_pos (1 / 2) ht').sub (geo_exp two_pos (2 - 1 / 2) ht')
    have h2 := Real.exp_pos (-(t / 2))
    set x := Real.exp (-(t / 2)) with hx
    have hx1 : x < 1 := exp_lt1 (by linarith)
    have h1 : Real.exp (-(2 * t)) = x ^ 4 := by rw [hx, ← Real.exp_nat_mul]; congr 1; push_cast; ring
    have h3 : Real.exp (-((2 - 1 / 2) * t)) = x ^ 3 := by rw [hx, ← Real.exp_nat_mul]; congr 1; push_cast; ring
    have h4 : 0 < 1 - x ^ 4 := by have := pow_lt_one₀ h2.le hx1 (n := 4) (by norm_num); linarith
    have h5 : Real.cosh (t / 2) = (1 + x ^ 2) / (2 * x) := by
      rw [Real.cosh_eq, show Real.exp (t / 2) = x⁻¹ by rw [hx, Real.exp_neg, inv_inv], ← hx]; field_simp
    have e : Real.exp (-(1 / 2 * t)) / (1 - Real.exp (-(2 * t))) - Real.exp (-((2 - 1 / 2) * t)) / (1 - Real.exp (-(2 * t))) = 1 / (2 * Real.cosh (t / 2)) := by
      rw [h1, h3, show Real.exp (-(1 / 2 * t)) = x by rw [hx]; congr 1; ring, h5]
      have : 0 < 1 + x ^ 2 := by positivity
      field_simp; ring
    rwa [e] at h
  obtain ⟨h1, h2⟩ := ser_cos (a := fun n : ℕ => 2 * (n : ℝ) + 1 / 2) (a' := fun n : ℕ => 2 * (n : ℝ) + (2 - 1 / 2)) (fun n => by positivity)
    (fun n => by norm_num) (pair_summable (by norm_num) (by norm_num)) hm
  have hev : ∀ r x : ℝ, 1 / Real.cosh (-x / 2) * Real.cos (r * -x) = 1 / Real.cosh (x / 2) * Real.cos (r * x) := fun r x => by
    rw [neg_div, Real.cosh_neg, mul_neg, Real.cos_neg]
  constructor
  · have h3 : IntegrableOn (fun u => 1 / Real.cosh (u / 2)) (Ioi 0) := (h1.const_mul 2).congr (ae_of_all _ fun t => by
      simp only; have := (Real.cosh_pos (t / 2)).ne'; field_simp)
    exact integrable_of_even (fun x => by rw [neg_div, Real.cosh_neg]) h3
  · intro r
    rw [half_real (f := fun u => 1 / Real.cosh (u / 2) * Real.cos (r * u)) (hev r)]
    have h3 := h2 r
    rw [(cot_sum_re (T := 2) (b := 1 / 2) (by norm_num) (by norm_num) r).1.tsum_eq, show π * (1 / 2) / 2 = π / 4 by ring, Real.sin_pi_div_four,
      Real.cos_pi_div_four] at h3
    have e1 : ∫ t in Ioi (0 : ℝ), 1 / Real.cosh (t / 2) * Real.cos (r * t) = 2 * ∫ t in Ioi (0 : ℝ), 1 / (2 * Real.cosh (t / 2)) * Real.cos (r * t) := by
      rw [← integral_const_mul]
      exact integral_congr_ae (ae_of_all _ fun t => by simp only; have := (Real.cosh_pos (t / 2)).ne'; field_simp)
    rw [e1, h3]
    have h4 : Real.cosh (π * r) = 1 + 2 * Real.sinh (π * r / 2) ^ 2 := by
      rw [show π * r = 2 * (π * r / 2) by ring, Real.cosh_two_mul, Real.cosh_sq, show 2 * (π * r / 2) / 2 = π * r / 2 by ring]; ring
    have h5 : √(2 : ℝ) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    rw [h4, div_pow, h5, show √2 / 2 * (√2 / 2) = 1 / 2 by nlinarith]
    have : 0 < 1 + 2 * Real.sinh (π * r / 2) ^ 2 := by positivity
    field_simp

/-- `∫ cos(ru) cosh(u/2)/(3 + 4 sinh²(u/2)) du = (π/√3) cosh(πr/3)/cosh(πr)`. -/
theorem KC : Integrable (fun u => Real.cosh (u / 2) / (3 + 4 * Real.sinh (u / 2) ^ 2)) ∧
    ∀ r, ∫ u : ℝ, Real.cosh (u / 2) / (3 + 4 * Real.sinh (u / 2) ^ 2) * Real.cos (r * u) = π / √3 * (Real.cosh (π * r / 3) / Real.cosh (π * r)) := by
  have hm : ∀ t ∈ Ioi (0 : ℝ), HasSum (fun n : ℕ => Real.exp (-((3 * (n : ℝ) + 1 / 2) * t)) - Real.exp (-((3 * (n : ℝ) + (3 - 1 / 2)) * t)))
      (2 * (Real.cosh (t / 2) / (3 + 4 * Real.sinh (t / 2) ^ 2))) := fun t ht => by
    have ht' : (0 : ℝ) < t := ht
    have h := (geo_exp three_pos (1 / 2) ht').sub (geo_exp three_pos (3 - 1 / 2) ht')
    have h2 := Real.exp_pos (-(t / 2))
    set x := Real.exp (-(t / 2)) with hx
    have hx1 : x < 1 := exp_lt1 (by linarith)
    have h1 : Real.exp (-(3 * t)) = x ^ 6 := by rw [hx, ← Real.exp_nat_mul]; congr 1; push_cast; ring
    have h3 : Real.exp (-((3 - 1 / 2) * t)) = x ^ 5 := by rw [hx, ← Real.exp_nat_mul]; congr 1; push_cast; ring
    have h4 : 0 < 1 - x ^ 6 := by have := pow_lt_one₀ h2.le hx1 (n := 6) (by norm_num); linarith
    have hi : Real.exp (t / 2) = x⁻¹ := by rw [hx, Real.exp_neg, inv_inv]
    have h5 : Real.cosh (t / 2) = (1 + x ^ 2) / (2 * x) := by rw [Real.cosh_eq, hi, ← hx]; field_simp
    have h6 : 3 + 4 * Real.sinh (t / 2) ^ 2 = (1 + x ^ 2 + x ^ 4) / x ^ 2 := by rw [Real.sinh_eq, hi, ← hx]; field_simp; ring
    have e : Real.exp (-(1 / 2 * t)) / (1 - Real.exp (-(3 * t))) - Real.exp (-((3 - 1 / 2) * t)) / (1 - Real.exp (-(3 * t))) =
        2 * (Real.cosh (t / 2) / (3 + 4 * Real.sinh (t / 2) ^ 2)) := by
      rw [h1, h3, show Real.exp (-(1 / 2 * t)) = x by rw [hx]; congr 1; ring, h5, h6]
      have : 0 < 1 + x ^ 2 + x ^ 4 := by positivity
      field_simp; ring
    rwa [e] at h
  obtain ⟨h1, h2⟩ := ser_cos (a := fun n : ℕ => 3 * (n : ℝ) + 1 / 2) (a' := fun n : ℕ => 3 * (n : ℝ) + (3 - 1 / 2)) (fun n => by positivity)
    (fun n => by norm_num) (pair_summable (by norm_num) (by norm_num)) hm
  have hev : ∀ r x : ℝ, Real.cosh (-x / 2) / (3 + 4 * Real.sinh (-x / 2) ^ 2) * Real.cos (r * -x) =
      Real.cosh (x / 2) / (3 + 4 * Real.sinh (x / 2) ^ 2) * Real.cos (r * x) := fun r x => by
    rw [neg_div, Real.cosh_neg, Real.sinh_neg, neg_sq, mul_neg, Real.cos_neg]
  constructor
  · have h3 : IntegrableOn (fun u => Real.cosh (u / 2) / (3 + 4 * Real.sinh (u / 2) ^ 2)) (Ioi 0) :=
      (h1.const_mul (1 / 2)).congr (ae_of_all _ fun t => by ring)
    exact integrable_of_even (fun x => by rw [neg_div, Real.cosh_neg, Real.sinh_neg, neg_sq]) h3
  · intro r
    rw [half_real (f := fun u => Real.cosh (u / 2) / (3 + 4 * Real.sinh (u / 2) ^ 2) * Real.cos (r * u)) (hev r)]
    have h3 := h2 r
    rw [(cot_sum_re (T := 3) (b := 1 / 2) (by norm_num) (by norm_num) r).1.tsum_eq, show π * (1 / 2) / 3 = π / 6 by ring, Real.sin_pi_div_six,
      Real.cos_pi_div_six] at h3
    have e1 : ∫ t in Ioi (0 : ℝ), 2 * (Real.cosh (t / 2) / (3 + 4 * Real.sinh (t / 2) ^ 2)) * Real.cos (r * t) =
        2 * ∫ t in Ioi (0 : ℝ), Real.cosh (t / 2) / (3 + 4 * Real.sinh (t / 2) ^ 2) * Real.cos (r * t) := by
      rw [← integral_const_mul]
      exact integral_congr_ae (ae_of_all _ fun t => by ring)
    rw [← e1, h3]
    have h4 : Real.cosh (π * r) = Real.cosh (π * r / 3) * (1 + 4 * Real.sinh (π * r / 3) ^ 2) := by
      rw [show π * r = 3 * (π * r / 3) by ring, Real.cosh_three_mul, show 3 * (π * r / 3) / 3 = π * r / 3 by ring]
      have := Real.cosh_sq (π * r / 3)
      linear_combination 4 * Real.cosh (π * r / 3) * this
    have h5 : √(3 : ℝ) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    have h6 : 0 < √(3 : ℝ) := by positivity
    have h7 := Real.cosh_pos (π * r / 3)
    have : 0 < 1 + 4 * Real.sinh (π * r / 3) ^ 2 := by positivity
    rw [h4]
    field_simp
    nlinarith

/-- `r ∫₀^∞ sin(rt) log tanh(t/4) dt = −(Re ψ(½ + ir) + 2 log 2 + γ)`. -/
theorem KD : IntegrableOn (fun t => t * Real.log (Real.tanh (t / 4))) (Ioi 0) ∧
    ∀ r, r * ∫ t in Ioi (0 : ℝ), Real.log (Real.tanh (t / 4)) * Real.sin (r * t) =
      -(RH.TriangleFamily.reDigammaHalf r + 2 * Real.log 2 + Real.eulerMascheroniConstant) := by
  have hm : ∀ t ∈ Ioi (0 : ℝ), HasSum (fun n : ℕ => -(1 / ((n : ℝ) + 1 / 2)) * Real.exp (-(((n : ℝ) + 1 / 2) * t))) (Real.log (Real.tanh (t / 4))) := fun t ht => by
    have ht' : (0 : ℝ) < t := ht
    have h2 := Real.exp_pos (-(t / 2))
    set x := Real.exp (-(t / 2)) with hx
    have hx1 : x < 1 := exp_lt1 (by linarith)
    have h := (Real.hasSum_log_sub_log_of_abs_lt_one (x := x) (by rw [abs_of_pos h2]; exact hx1)).neg
    have h3 : Real.tanh (t / 4) = (1 - x) / (1 + x) := by
      have h4 := Real.exp_pos (t / 4)
      have h5 : x = (Real.exp (t / 4) ^ 2)⁻¹ := by rw [hx, Real.exp_neg, ← Real.exp_nat_mul]; congr 2; push_cast; ring
      rw [Real.tanh_eq, h5, Real.exp_neg]; field_simp
    rw [h3, Real.log_div (by linarith) (by linarith)]
    rw [neg_sub] at h
    refine h.congr_fun fun n => ?_
    have h4 : x ^ (2 * n + 1) = Real.exp (-(((n : ℝ) + 1 / 2) * t)) := by rw [hx, ← Real.exp_nat_mul]; congr 1; push_cast; ring
    rw [h4]
    have hn : (0 : ℝ) ≤ n := n.cast_nonneg
    field_simp
  have hs : Summable fun n : ℕ => |-(1 / ((n : ℝ) + 1 / 2))| / ((n : ℝ) + 1 / 2) ^ 2 := by
    refine Summable.of_nonneg_of_le (fun n => by positivity) (fun n => ?_) (half_sq_summable.mul_left 2)
    have hn : (0 : ℝ) ≤ n := n.cast_nonneg
    rw [abs_neg, abs_of_pos (by positivity), div_eq_mul_one_div]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    rw [div_le_iff₀ (by positivity)]; linarith
  obtain ⟨h1, h2⟩ := ser_sin (fun n : ℕ => (by positivity : 0 < (n : ℝ) + 1 / 2)) hs hm
  refine ⟨h1, fun r => ?_⟩
  rw [h2 r, ← tsum_mul_left]
  have h3 := (RH.Plans.TriangleGeometric.digamma_re_series r).neg.tsum_eq
  have e : RH.TriangleFamily.reDigammaHalf r = (Complex.digamma ((1 / 2 : ℂ) + r * Complex.I)).re := rfl
  rw [e, ← h3]
  refine tsum_congr fun n => ?_
  have hn : (0 : ℝ) ≤ n := n.cast_nonneg
  field_simp

end RH.GravityLaw.ClassicalLimit
