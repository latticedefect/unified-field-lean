import Vendor.Whole.Jan01.ShrinkingPair.SpinWave

/-!
# The electron's wave near the edge of a warm charged hole, exactly

Tom, 2027-01-02: "Yes, go", to holes with less charge than mass. Such a hole is warm. Near its edge the electron's wave has two parts again,

`a' = (i/h)(W − L (1 + h²)/(1 − h²)) a + 2ν/(1 − h²) b`,  `b' = −(i/h)(W − L (1 + h²)/(1 − h²)) b + 2ν̄/(1 − h²) a`,

with `h` between `0` at the edge and `1` far out (`WarmHole.lean` has this from Dirac's equation). `L` is the charge of the electron times the hole's mass, `W` its frequency against the temperature, `ν = k ± imM`, and `u² = L² − |ν|²`. `a` falls into the edge and `b` comes out of it. As the hole gets cold, `W` grows and this is the wave of `SpinWave.lean`.

* `Warm.kept`: what falls less what comes out is the same everywhere. Far out it is what goes in less what comes back.
* **`warm_far`**: of every wave that only falls in at the edge the two sizes far out are known. **`comes_back_warm`**: `1 − Γ` of what was sent comes back, **`Γ = cosh π(W − L) · sinh 2πu/(cosh π(W − u) · sinh π(L + u))`** (`through`), with `0 < Γ < 1`. `warm_exist`: there are such waves.

**How it is proved.** One solution is an integral of Euler's, `∫ t^(A−1) (1 − t)^(G−1) (1 − yt)^(−H) dt`, `y = h²`. By parts its slope is made of itself and its neighbour (`slope_one`, `slope_two`). At the edge, and far out in the one combination that settles there, it is a value of Euler's `B`, and so of `Γ`.

**What it teaches.** The cold hole needed a half-turn in a complex distance. The warm one does not: the temperature parts the two edges that fall together in the cold one.

**Triviality check.** The equation is Gauss's. Chen, Kim, Lin, Sun and Wu, 2012, have the number without spin, by Gauss's function and its connection formula. Here neither is used. New in the tree.
-/

set_option autoImplicit false

noncomputable section

namespace RH.ShrinkingPair.WarmWave

open Complex MeasureTheory Set Filter Topology RH.ShrinkingPair.SpinWave RH.ShrinkingPair.OneLaw
open RH.GravityLaw.Bogoliubov (gammaSq gammaSq_eq gammaSq_neg)

local macro "fsr" : tactic => `(tactic| first | (field_simp; done) | (field_simp; ring))

/-! ## 1. Euler's integral -/

def ker (A G H : ℂ) (y t : ℝ) : ℂ := (t : ℂ) ^ (A - 1) * (((1 - t : ℝ) : ℂ) ^ (G - 1) * ((1 - y * t : ℝ) : ℂ) ^ (-H))

/-- `∫ t^(A−1) (1 − t)^(G−1) (1 − yt)^(−H) dt` from `0` to `1`. -/
def kk (A G H : ℂ) (y : ℝ) : ℂ := ∫ t in Ioo (0 : ℝ) 1, ker A G H y t

section euler
variable {A G H : ℂ} {y : ℝ}

theorem ker_meas (A G H : ℂ) (y : ℝ) : Measurable (ker A G H y) := by unfold ker; fun_prop

theorem under {y t : ℝ} (hy : |y| < 1) (ht : t ∈ Ioo (0 : ℝ) 1) : 1 - |y| ≤ 1 - y * t := by
  have h1 : y * t ≤ |y| * 1 := (mul_le_mul_of_nonneg_right (le_abs_self y) ht.1.le).trans (mul_le_mul_of_nonneg_left ht.2.le (abs_nonneg y))
  linarith

theorem ker_norm (A G H : ℂ) {y t : ℝ} (hy : 0 < 1 - y * t) (ht : t ∈ Ioo (0 : ℝ) 1) : ‖ker A G H y t‖ = t ^ (A.re - 1) * ((1 - t) ^ (G.re - 1) * (1 - y * t) ^ (-H.re)) := by
  rw [ker, norm_mul, norm_mul, norm_cpow_eq_rpow_re_of_pos ht.1, norm_cpow_eq_rpow_re_of_pos (by linarith [ht.2]), norm_cpow_eq_rpow_re_of_pos hy, sub_re, sub_re, one_re, neg_re]

theorem base_int {p q : ℝ} (hp : 0 < p) (hq : 0 < q) : IntegrableOn (fun t : ℝ => t ^ (p - 1) * (1 - t) ^ (q - 1)) (Ioo 0 1) := by
  have h := (betaIntegral_convergent (u := p) (v := q) (by rwa [ofReal_re]) (by rwa [ofReal_re])).norm
  rw [intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one] at h
  refine h.congr_fun (fun t ht => ?_) measurableSet_Ioo
  have e : (1 : ℂ) - (t : ℂ) = ((1 - t : ℝ) : ℂ) := by push_cast; rfl
  show ‖(t : ℂ) ^ ((p : ℂ) - 1) * (1 - (t : ℂ)) ^ ((q : ℂ) - 1)‖ = _
  rw [e, norm_mul, norm_cpow_eq_rpow_re_of_pos ht.1, norm_cpow_eq_rpow_re_of_pos (by linarith [ht.2]), sub_re, sub_re, one_re, ofReal_re, ofReal_re]

theorem ker_le {c t : ℝ} (hc : 0 < c) (hH : 0 ≤ H.re) (hy : c ≤ 1 - y * t) (ht : t ∈ Ioo (0 : ℝ) 1) : ‖ker A G H y t‖ ≤ c ^ (-H.re) * (t ^ (A.re - 1) * (1 - t) ^ (G.re - 1)) := by
  rw [ker_norm A G H (hc.trans_le hy) ht]
  have h1 : (1 - y * t) ^ (-H.re) ≤ c ^ (-H.re) := Real.rpow_le_rpow_of_nonpos hc hy (by linarith)
  have h2 : 0 ≤ t ^ (A.re - 1) * (1 - t) ^ (G.re - 1) := mul_nonneg (Real.rpow_nonneg ht.1.le _) (Real.rpow_nonneg (by linarith [ht.2]) _)
  calc t ^ (A.re - 1) * ((1 - t) ^ (G.re - 1) * (1 - y * t) ^ (-H.re)) = (1 - y * t) ^ (-H.re) * (t ^ (A.re - 1) * (1 - t) ^ (G.re - 1)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right h1 h2

theorem ker_int (hA : 0 < A.re) (hG : 0 < G.re) (hH : 0 ≤ H.re) (hy : |y| < 1) : IntegrableOn (ker A G H y) (Ioo 0 1) := by
  refine ((base_int hA hG).const_mul ((1 - |y|) ^ (-H.re))).mono' (ker_meas A G H y).aestronglyMeasurable ?_
  filter_upwards [self_mem_ae_restrict measurableSet_Ioo] with t ht using ker_le (by linarith) hH (under hy ht) ht

theorem up_one {t : ℝ} (ht : 0 < t) (A : ℂ) : (t : ℂ) ^ (A + 1 - 1) = (t : ℂ) ^ (A - 1) * t := by
  rw [show A + 1 - 1 = (A - 1) + 1 by ring, cpow_add _ _ (ofReal_ne_zero.2 ht.ne'), cpow_one]

theorem down_one {t : ℝ} (ht : 0 < t) (H : ℂ) : (t : ℂ) ^ (-H) = (t : ℂ) ^ (-(H + 1)) * t := by
  have := cpow_add (-(H + 1)) 1 (ofReal_ne_zero.2 ht.ne')
  rwa [show -(H + 1) + 1 = -H by ring, cpow_one] at this

/-- Its slope. -/
theorem kk_deriv (hA : 0 < A.re) (hG : 0 < G.re) (hH : 0 ≤ H.re) (hy : |y| < 1) : HasDerivAt (kk A G H) (H * kk (A + 1) G (H + 1) y) y := by
  set r := (1 - |y|) / 2 with hr
  have r0 : 0 < r := by rw [hr]; linarith
  have near : ∀ {z t : ℝ}, z ∈ Metric.ball y r → t ∈ Ioo (0 : ℝ) 1 → r ≤ 1 - z * t := fun {z t} hz ht => by
    have h1 : |z| < |y| + r := by
      have h2 := abs_sub_abs_le_abs_sub z y
      have h3 : |z - y| < r := by rwa [← Real.dist_eq]
      linarith
    have h4 : |z| < 1 := by rw [hr] at h1; linarith
    have := under h4 ht
    rw [hr] at h1 ⊢; linarith
  have hA' : 0 < (A + 1).re := by rw [add_re, one_re]; linarith
  have hH' : 0 ≤ (H + 1).re := by rw [add_re, one_re]; linarith
  have key := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume.restrict (Ioo (0 : ℝ) 1)) (F := fun (z t : ℝ) => ker A G H z t) (x₀ := y)
    (F' := fun (z t : ℝ) => H * ker (A + 1) G (H + 1) z t) (bound := fun t : ℝ => ‖H‖ * (r ^ (-(H + 1).re) * (t ^ ((A + 1).re - 1) * (1 - t) ^ (G.re - 1)))) (Metric.ball_mem_nhds y r0)
    (Eventually.of_forall fun z => (ker_meas A G H z).aestronglyMeasurable) (ker_int hA hG hH hy) ?_ ?_ ?_ ?_).2
  · refine key.congr_deriv ?_
    rw [kk, ← integral_const_mul]
  · exact ((ker_meas (A + 1) G (H + 1) y).const_mul H).aestronglyMeasurable
  · filter_upwards [self_mem_ae_restrict measurableSet_Ioo] with t ht z hz
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (ker_le r0 hH' (near hz ht) ht) (norm_nonneg _)
  · exact ((base_int hA' hG).const_mul _).const_mul _
  · filter_upwards [self_mem_ae_restrict measurableSet_Ioo] with t ht z hz
    have p0 : 0 < 1 - z * t := r0.trans_le (near hz ht)
    have d1 : HasDerivAt (fun z : ℝ => ((1 - z * t : ℝ) : ℂ)) ((-t : ℝ) : ℂ) z := by
      have : HasDerivAt (fun z : ℝ => 1 - z * t) (-t) z := by simpa using ((hasDerivAt_id z).mul_const t).const_sub 1
      exact this.ofReal_comp
    have d2 : HasDerivAt (fun z : ℝ => ((1 - z * t : ℝ) : ℂ) ^ (-H)) (-H * ((1 - z * t : ℝ) : ℂ) ^ (-H - 1) * ((-t : ℝ) : ℂ)) z := by
      have h3 : ((1 - z * t : ℝ) : ℂ) ∈ slitPlane := by rw [ofReal_mem_slitPlane]; exact p0
      exact (hasDerivAt_id ((1 - z * t : ℝ) : ℂ)).cpow_const (c := -H) h3 |>.comp_of_eq z d1 rfl |>.congr_deriv (by simp only [id, mul_one])
    refine ((d2.const_mul (((1 - t : ℝ) : ℂ) ^ (G - 1))).const_mul ((t : ℂ) ^ (A - 1))).congr_deriv ?_
    rw [ker, up_one ht.1, show -H - 1 = -(H + 1) by ring]; push_cast; ring

/-- One part is the sum of two. -/
theorem split_one (hA : 0 < A.re) (hG : 0 < G.re) (hH : 0 ≤ H.re) (hy : |y| < 1) : kk A G H y = kk A (G + 1) H y + kk (A + 1) G H y := by
  have hA' : 0 < (A + 1).re := by rw [add_re, one_re]; linarith
  have hG' : 0 < (G + 1).re := by rw [add_re, one_re]; linarith
  rw [kk, kk, kk, ← integral_add (ker_int hA hG' hH hy) (ker_int hA' hG hH hy)]
  refine setIntegral_congr_fun measurableSet_Ioo fun t ht => ?_
  show ker A G H y t = ker A (G + 1) H y t + ker (A + 1) G H y t
  rw [ker, ker, ker, up_one ht.1, up_one (by linarith [ht.2] : 0 < 1 - t)]; push_cast; ring

theorem split_two (hA : 0 < A.re) (hG : 0 < G.re) (hH : 0 ≤ H.re) (hy : |y| < 1) : (1 - y) * kk A G (H + 1) y = kk A G H y - y * kk A (G + 1) (H + 1) y := by
  have hG' : 0 < (G + 1).re := by rw [add_re, one_re]; linarith
  have hH' : 0 ≤ (H + 1).re := by rw [add_re, one_re]; linarith
  rw [kk, kk, kk, ← integral_const_mul, ← integral_const_mul, ← integral_sub (ker_int hA hG hH hy) ((ker_int hA hG' hH' hy).const_mul _)]
  refine setIntegral_congr_fun measurableSet_Ioo fun t ht => ?_
  show (1 - y) * ker A G (H + 1) y t = ker A G H y t - y * ker A (G + 1) (H + 1) y t
  have p0 : 0 < 1 - y * t := (by linarith : 0 < 1 - |y|).trans_le (under hy ht)
  rw [ker, ker, ker, down_one p0 H, up_one (by linarith [ht.2] : 0 < 1 - t) G]; push_cast; ring

/-- By parts. -/
theorem parts (hA : 0 < A.re) (hG : 0 < G.re) (hH : 0 ≤ H.re) (hy : |y| < 1) : A * kk A (G + 1) H y - G * kk (A + 1) G H y + H * y * kk (A + 1) (G + 1) (H + 1) y = 0 := by
  have hA' : 0 < (A + 1).re := by rw [add_re, one_re]; linarith
  have hG' : 0 < (G + 1).re := by rw [add_re, one_re]; linarith
  have hH' : 0 ≤ (H + 1).re := by rw [add_re, one_re]; linarith
  have A0 : A ≠ 0 := fun h => by rw [h, zero_re] at hA; exact lt_irrefl _ hA
  have G0 : G ≠ 0 := fun h => by rw [h, zero_re] at hG; exact lt_irrefl _ hG
  have i1 := (ker_int hA hG' hH hy).const_mul A
  have i2 := (ker_int hA' hG hH hy).const_mul G
  have i3 := (ker_int hA' hG' hH' hy).const_mul (H * y)
  have pos : ∀ t ∈ Icc (0 : ℝ) 1, 0 < 1 - y * t := fun t ht => by
    have h1 : y * t ≤ |y| * 1 := (mul_le_mul_of_nonneg_right (le_abs_self y) ht.1).trans (mul_le_mul_of_nonneg_left ht.2 (abs_nonneg y))
    linarith
  set P : ℝ → ℂ := fun t => (t : ℂ) ^ A * (((1 - t : ℝ) : ℂ) ^ G * ((1 - y * t : ℝ) : ℂ) ^ (-H)) with hP
  have hc : ContinuousOn P (Icc 0 1) := by
    have c1 : Continuous fun t : ℝ => (t : ℂ) ^ A := continuous_ofReal_cpow_const hA
    have c2 : Continuous fun t : ℝ => ((1 - t : ℝ) : ℂ) ^ G := (continuous_ofReal_cpow_const hG).comp (continuous_const.sub continuous_id)
    refine c1.continuousOn.mul (c2.continuousOn.mul fun t ht => ?_)
    have h3 : ((1 - y * t : ℝ) : ℂ) ∈ slitPlane := by rw [ofReal_mem_slitPlane]; exact pos t ht
    have c4 : ContinuousAt (fun t : ℝ => ((1 - y * t : ℝ) : ℂ)) t := by fun_prop
    exact (c4.cpow continuousAt_const h3).continuousWithinAt
  have hd : ∀ t ∈ Ioo (0 : ℝ) 1, HasDerivAt P (A * ker A (G + 1) H y t - G * ker (A + 1) G H y t + H * y * ker (A + 1) (G + 1) (H + 1) y t) t := fun t ht => by
    have t1 : 0 < 1 - t := by linarith [ht.2]
    have p0 := pos t ⟨ht.1.le, ht.2.le⟩
    have pw : ∀ (c : ℂ) {f : ℝ → ℝ} {f' : ℝ}, HasDerivAt f f' t → 0 < f t → HasDerivAt (fun t => ((f t : ℝ) : ℂ) ^ c) (c * ((f t : ℝ) : ℂ) ^ (c - 1) * (f' : ℂ)) t := fun c {f f'} hf h0 => by
      have h3 : ((f t : ℝ) : ℂ) ∈ slitPlane := by rw [ofReal_mem_slitPlane]; exact h0
      exact (hasDerivAt_id ((f t : ℝ) : ℂ)).cpow_const (c := c) h3 |>.comp_of_eq t hf.ofReal_comp rfl |>.congr_deriv (by simp only [id, mul_one])
    have d1 := pw A (hasDerivAt_id t) ht.1
    have d2 := pw G (f := fun t => 1 - t) (f' := -1) ((hasDerivAt_id t).const_sub 1) t1
    have d3 := pw (-H) (f := fun t => 1 - y * t) (f' := -y) (by simpa using ((hasDerivAt_id t).const_mul y).const_sub 1) p0
    refine (d1.mul (d2.mul d3)).congr_deriv ?_
    simp only [id]
    have e1 : (t : ℂ) ^ A = (t : ℂ) ^ (A - 1) * t := by have := up_one ht.1 A; rwa [add_sub_cancel_right] at this
    have e2 : ((1 - t : ℝ) : ℂ) ^ G = ((1 - t : ℝ) : ℂ) ^ (G - 1) * ((1 - t : ℝ) : ℂ) := by have := up_one t1 G; rwa [add_sub_cancel_right] at this
    have e3 := down_one p0 H
    rw [ker, ker, ker, add_sub_cancel_right, add_sub_cancel_right, show -H - 1 = -(H + 1) by ring]
    show A * (t : ℂ) ^ (A - 1) * ((1 : ℝ) : ℂ) * (((1 - t : ℝ) : ℂ) ^ G * ((1 - y * t : ℝ) : ℂ) ^ (-H)) + (t : ℂ) ^ A * (G * ((1 - t : ℝ) : ℂ) ^ (G - 1) * ((-1 : ℝ) : ℂ) * ((1 - y * t : ℝ) : ℂ) ^ (-H) + ((1 - t : ℝ) : ℂ) ^ G * (-H * ((1 - y * t : ℝ) : ℂ) ^ (-(H + 1)) * ((-y : ℝ) : ℂ))) = _
    push_cast; ring
  have ii : IntervalIntegrable (fun t => A * ker A (G + 1) H y t - G * ker (A + 1) G H y t + H * y * ker (A + 1) (G + 1) (H + 1) y t) volume 0 1 := by
    rw [intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one]; exact (i1.sub i2).add i3
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one hc hd ii
  have z1 : P 1 = 0 := by show ((1 : ℝ) : ℂ) ^ A * (((1 - 1 : ℝ) : ℂ) ^ G * _) = 0; rw [sub_self, ofReal_zero, zero_cpow G0, zero_mul, mul_zero]
  have z0 : P 0 = 0 := by show ((0 : ℝ) : ℂ) ^ A * _ = 0; rw [ofReal_zero, zero_cpow A0, zero_mul]
  have i12 : IntegrableOn (fun t => A * ker A (G + 1) H y t - G * ker (A + 1) G H y t) (Ioo 0 1) := i1.sub i2
  rw [z1, z0, sub_self, intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo, integral_add i12 i3, integral_sub i1 i2, integral_const_mul, integral_const_mul, integral_const_mul] at h
  exact h

/-- **The slope of the integral, by itself and its neighbour.** -/
theorem slope_one (hA : 0 < A.re) (hG : 0 < G.re) (hH : 0 ≤ H.re) (hy : |y| < 1) : (1 - y) * (H * kk (A + 1) G (H + 1) y) = -(G - H) * kk A G H y + (A + G - H) * kk A (G + 1) H y := by
  have hA' : 0 < (A + 1).re := by rw [add_re, one_re]; linarith
  linear_combination H * split_two hA' hG hH hy - parts hA hG hH hy + (H - G) * (-1 : ℂ) * (-1 : ℂ) * (-1 : ℂ) * split_one hA hG hH hy

/-- **And of its neighbour.** -/
theorem slope_two (hA : 0 < A.re) (hG : 0 < G.re) (hH : 0 ≤ H.re) (hy : |y| < 1) : y * (H * kk (A + 1) (G + 1) (H + 1) y) = G * kk A G H y - (A + G) * kk A (G + 1) H y := by
  linear_combination parts hA hG hH hy - G * split_one hA hG hH hy

/-- At nothing it is Euler's `B`. -/
theorem kk_zero (A G H : ℂ) : kk A G H 0 = betaIntegral A G := by
  rw [kk, betaIntegral, intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo]
  refine setIntegral_congr_fun measurableSet_Ioo fun t _ => ?_
  show ker A G H 0 t = (t : ℂ) ^ (A - 1) * (1 - (t : ℂ)) ^ (G - 1)
  rw [ker, zero_mul, sub_zero, ofReal_one, one_cpow, mul_one, ofReal_sub, ofReal_one]

/-- **At one the neighbour is a `B` too.** -/
theorem kk_one (hA : A.re = 1) (hG : G.re = 1 / 2) (hH : H.re = 1 / 2) : Tendsto (kk A (G + 1) H) (𝓝[<] 1) (𝓝 (betaIntegral A (G - H + 1))) := by
  have e : betaIntegral A (G - H + 1) = ∫ t in Ioo (0 : ℝ) 1, ker A (G + 1) H 1 t := by
    rw [betaIntegral, intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo]
    refine setIntegral_congr_fun measurableSet_Ioo fun t ht => ?_
    have t1 : ((1 - t : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.2 (by linarith [ht.2])
    show (t : ℂ) ^ (A - 1) * (1 - (t : ℂ)) ^ (G - H + 1 - 1) = ker A (G + 1) H 1 t
    rw [ker, one_mul, ← cpow_add _ _ t1, ← ofReal_one, ← ofReal_sub, ofReal_one]
    congr 2; ring
  rw [e]
  refine tendsto_integral_filter_of_dominated_convergence (fun _ => (1 : ℝ)) ?_ ?_ ?_ ?_
  · exact Eventually.of_forall fun y => (ker_meas A (G + 1) H y).aestronglyMeasurable
  · filter_upwards [self_mem_nhdsWithin, Ioo_mem_nhdsLT (show (0 : ℝ) < 1 from one_pos)] with y _ hy
    filter_upwards [self_mem_ae_restrict measurableSet_Ioo] with t ht
    have t1 : 0 < 1 - t := by linarith [ht.2]
    have h1 : 1 - t ≤ 1 - y * t := by have := mul_lt_mul_of_pos_right hy.2 ht.1; linarith
    rw [ker_norm A (G + 1) H (t1.trans_le h1) ht, hA, sub_self, Real.rpow_zero, one_mul, add_re, one_re, hG, hH, add_sub_cancel_right]
    calc (1 - t) ^ (1 / 2 : ℝ) * (1 - y * t) ^ (-(1 / 2) : ℝ) ≤ (1 - t) ^ (1 / 2 : ℝ) * (1 - t) ^ (-(1 / 2) : ℝ) := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos t1 h1 (by norm_num)) (Real.rpow_nonneg t1.le _)
      _ = 1 := by rw [← Real.rpow_add t1, add_neg_cancel, Real.rpow_zero]
  · exact integrable_const _
  · filter_upwards [self_mem_ae_restrict measurableSet_Ioo] with t ht
    have t1 : 0 < 1 - t := by linarith [ht.2]
    have c : ContinuousAt (fun y : ℝ => ker A (G + 1) H y t) 1 := by
      have h3 : ((1 - 1 * t : ℝ) : ℂ) ∈ slitPlane := by rw [ofReal_mem_slitPlane, one_mul]; exact t1
      unfold ker
      refine continuousAt_const.mul (continuousAt_const.mul (ContinuousAt.cpow ?_ continuousAt_const h3))
      fun_prop
    exact c.tendsto.mono_left nhdsWithin_le_nhds

/-- It grows slowly at one. -/
theorem kk_slow (hA : A.re = 1) (hG : G.re = 1 / 2) (hH : H.re = 1 / 2) : ∃ C : ℝ, 0 ≤ C ∧ ∀ y : ℝ, 0 < y → y < 1 → ‖kk A G H y‖ ≤ C * (1 - y) ^ (-(1 / 2) : ℝ) := by
  have i0 := base_int (p := 1) (q := 1 / 2) one_pos (by norm_num)
  refine ⟨∫ t in Ioo (0 : ℝ) 1, t ^ ((1 : ℝ) - 1) * (1 - t) ^ ((1 / 2 : ℝ) - 1), setIntegral_nonneg measurableSet_Ioo fun t ht => mul_nonneg (Real.rpow_nonneg ht.1.le _) (Real.rpow_nonneg (by linarith [ht.2]) _), fun y h0 h1 => ?_⟩
  rw [mul_comm, ← integral_const_mul]
  refine norm_integral_le_of_norm_le (i0.const_mul _) ?_
  filter_upwards [self_mem_ae_restrict measurableSet_Ioo] with t ht
  have h2 := ker_le (A := A) (G := G) (H := H) (y := y) (c := 1 - y) (by linarith) (by rw [hH]; norm_num) (by have := mul_lt_mul_of_pos_left ht.2 h0; linarith) ht
  rwa [hA, hG, hH] at h2

end euler

/-! ## 2. The two parts -/

/-- **The electron's wave near the edge of a warm charged hole.** `a` falls in, `b` comes out. -/
structure Warm (W L : ℝ) (ν : ℂ) (a b : ℝ → ℂ) : Prop where
  fall : ∀ h ∈ Ioo (0 : ℝ) 1, HasDerivAt a (I * (((W - L * (1 + h ^ 2) / (1 - h ^ 2)) / h : ℝ) : ℂ) * a h + 2 * ν / ((1 - h ^ 2 : ℝ) : ℂ) * b h) h
  rise : ∀ h ∈ Ioo (0 : ℝ) 1, HasDerivAt b (-I * (((W - L * (1 + h ^ 2) / (1 - h ^ 2)) / h : ℝ) : ℂ) * b h + 2 * star ν / ((1 - h ^ 2 : ℝ) : ℂ) * a h) h

theorem const_Ioo {f : ℝ → ℂ} (hf : ∀ h ∈ Ioo (0 : ℝ) 1, HasDerivAt f 0 h) {x y : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) (hy : y ∈ Ioo (0 : ℝ) 1) : f x = f y := by
  have := (convex_Ioo (0 : ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le (f' := fun _ => (0 : ℂ)) (C := 0) (fun h hh => (hf h hh).hasDerivWithinAt) (fun _ _ => by rw [norm_zero]) hy hx
  rw [zero_mul] at this
  exact sub_eq_zero.1 (norm_le_zero_iff.1 this)

section law
variable {W L u : ℝ} {ν : ℂ} {a b c d : ℝ → ℂ}

/-- **What falls less what comes out is the same everywhere.** -/
theorem Warm.kept (h : Warm W L ν a b) {x y : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) (hy : y ∈ Ioo (0 : ℝ) 1) : ‖a x‖ ^ 2 - ‖b x‖ ^ 2 = ‖a y‖ ^ 2 - ‖b y‖ ^ 2 := by
  have key : star (a x) * a x - star (b x) * b x = star (a y) * a y - star (b y) * b y := const_Ioo (f := fun x => star (a x) * a x - star (b x) * b x) (fun x hx => by
    refine (((h.fall x hx).star.mul (h.fall x hx)).sub ((h.rise x hx).star.mul (h.rise x hx))).congr_deriv ?_
    simp only [star_def, map_add, map_mul, map_neg, map_div₀, conj_ofReal, conj_I, conj_conj, map_ofNat]
    ring) hx hy
  rw [star_self, star_self, star_self, star_self, ← ofReal_sub, ← ofReal_sub] at key
  exact ofReal_injective key

/-- Two waves keep their determinant. -/
theorem Warm.cross (h : Warm W L ν a b) (h' : Warm W L ν c d) {x y : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) (hy : y ∈ Ioo (0 : ℝ) 1) : a x * d x - b x * c x = a y * d y - b y * c y := by
  refine const_Ioo (f := fun x => a x * d x - b x * c x) (fun x hx => ?_) hx hy
  refine (((h.fall x hx).mul (h'.rise x hx)).sub ((h.rise x hx).mul (h'.fall x hx))).congr_deriv ?_
  ring

/-- Turned over, what falls comes out. -/
theorem Warm.mirror (h : Warm W L ν a b) : Warm W L ν (fun x => star (b x)) fun x => star (a x) := by
  constructor
  · intro x hx
    refine (h.rise x hx).star.congr_deriv ?_
    simp only [star_def, map_add, map_mul, map_neg, map_div₀, conj_ofReal, conj_I, conj_conj, map_ofNat, neg_neg]
  · intro x hx
    refine (h.fall x hx).star.congr_deriv ?_
    simp only [star_def, map_add, map_mul, map_div₀, conj_ofReal, conj_I, map_ofNat]

end law

/-! ## 3. One solution -/

section one
variable (W L u : ℝ) (ν : ℂ)

def qa : ℂ := 1 - ((L + u : ℝ) : ℂ) * I

def qg : ℂ := 1 / 2 + ((W + u : ℝ) : ℂ) * I

def qh : ℂ := 1 / 2 + ((W - u : ℝ) : ℂ) * I

theorem qa_re : (qa L u).re = 1 := by rw [qa, sub_re, one_re, re_ofReal_mul, I_re, mul_zero, sub_zero]

theorem qg_re : (qg W u).re = 1 / 2 := by rw [qg, add_re, re_ofReal_mul, I_re, mul_zero, add_zero]; norm_num

theorem qh_re : (qh W u).re = 1 / 2 := by rw [qh, add_re, re_ofReal_mul, I_re, mul_zero, add_zero]; norm_num

/-- The integral and its neighbour. -/
def K0 (y : ℝ) : ℂ := kk (qa L u) (qg W u) (qh W u) y

def K1 (y : ℝ) : ℂ := kk (qa L u) (qg W u + 1) (qh W u) y

/-- The part that only turns. -/
def spinAt (h : ℝ) : ℂ := (h : ℂ) ^ (((W - L : ℝ) : ℂ) * I) * ((1 - h ^ 2 : ℝ) : ℂ) ^ (-((u : ℂ) * I))

/-- The part that is small at the edge. -/
def Bw (h : ℝ) : ℂ := spinAt W L u h * (h * K0 W L u (h ^ 2))

/-- The part that is not. -/
def Aw (h : ℝ) : ℂ := (2 * star ν)⁻¹ * (spinAt W L u h * (((1 - h ^ 2 : ℝ) + 2 * ((W - L : ℝ) : ℂ) * I - 2 * (h : ℂ) ^ 2 * ((W + u : ℝ) : ℂ) * I) * K0 W L u (h ^ 2) + 2 * (h : ℂ) ^ 2 * (1 - ((L - u : ℝ) : ℂ) * I) * K1 W L u (h ^ 2)))

variable {W L u ν}

theorem spin_norm {h : ℝ} (hh : h ∈ Ioo (0 : ℝ) 1) : ‖spinAt W L u h‖ = 1 := by
  have h1 : 0 < 1 - h ^ 2 := by nlinarith [hh.1, hh.2]
  rw [spinAt, norm_mul, norm_cpow_eq_rpow_re_of_pos hh.1, norm_cpow_eq_rpow_re_of_pos h1, neg_re, re_ofReal_mul, re_ofReal_mul, I_re, mul_zero, mul_zero, neg_zero, Real.rpow_zero, Real.rpow_zero, mul_one]

theorem spin_deriv {h : ℝ} (hh : h ∈ Ioo (0 : ℝ) 1) : HasDerivAt (spinAt W L u) (spinAt W L u h * (((W - L : ℝ) : ℂ) * I * (h : ℂ)⁻¹ + 2 * (u : ℂ) * I * h * ((1 - h ^ 2 : ℝ) : ℂ)⁻¹)) h := by
  have h1 : 0 < 1 - h ^ 2 := by nlinarith [hh.1, hh.2]
  have pw : ∀ (c : ℂ) {f : ℝ → ℝ} {f' : ℝ}, HasDerivAt f f' h → 0 < f h → HasDerivAt (fun t => ((f t : ℝ) : ℂ) ^ c) (((f h : ℝ) : ℂ) ^ c * (c * ((f h : ℝ) : ℂ)⁻¹ * (f' : ℂ))) h := fun c {f f'} hf h0 => by
    have h3 : ((f h : ℝ) : ℂ) ∈ slitPlane := by rw [ofReal_mem_slitPlane]; exact h0
    refine ((hasDerivAt_id ((f h : ℝ) : ℂ)).cpow_const (c := c) h3 |>.comp_of_eq h hf.ofReal_comp rfl).congr_deriv ?_
    simp only [id, mul_one]
    rw [cpow_sub _ _ (ofReal_ne_zero.2 h0.ne'), cpow_one]; ring
  have d1 := pw (((W - L : ℝ) : ℂ) * I) (hasDerivAt_id h) hh.1
  have d2 := pw (-((u : ℂ) * I)) (f := fun h => 1 - h ^ 2) (f' := -(2 * h)) (by simpa using (hasDerivAt_pow 2 h).const_sub 1) h1
  refine (d1.mul d2).congr_deriv ?_
  rw [spinAt]
  simp only [id]
  push_cast; ring

theorem K_deriv {h : ℝ} (hh : h ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt (fun h => K0 W L u (h ^ 2)) (2 * h * (((1 - h ^ 2 : ℝ) : ℂ)⁻¹ * (-(2 * (u : ℂ) * I) * K0 W L u (h ^ 2) + (1 - ((L - u : ℝ) : ℂ) * I) * K1 W L u (h ^ 2)))) h ∧
      HasDerivAt (fun h => K1 W L u (h ^ 2)) (2 * (h : ℂ)⁻¹ * (qg W u * K0 W L u (h ^ 2) - (qa L u + qg W u) * K1 W L u (h ^ 2))) h := by
  have h1 : 0 < 1 - h ^ 2 := by nlinarith [hh.1, hh.2]
  have hy : |h ^ 2| < 1 := by rw [abs_of_nonneg (sq_nonneg h)]; linarith
  have a0 : 0 < (qa L u).re := by rw [qa_re]; norm_num
  have g0 : 0 < (qg W u).re := by rw [qg_re]; norm_num
  have g1 : 0 < (qg W u + 1).re := by rw [add_re, one_re, qg_re]; norm_num
  have h0 : 0 ≤ (qh W u).re := by rw [qh_re]; norm_num
  have hc : (h : ℂ) ≠ 0 := ofReal_ne_zero.2 hh.1.ne'
  have h1c : ((1 - h ^ 2 : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.2 h1.ne'
  have dp : HasDerivAt (fun h : ℝ => h ^ 2) (2 * h) h := by simpa using hasDerivAt_pow 2 h
  have s1 := slope_one a0 g0 h0 hy
  have s2 := slope_two a0 g0 h0 hy
  have e1 : qg W u - qh W u = 2 * (u : ℂ) * I := by rw [qg, qh]; push_cast; ring
  have e2 : qa L u + qg W u - qh W u = 1 - ((L - u : ℝ) : ℂ) * I := by rw [qa, qg, qh]; push_cast; ring
  rw [e1, e2] at s1
  constructor
  · refine (HasDerivAt.scomp (h := fun h : ℝ => h ^ 2) h (kk_deriv a0 g0 h0 hy) dp).congr_deriv ?_
    have : qh W u * kk (qa L u + 1) (qg W u) (qh W u + 1) (h ^ 2) = ((1 - h ^ 2 : ℝ) : ℂ)⁻¹ * (-(2 * (u : ℂ) * I) * K0 W L u (h ^ 2) + (1 - ((L - u : ℝ) : ℂ) * I) * K1 W L u (h ^ 2)) := by
      rw [eq_inv_mul_iff_mul_eq₀ h1c, K0, K1, ← s1]; push_cast; ring
    rw [real_smul, this]; push_cast; ring
  · refine (HasDerivAt.scomp (h := fun h : ℝ => h ^ 2) h (kk_deriv a0 g1 h0 hy) dp).congr_deriv ?_
    have : (h : ℂ) ^ 2 * (qh W u * kk (qa L u + 1) (qg W u + 1) (qh W u + 1) (h ^ 2)) = qg W u * K0 W L u (h ^ 2) - (qa L u + qg W u) * K1 W L u (h ^ 2) := by
      rw [K0, K1, ← s2]; push_cast; ring
    rw [real_smul, ← this]; push_cast; fsr

/-- **It is the electron's wave.** -/
theorem one_warm (hν : ν ≠ 0) (hμ : ν * star ν = (L : ℂ) ^ 2 - (u : ℂ) ^ 2) : Warm W L ν (Aw W L u ν) (Bw W L u) := by
  have sn : star ν ≠ 0 := star_ne_zero.2 hν
  constructor
  · intro h hh
    have h1 : 0 < 1 - h ^ 2 := by nlinarith [hh.1, hh.2]
    have hc : (h : ℂ) ≠ 0 := ofReal_ne_zero.2 hh.1.ne'
    have h1c : ((1 - h ^ 2 : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.2 h1.ne'
    have hid : HasDerivAt (fun h : ℝ => (h : ℂ)) 1 h := (hasDerivAt_id h).ofReal_comp
    have hsq : HasDerivAt (fun h : ℝ => (h : ℂ) ^ 2) (2 * (h : ℂ)) h := by
      have h3 : HasDerivAt (fun h : ℝ => (h : ℂ) ^ 2) _ h := hid.pow 2
      refine h3.congr_deriv ?_
      push_cast; ring
    obtain ⟨k0, k1⟩ := K_deriv (W := W) (L := L) (u := u) hh
    have p0 : HasDerivAt (fun h : ℝ => ((1 - h ^ 2 : ℝ) : ℂ) + 2 * ((W - L : ℝ) : ℂ) * I - 2 * (h : ℂ) ^ 2 * ((W + u : ℝ) : ℂ) * I) (-(2 * (h : ℂ)) - 2 * (2 * (h : ℂ)) * ((W + u : ℝ) : ℂ) * I) h := by
      have h4 : HasDerivAt (fun h : ℝ => ((1 - h ^ 2 : ℝ) : ℂ)) (-(2 * (h : ℂ))) h := by
        have : (fun h : ℝ => ((1 - h ^ 2 : ℝ) : ℂ)) = fun h : ℝ => 1 - (h : ℂ) ^ 2 := funext fun h => by push_cast; rfl
        rw [this]; exact hsq.const_sub 1
      exact (h4.add_const _).sub (((hsq.const_mul 2).mul_const _).mul_const I)
    have p1 : HasDerivAt (fun h : ℝ => 2 * (h : ℂ) ^ 2 * (1 - ((L - u : ℝ) : ℂ) * I)) (2 * (2 * (h : ℂ)) * (1 - ((L - u : ℝ) : ℂ) * I)) h := (hsq.const_mul 2).mul_const _
    have dS := (p0.mul k0).add (p1.mul k1)
    have d : HasDerivAt (Aw W L u ν) _ h := ((spin_deriv (W := W) (L := L) (u := u) hh).mul dS).const_mul (2 * star ν)⁻¹
    refine d.congr_deriv ?_
    have E : (((W - L * (1 + h ^ 2) / (1 - h ^ 2)) / h : ℝ) : ℂ) = (W - L * (1 + (h : ℂ) ^ 2) * ((1 - h ^ 2 : ℝ) : ℂ)⁻¹) * (h : ℂ)⁻¹ := by push_cast; ring
    rw [E, Aw, Bw, qa, qg]
    have q1 : ((1 - h ^ 2 : ℝ) : ℂ) = 1 - (h : ℂ) ^ 2 := by push_cast; rfl
    have h1c' : (1 : ℂ) - (h : ℂ) ^ 2 ≠ 0 := by rw [← q1]; exact h1c
    have hn : star ν * (2 * star ν)⁻¹ = 1 / 2 := by field_simp
    simp only [Pi.add_apply, Pi.mul_apply, div_eq_mul_inv]
    simp only [q1]
    clear d dS p0 p1 k0 k1 E q1 h1c hid hsq
    generalize K0 W L u (h ^ 2) = k
    generalize K1 W L u (h ^ 2) = l
    generalize spinAt W L u h = S
    generalize (2 * star ν)⁻¹ = n at *
    generalize star ν = m at *
    have i2 : I ^ 2 = -1 := I_sq
    have n2 : ν = 2 * n * ((L : ℂ) ^ 2 - (u : ℂ) ^ 2) := by linear_combination (-2 * ν) * hn + (2 * n) * hμ
    rw [n2]
    push_cast
    field_simp
    ring_nf
    simp only [i2, show I ^ 3 = -I by rw [pow_succ, i2]; ring]
    ring
  · intro h hh
    have h1 : 0 < 1 - h ^ 2 := by nlinarith [hh.1, hh.2]
    have hc : (h : ℂ) ≠ 0 := ofReal_ne_zero.2 hh.1.ne'
    have h1c : ((1 - h ^ 2 : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.2 h1.ne'
    have hid : HasDerivAt (fun h : ℝ => (h : ℂ)) 1 h := (hasDerivAt_id h).ofReal_comp
    obtain ⟨k0, -⟩ := K_deriv (W := W) (L := L) (u := u) hh
    have d : HasDerivAt (Bw W L u) _ h := (spin_deriv (W := W) (L := L) (u := u) hh).mul (hid.mul k0)
    refine d.congr_deriv ?_
    have E : (((W - L * (1 + h ^ 2) / (1 - h ^ 2)) / h : ℝ) : ℂ) = (W - L * (1 + (h : ℂ) ^ 2) * ((1 - h ^ 2 : ℝ) : ℂ)⁻¹) * (h : ℂ)⁻¹ := by push_cast; ring
    rw [E, Aw, Bw]
    have q1 : ((1 - h ^ 2 : ℝ) : ℂ) = 1 - (h : ℂ) ^ 2 := by push_cast; rfl
    have hn : star ν * (2 * star ν)⁻¹ = 1 / 2 := by field_simp
    have hn' : 2 * star ν / ((1 - h ^ 2 : ℝ) : ℂ) * ((2 * star ν)⁻¹ * (spinAt W L u h * (((1 - h ^ 2 : ℝ) + 2 * ((W - L : ℝ) : ℂ) * I - 2 * (h : ℂ) ^ 2 * ((W + u : ℝ) : ℂ) * I) * K0 W L u (h ^ 2) + 2 * (h : ℂ) ^ 2 * (1 - ((L - u : ℝ) : ℂ) * I) * K1 W L u (h ^ 2))))
        = ((1 - h ^ 2 : ℝ) : ℂ)⁻¹ * (spinAt W L u h * (((1 - h ^ 2 : ℝ) + 2 * ((W - L : ℝ) : ℂ) * I - 2 * (h : ℂ) ^ 2 * ((W + u : ℝ) : ℂ) * I) * K0 W L u (h ^ 2) + 2 * (h : ℂ) ^ 2 * (1 - ((L - u : ℝ) : ℂ) * I) * K1 W L u (h ^ 2))) := by
      rw [div_eq_mul_inv]; linear_combination (2 * ((1 - h ^ 2 : ℝ) : ℂ)⁻¹ * (spinAt W L u h * (((1 - h ^ 2 : ℝ) + 2 * ((W - L : ℝ) : ℂ) * I - 2 * (h : ℂ) ^ 2 * ((W + u : ℝ) : ℂ) * I) * K0 W L u (h ^ 2) + 2 * (h : ℂ) ^ 2 * (1 - ((L - u : ℝ) : ℂ) * I) * K1 W L u (h ^ 2)))) * hn
    have h1c' : (1 : ℂ) - (h : ℂ) ^ 2 ≠ 0 := by rw [← q1]; exact h1c
    rw [hn']
    simp only [q1, id]
    clear d k0 E hn' q1 h1c hid
    generalize K0 W L u (h ^ 2) = k
    generalize K1 W L u (h ^ 2) = l
    generalize spinAt W L u h = S
    push_cast
    field_simp
    ring

end one

/-! ## 4. At the edge and far out -/

section ends
variable {W L u : ℝ} {ν : ℂ}

theorem in_small {h : ℝ} (hh : h ∈ Ioo (0 : ℝ) 1) : 0 < 1 - h ^ 2 ∧ 1 - h ≤ 1 - h ^ 2 := by constructor <;> nlinarith [hh.1, hh.2]

theorem K_at_edge (W L u : ℝ) : Tendsto (fun h : ℝ => K0 W L u (h ^ 2)) (𝓝[>] 0) (𝓝 (betaIntegral (qa L u) (qg W u))) ∧ ∃ C, Tendsto (fun h : ℝ => K1 W L u (h ^ 2)) (𝓝[>] 0) (𝓝 C) := by
  have a0 : 0 < (qa L u).re := by rw [qa_re]; norm_num
  have g0 : 0 < (qg W u).re := by rw [qg_re]; norm_num
  have g1 : 0 < (qg W u + 1).re := by rw [add_re, one_re, qg_re]; norm_num
  have h0 : 0 ≤ (qh W u).re := by rw [qh_re]; norm_num
  have sq : Tendsto (fun h : ℝ => h ^ 2) (𝓝[>] 0) (𝓝 0) := by
    have : Tendsto (fun h : ℝ => h ^ 2) (𝓝 0) (𝓝 (0 ^ 2)) := (continuous_pow 2).tendsto 0
    rw [zero_pow two_ne_zero] at this
    exact this.mono_left nhdsWithin_le_nhds
  have z : |(0 : ℝ)| < 1 := by rw [abs_zero]; exact one_pos
  constructor
  · rw [← kk_zero (qa L u) (qg W u) (qh W u)]
    exact (kk_deriv a0 g0 h0 z).continuousAt.tendsto.comp sq
  · exact ⟨_, (kk_deriv a0 g1 h0 z).continuousAt.tendsto.comp sq⟩

/-- What flows at the edge. -/
def Fw (W L u : ℝ) (ν : ℂ) : ℝ := ‖(2 * star ν)⁻¹‖ ^ 2 * ‖(1 + 2 * ((W - L : ℝ) : ℂ) * I) * betaIntegral (qa L u) (qg W u)‖ ^ 2

theorem B_edge (W L u : ℝ) : Tendsto (Bw W L u) (𝓝[>] 0) (𝓝 0) := by
  have h1 := (K_at_edge W L u).1
  have hid : Tendsto (fun h : ℝ => (h : ℂ)) (𝓝[>] 0) (𝓝 0) := by
    have : Tendsto (fun h : ℝ => (h : ℂ)) (𝓝 0) (𝓝 ((0 : ℝ) : ℂ)) := continuous_ofReal.tendsto 0
    rw [ofReal_zero] at this
    exact this.mono_left nhdsWithin_le_nhds
  have h2 := hid.mul h1
  rw [zero_mul] at h2
  refine tendsto_zero_iff_norm_tendsto_zero.2 ((tendsto_zero_iff_norm_tendsto_zero.1 h2).congr' ?_)
  filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 from one_pos)] with h hh
  rw [Bw, norm_mul (spinAt W L u h), spin_norm hh, one_mul]

theorem A_edge (W L u : ℝ) (ν : ℂ) : Tendsto (fun h => ‖Aw W L u ν h‖ ^ 2) (𝓝[>] 0) (𝓝 (Fw W L u ν)) := by
  obtain ⟨h1, C, h2⟩ := K_at_edge W L u
  have hp : Tendsto (fun h : ℝ => (((1 - h ^ 2 : ℝ) : ℂ) + 2 * ((W - L : ℝ) : ℂ) * I - 2 * (h : ℂ) ^ 2 * ((W + u : ℝ) : ℂ) * I)) (𝓝[>] 0) (𝓝 (1 + 2 * ((W - L : ℝ) : ℂ) * I)) := by
    have c : Continuous fun h : ℝ => (((1 - h ^ 2 : ℝ) : ℂ) + 2 * ((W - L : ℝ) : ℂ) * I - 2 * (h : ℂ) ^ 2 * ((W + u : ℝ) : ℂ) * I) := by fun_prop
    have := c.tendsto 0
    simp only [ofReal_zero, zero_pow two_ne_zero, sub_zero, ofReal_one, mul_zero, zero_mul] at this
    exact this.mono_left nhdsWithin_le_nhds
  have hr : Tendsto (fun h : ℝ => 2 * (h : ℂ) ^ 2 * (1 - ((L - u : ℝ) : ℂ) * I)) (𝓝[>] 0) (𝓝 0) := by
    have c : Continuous fun h : ℝ => 2 * (h : ℂ) ^ 2 * (1 - ((L - u : ℝ) : ℂ) * I) := by fun_prop
    have := c.tendsto 0
    simp only [ofReal_zero, zero_pow two_ne_zero, mul_zero, zero_mul] at this
    exact this.mono_left nhdsWithin_le_nhds
  have h3 := (hp.mul h1).add (hr.mul h2)
  rw [zero_mul, add_zero] at h3
  refine ((h3.norm.pow 2).const_mul (‖(2 * star ν)⁻¹‖ ^ 2)).congr' ?_
  filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 from one_pos)] with h hh
  rw [Aw, norm_mul (2 * star ν)⁻¹, norm_mul (spinAt W L u h), spin_norm hh, one_mul, mul_pow]

/-- **What flows is known from the edge.** -/
theorem one_kept (hν : ν ≠ 0) (hμ : ν * star ν = (L : ℂ) ^ 2 - (u : ℂ) ^ 2) {h : ℝ} (hh : h ∈ Ioo (0 : ℝ) 1) : ‖Aw W L u ν h‖ ^ 2 - ‖Bw W L u h‖ ^ 2 = Fw W L u ν := by
  have h1 := (A_edge W L u ν).sub ((tendsto_zero_iff_norm_tendsto_zero.1 (B_edge W L u)).pow 2)
  rw [zero_pow two_ne_zero, sub_zero] at h1
  refine tendsto_nhds_unique (tendsto_const_nhds.congr' ?_) h1
  filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 from one_pos)] with y hy
  exact (one_warm hν hμ).kept hh hy

/-- **Far out the part that comes back settles**, and its size is a `B`. -/
theorem out_far (hν : ν ≠ 0) (hμ : ν * star ν = (L : ℂ) ^ 2 - (u : ℂ) ^ 2) :
    Tendsto (fun h => ‖I * ((L + -u : ℝ) : ℂ) * Aw W L u ν h - ν * Bw W L u h‖ ^ 2) (𝓝[<] 1) (𝓝 (‖I * ((L - u : ℝ) : ℂ) * (star ν)⁻¹ * (1 - ((L - u : ℝ) : ℂ) * I) * betaIntegral (qa L u) (2 * (u : ℂ) * I + 1)‖ ^ 2)) := by
  have sn : star ν ≠ 0 := star_ne_zero.2 hν
  have sq : Tendsto (fun h : ℝ => h ^ 2) (𝓝[<] 1) (𝓝[<] 1) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have : Tendsto (fun h : ℝ => h ^ 2) (𝓝 1) (𝓝 (1 ^ 2)) := (continuous_pow 2).tendsto 1
      rw [one_pow] at this
      exact this.mono_left nhdsWithin_le_nhds
    · filter_upwards [Ioo_mem_nhdsLT (show (0 : ℝ) < 1 from one_pos)] with h hh
      have := (in_small hh).1
      show h ^ 2 < 1
      linarith
  have e0 : qg W u - qh W u + 1 = 2 * (u : ℂ) * I + 1 := by rw [qg, qh]; push_cast; ring
  have t1 := (kk_one (A := qa L u) (G := qg W u) (H := qh W u) (qa_re L u) (qg_re W u) (qh_re W u)).comp sq
  rw [e0] at t1
  obtain ⟨C, C0, hC⟩ := kk_slow (A := qa L u) (G := qg W u) (H := qh W u) (qa_re L u) (qg_re W u) (qh_re W u)
  -- what stands before the other integral dies
  set D := ‖ν‖ + ‖I * ((L - u : ℝ) : ℂ) * (star ν)⁻¹ * qg W u‖ with hD
  have t2 : Tendsto (fun h : ℝ => (ν * ((1 - h : ℝ) : ℂ) + I * ((L - u : ℝ) : ℂ) * (star ν)⁻¹ * qg W u * ((1 - h ^ 2 : ℝ) : ℂ)) * K0 W L u (h ^ 2)) (𝓝[<] 1) (𝓝 0) := by
    have l1 : Tendsto (fun h : ℝ => D * C * (1 - h ^ 2) ^ (1 / 2 : ℝ)) (𝓝[<] 1) (𝓝 0) := by
      have c : Continuous fun h : ℝ => D * C * (1 - h ^ 2) ^ (1 / 2 : ℝ) := continuous_const.mul ((continuous_const.sub (continuous_pow 2)).rpow_const fun _ => Or.inr (by norm_num))
      have := c.tendsto 1
      rw [one_pow, sub_self, Real.zero_rpow (by norm_num), mul_zero] at this
      exact this.mono_left nhdsWithin_le_nhds
    refine squeeze_zero_norm' ?_ l1
    filter_upwards [Ioo_mem_nhdsLT (show (0 : ℝ) < 1 from one_pos)] with h hh
    obtain ⟨p0, p1⟩ := in_small hh
    have b1 := hC (h ^ 2) (pow_pos hh.1 2) (by linarith)
    have b2 : ‖ν * ((1 - h : ℝ) : ℂ) + I * ((L - u : ℝ) : ℂ) * (star ν)⁻¹ * qg W u * ((1 - h ^ 2 : ℝ) : ℂ)‖ ≤ D * (1 - h ^ 2) := by
      refine (norm_add_le _ _).trans ?_
      rw [norm_mul ν, norm_mul (I * ((L - u : ℝ) : ℂ) * (star ν)⁻¹ * qg W u), norm_real, norm_real, Real.norm_of_nonneg p0.le, Real.norm_of_nonneg (by linarith [hh.2] : 0 ≤ 1 - h), hD, add_mul]
      have := mul_le_mul_of_nonneg_left p1 (norm_nonneg ν)
      linarith
    rw [norm_mul]
    have D0 : 0 ≤ D := by positivity
    calc _ ≤ D * (1 - h ^ 2) * (C * (1 - h ^ 2) ^ (-(1 / 2) : ℝ)) := mul_le_mul b2 b1 (norm_nonneg _) (by positivity)
      _ = D * C * ((1 - h ^ 2) * (1 - h ^ 2) ^ (-(1 / 2) : ℝ)) := by ring
      _ = D * C * (1 - h ^ 2) ^ (1 / 2 : ℝ) := by
        congr 1
        nth_rewrite 1 [← Real.rpow_one (1 - h ^ 2)]
        rw [← Real.rpow_add p0]; norm_num
  have c1 : Tendsto (fun h : ℝ => I * ((L - u : ℝ) : ℂ) * (star ν)⁻¹ * (1 - ((L - u : ℝ) : ℂ) * I) * (h : ℂ) ^ 2) (𝓝[<] 1) (𝓝 (I * ((L - u : ℝ) : ℂ) * (star ν)⁻¹ * (1 - ((L - u : ℝ) : ℂ) * I))) := by
    have c : Continuous fun h : ℝ => I * ((L - u : ℝ) : ℂ) * (star ν)⁻¹ * (1 - ((L - u : ℝ) : ℂ) * I) * (h : ℂ) ^ 2 := by fun_prop
    have := c.tendsto 1
    rw [ofReal_one, one_pow, mul_one] at this
    exact this.mono_left nhdsWithin_le_nhds
  have t3 := (t2.add (c1.mul t1)).norm.pow 2
  rw [zero_add] at t3
  refine t3.congr' ?_
  filter_upwards [Ioo_mem_nhdsLT (show (0 : ℝ) < 1 from one_pos)] with h hh
  have e : I * ((L + -u : ℝ) : ℂ) * Aw W L u ν h - ν * Bw W L u h = spinAt W L u h * ((ν * ((1 - h : ℝ) : ℂ) + I * ((L - u : ℝ) : ℂ) * (star ν)⁻¹ * qg W u * ((1 - h ^ 2 : ℝ) : ℂ)) * K0 W L u (h ^ 2) + I * ((L - u : ℝ) : ℂ) * (star ν)⁻¹ * (1 - ((L - u : ℝ) : ℂ) * I) * (h : ℂ) ^ 2 * K1 W L u (h ^ 2)) := by
    have n2 : ν = (star ν)⁻¹ * ((L : ℂ) ^ 2 - (u : ℂ) ^ 2) := by rw [← hμ]; field_simp
    have n3 : (2 * star ν)⁻¹ = (star ν)⁻¹ / 2 := by field_simp
    rw [Aw, Bw, n3, qg]
    generalize (star ν)⁻¹ = n at *
    rw [n2]
    push_cast
    linear_combination (spinAt W L u h * K0 W L u (h ^ 2) * n * ((L : ℂ) - u) * ((W : ℂ) - L - (h : ℂ) ^ 2 * (W + u) - (W + u) * (1 - (h : ℂ) ^ 2))) * I_sq
  rw [e, norm_mul (spinAt W L u h), spin_norm hh, one_mul]; rfl

/-! ## 5. The sizes -/

theorem half_gamma (x : ℝ) : ‖Gamma (1 / 2 + (x : ℂ) * I)‖ ^ 2 = Real.pi / Real.cosh (Real.pi * x) := OneWave.gamma_half x

/-- **What flows, by hyperbolic functions.** -/
theorem Fw_eq (W L u : ℝ) (hν : ν ≠ 0) : Fw W L u ν = ‖(star ν)⁻¹‖ ^ 2 * ‖Gamma (qa L u)‖ ^ 2 * (Real.cosh (Real.pi * (W - L)) / Real.cosh (Real.pi * (W + u))) := by
  have a0 : 0 < (qa L u).re := by rw [qa_re]; norm_num
  have g0 : 0 < (qg W u).re := by rw [qg_re]; norm_num
  have c1 := Real.cosh_pos (Real.pi * (W - L))
  have c2 := Real.cosh_pos (Real.pi * (W + u))
  set z : ℂ := 1 / 2 + ((W - L : ℝ) : ℂ) * I with hz
  have zr : z.re = 1 / 2 := by rw [hz, add_re, re_ofReal_mul, I_re, mul_zero, add_zero]; norm_num
  have z0 : z ≠ 0 := fun h => by rw [h, zero_re] at zr; norm_num at zr
  have e1 : qa L u + qg W u = z + 1 := by rw [qa, qg, hz]; push_cast; ring
  have gz : Gamma z ≠ 0 := Gamma_ne_zero_of_re_pos (by rw [zr]; norm_num)
  have e2 : (1 + 2 * ((W - L : ℝ) : ℂ) * I) * betaIntegral (qa L u) (qg W u) = 2 * (Gamma (qa L u) * Gamma (qg W u) / Gamma z) := by
    rw [betaIntegral_eq_Gamma_mul_div _ _ a0 g0, e1, Gamma_add_one z z0, show (1 + 2 * ((W - L : ℝ) : ℂ) * I) = 2 * z by rw [hz]; ring]
    field_simp
  have n1 : ‖Gamma (qg W u)‖ ^ 2 = Real.pi / Real.cosh (Real.pi * (W + u)) := half_gamma (W + u)
  have n2 : ‖Gamma z‖ ^ 2 = Real.pi / Real.cosh (Real.pi * (W - L)) := half_gamma (W - L)
  rw [Fw, e2, mul_inv, norm_mul, norm_mul, norm_div, norm_mul, mul_pow, mul_pow, div_pow, mul_pow, n1, n2, norm_inv, Complex.norm_two]
  have := Real.pi_pos.ne'
  field_simp

/-- **And what comes back.** -/
theorem out_eq (hu : 0 < u) (huL : u < L) (ν : ℂ) : ‖I * ((L - u : ℝ) : ℂ) * (star ν)⁻¹ * (1 - ((L - u : ℝ) : ℂ) * I) * betaIntegral (qa L u) (2 * (u : ℂ) * I + 1)‖ ^ 2 / (2 * u * (L + -u)) = ‖(star ν)⁻¹‖ ^ 2 * ‖Gamma (qa L u)‖ ^ 2 * (Real.sinh (Real.pi * (L - u)) / Real.sinh (2 * (Real.pi * u))) := by
  have a0 : 0 < (qa L u).re := by rw [qa_re]; norm_num
  have v0 : 0 < L - u := by linarith
  have b0 : 0 < (2 * (u : ℂ) * I + 1).re := by
    rw [show 2 * (u : ℂ) * I + 1 = ((2 * u : ℝ) : ℂ) * I + 1 by push_cast; ring, add_re, one_re, re_ofReal_mul, I_re, mul_zero, zero_add]; norm_num
  set z : ℂ := 1 - ((L - u : ℝ) : ℂ) * I with hz
  have zr : z.re = 1 := by rw [hz, sub_re, one_re, re_ofReal_mul, I_re, mul_zero, sub_zero]
  have z0 : z ≠ 0 := fun h => by rw [h, zero_re] at zr; norm_num at zr
  have gz : Gamma z ≠ 0 := Gamma_ne_zero_of_re_pos (by rw [zr]; norm_num)
  have e1 : qa L u + (2 * (u : ℂ) * I + 1) = z + 1 := by rw [qa, hz]; push_cast; ring
  have e2 : z * betaIntegral (qa L u) (2 * (u : ℂ) * I + 1) = Gamma (qa L u) * Gamma (2 * (u : ℂ) * I + 1) / Gamma z := by
    rw [betaIntegral_eq_Gamma_mul_div _ _ a0 b0, e1, Gamma_add_one z z0]; field_simp
  have n1 : ‖Gamma (2 * (u : ℂ) * I + 1)‖ ^ 2 = Real.pi * (2 * u) / Real.sinh (Real.pi * (2 * u)) := by
    rw [← gammaSq_eq (by linarith : 0 < 2 * u), gammaSq]; congr 3; push_cast; ring
  have n2 : ‖Gamma z‖ ^ 2 = Real.pi * (L - u) / Real.sinh (Real.pi * (L - u)) := by
    rw [← gammaSq_eq v0, ← gammaSq_neg, gammaSq, hz]; congr 3; push_cast; ring
  have s1 : 0 < Real.sinh (Real.pi * (2 * u)) := Real.sinh_pos_iff.2 (by have := Real.pi_pos; positivity)
  have s2 : 0 < Real.sinh (Real.pi * (L - u)) := Real.sinh_pos_iff.2 (mul_pos Real.pi_pos v0)
  rw [mul_assoc, e2, norm_mul, norm_mul, norm_mul, norm_I, one_mul, norm_div, norm_mul, norm_real, Real.norm_of_nonneg v0.le, mul_pow, mul_pow, div_pow, mul_pow, n1, n2, show 2 * (Real.pi * u) = Real.pi * (2 * u) by ring, show L + -u = L - u by ring]
  have := Real.pi_pos.ne'
  have := hu.ne'
  have := v0.ne'
  field_simp

end ends

/-! ## 6. Every wave that only falls in -/

/-- **How much of a wave goes through the edge of a warm hole.** -/
def through (W L u : ℝ) : ℝ := Real.cosh (Real.pi * (W - L)) * Real.sinh (2 * (Real.pi * u)) / (Real.cosh (Real.pi * (W - u)) * Real.sinh (Real.pi * (L + u)))

section far
variable {W L u : ℝ} {ν : ℂ} {a b : ℝ → ℂ}

/-- The identity of the hyperbolic functions behind it. -/
theorem hyper (W L u : ℝ) : Real.sinh (Real.pi * (L + u)) * Real.cosh (Real.pi * (W - u)) - Real.sinh (Real.pi * (L - u)) * Real.cosh (Real.pi * (W + u)) = Real.cosh (Real.pi * (W - L)) * Real.sinh (2 * (Real.pi * u)) := by
  rw [show 2 * (Real.pi * u) = Real.pi * u + Real.pi * u by ring]
  simp only [mul_add, mul_sub, Real.sinh_add, Real.sinh_sub, Real.cosh_add, Real.cosh_sub]
  have h1 := Real.cosh_sq (Real.pi * u)
  have h2 := Real.cosh_sq (Real.pi * L)
  have h3 := Real.cosh_sq (Real.pi * W)
  ring

theorem through_mem (hu : 0 < u) (huL : u < L) (W : ℝ) : 0 < through W L u ∧ through W L u < 1 := by
  have p := Real.pi_pos
  have c1 := Real.cosh_pos (Real.pi * (W - L))
  have c2 := Real.cosh_pos (Real.pi * (W - u))
  have c3 := Real.cosh_pos (Real.pi * (W + u))
  have s1 : 0 < Real.sinh (2 * (Real.pi * u)) := Real.sinh_pos_iff.2 (by positivity)
  have s2 : 0 < Real.sinh (Real.pi * (L + u)) := Real.sinh_pos_iff.2 (mul_pos p (by linarith))
  have s3 : 0 < Real.sinh (Real.pi * (L - u)) := Real.sinh_pos_iff.2 (mul_pos p (by linarith))
  refine ⟨by unfold through; positivity, ?_⟩
  rw [through, div_lt_one (by positivity), ← hyper W L u]
  have := mul_pos s3 c3
  linarith

/-- The two sizes, for a wave of which one falls in. -/
theorem sizes (hu : 0 < u) (huL : u < L) (W : ℝ) : 1 + Real.sinh (Real.pi * (L - u)) * Real.cosh (Real.pi * (W + u)) / (Real.sinh (2 * (Real.pi * u)) * Real.cosh (Real.pi * (W - L))) = (through W L u)⁻¹ ∧
    Real.sinh (Real.pi * (L - u)) * Real.cosh (Real.pi * (W + u)) / (Real.sinh (2 * (Real.pi * u)) * Real.cosh (Real.pi * (W - L))) = (1 - through W L u) * (through W L u)⁻¹ := by
  have p := Real.pi_pos
  have c1 := (Real.cosh_pos (Real.pi * (W - L))).ne'
  have c2 := (Real.cosh_pos (Real.pi * (W - u))).ne'
  have s1 : Real.sinh (2 * (Real.pi * u)) ≠ 0 := (Real.sinh_pos_iff.2 (by positivity)).ne'
  have s2 : Real.sinh (Real.pi * (L + u)) ≠ 0 := (Real.sinh_pos_iff.2 (mul_pos p (by linarith))).ne'
  have t0 := (through_mem hu huL W).1.ne'
  have e1 : 1 + Real.sinh (Real.pi * (L - u)) * Real.cosh (Real.pi * (W + u)) / (Real.sinh (2 * (Real.pi * u)) * Real.cosh (Real.pi * (W - L))) = (through W L u)⁻¹ := by
    have h := hyper W L u
    rw [through, inv_div, eq_div_iff (by positivity), add_mul, one_mul, div_mul_eq_mul_div, mul_comm (Real.cosh (Real.pi * (W - L))), mul_div_cancel_right₀ _ (mul_ne_zero s1 c1)]
    linear_combination -h
  refine ⟨e1, ?_⟩
  rw [sub_mul, one_mul, mul_inv_cancel₀ t0, ← e1]; ring

/-- **The two sizes far out of every wave that only falls in at the edge of a warm hole.** -/
theorem warm_far (hu : 0 < u) (huL : u < L) (hν : ‖ν‖ ^ 2 = L ^ 2 - u ^ 2) (h : Warm W L ν a b) (falls : Tendsto b (𝓝[>] 0) (𝓝 0)) {y : ℝ} (hy : y ∈ Ioo (0 : ℝ) 1) :
    Tendsto (goes L u ν u a b) (𝓝[<] 1) (𝓝 ((‖a y‖ ^ 2 - ‖b y‖ ^ 2) * (through W L u)⁻¹)) ∧ Tendsto (goes L u ν (-u) a b) (𝓝[<] 1) (𝓝 ((‖a y‖ ^ 2 - ‖b y‖ ^ 2) * ((1 - through W L u) * (through W L u)⁻¹))) ∧ ((∃ x ∈ Ioo (0 : ℝ) 1, a x ≠ 0 ∨ b x ≠ 0) → 0 < ‖a y‖ ^ 2 - ‖b y‖ ^ 2) := by
  have hμ := nu_sq hν
  have hn := nu_ne hu huL hν
  have H := one_warm (W := W) hn hμ
  have E0 := B_edge W L u
  set F := ‖a y‖ ^ 2 - ‖b y‖ ^ 2 with hF
  set F0 := Fw W L u ν with hF0
  have near : ∀ᶠ x in 𝓝[>] (0 : ℝ), x ∈ Ioo (0 : ℝ) 1 := Ioo_mem_nhdsGT one_pos
  have near1 : ∀ᶠ x in 𝓝[<] (1 : ℝ), x ∈ Ioo (0 : ℝ) 1 := Ioo_mem_nhdsLT one_pos
  have g0 : 0 < ‖(star ν)⁻¹‖ ^ 2 * ‖Gamma (qa L u)‖ ^ 2 := by
    have := norm_pos_iff.2 (Gamma_ne_zero_of_re_pos (show 0 < (qa L u).re by rw [qa_re]; norm_num))
    have := norm_pos_iff.2 (inv_ne_zero (star_ne_zero.2 hn))
    positivity
  have F00 : 0 < F0 := by
    rw [hF0, Fw_eq W L u hn]
    exact mul_pos g0 (div_pos (Real.cosh_pos _) (Real.cosh_pos _))
  have fl : ∀ {x : ℝ}, x ∈ Ioo (0 : ℝ) 1 → ‖Aw W L u ν x‖ ^ 2 - ‖Bw W L u x‖ ^ 2 = F0 := fun hx => one_kept hn hμ hx
  have nz : ∀ {x : ℝ}, x ∈ Ioo (0 : ℝ) 1 → Aw W L u ν x ≠ 0 := fun {x} hx h0 => by
    have h1 := fl hx
    rw [h0, norm_zero] at h1
    have := sq_nonneg ‖Bw W L u x‖
    nlinarith
  have bd : ∀ {p q : ℝ → ℂ} {K : ℝ}, Tendsto q (𝓝[>] 0) (𝓝 0) → (∀ x ∈ Ioo (0 : ℝ) 1, ‖p x‖ ^ 2 - ‖q x‖ ^ 2 = K) → ∀ᶠ x in 𝓝[>] (0 : ℝ), ‖p x‖ ≤ |K| + 1 := fun {p q K} hq hk => by
    filter_upwards [near, (tendsto_zero_iff_norm_tendsto_zero.1 hq).eventually (gt_mem_nhds zero_lt_one)] with x hx h1
    have h2 := hk x hx
    have h3 := le_abs_self K
    have h4 := abs_nonneg K
    have h5 := norm_nonneg (q x)
    by_contra hc
    push Not at hc
    nlinarith
  have zero : ∀ x ∈ Ioo (0 : ℝ) 1, a x * Bw W L u x - b x * Aw W L u ν x = 0 := by
    have sm : ∀ {p q : ℝ → ℂ} {K : ℝ}, (∀ᶠ x in 𝓝[>] (0 : ℝ), ‖p x‖ ≤ K) → Tendsto q (𝓝[>] 0) (𝓝 0) → Tendsto (fun x => p x * q x) (𝓝[>] 0) (𝓝 0) := fun {p q K} hp hq => by
      have := (tendsto_zero_iff_norm_tendsto_zero.1 hq).const_mul K
      rw [mul_zero] at this
      refine squeeze_zero_norm' ?_ this
      filter_upwards [hp] with x hx
      rw [norm_mul]; exact mul_le_mul_of_nonneg_right hx (norm_nonneg _)
    have l1 := (sm (bd falls fun x hx => h.kept hx hy) E0).sub (sm (bd E0 fun x hx => fl hx) falls)
    rw [sub_zero] at l1
    intro x hx
    refine tendsto_nhds_unique (tendsto_const_nhds.congr' ?_) l1
    filter_upwards [near] with z hz
    rw [h.cross H hx hz]; ring
  have mult : ∀ x ∈ Ioo (0 : ℝ) 1, a x = a x / Aw W L u ν x * Aw W L u ν x ∧ b x = a x / Aw W L u ν x * Bw W L u x := fun x hx => by
    have n0 := nz hx
    refine ⟨(div_mul_cancel₀ _ n0).symm, ?_⟩
    rw [div_mul_eq_mul_div, eq_div_iff n0]; linear_combination -zero x hx
  have size : ∀ x ∈ Ioo (0 : ℝ) 1, ‖a x / Aw W L u ν x‖ ^ 2 = F / F0 := fun x hx => by
    obtain ⟨m1, m2⟩ := mult x hx
    have h1 : ‖a x‖ ^ 2 - ‖b x‖ ^ 2 = F := h.kept hx hy
    generalize a x / Aw W L u ν x = k at *
    rw [m1, m2, norm_mul, norm_mul, mul_pow, mul_pow, ← mul_sub, fl hx] at h1
    rw [eq_div_iff F00.ne', h1]
  have t2 : Tendsto (goes L u ν (-u) a b) (𝓝[<] 1) (𝓝 (F * ((1 - through W L u) * (through W L u)⁻¹))) := by
    have h1 := ((out_far (W := W) hn hμ).div_const (2 * u * (L + -u))).const_mul (F / F0)
    rw [out_eq hu huL ν] at h1
    have e : F / F0 * (‖(star ν)⁻¹‖ ^ 2 * ‖Gamma (qa L u)‖ ^ 2 * (Real.sinh (Real.pi * (L - u)) / Real.sinh (2 * (Real.pi * u)))) = F * ((1 - through W L u) * (through W L u)⁻¹) := by
      rw [← (sizes hu huL W).2, hF0, Fw_eq W L u hn]
      have := g0.ne'
      generalize ‖(star ν)⁻¹‖ ^ 2 * ‖Gamma (qa L u)‖ ^ 2 = g at *
      have c1 := (Real.cosh_pos (Real.pi * (W - L))).ne'
      have c2 := (Real.cosh_pos (Real.pi * (W + u))).ne'
      have s1 : Real.sinh (2 * (Real.pi * u)) ≠ 0 := (Real.sinh_pos_iff.2 (by have := Real.pi_pos; positivity)).ne'
      field_simp
    rw [e] at h1
    refine h1.congr' ?_
    filter_upwards [near1] with x hx
    obtain ⟨m1, m2⟩ := mult x hx
    rw [goes, ← size x hx]
    generalize a x / Aw W L u ν x = k at *
    rw [m1, m2, show I * ((L + -u : ℝ) : ℂ) * (k * Aw W L u ν x) - ν * (k * Bw W L u x) = k * (I * ((L + -u : ℝ) : ℂ) * Aw W L u ν x - ν * Bw W L u x) by ring, norm_mul, mul_pow, mul_div_assoc]
  refine ⟨?_, t2, fun ⟨x, hx, hne⟩ => ?_⟩
  · have h1 := t2.const_add F
    have t0 := (through_mem hu huL W).1.ne'
    rw [show F + F * ((1 - through W L u) * (through W L u)⁻¹) = F * (through W L u)⁻¹ by field_simp; ring] at h1
    refine h1.congr' ?_
    filter_upwards [near1] with x hx
    have h2 := two_split (a := a) (b := b) hu huL hν x
    rw [h.kept hx hy] at h2
    linarith
  · have h1 := size x hx
    have h2 : a x ≠ 0 := by
      intro h0
      rcases hne with h3 | h3
      · exact h3 h0
      · exact h3 (by rw [(mult x hx).2, h0, zero_div, zero_mul])
    have h3 : 0 < ‖a x / Aw W L u ν x‖ ^ 2 := pow_pos (norm_pos_iff.2 (div_ne_zero h2 (nz hx))) 2
    rw [h1] at h3
    exact (div_pos_iff_of_pos_right F00).1 h3

/-- **Of every wave that only falls in at the edge of a warm hole, `1 − Γ` of what was sent comes back.** -/
theorem comes_back_warm (hu : 0 < u) (huL : u < L) (hν : ‖ν‖ ^ 2 = L ^ 2 - u ^ 2) (h : Warm W L ν a b) (falls : Tendsto b (𝓝[>] 0) (𝓝 0)) (some : ∃ x ∈ Ioo (0 : ℝ) 1, a x ≠ 0 ∨ b x ≠ 0) :
    ∃ sent : ℝ, 0 < sent ∧ Tendsto (goes L u ν u a b) (𝓝[<] 1) (𝓝 sent) ∧ Tendsto (goes L u ν (-u) a b) (𝓝[<] 1) (𝓝 ((1 - through W L u) * sent)) := by
  obtain ⟨t1, t2, t3⟩ := warm_far hu huL hν h falls (y := 1 / 2) ⟨by norm_num, by norm_num⟩
  refine ⟨_, mul_pos (t3 some) (inv_pos.2 (through_mem hu huL W).1), t1, ?_⟩
  rw [mul_left_comm] at t2
  exact t2

/-- **There are such waves.** -/
theorem warm_exist (hu : 0 < u) (huL : u < L) (hν : ‖ν‖ ^ 2 = L ^ 2 - u ^ 2) (W : ℝ) : ∃ a b : ℝ → ℂ, Warm W L ν a b ∧ Tendsto b (𝓝[>] 0) (𝓝 0) ∧ ∃ x ∈ Ioo (0 : ℝ) 1, a x ≠ 0 ∨ b x ≠ 0 := by
  have hμ := nu_sq hν
  have hn := nu_ne hu huL hν
  have hh : (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  refine ⟨_, _, one_warm hn hμ, B_edge W L u, 1 / 2, hh, Or.inl fun h0 => ?_⟩
  have h1 := one_kept (W := W) hn hμ hh
  rw [h0, norm_zero, Fw_eq W L u hn] at h1
  have := norm_pos_iff.2 (Gamma_ne_zero_of_re_pos (show 0 < (qa L u).re by rw [qa_re]; norm_num))
  have := norm_pos_iff.2 (inv_ne_zero (star_ne_zero.2 hn))
  have h2 : 0 < ‖(star ν)⁻¹‖ ^ 2 * ‖Gamma (qa L u)‖ ^ 2 * (Real.cosh (Real.pi * (W - L)) / Real.cosh (Real.pi * (W + u))) := mul_pos (by positivity) (div_pos (Real.cosh_pos _) (Real.cosh_pos _))
  have := sq_nonneg ‖Bw W L u (1 / 2)‖
  nlinarith

end far

end RH.ShrinkingPair.WarmWave

end

#print axioms RH.ShrinkingPair.WarmWave.kk_deriv
#print axioms RH.ShrinkingPair.WarmWave.slope_one
#print axioms RH.ShrinkingPair.WarmWave.slope_two
#print axioms RH.ShrinkingPair.WarmWave.kk_one
#print axioms RH.ShrinkingPair.WarmWave.Warm.kept
#print axioms RH.ShrinkingPair.WarmWave.one_warm
#print axioms RH.ShrinkingPair.WarmWave.out_far
#print axioms RH.ShrinkingPair.WarmWave.Fw_eq
#print axioms RH.ShrinkingPair.WarmWave.out_eq
#print axioms RH.ShrinkingPair.WarmWave.through_mem
#print axioms RH.ShrinkingPair.WarmWave.warm_far
#print axioms RH.ShrinkingPair.WarmWave.comes_back_warm
#print axioms RH.ShrinkingPair.WarmWave.warm_exist
