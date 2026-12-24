import Vendor.Whole.Dec24.GravityLaw.BianchiNine.Slow

/-!
# Which solutions stay in a cusp

A solution whose direction `−b/|S|` tends to a corner of the triangle of directions has two equal scale factors:

* `Flow.scale_le`: `bᵢ ≤ ε |S|` toward the singularity, for every `ε > 0`.
* `Flow.cusp_equal`: if `(b₀ + b₁)/S → 0`, then `b₀ = b₁` and `b₀' = b₁'` at some time. There the sum of the two velocities is
  smaller than every constant and `½ (b₀' − b₁')² + ½ (e^(2b₀) − e^(2b₁))²` tends to `0` by the constraint, while its logarithm has a
  bounded variation.
* `equal_everywhere`: two scale factors that agree with their velocities at one time agree at all times.
* `Flow.off_cusp`: if no two scale factors agree, the direction returns, at times tending to the singularity, to a compact part of the
  inside of the cone.

On the proof path: it gives the approach to the singularity limits inside the cone, where the billiard is one of the half-plane.
-/

set_option autoImplicit false

noncomputable section

namespace RH.GravityLaw.BianchiNine

open RH.GravityLaw
open RH.GravityLaw.DeWittWave (dewitt dewitt_eq)
open Real (exp log)
open Filter Set
open scoped BigOperators Topology

/-! ## 1. Two scale factors -/

/-- `½ (v₀ − v₁)² + ½ (e^(2b₀) − e^(2b₁))²`. -/
def gapE (b v : Fin 3 → ℝ → ℝ) (t : ℝ) : ℝ :=
  1 / 2 * (v 0 t - v 1 t) ^ 2 + 1 / 2 * (exp (2 * b 0 t) - exp (2 * b 1 t)) ^ 2

theorem gapE_nonneg (b v : Fin 3 → ℝ → ℝ) (t : ℝ) : 0 ≤ gapE b v t := by unfold gapE; positivity

theorem gapE_eq_zero {b v : Fin 3 → ℝ → ℝ} {t : ℝ} (h : gapE b v t = 0) : b 0 t = b 1 t ∧ v 0 t = v 1 t := by
  unfold gapE at h
  have h1 := sq_nonneg (v 0 t - v 1 t)
  have h2 := sq_nonneg (exp (2 * b 0 t) - exp (2 * b 1 t))
  have h3 : v 0 t - v 1 t = 0 := pow_eq_zero_iff two_ne_zero |>.1 (by linarith)
  have h4 : exp (2 * b 0 t) - exp (2 * b 1 t) = 0 := pow_eq_zero_iff two_ne_zero |>.1 (by linarith)
  have h5 := Real.exp_injective (sub_eq_zero.1 h4)
  exact ⟨by linarith, by linarith⟩

/-- The derivative of `gapE`. -/
theorem hasDerivAt_gapE {b v : Fin 3 → ℝ → ℝ} {t : ℝ} (d1 : ∀ i, HasDerivAt (b i) (v i t) t)
    (d2 : ∀ i, HasDerivAt (v i) (wallForce (fun k => b k t) i) t) :
    ∃ d, HasDerivAt (gapE b v) d t ∧ |d| ≤ (exp (2 * b 2 t) + 2 * |v 0 t + v 1 t|) * gapE b v t := by
  have e := fun i => ((d1 i).const_mul 2).exp
  refine ⟨_, ((((d2 0).fun_sub (d2 1)).fun_pow 2).const_mul (1 / 2)).fun_add
    ((((e 0).fun_sub (e 1)).fun_pow 2).const_mul (1 / 2)), ?_⟩
  rw [wallForce_zero, wallForce_one, gapE]
  generalize exp (2 * b 0 t) = x
  generalize exp (2 * b 1 t) = y
  have hz := Real.exp_pos (2 * b 2 t)
  generalize exp (2 * b 2 t) = z at hz ⊢
  generalize v 0 t = p
  generalize v 1 t = q
  have e1 : 1 / 2 * (((2 : ℕ) : ℝ) * (p - q) ^ (2 - 1) * (1 / 2 * ((y - z) ^ 2 - x ^ 2) - 1 / 2 * ((z - x) ^ 2 - y ^ 2))) +
      1 / 2 * (((2 : ℕ) : ℝ) * (x - y) ^ (2 - 1) * (x * (2 * p) - y * (2 * q))) =
      z * ((p - q) * (x - y)) + (p + q) * (x - y) ^ 2 := by push_cast; ring
  rw [e1]
  refine (abs_add_le _ _).trans ?_
  have h1 : |(p - q) * (x - y)| ≤ 1 / 2 * (p - q) ^ 2 + 1 / 2 * (x - y) ^ 2 := by
    rw [abs_le]
    constructor <;> nlinarith [sq_nonneg (p - q + (x - y)), sq_nonneg (p - q - (x - y))]
  rw [abs_mul, abs_mul (p + q), abs_of_pos hz, abs_of_nonneg (sq_nonneg (x - y))]
  have h2 := mul_le_mul_of_nonneg_left h1 hz.le
  have h3 := mul_nonneg (abs_nonneg (p + q)) (sq_nonneg (p - q))
  linarith

/-- **Two scale factors that agree with their velocities at one time agree at all times.** -/
theorem equal_everywhere {b v : Fin 3 → ℝ → ℝ} {t₀ t₁ : ℝ} (ht₁ : t₁ < t₀) (d1 : ∀ t < t₀, ∀ i, HasDerivAt (b i) (v i t) t)
    (d2 : ∀ t < t₀, ∀ i, HasDerivAt (v i) (wallForce (fun k => b k t) i) t) (h0 : gapE b v t₁ = 0) :
    ∀ t < t₀, b 0 t = b 1 t := by
  have hd := fun t (ht : t < t₀) => hasDerivAt_gapE (d1 t ht) (d2 t ht)
  choose! H' hH hH' using hd
  have hcont : ContinuousOn (fun t => exp (2 * b 2 t) + 2 * |v 0 t + v 1 t|) (Iio t₀) := fun t ht =>
    ((((d1 t ht 2).continuousAt.const_mul 2).rexp).add
      ((((d2 t ht 0).continuousAt.add (d2 t ht 1).continuousAt).abs).const_mul 2)).continuousWithinAt
  intro t ht
  refine (gapE_eq_zero (v := v) (le_antisymm ?_ (gapE_nonneg b v t))).1
  rcases le_total t t₁ with hle | hle
  · obtain ⟨M, hM⟩ := (isCompact_Icc (a := t) (b := t₁)).exists_bound_of_continuousOn
      (hcont.mono fun x hx => hx.2.trans_lt ht₁)
    have h1 := mvt_ge (f := fun r => gapE b v r * exp (M * r)) (f' := fun r => H' r * exp (M * r) + gapE b v r * (exp (M * r) * M))
      (C := 0) (fun x hx => (hH x (hx.2.trans_lt ht₁)).fun_mul (by
        simpa using ((hasDerivAt_id' x).const_mul M).exp)) (fun x hx => by
        have a1 := (abs_le.1 (hH' x (hx.2.trans_lt ht₁))).1
        have a2 := mul_le_mul_of_nonneg_right ((le_abs_self _).trans (hM x hx)) (gapE_nonneg b v x)
        have a3 : 0 ≤ H' x + M * gapE b v x := by linarith
        have := mul_nonneg a3 (Real.exp_pos (M * x)).le
        linarith) (left_mem_Icc.2 hle) (right_mem_Icc.2 hle) hle
    beta_reduce at h1
    rw [h0, zero_mul, zero_mul] at h1
    exact nonpos_of_mul_nonpos_left (by linarith) (Real.exp_pos (M * t))
  · obtain ⟨M, hM⟩ := (isCompact_Icc (a := t₁) (b := t)).exists_bound_of_continuousOn
      (hcont.mono fun x hx => hx.2.trans_lt ht)
    have h1 := mvt_le (f := fun r => gapE b v r * exp (-M * r))
      (f' := fun r => H' r * exp (-M * r) + gapE b v r * (exp (-M * r) * -M))
      (C := 0) (fun x hx => (hH x (hx.2.trans_lt ht)).fun_mul (by
        simpa using ((hasDerivAt_id' x).const_mul (-M)).exp)) (fun x hx => by
        have a1 := (abs_le.1 (hH' x (hx.2.trans_lt ht))).2
        have a2 := mul_le_mul_of_nonneg_right ((le_abs_self _).trans (hM x hx)) (gapE_nonneg b v x)
        have a3 : 0 ≤ M * gapE b v x - H' x := by linarith
        have := mul_nonneg a3 (Real.exp_pos (-M * x)).le
        linarith) (left_mem_Icc.2 hle) (right_mem_Icc.2 hle) hle
    beta_reduce at h1
    rw [h0, zero_mul, zero_mul] at h1
    exact nonpos_of_mul_nonpos_left (by linarith) (Real.exp_pos (-M * t))

section

variable {b v : Fin 3 → ℝ → ℝ} {t₀ : ℝ} (h : Flow b v t₀)

include h

theorem Flow.vol_tendsto : Tendsto (fun T => -sumB b T) atBot atTop := tendsto_neg_atBot_atTop.comp h.sumB_tendsto

/-- **No scale factor grows at a positive rate**: `bᵢ ≤ ε |S|`. -/
theorem Flow.scale_le {ε : ℝ} (hε : 0 < ε) : ∀ᶠ t in atBot, ∀ i, b i t ≤ ε * -sumB b t := by
  obtain ⟨C, hC⟩ := h.scale_bound (sub_one_lt t₀) (ε := ε / 2) (by positivity)
  filter_upwards [eventually_le_atBot (t₀ - 1), h.log_expan_small (half_pos hε), h.vol_tendsto.eventually_gt_atTop 0,
    h.vol_tendsto.eventually_gt_atTop (C / ε)] with t ht h1 h2 h3 i
  have h4 := hC t ht i
  have h5 : |sumB b t| = -sumB b t := abs_of_neg (by linarith)
  rw [h5] at h4
  have h6 : C < -sumB b t * ε := by rwa [div_lt_iff₀ hε] at h3
  linarith [(abs_le.1 h1).2]

/-- A sum of scale factors that is small compared with `S` has no drift. -/
theorem Flow.no_drift {a A : ℝ → ℝ} {t₁ c : ℝ} (ht₁ : t₁ < t₀) (ha : ∀ t ≤ t₁, HasDerivAt a (A t) t) (hc : 0 < c)
    (hA : ∀ t ≤ t₁, c ≤ A t) (hs : ∀ κ > 0, ∀ᶠ t in atBot, -a t ≤ κ * -sumB b t) : False := by
  set M := velK b v t₁ * expan v t₁ with hM
  have hM0 : 0 < M := mul_pos (by linarith [one_le_velK b v t₁]) (h.pos t₁ ht₁)
  obtain ⟨t, h1, h2, h3⟩ := ((hs (c / (2 * M)) (by positivity)).and ((eventually_le_atBot t₁).and
    (eventually_lt_atBot (t₁ - (a t₁ + c / (2 * M) * -sumB b t₁) * (2 / c))))).exists
  have h4 := mvt_ge (fun x hx => ha x hx.2) (fun x hx => hA x hx.2) (left_mem_Icc.2 h2) (right_mem_Icc.2 h2) h2
  have h5 := mvt_le (f := sumB b) (f' := expan v) (fun x hx => h.hasDerivAt_sumB (hx.2.trans_lt ht₁))
    (fun x hx => h.expan_le hx.2 le_rfl ht₁) (left_mem_Icc.2 h2) (right_mem_Icc.2 h2) h2
  have h6 := mul_le_mul_of_nonneg_left h5 (by positivity : 0 ≤ c / (2 * M))
  have h7 : c / (2 * M) * (M * (t₁ - t)) = c / 2 * (t₁ - t) := by field_simp
  have h8 : c / 2 * (t₁ - t) ≤ a t₁ + c / (2 * M) * -sumB b t₁ := by
    rw [← hM, h7] at h6
    linarith
  have h9 : (a t₁ + c / (2 * M) * -sumB b t₁) * (2 / c) < t₁ - t := by linarith
  have h10 := mul_lt_mul_of_pos_left h9 (by positivity : 0 < c / 2)
  have h11 : c / 2 * ((a t₁ + c / (2 * M) * -sumB b t₁) * (2 / c)) = a t₁ + c / (2 * M) * -sumB b t₁ := by field_simp
  linarith

/-- **A solution that goes into the cusp `(0, 0, 1)` has two equal scale factors.** -/
theorem Flow.cusp_equal (hz : ∀ κ > 0, ∀ᶠ t in atBot, -(b 0 t + b 1 t) ≤ κ * -sumB b t) :
    ∃ t < t₀, gapE b v t = 0 := by
  obtain ⟨T, hT⟩ := ((eventually_le_atBot (t₀ - 1)).and ((h.vol_tendsto.eventually_gt_atTop 10).and
    ((h.scale_le (ε := 1 / 40) (by norm_num)).and ((h.log_expan_small (ε := 1 / 20) (by norm_num)).and
      (hz (1 / 10) (by norm_num)))))).exists_forall_of_atBot
  have hTt : T < t₀ := by linarith [(hT T le_rfl).1]
  have hlt : ∀ t ≤ T, t < t₀ := fun t ht => ht.trans_lt hTt
  -- pointwise bounds, in terms of `ℓ = −S`
  have hP1 : ∀ t ≤ T, exp (1 / 20 * sumB b t) ≤ expan v t := fun t ht => by
    rw [← Real.exp_log (h.pos t (hlt t ht))]
    exact Real.exp_le_exp.2 (by linarith [(abs_le.1 (hT t ht).2.2.2.1).1])
  have hx2 : ∀ t ≤ T, exp (2 * b 2 t) ≤ exp (18 / 10 * sumB b t) := fun t ht => by
    refine Real.exp_le_exp.2 ?_
    have h1 := (hT t ht).2.2.2.2
    have h2 : sumB b t = b 0 t + b 1 t + b 2 t := rfl
    linarith
  have hxi : ∀ t ≤ T, ∀ i, exp (2 * b i t) ≤ exp (-(1 / 20) * sumB b t) := fun t ht i =>
    Real.exp_le_exp.2 (by linarith [(hT t ht).2.2.1 i])
  have hS10 : ∀ t ≤ T, sumB b t < -10 := fun t ht => by linarith [(hT t ht).2.1]
  have h5e : ∀ t ≤ T, 5 * exp (1 / 5 * sumB b t) ≤ 1 := fun t ht => by
    have h1 : exp (1 / 5 * sumB b t) ≤ exp (-2) := Real.exp_le_exp.2 (by linarith [hS10 t ht])
    have h2 : exp (-2) * exp 2 = 1 := by rw [← Real.exp_add]; norm_num
    have h3 : 5 ≤ exp 2 := by
      have h4 := Real.quadratic_le_exp_of_nonneg (x := 2) (by norm_num)
      norm_num at h4; exact h4
    nlinarith [Real.exp_pos (-2)]
  -- the acceleration of `b₀ + b₁`
  have hacc : ∀ t ≤ T, |exp (2 * b 2 t) * (2 * exp (2 * b 2 t) - (exp (2 * b 0 t) + exp (2 * b 1 t) + exp (2 * b 2 t)))| ≤
      3 / 2 * expan v t * exp (3 / 2 * sumB b t) := fun t ht => by
    have x0 := hxi t ht 0
    have x1 := hxi t ht 1
    have x2 := hxi t ht 2
    have p0 := Real.exp_pos (2 * b 0 t)
    have p1 := Real.exp_pos (2 * b 1 t)
    have p2 := Real.exp_pos (2 * b 2 t)
    rw [abs_mul, abs_of_pos p2]
    have h1 := mul_le_mul (hx2 t ht) (abs_le.2 ⟨by linarith, by linarith⟩ :
      |2 * exp (2 * b 2 t) - (exp (2 * b 0 t) + exp (2 * b 1 t) + exp (2 * b 2 t))| ≤ 5 * exp (-(1 / 20) * sumB b t))
      (abs_nonneg _) (Real.exp_pos _).le
    refine h1.trans ?_
    have e1 : exp (18 / 10 * sumB b t) * (5 * exp (-(1 / 20) * sumB b t)) =
        5 * exp (1 / 5 * sumB b t) * (exp (1 / 20 * sumB b t) * exp (3 / 2 * sumB b t)) := by
      rw [show 5 * exp (1 / 5 * sumB b t) * (exp (1 / 20 * sumB b t) * exp (3 / 2 * sumB b t)) =
        5 * (exp (1 / 5 * sumB b t) * exp (1 / 20 * sumB b t) * exp (3 / 2 * sumB b t)) by ring,
        ← Real.exp_add, ← Real.exp_add, mul_left_comm, ← Real.exp_add]
      congr 2; ring
    rw [e1]
    have h2 := mul_le_mul_of_nonneg_right (hP1 t ht) (Real.exp_pos (3 / 2 * sumB b t)).le
    have h3 := mul_le_mul_of_nonneg_right (h5e t ht)
      (by positivity : 0 ≤ exp (1 / 20 * sumB b t) * exp (3 / 2 * sumB b t))
    have h4 := mul_pos (h.pos t (hlt t ht)) (Real.exp_pos (3 / 2 * sumB b t))
    linarith
  set A := fun t => expan v t - v 2 t with hA
  have hA01 : ∀ t, A t = v 0 t + v 1 t := fun t => by simp only [hA, expan]; ring
  have hdA : ∀ t ≤ T, HasDerivAt A _ t := fun t ht => h.pair_accel (hlt t ht) 2
  have hdG : ∀ (m t : ℝ), t ≤ T → HasDerivAt (fun r => exp (m * sumB b r)) (exp (m * sumB b t) * (m * expan v t)) t :=
    fun m t ht => ((h.hasDerivAt_sumB (hlt t ht)).const_mul m).exp
  have hda : ∀ t ≤ T, HasDerivAt (fun r => b 0 r + b 1 r) (A t) t := fun t ht => by
    rw [hA01]; exact (h.d1 t (hlt t ht) 0).fun_add (h.d1 t (hlt t ht) 1)
  -- `|b₀' + b₁'| ≤ e^((3/2) S)`
  have hAG : ∀ t ≤ T, |A t| ≤ exp (3 / 2 * sumB b t) := by
    intro t₁ ht₁
    by_contra hc
    rw [abs_le, not_and_or] at hc
    push Not at hc
    rcases hc with hc | hc
    · refine h.no_drift (a := fun r => -(b 0 r + b 1 r)) (A := fun r => -A r) (c := -A t₁ - exp (3 / 2 * sumB b t₁))
        (hlt t₁ ht₁) (fun t ht => (hda t (ht.trans ht₁)).fun_neg) (by linarith) (fun t ht => ?_) fun κ hκ => ?_
      · have h1 := mvt_ge (f := fun r => A r + exp (3 / 2 * sumB b r)) (C := 0)
          (fun x hx => (hdA x (hx.2.trans ht₁)).fun_add (hdG (3 / 2) x (hx.2.trans ht₁)))
          (fun x hx => by linarith [(abs_le.1 (hacc x (hx.2.trans ht₁))).1]) (left_mem_Icc.2 ht) (right_mem_Icc.2 ht) ht
        beta_reduce at h1
        linarith [Real.exp_pos (3 / 2 * sumB b t)]
      · filter_upwards [h.scale_le (half_pos hκ)] with t ht
        linarith [ht 0, ht 1]
    · refine h.no_drift (a := fun r => b 0 r + b 1 r) (A := A) (c := A t₁ - exp (3 / 2 * sumB b t₁))
        (hlt t₁ ht₁) (fun t ht => hda t (ht.trans ht₁)) (by linarith) (fun t ht => ?_) hz
      have h1 := mvt_le (f := fun r => A r - exp (3 / 2 * sumB b r)) (C := 0)
        (fun x hx => (hdA x (hx.2.trans ht₁)).fun_sub (hdG (3 / 2) x (hx.2.trans ht₁)))
        (fun x hx => by linarith [(abs_le.1 (hacc x (hx.2.trans ht₁))).2]) (left_mem_Icc.2 ht) (right_mem_Icc.2 ht) ht
      beta_reduce at h1
      linarith [Real.exp_pos (3 / 2 * sumB b t)]
  -- the logarithm of `gapE` has a bounded variation
  have hd := fun t (ht : t ≤ T) => hasDerivAt_gapE (h.d1 t (hlt t ht)) (h.d2 t (hlt t ht))
  choose! H' hH hH' using hd
  have hlow : ∀ t ≤ T, gapE b v T * exp (-3 * exp (1 * sumB b T)) ≤ gapE b v t := by
    intro t ht
    have h1 := mvt_le (f := fun r => gapE b v r * exp (-3 * exp (1 * sumB b r))) (C := 0)
      (fun x hx => (hH x hx.2).fun_mul (((hdG 1 x hx.2).const_mul (-3)).exp)) (fun x hx => by
        have a1 := (abs_le.1 (hH' x hx.2)).2
        rw [← hA01] at a1
        have hPx := hP1 x hx.2
        have g1 : exp (2 * b 2 x) ≤ expan v x * exp (1 * sumB b x) := by
          have : exp (18 / 10 * sumB b x) ≤ exp (1 / 20 * sumB b x) * exp (1 * sumB b x) := by
            rw [← Real.exp_add]; exact Real.exp_le_exp.2 (by linarith [hS10 x hx.2])
          exact ((hx2 x hx.2).trans this).trans (mul_le_mul_of_nonneg_right hPx (Real.exp_pos _).le)
        have g2 : |A x| ≤ expan v x * exp (1 * sumB b x) := by
          have : exp (3 / 2 * sumB b x) ≤ exp (1 / 20 * sumB b x) * exp (1 * sumB b x) := by
            rw [← Real.exp_add]; exact Real.exp_le_exp.2 (by linarith [hS10 x hx.2])
          exact ((hAG x hx.2).trans this).trans (mul_le_mul_of_nonneg_right hPx (Real.exp_pos _).le)
        have g3 := mul_le_mul_of_nonneg_right (by linarith :
          exp (2 * b 2 x) + 2 * |A x| ≤ 3 * (expan v x * exp (1 * sumB b x))) (gapE_nonneg b v x)
        have g4 : 0 ≤ 3 * (expan v x * exp (1 * sumB b x)) * gapE b v x - H' x := by linarith
        have g5 := mul_nonneg g4 (Real.exp_pos (-3 * exp (1 * sumB b x))).le
        linarith) (left_mem_Icc.2 ht) (right_mem_Icc.2 ht) ht
    have h2 : gapE b v t * exp (-3 * exp (1 * sumB b t)) ≤ gapE b v t * 1 :=
      mul_le_mul_of_nonneg_left (Real.exp_le_one_iff.2 (by linarith [Real.exp_pos (1 * sumB b t)])) (gapE_nonneg b v t)
    beta_reduce at h1
    linarith
  -- and `gapE` tends to `0`
  set M := velK b v (t₀ - 1) * (velK b v (t₀ - 1) * expan v T) with hM
  have hTt1 := (hT T le_rfl).1
  have hK0 : 0 < velK b v (t₀ - 1) := by linarith [one_le_velK b v (t₀ - 1)]
  have hM0 : 0 < M := mul_pos hK0 (mul_pos hK0 (h.pos T hTt))
  have hup : ∀ t ≤ T, gapE b v t ≤ (3 + 2 * M) * exp (1 * sumB b t) := by
    intro t ht
    have ht0 := hlt t ht
    have h1 := h.sum_sq ht0
    have hVeq : pot b t = _ := wallPot_eq fun k => b k t
    rw [hVeq] at h1
    have h2 : gapE b v t = A t * (1 / 2 * A t + 2 * v 2 t) + exp (2 * b 2 t) * (exp (2 * b 0 t) + exp (2 * b 1 t)) -
        1 / 2 * exp (2 * b 2 t) ^ 2 := by
      rw [hA01, gapE]; unfold expan at h1; linear_combination h1
    have hv2 : |v 2 t| ≤ M := (h.vel_le (ht.trans hTt1) (sub_one_lt t₀) 2).trans
      (mul_le_mul_of_nonneg_left (h.expan_le ht hTt1 (sub_one_lt t₀)) hK0.le)
    have g := hAG t ht
    have hS := hS10 t ht
    have g1 : exp (3 / 2 * sumB b t) ≤ exp (1 * sumB b t) := Real.exp_le_exp.2 (by linarith)
    have g2 : exp (1 * sumB b t) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
    have g3 : exp (2 * b 2 t) * (exp (2 * b 0 t) + exp (2 * b 1 t)) ≤ 2 * exp (1 * sumB b t) := by
      have k1 := mul_le_mul (hx2 t ht) (add_le_add (hxi t ht 0) (hxi t ht 1)) (by positivity) (Real.exp_pos _).le
      have k2 : exp (18 / 10 * sumB b t) * exp (-(1 / 20) * sumB b t) ≤ exp (1 * sumB b t) := by
        rw [← Real.exp_add]; exact Real.exp_le_exp.2 (by linarith)
      linarith
    have g4 : A t * (1 / 2 * A t + 2 * v 2 t) ≤ exp (1 * sumB b t) * (1 / 2 * 1 + 2 * M) := by
      have k0 := g.trans g1
      have k1 : |1 / 2 * A t + 2 * v 2 t| ≤ 1 / 2 * 1 + 2 * M := by
        have := k0.trans g2
        have a1 := abs_le.1 this
        have a2 := abs_le.1 hv2
        exact abs_le.2 ⟨by linarith, by linarith⟩
      have k2 := mul_le_mul k0 k1 (abs_nonneg _) (Real.exp_pos _).le
      rw [← abs_mul] at k2
      exact (le_abs_self _).trans k2
    rw [h2]
    linarith [sq_nonneg (exp (2 * b 2 t)), Real.exp_pos (1 * sumB b t)]
  have hlim : Tendsto (fun t => (3 + 2 * M) * exp (1 * sumB b t)) atBot (𝓝 0) := by
    have := (Real.tendsto_exp_atBot.comp (h.sumB_tendsto.const_mul_atBot one_pos)).const_mul (3 + 2 * M)
    simpa using this
  have h0 : gapE b v T * exp (-3 * exp (1 * sumB b T)) ≤ 0 := by
    refine ge_of_tendsto hlim ?_
    filter_upwards [eventually_le_atBot T] with t ht
    exact (hlow t ht).trans (hup t ht)
  exact ⟨T, hTt, le_antisymm (nonpos_of_mul_nonpos_left h0 (Real.exp_pos _)) (gapE_nonneg b v T)⟩

end

theorem gapE_relabel (b v : Fin 3 → ℝ → ℝ) (σ : Equiv.Perm (Fin 3)) (t : ℝ) :
    gapE (fun i => b (σ i)) (fun i => v (σ i)) t =
      1 / 2 * (v (σ 0) t - v (σ 1) t) ^ 2 + 1 / 2 * (exp (2 * b (σ 0) t) - exp (2 * b (σ 1) t)) ^ 2 := rfl

/-- Near the cone a direction is near a corner. -/
theorem near_corner {y : Fin 3 → ℝ} (h1 : y 0 + y 1 + y 2 = 1) (hy : ∀ i, -(1 / 100) ≤ y i)
    (hq : y 0 * y 1 + y 1 * y 2 + y 2 * y 0 < 1 / 100) : ∃ k, 9 / 10 < y k := by
  by_contra hc
  push Not at hc
  have a0 := hy 0
  have a1 := hy 1
  have a2 := hy 2
  have c0 := hc 0
  have c1 := hc 1
  have c2 := hc 2
  have key : ∀ x p q : ℝ, x + p + q = 1 → -(1 / 100) ≤ p → -(1 / 100) ≤ q → 1 / 3 ≤ x → x ≤ 9 / 10 →
      1 / 100 ≤ x * p + p * q + q * x := by
    intro x p q e hp hq h3 h9
    have e1 : p + q = 1 - x := by linarith
    have e2 : 1 / 100 * (9 / 10) + 7 / 100 ≤ x * (1 - x) := by nlinarith
    have e3 : 0 ≤ (p + 1 / 100) * (q + 1 / 100) := mul_nonneg (by linarith) (by linarith)
    nlinarith
  by_cases k0 : 1 / 3 ≤ y 0
  · linarith [key _ _ _ h1 a1 a2 k0 c0]
  by_cases k1 : 1 / 3 ≤ y 1
  · linarith [key (y 1) (y 2) (y 0) (by linarith) a2 a0 k1 c1]
  · push Not at k0 k1
    linarith [key (y 2) (y 0) (y 1) (by linarith) a0 a1 (by linarith) c2]

/-- **A solution with no two equal scale factors returns inside the cone**: at times tending to the singularity its direction `−b/|S|` is in
a fixed compact part of the inside of the cone of the DeWitt form. -/
theorem Flow.off_cusp {b v : Fin 3 → ℝ → ℝ} {t₀ : ℝ} (h : Flow b v t₀)
    (hne : ∀ i j, i ≠ j → ∃ t < t₀, b i t ≠ b j t) :
    ∃ κ > 0, ∃ᶠ t in atBot, dewitt (fun i => -b i t / -sumB b t) ≤ -κ := by
  by_contra hcon
  push Not at hcon
  have hcone : ∀ κ > 0, ∀ᶠ t in atBot, -κ < dewitt (fun i => -b i t / -sumB b t) := fun κ hκ => by
    simpa only [not_frequently, not_le] using hcon κ hκ
  -- the direction
  set y := fun t (i : Fin 3) => -b i t / -sumB b t with hy
  have hvol := h.vol_tendsto
  have hdata : ∀ ε > 0, ∀ᶠ t in atBot, (y t 0 + y t 1 + y t 2 = 1 ∧ (∀ i, -ε ≤ y t i)) ∧
      y t 0 * y t 1 + y t 1 * y t 2 + y t 2 * y t 0 < ε := fun ε hε => by
    filter_upwards [hvol.eventually_gt_atTop 0, h.scale_le hε, hcone (2 * ε) (by positivity)] with t h1 h2 h3
    refine ⟨⟨?_, fun i => ?_⟩, ?_⟩
    · simp only [hy]
      rw [← add_div, ← add_div, div_eq_one_iff_eq h1.ne', sumB]; ring
    · simp only [hy]
      rw [le_div_iff₀ h1]; linarith [h2 i]
    · rw [dewitt_eq] at h3
      simp only [hy]
      linarith
  obtain ⟨T, hT⟩ := ((hdata (1 / 100) (by norm_num)).and ((eventually_lt_atBot t₀).and
    (hvol.eventually_gt_atTop 0))).exists_forall_of_atBot
  have hcor : ∀ t ≤ T, ∃ k, 9 / 10 < y t k := fun t ht =>
    near_corner (hT t ht).1.1.1 (hT t ht).1.1.2 (hT t ht).1.2
  obtain ⟨k, hk⟩ := hcor T le_rfl
  have hcontb : ∀ t < t₀, ∀ i, ContinuousAt (b i) t := fun t ht i => (h.d1 t ht i).continuousAt
  -- the corner does not change
  have hstay : ∀ t ≤ T, 9 / 10 < y t k := by
    intro t ht
    by_contra hc
    push Not at hc
    have hcy : ContinuousOn (fun t => y t k) (Icc t T) := fun r hr =>
      ((hcontb r (hT r hr.2).2.1 k).neg.div (h.hasDerivAt_sumB (hT r hr.2).2.1).continuousAt.neg
        (hT r hr.2).2.2.ne').continuousWithinAt
    obtain ⟨r, hr, hre⟩ := intermediate_value_Icc ht hcy ⟨hc, hk.le⟩
    beta_reduce at hre
    obtain ⟨j, hj⟩ := hcor r hr.2
    have hs := (hT r hr.2).1.1.1
    have hl := (hT r hr.2).1.1.2
    have l0 := hl 0
    have l1 := hl 1
    have l2 := hl 2
    have hjk : j ≠ k := fun e => by rw [e] at hj; linarith
    fin_cases j <;> fin_cases k <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] at hj hre hjk <;>
      first
      | exact hjk rfl
      | linarith
  obtain ⟨σ, hσ⟩ : ∃ σ : Equiv.Perm (Fin 3), σ 2 = k := ⟨Equiv.swap 2 k, Equiv.swap_apply_left 2 k⟩
  have hσs := fun t => sumB_relabel b σ t
  -- the two other scale factors are small
  obtain ⟨t, ht, h0⟩ := (h.relabel σ).cusp_equal fun κ hκ => by
    have hκ' : 0 < min (κ / 4) (1 / 100) := lt_min (by positivity) (by norm_num)
    filter_upwards [hdata _ hκ', eventually_le_atBot T] with t h1 h2
    have h3 := hstay t h2
    have h4 := (hT t h2).2.2
    rw [hσs t]
    have hsum : y t (σ 0) + y t (σ 1) + y t k = 1 := by
      have := Equiv.sum_comp σ fun i => y t i
      rw [Fin.sum_univ_three, Fin.sum_univ_three, hσ, h1.1.1] at this
      exact this
    have hq : (y t (σ 0) + y t (σ 1)) * y t k + y t (σ 0) * y t (σ 1) < min (κ / 4) (1 / 100) := by
      have := dewitt_relabel σ (y t)
      rw [dewitt_eq, dewitt_eq, hσ] at this
      linarith [h1.2]
    have l0 := h1.1.2 (σ 0)
    have l1 := h1.1.2 (σ 1)
    set m := min (κ / 4) (1 / 100) with hm
    have hm1 : m ≤ κ / 4 := min_le_left _ _
    have hm2 : m ≤ 1 / 100 := min_le_right _ _
    have h5 : y t (σ 0) + y t (σ 1) ≤ 4 * m := by
      nlinarith [mul_nonneg (by linarith : 0 ≤ y t (σ 0) + m) (by linarith : 0 ≤ y t (σ 1) + m)]
    have e : -(b (σ 0) t + b (σ 1) t) = (y t (σ 0) + y t (σ 1)) * -sumB b t := by
      simp only [hy]
      rw [← add_div, div_mul_cancel₀ _ h4.ne']; ring
    rw [e]
    exact mul_le_mul_of_nonneg_right (by linarith) h4.le
  have heq := equal_everywhere ht (h.relabel σ).d1 (h.relabel σ).d2 h0
  obtain ⟨r, hr, hrne⟩ := hne (σ 0) (σ 1) fun e => absurd (σ.injective e) (by decide)
  exact hrne (heq r hr)

end RH.GravityLaw.BianchiNine
