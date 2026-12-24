import Vendor.Whole.Dec24.GravityLaw.ClassicalLimit.PeriodRelation
import Vendor.Whole.Dec24.GravityLaw.ClassicalLimit.Branches
import Vendor.Whole.Dec22.HartnollAdelic.GaussMeasure
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.Analytic.IsolatedZeros

/-!
# An odd wave is an eigenfunction of Mayer's transfer operator with eigenvalue −1

For an odd Hecke wave `ψ` with parameter `s`, `perW ψ s z = ∫₀^∞ t^s ((z + 1)² + t²)^{−s} ∂ₓψ(it) dt`.

* `differentiableOn_perW`: it is holomorphic on `Re z > −1`.
* `perW_zero`: it vanishes at `z = 0`.
* `mayer_perW`: `mayer s (perW ψ s) z = −perW ψ s z` on `Re z > −1`, the series converging absolutely (`summable_perW`): the
  transfer operator of the Gauss map, at the wave's own `s` on the line `Re s = ½`.

On the proof path: the quantum wave of the table is an eigenfunction of the classical transfer operator of the table's eras;
the eigenvalue is `−1`, so the odd waves belong to the factor `det (1 + L_s)`.
-/

set_option autoImplicit false

noncomputable section

namespace RH.GravityLaw.ClassicalLimit

open scoped Topology ContDiff
open Complex Set Filter MeasureTheory RH.BilliardBound

variable {ψ : ℂ → ℂ} {s : ℂ} {lam : ℕ → ℂ}

/-- **The period function of the wave** at the point `z + 1`. -/
def perW (ψ : ℂ → ℂ) (s z : ℂ) : ℂ := ∫ t in Ioi (0 : ℝ), (t : ℂ) ^ s * ((z + 1) ^ 2 + (t : ℂ) ^ 2) ^ (-s) * gx ψ t

theorem perW_ofReal (ψ : ℂ → ℂ) (s : ℂ) {x : ℝ} (_hx : -1 < x) : perW ψ s x = perR ψ s (x + 1) := by
  refine setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
  have ht0 : 0 < t := ht
  have h1 : 0 < (x + 1) ^ 2 + t ^ 2 := by positivity
  simp only [perK]
  congr 1
  have e : ((x : ℂ) + 1) ^ 2 + (t : ℂ) ^ 2 = (((x + 1) ^ 2 + t ^ 2 : ℝ) : ℂ) := by push_cast; ring
  rw [e, Complex.ofReal_div, Complex.div_cpow_ofReal_nonneg ht0.le h1.le, Complex.cpow_neg, div_eq_mul_inv]

/-- `|w² + t²| ≥ (Re w)²`. -/
theorem norm_sq_add_ge {w : ℂ} (hw : 0 < w.re) (t : ℝ) : w.re ^ 2 ≤ ‖w ^ 2 + (t : ℂ) ^ 2‖ := by
  have e : w ^ 2 + (t : ℂ) ^ 2 = (w + t * I) * (w - t * I) := by linear_combination (t : ℂ) ^ 2 * I_sq
  rw [e, norm_mul, sq]
  have h1 : w.re ≤ ‖w + t * I‖ := by simpa using Complex.re_le_norm (w + t * I)
  have h2 : w.re ≤ ‖w - t * I‖ := by simpa using Complex.re_le_norm (w - t * I)
  exact mul_le_mul h1 h2 hw.le (norm_nonneg _)

theorem sq_add_slit {w : ℂ} (hw : 0 < w.re) (t : ℝ) : w ^ 2 + (t : ℂ) ^ 2 ∈ slitPlane := by
  rw [Complex.mem_slitPlane_iff]
  by_cases h : w.im = 0
  · left
    have e : (w ^ 2 + (t : ℂ) ^ 2).re = w.re ^ 2 - w.im ^ 2 + t ^ 2 := by simp [sq]
    rw [e, h]; nlinarith [pow_pos hw 2, sq_nonneg t]
  · right
    have e : (w ^ 2 + (t : ℂ) ^ 2).im = 2 * w.re * w.im := by simp [sq]; ring
    rw [e]
    exact mul_ne_zero (by positivity) h

theorem norm_cpow_le_of_ge {z w : ℂ} {r : ℝ} (hr : 0 < r) (hz : r ≤ ‖z‖) (hw : w.re ≤ 0) :
    ‖z ^ w‖ ≤ r ^ w.re * Real.exp (Real.pi * |w.im|) := by
  have hz0 : z ≠ 0 := norm_pos_iff.1 (hr.trans_le hz)
  rw [Complex.norm_cpow_of_ne_zero hz0, div_eq_mul_inv, ← Real.exp_neg]
  refine mul_le_mul (Real.rpow_le_rpow_of_nonpos hr hz hw) (Real.exp_le_exp.2 ?_) (Real.exp_nonneg _) (by positivity)
  calc -(z.arg * w.im) ≤ |z.arg * w.im| := neg_le_abs _
    _ = |z.arg| * |w.im| := abs_mul _ _
    _ ≤ Real.pi * |w.im| := by gcongr; exact Complex.abs_arg_le_pi z

/-- **The period function is holomorphic** on `Re z > −1`. -/
theorem differentiableOn_perW (h : HeckeWave ψ s lam) : DifferentiableOn ℂ (perW ψ s) halfPl := by
  intro z₀ hz₀
  have hz1 : -1 < z₀.re := hz₀
  set r : ℝ := (z₀.re + 1) / 2 with hr
  have hr0 : 0 < r := by rw [hr]; linarith
  have hball : ∀ z ∈ Metric.ball z₀ r, r ≤ (z + 1).re ∧ ‖z + 1‖ ≤ ‖z₀‖ + r + 1 := by
    intro z hz
    rw [mem_ball_iff_norm] at hz
    have h1 := (abs_lt.1 ((Complex.abs_re_le_norm (z - z₀)).trans_lt hz)).1
    simp only [Complex.sub_re] at h1
    refine ⟨by simp; linarith, ?_⟩
    calc ‖z + 1‖ = ‖(z - z₀) + z₀ + 1‖ := by ring_nf
      _ ≤ ‖z - z₀‖ + ‖z₀‖ + ‖(1 : ℂ)‖ := norm_add₃_le
      _ ≤ _ := by rw [norm_one]; linarith
  have hsre := h.half
  have hcont : ∀ w : ℂ, 0 < w.re → ∀ q : ℂ, ContinuousOn (fun t : ℝ => (t : ℂ) ^ s * (w ^ 2 + (t : ℂ) ^ 2) ^ q * gx ψ t) (Ioi 0) := by
    intro w hw q
    refine ContinuousOn.mul (ContinuousOn.mul (fun t ht => ?_) (fun t _ => ?_)) (continuousOn_gx h)
    · exact (Complex.continuous_ofReal.continuousAt.cpow continuousAt_const
        (Complex.ofReal_mem_slitPlane.2 ht)).continuousWithinAt
    · exact (ContinuousAt.cpow (by fun_prop : ContinuousAt (fun t : ℝ => w ^ 2 + (t : ℂ) ^ 2) t) continuousAt_const
        (sq_add_slit hw t)).continuousWithinAt
  set F : ℂ → ℝ → ℂ := fun z t => (t : ℂ) ^ s * ((z + 1) ^ 2 + (t : ℂ) ^ 2) ^ (-s) * gx ψ t with hF
  set F' : ℂ → ℝ → ℂ := fun z t => (t : ℂ) ^ s * (-s * ((z + 1) ^ 2 + (t : ℂ) ^ 2) ^ (-s - 1) * (2 * (z + 1))) * gx ψ t with hF'
  set B : ℝ := ‖s‖ * ((r ^ 2) ^ (-(3 / 2) : ℝ) * Real.exp (Real.pi * |s.im|)) * (2 * (‖z₀‖ + r + 1)) with hB
  have hint := integrable_rpow_gx h (1 / 2)
  have hnt : ∀ t : ℝ, 0 < t → ‖(t : ℂ) ^ s‖ = t ^ (1 / 2 : ℝ) := fun t ht => by
    rw [Complex.norm_cpow_eq_rpow_re_of_pos ht, hsre]
  have hmain := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume.restrict (Ioi (0 : ℝ))) (F := F) (F' := F')
    (x₀ := z₀) (s := Metric.ball z₀ r) (bound := fun t => B * (t ^ (1 / 2 : ℝ) * ‖gx ψ t‖)) (Metric.ball_mem_nhds _ hr0)
    ?_ ?_ ?_ ?_ (hint.const_mul B) ?_
  · exact hmain.2.differentiableAt.differentiableWithinAt
  · filter_upwards [Metric.ball_mem_nhds z₀ hr0] with z hz
    exact (hcont (z + 1) (hr0.trans_le (hball z hz).1) (-s)).aestronglyMeasurable measurableSet_Ioi
  · have h1 := (hball z₀ (Metric.mem_ball_self hr0)).1
    refine Integrable.mono' (hint.const_mul ((r ^ 2) ^ (-(1 / 2) : ℝ) * Real.exp (Real.pi * |s.im|)))
      ((hcont (z₀ + 1) (hr0.trans_le h1) (-s)).aestronglyMeasurable measurableSet_Ioi) ?_
    refine (ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun t ht => ?_)
    have h2 := norm_cpow_le_of_ge (w := -s) (r := r ^ 2) (by positivity)
      ((pow_le_pow_left₀ hr0.le h1 2).trans (norm_sq_add_ge (hr0.trans_le h1) t)) (by simp [hsre])
    simp only [neg_re, neg_im, abs_neg, hsre] at h2
    rw [hF, norm_mul, norm_mul, hnt t ht]
    calc t ^ (1 / 2 : ℝ) * ‖((z₀ + 1) ^ 2 + (t : ℂ) ^ 2) ^ (-s)‖ * ‖gx ψ t‖
        ≤ t ^ (1 / 2 : ℝ) * ((r ^ 2) ^ (-(1 / 2) : ℝ) * Real.exp (Real.pi * |s.im|)) * ‖gx ψ t‖ := by
          have : (0 : ℝ) < t := ht
          gcongr
      _ = _ := by ring
  · have h1 := (hball z₀ (Metric.mem_ball_self hr0)).1
    have h2 := ((hcont (z₀ + 1) (hr0.trans_le h1) (-s - 1)).mul (continuousOn_const (c := -s * (2 * (z₀ + 1)))))
    refine (h2.congr fun t _ => ?_).aestronglyMeasurable measurableSet_Ioi
    simp only [hF', Pi.mul_apply]; ring
  · refine (ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun t ht z hz => ?_)
    obtain ⟨h1, h1'⟩ := hball z hz
    have h2 := norm_cpow_le_of_ge (w := -s - 1) (r := r ^ 2) (by positivity)
      ((pow_le_pow_left₀ hr0.le h1 2).trans (norm_sq_add_ge (hr0.trans_le h1) t)) (by simp [hsre]; norm_num)
    have e1 : (-s - 1).re = -(3 / 2) := by simp [hsre]; norm_num
    have e2 : |(-s - 1).im| = |s.im| := by simp
    rw [e1, e2] at h2
    have ht0 : (0 : ℝ) < t := ht
    simp only [hF', norm_mul, norm_neg, hnt t ht, Complex.norm_ofNat]
    calc t ^ (1 / 2 : ℝ) * (‖s‖ * ‖((z + 1) ^ 2 + (t : ℂ) ^ 2) ^ (-s - 1)‖ * (2 * ‖z + 1‖)) * ‖gx ψ t‖
        ≤ t ^ (1 / 2 : ℝ) * (‖s‖ * ((r ^ 2) ^ (-(3 / 2) : ℝ) * Real.exp (Real.pi * |s.im|)) * (2 * (‖z₀‖ + r + 1))) *
            ‖gx ψ t‖ := by gcongr
      _ = B * (t ^ (1 / 2 : ℝ) * ‖gx ψ t‖) := by rw [hB]; ring
  · refine (ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun t ht z hz => ?_)
    obtain ⟨h1, -⟩ := hball z hz
    have h2 : HasDerivAt (fun z : ℂ => (z + 1) ^ 2 + (t : ℂ) ^ 2) (2 * (z + 1)) z := by
      simpa using (((hasDerivAt_id z).add_const 1).pow 2).add_const ((t : ℂ) ^ 2)
    exact ((h2.cpow_const (sq_add_slit (hr0.trans_le h1) t)).const_mul _).mul_const _

/-- **The substitution `t ↦ 1/t`**: `perR (1/a) = −a^{2s} perR a`, at `a = 1`: the period integral vanishes there. -/
theorem perR_one (h : HeckeWave ψ s lam) : perR ψ s 1 = 0 := by
  have h1 : perR ψ s 1 = -perR ψ s 1 := by
    have h2 := integral_comp_rpow_Ioi (perK ψ s 1) (p := -1) (by norm_num)
    conv_lhs => rw [perR, ← h2]
    rw [perR, ← integral_neg]
    refine setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
    have ht0 : (0 : ℝ) < t := ht
    have e1 : t ^ (-1 : ℝ) = t⁻¹ := Real.rpow_neg_one t
    have e2 : t ^ (-1 - 1 : ℝ) = (t ^ 2)⁻¹ := by
      rw [show (-1 - 1 : ℝ) = -(2 : ℕ) by norm_num, Real.rpow_neg ht0.le, Real.rpow_natCast]
    have e3 : t⁻¹ / ((1 : ℝ) ^ 2 + t⁻¹ ^ 2) = t / (1 ^ 2 + t ^ 2) := by field_simp; ring
    rw [e1, e2, perK, perK, e3, gx_S h.smooth h.inv ht0]
    simp
    ring
  linear_combination h1 / 2

/-- **The period function vanishes at `0`.** -/
theorem perW_zero (h : HeckeWave ψ s lam) : perW ψ s 0 = 0 := by
  have := perW_ofReal ψ s (x := 0) (by norm_num)
  rw [zero_add, perR_one h] at this
  simpa using this

/-- It tends to `0` along the reals. -/
theorem norm_perR_le (h : HeckeWave ψ s lam) {a : ℝ} (ha : 0 < a) :
    ‖perR ψ s a‖ ≤ a⁻¹ * ∫ t in Ioi (0 : ℝ), t ^ (1 / 2 : ℝ) * ‖gx ψ t‖ := by
  rw [← integral_const_mul]
  refine norm_integral_le_of_norm_le ((integrable_rpow_gx h (1 / 2)).const_mul _) ?_
  refine (ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun t ht => ?_)
  have ht0 : 0 < t := ht
  have h1 : 0 < t / (a ^ 2 + t ^ 2) := by positivity
  rw [perK, norm_mul, norm_cpow_real h1, h.half, ← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
  have e : a⁻¹ * t ^ (1 / 2 : ℝ) = (t / a ^ 2) ^ (1 / 2 : ℝ) := by
    rw [Real.div_rpow ht0.le (by positivity), ← Real.sqrt_eq_rpow (a ^ 2), Real.sqrt_sq ha.le]; ring
  rw [e]
  refine Real.rpow_le_rpow h1.le ?_ (by norm_num)
  exact div_le_div_of_nonneg_left ht0.le (by positivity) (by nlinarith)

/-! ## The eigenvalue equation -/

/-- Near `0` the period function is at most linear, uniformly on compact parts of the closed right half plane. -/
theorem perW_linear (h : HeckeWave ψ s lam) (R : ℝ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ w : ℂ, 0 ≤ w.re → ‖w‖ ≤ R → ‖perW ψ s w‖ ≤ C * ‖w‖ := by
  have hd := differentiableOn_perW h
  have h0 : halfPl ∈ 𝓝 (0 : ℂ) := isOpen_halfPl.mem_nhds (show (-1 : ℝ) < (0 : ℂ).re by simp)
  have hs : ContinuousOn (dslope (perW ψ s) 0) halfPl := ((Complex.differentiableOn_dslope h0).2 hd).continuousOn
  have hK : IsCompact ({w : ℂ | 0 ≤ w.re} ∩ Metric.closedBall 0 R) :=
    (isCompact_closedBall _ _).inter_left (isClosed_le continuous_const Complex.continuous_re)
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn (hs.mono fun w hw => show (-1 : ℝ) < w.re by
    have : (0 : ℝ) ≤ w.re := hw.1
    linarith)
  refine ⟨|C|, abs_nonneg _, fun w hw hwR => ?_⟩
  have h1 := sub_smul_dslope (perW ψ s) 0 w
  rw [perW_zero h, sub_zero, sub_zero, smul_eq_mul] at h1
  rw [← h1, norm_mul, mul_comm]
  exact mul_le_mul_of_nonneg_right ((hC w ⟨hw, by simpa using hwR⟩).trans (le_abs_self _)) (norm_nonneg _)

/-- One term of `mayer s` on the period function. -/
def mTerm (ψ : ℂ → ℂ) (s : ℂ) (m : ℕ) (z : ℂ) : ℂ := (z + (m + 1)) ^ (-(2 * s)) * perW ψ s (z + (m + 1))⁻¹

theorem norm_mTerm_le (h : HeckeWave ψ s lam) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (m : ℕ) (z : ℂ), -1 + ε ≤ z.re → ‖mTerm ψ s m z‖ ≤ C * (((m : ℝ) + ε) ^ 2)⁻¹ := by
  obtain ⟨C, hC0, hC⟩ := perW_linear h ε⁻¹
  refine ⟨Real.exp (Real.pi * |2 * s.im|) * C, by positivity, fun m z hz => ?_⟩
  have h1 : (m : ℝ) + ε ≤ (z + ((m : ℂ) + 1)).re := by simp; linarith
  have h2 : (0 : ℝ) < m + ε := by positivity
  have h3 : (m : ℝ) + ε ≤ ‖z + ((m : ℂ) + 1)‖ := h1.trans (Complex.re_le_norm _)
  have h4 := norm_cpow_le_of_ge (w := -(2 * s)) h2 h3 (by simp [h.half])
  have e1 : (-(2 * s)).re = -1 := by simp [h.half]
  have e2 : |(-(2 * s)).im| = |2 * s.im| := by simp
  rw [e1, e2, Real.rpow_neg_one] at h4
  have h5 : ‖(z + ((m : ℂ) + 1))⁻¹‖ ≤ ((m : ℝ) + ε)⁻¹ := by rw [norm_inv]; exact inv_anti₀ h2 h3
  have h6 := hC (z + ((m : ℂ) + 1))⁻¹ (inv_pos_re (h2.trans_le h1)).le
    (h5.trans (inv_anti₀ hε (by linarith [(m.cast_nonneg : (0 : ℝ) ≤ m)])))
  rw [mTerm, norm_mul]
  calc ‖(z + ((m : ℂ) + 1)) ^ (-(2 * s))‖ * ‖perW ψ s (z + ((m : ℂ) + 1))⁻¹‖
      ≤ (((m : ℝ) + ε)⁻¹ * Real.exp (Real.pi * |2 * s.im|)) * (C * ((m : ℝ) + ε)⁻¹) :=
        mul_le_mul h4 (h6.trans (by gcongr)) (norm_nonneg _) (by positivity)
    _ = _ := by rw [sq, mul_inv]; ring

theorem summable_inv_sq {ε : ℝ} (hε : 0 < ε) : Summable fun m : ℕ => (((m : ℝ) + ε) ^ 2)⁻¹ := by
  have h1 : Summable fun m : ℕ => (((m : ℝ) + 1) ^ 2)⁻¹ := by
    have := (summable_nat_add_iff 1).2 (Real.summable_nat_pow_inv.2 one_lt_two)
    exact_mod_cast this
  refine Summable.of_nonneg_of_le (fun m => by positivity) (fun m => ?_) (h1.mul_left (((min 1 ε) ^ 2)⁻¹))
  have hm : (0 : ℝ) ≤ m := m.cast_nonneg
  have h2 : 0 < min 1 ε := lt_min one_pos hε
  rw [← mul_inv, ← mul_pow]
  refine inv_anti₀ (by positivity) (pow_le_pow_left₀ (by positivity) ?_ 2)
  have h3 : min 1 ε * m ≤ m := mul_le_of_le_one_left hm (min_le_left _ _)
  nlinarith [min_le_right 1 ε]

/-- **The series of `mayer s` on the period function converges absolutely**, at the wave's own `s`. -/
theorem summable_perW (h : HeckeWave ψ s lam) {z : ℂ} (hz : -1 < z.re) : Summable fun m : ℕ => ‖mTerm ψ s m z‖ := by
  obtain ⟨C, -, hC⟩ := norm_mTerm_le h (ε := z.re + 1) (by linarith)
  exact Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun m => hC m z (by linarith))
    ((summable_inv_sq (by linarith)).mul_left C)

theorem cpow_neg_two {b : ℝ} (hb : 0 < b) (s : ℂ) : (b : ℂ) ^ (-(2 * s)) = (((b ^ 2)⁻¹ : ℝ) : ℂ) ^ s := by
  have h1 : 0 < (b ^ 2)⁻¹ := by positivity
  rw [Complex.cpow_def_of_ne_zero (by exact_mod_cast hb.ne'), Complex.cpow_def_of_ne_zero (by exact_mod_cast h1.ne'),
    ← Complex.ofReal_log hb.le, ← Complex.ofReal_log h1.le, Real.log_inv, Real.log_pow]
  congr 1
  push_cast; ring

/-- The equation at the points of the half line, by telescoping the three-term relation. -/
theorem mayer_perW_real (h : HeckeWave ψ s lam) {x : ℝ} (hx : -1 < x) : ∑' m, mTerm ψ s m x = -perW ψ s x := by
  have hpos : ∀ m : ℕ, 0 < x + (m + 1) := fun m => by linarith [(m.cast_nonneg : (0 : ℝ) ≤ m)]
  set a : ℕ → ℂ := fun m => perR ψ s (x + 1 + m) with ha
  have hterm : ∀ m : ℕ, mTerm ψ s m x = -(a m - a (m + 1)) := by
    intro m
    have h1 := perR_three_term h (hpos m)
    have e1 : a m = perR ψ s (x + (m + 1)) := by simp only [ha]; congr 1; ring
    have e2 : a (m + 1) = perR ψ s (x + (m + 1) + 1) := by simp only [ha]; congr 1; push_cast; ring
    have e5 : (x : ℂ) + ((m : ℂ) + 1) = ((x + (m + 1) : ℝ) : ℂ) := by push_cast; rfl
    have h2 : 0 < (x + (m + 1))⁻¹ := inv_pos.2 (hpos m)
    have e4 : (x + (m + 1))⁻¹ + 1 = 1 + 1 / (x + (m + 1)) := by rw [one_div]; ring
    rw [mTerm, e1, e2, h1, e5, ← Complex.ofReal_inv, perW_ofReal ψ s (by linarith), e4, cpow_neg_two (hpos m)]
    ring
  have hs : Summable fun m => a m - a (m + 1) := by
    have := (summable_perW h (z := (x : ℂ)) (by simpa using hx)).of_norm.neg
    refine this.congr fun m => ?_
    rw [hterm, neg_neg]
  have ha0 : Tendsto a atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have h1 : Tendsto (fun m : ℕ => (x + 1 + (m : ℝ))⁻¹ * ∫ t in Ioi (0 : ℝ), t ^ (1 / 2 : ℝ) * ‖gx ψ t‖) atTop (𝓝 0) := by
      have := (tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_left atTop (x + 1) tendsto_natCast_atTop_atTop)).mul_const
        (∫ t in Ioi (0 : ℝ), t ^ (1 / 2 : ℝ) * ‖gx ψ t‖)
      rw [zero_mul] at this
      exact this
    refine squeeze_zero (fun _ => norm_nonneg _) (fun m => norm_perR_le h ?_) h1
    linarith [(m.cast_nonneg : (0 : ℝ) ≤ m)]
  have h1 := (hasSum_sub_succ hs ha0).neg.tsum_eq
  rw [tsum_congr hterm, h1, perW_ofReal ψ s hx]
  simp [ha]

/-- **An odd wave is an eigenfunction of Mayer's transfer operator with eigenvalue `−1`**: `mayer s (perW ψ s) = −perW ψ s` on
`Re z > −1`, at the wave's own parameter `s`. -/
theorem mayer_perW (h : HeckeWave ψ s lam) {z : ℂ} (hz : -1 < z.re) : mayer s (perW ψ s) z = -perW ψ s z := by
  have h0 : mayer s (perW ψ s) z = ∑' m, mTerm ψ s m z := rfl
  rw [h0]
  -- a half plane containing `z` and the half line on which the series converges uniformly
  set ε : ℝ := min 1 ((z.re + 1) / 2) with hε
  have hε0 : 0 < ε := lt_min one_pos (by linarith)
  set U : Set ℂ := {w | -1 + ε < w.re} with hU
  have hUo : IsOpen U := isOpen_lt continuous_const Complex.continuous_re
  have hUc : Convex ℝ U := convex_halfSpace_re_gt _
  have hUh : U ⊆ halfPl := fun w hw => by
    have h1 : -1 + ε < w.re := hw
    show -1 < w.re
    linarith
  have hzU : z ∈ U := by
    show -1 + ε < z.re
    linarith [min_le_right 1 ((z.re + 1) / 2)]
  obtain ⟨C, -, hC⟩ := norm_mTerm_le h hε0
  have hd : DifferentiableOn ℂ (fun w => ∑' m, mTerm ψ s m w) U := by
    refine Complex.differentiableOn_tsum_of_summable_norm ((summable_inv_sq hε0).mul_left C) (fun m => ?_) hUo
      fun m w hw => hC m w (le_of_lt hw)
    refine DifferentiableOn.mul ?_ (((differentiableOn_perW h).comp (differentiableOn_letter m) (mapsTo_letter m)).mono hUh)
    exact ((differentiableOn_id.add_const _).cpow_const fun w hw => Or.inl (re_add_letter hw m)).mono hUh
  have h1 : AnalyticOnNhd ℂ (fun w => ∑' m, mTerm ψ s m w) U := hd.analyticOnNhd hUo
  have h2 : AnalyticOnNhd ℂ (fun w => -perW ψ s w) U := ((differentiableOn_perW h).mono hUh).neg.analyticOnNhd hUo
  have h1U : (1 : ℂ) ∈ U := by
    show -1 + ε < (1 : ℂ).re
    rw [Complex.one_re]
    linarith [min_le_left 1 ((z.re + 1) / 2)]
  refine h1.eqOn_of_preconnected_of_frequently_eq h2 hUc.isPreconnected h1U ?_ hzU
  -- the two agree at the reals near `1`
  have h3 : Tendsto (fun n : ℕ => ((1 + 1 / ((n : ℝ) + 1) : ℝ) : ℂ)) atTop (𝓝[≠] 1) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall fun n => ?_⟩
    · have h4 := (tendsto_const_nhds (x := (1 : ℝ))).add tendsto_one_div_add_atTop_nhds_zero_nat
      rw [add_zero] at h4
      have h5 := (Complex.continuous_ofReal.tendsto _).comp h4
      rw [Complex.ofReal_one] at h5
      exact h5
    · have h5 : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
      intro h6
      have h7 : (1 + 1 / ((n : ℝ) + 1) : ℝ) = 1 := Complex.ofReal_injective (by
        rw [Complex.ofReal_one]; exact h6)
      linarith
  refine h3.frequently (Frequently.of_forall fun n => ?_)
  have h5 : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
  exact mayer_perW_real h (by linarith)

end RH.GravityLaw.ClassicalLimit
