import Vendor.Whole.Jan01.ShrinkingPair.HowOften

/-!
# Without spin in a uniform field: more goes on than was sent, by `e^(−πb)`, exactly

Tom, 2027-01-02: "Yes, go", to one law behind the numbers for pairs. This is the number that was missing: a particle without spin in a uniform field, `φ'' + (b + x²) φ = 0`, where `x` is the time and `b = (m² + p² + q²)/ε`, the same `b` as for an electron (`ElectronWave.lean`).

* `charge_split`: what is kept is the part that goes forward in time less the part that goes backward. `charge_kept`: it is the same at every time.
* **`no_spin`**: a wave that goes only forward at first has at the end a part `e^(−πb)` that goes backward, and `1 + e^(−πb)` that goes forward. Every such wave, exactly. `starts`: there are such waves.
* **`without_spin`**: in the field, for every momentum, the number is `HowOften.share`, the electron's. The electron has `N` and `1 − N`, since no two share a state; here it is `N` and `1 + N`.

**How it is proved.** One solution is the integral `F` of `OneWave.lean`, at `s = 1/2 + ib/2`. For large `x` it is `x^(−s)` times `(1+i)^(−s) Γ(s)` (`watson`), so what flows is known: `q b = e^(πb/4) |Γ(s)|²/√2` (`charge_f`). A quarter-turn of `x` gives the wave for `−b`, and its flow is `q (−b) = e^(−πb/2) q b` (`q_flip`). In the middle the two flows are the two parts of one number (`middle`). That settles every wave.

**What it teaches.** No value of a special function is used, only how much the wave turns at its far end, `x^(−ib/2)`.

**Triviality check.** Narozhny and Nikishov, 1970, by Weber's functions. The proof by the two flows is that of `ThroatWave.lean`. New in the tree.

**Put in.** The equation of a particle without spin for a plane wave in a field that is the same everywhere. That the part that goes backward in time is the other particle is Stückelberg's and Feynman's reading (`PairMaking.lean`).
-/

set_option autoImplicit false

noncomputable section

namespace RH.ShrinkingPair.SpinlessField

open Complex MeasureTheory Set Filter Topology RH.ShrinkingPair.OneWave
open RH.GravityLaw.Bogoliubov (integrableOn_rpow_exp gammaLaplace)

/-! ## 1. The law -/

/-- **The wave of a particle without spin in a uniform field.** -/
structure Flat (b : ℝ) (φ φ₁ : ℝ → ℂ) : Prop where
  one : ∀ x, HasDerivAt φ (φ₁ x) x
  two : ∀ x, HasDerivAt φ₁ (-((b + x ^ 2 : ℝ) : ℂ) * φ x) x

/-- What is kept. -/
def charge (φ φ₁ : ℝ → ℂ) (x : ℝ) : ℝ := -(star (φ x) * φ₁ x).im

/-- The part that goes forward in time, `e^(−i|x|…)`. -/
def ahead (φ φ₁ : ℝ → ℂ) (x : ℝ) : ℝ := ‖φ₁ x - I * ((|x| : ℝ) : ℂ) * φ x‖ ^ 2 / (4 * |x|)

/-- The part that goes backward. -/
def back (φ φ₁ : ℝ → ℂ) (x : ℝ) : ℝ := ‖φ₁ x + I * ((|x| : ℝ) : ℂ) * φ x‖ ^ 2 / (4 * |x|)

section law
variable {b : ℝ} {φ φ₁ ψ ψ₁ : ℝ → ℂ}

theorem parts_differ (z w : ℂ) (r : ℝ) : ‖w - I * (r : ℂ) * z‖ ^ 2 - ‖w + I * (r : ℂ) * z‖ ^ 2 = 4 * r * -(star z * w).im := by
  rw [← normSq_eq_norm_sq, ← normSq_eq_norm_sq, normSq_apply, normSq_apply]
  simp only [sub_re, sub_im, add_re, add_im, mul_re, mul_im, ofReal_re, ofReal_im, I_re, I_im, star_def, conj_re, conj_im]
  ring

/-- **What is kept is the part forward less the part backward.** -/
theorem charge_split {x : ℝ} (hx : x ≠ 0) : charge φ φ₁ x = ahead φ φ₁ x - back φ φ₁ x := by
  have h0 := abs_pos.2 hx
  rw [ahead, back, ← sub_div, parts_differ, charge, mul_div_cancel_left₀ _ (by positivity)]

theorem Flat.charge_kept (h : Flat b φ φ₁) (x y : ℝ) : charge φ φ₁ x = charge φ φ₁ y := by
  have key : ∀ x, HasDerivAt (charge φ φ₁) 0 x := fun x => by
    have h1 := (h.one x).star.mul (h.two x)
    have h2 := (imCLM.hasFDerivAt.comp_hasDerivAt x h1).neg
    refine h2.congr_deriv ?_
    show -(star (φ₁ x) * φ₁ x + star (φ x) * (-((b + x ^ 2 : ℝ) : ℂ) * φ x)).im = 0
    generalize (b + x ^ 2 : ℝ) = q
    simp only [add_im, mul_im, mul_re, neg_re, neg_im, star_def, conj_re, conj_im, ofReal_re, ofReal_im]
    ring
  exact is_const_of_deriv_eq_zero (fun x => (key x).differentiableAt) (fun x => (key x).deriv) x y

/-- Two waves keep their determinant. -/
theorem Flat.cross (h : Flat b φ φ₁) (h' : Flat b ψ ψ₁) (x y : ℝ) : φ x * ψ₁ x - φ₁ x * ψ x = φ y * ψ₁ y - φ₁ y * ψ y := by
  have key : ∀ x, HasDerivAt (fun x => φ x * ψ₁ x - φ₁ x * ψ x) 0 x := fun x => by
    refine (((h.one x).mul (h'.two x)).sub ((h.two x).mul (h'.one x))).congr_deriv ?_
    ring
  exact is_const_of_deriv_eq_zero (fun x => (key x).differentiableAt) (fun x => (key x).deriv) x y

theorem Flat.conj (h : Flat b φ φ₁) : Flat b (fun x => star (φ x)) fun x => star (φ₁ x) := by
  refine ⟨fun x => (h.one x).star, fun x => (h.two x).star.congr_deriv ?_⟩
  rw [star_mul', star_neg, star_def, conj_ofReal]

/-- The law is the same when time is turned round. -/
theorem Flat.reverse (h : Flat b φ φ₁) : Flat b (fun x => φ (-x)) fun x => -φ₁ (-x) := by
  constructor
  · intro x
    refine ((h.one (-x)).scomp x (hasDerivAt_neg' x)).congr_deriv ?_
    rw [neg_one_smul]
  · intro x
    refine ((h.two (-x)).scomp x (hasDerivAt_neg' x)).neg.congr_deriv ?_
    rw [neg_one_smul, neg_neg, neg_sq]

theorem ahead_reverse (x : ℝ) : ahead (fun x => φ (-x)) (fun x => -φ₁ (-x)) x = back φ φ₁ (-x) := by
  rw [ahead, back, abs_neg, ← norm_neg (-φ₁ (-x) - _)]
  congr 3; ring

end law

/-! ## 2. One solution, and how large it is far away -/

/-- The exponent `1/2 + ib/2`. -/
def sp (b : ℝ) : ℂ := 1 / 2 + ((b / 2 : ℝ) : ℂ) * I

theorem sp_re (b : ℝ) : (sp b).re = 1 / 2 := by rw [sp, add_re, re_ofReal_mul, I_re, mul_zero, add_zero]; norm_num

theorem sp_im (b : ℝ) : (sp b).im = b / 2 := by rw [sp, add_im, im_ofReal_mul, I_im, mul_one]; norm_num

theorem sp_pos (b : ℝ) : 0 < (sp b).re ∧ 0 < (sp b + 1).re := by
  rw [add_re, one_re, sp_re]; norm_num

theorem sp_neg (b : ℝ) : sp (-b) = (starRingEnd ℂ) (sp b) := by
  apply Complex.ext
  · rw [conj_re, sp_re, sp_re]
  · rw [conj_im, sp_im, sp_im]; ring

/-- The solution. -/
def f (b x : ℝ) : ℂ := turn x * F (sp b) x

/-- What its slope has besides the turning. -/
def rest (b x : ℝ) : ℂ := (1 + I) * (turn x * F (sp b + 1) x)

def f1 (b x : ℝ) : ℂ := -(I * x * f b x) - rest b x

theorem f_flat (b : ℝ) : Flat b (f b) (f1 b) := by
  obtain ⟨r0, r1⟩ := sp_pos b
  have d0 : ∀ x, HasDerivAt (f b) (f1 b x) x := fun x => by
    refine ((turn_deriv x).mul (F_deriv r0 x)).congr_deriv ?_
    rw [f1, f, rest]; ring
  refine ⟨d0, fun x => ?_⟩
  have h2 : HasDerivAt (fun y : ℝ => (y : ℂ)) 1 x := (hasDerivAt_id x).ofReal_comp
  have hP := F_parts r0 x
  have hs : 2 * sp b - 1 = I * b := by rw [sp]; push_cast; ring
  have d1 : HasDerivAt (rest b) ((1 + I) * (turn x * (-(I * x)) * F (sp b + 1) x + turn x * (-(1 + I) * F (sp b + 1 + 1) x))) x := ((turn_deriv x).mul (F_deriv r1 x)).const_mul (1 + I)
  have d2 : HasDerivAt (fun y : ℝ => I * (y : ℂ) * f b y) (I * 1 * f b x + I * x * f1 b x) x := (h2.const_mul I).mul (d0 x)
  have d3 : HasDerivAt (f1 b) (-(I * 1 * f b x + I * x * f1 b x) - (1 + I) * (turn x * (-(I * x)) * F (sp b + 1) x + turn x * (-(1 + I) * F (sp b + 1 + 1) x))) x := d2.neg.sub d1
  refine d3.congr_deriv ?_
  rw [f1, f, rest]; push_cast
  linear_combination (-(2 * I) * turn x) * hP + (turn x * I * F (sp b) x) * hs + (turn x * ((x : ℂ) ^ 2 * F (sp b) x + b * F (sp b) x + F (sp b + 1 + 1) x)) * I_sq

/-- The integral in the scale of `x`. -/
theorem scaled (s : ℂ) {x : ℝ} (hx : 0 < x) : (x : ℂ) ^ s * F s x = ∫ t in Ioi (0 : ℝ), (t : ℂ) ^ (s - 1) * cexp (-((1 + I) * t) - ((t / x : ℝ) : ℂ) ^ 2 / 2) := by
  have hx' : (x : ℂ) ≠ 0 := ofReal_ne_zero.2 hx.ne'
  have h := integral_comp_mul_left_Ioi (fun t : ℝ => (t : ℂ) ^ (s - 1) * cexp (-((1 + I) * t) - ((t / x : ℝ) : ℂ) ^ 2 / 2)) 0 hx
  have e : ∫ t in Ioi (0 : ℝ), ((x * t : ℝ) : ℂ) ^ (s - 1) * cexp (-((1 + I) * ((x * t : ℝ) : ℂ)) - ((x * t / x : ℝ) : ℂ) ^ 2 / 2) = (x : ℂ) ^ (s - 1) * F s x := by
    rw [F, ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
    have e2 : -((1 + I) * ((x * t : ℝ) : ℂ)) - ((x * t / x : ℝ) : ℂ) ^ 2 / 2 = ph x t := by rw [mul_div_cancel_left₀ _ hx.ne', ph]; push_cast; ring
    show ((x * t : ℝ) : ℂ) ^ (s - 1) * cexp (-((1 + I) * ((x * t : ℝ) : ℂ)) - ((x * t / x : ℝ) : ℂ) ^ 2 / 2) = (x : ℂ) ^ (s - 1) * ((t : ℂ) ^ (s - 1) * cexp (ph x t))
    rw [e2, ofReal_mul, mul_cpow_ofReal_nonneg hx.le (le_of_lt ht), mul_assoc]
  have e3 : (x : ℂ) ^ s = x * (x : ℂ) ^ (s - 1) := by
    have := cpow_add (s - 1) 1 hx'
    rwa [sub_add_cancel, cpow_one, mul_comm] at this
  rw [mul_zero] at h
  have h3 := e.symm.trans h
  rw [e3, mul_assoc, h3, real_smul, ofReal_inv, mul_inv_cancel_left₀ hx']

/-- **How the integral goes far away**: as `x^(−s)`, with a number that is known. -/
theorem watson {s : ℂ} (hs : 0 < s.re) : Tendsto (fun x : ℝ => (x : ℂ) ^ s * F s x) atTop (𝓝 ((1 + I) ^ (-s) * Gamma s)) := by
  rw [← gammaLaplace hs (show 0 < ((1 : ℂ) + I).re by simp)]
  have key : Tendsto (fun x : ℝ => ∫ t in Ioi (0 : ℝ), (t : ℂ) ^ (s - 1) * cexp (-((1 + I) * t) - ((t / x : ℝ) : ℂ) ^ 2 / 2)) atTop (𝓝 (∫ t in Ioi (0 : ℝ), (t : ℂ) ^ (s - 1) * cexp (-((1 + I) * t)))) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun t : ℝ => t ^ (s.re - 1) * Real.exp (-(1 * t))) ?_ ?_ ?_ ?_
    · exact Eventually.of_forall fun x => Measurable.aestronglyMeasurable (by fun_prop)
    · refine Eventually.of_forall fun x => ?_
      filter_upwards [self_mem_ae_restrict measurableSet_Ioi] with t ht
      have ht' : (0 : ℝ) < t := ht
      have e : -((1 + I) * t) - ((t / x : ℝ) : ℂ) ^ 2 / 2 = ((-t - (t / x) ^ 2 / 2 : ℝ) : ℂ) + ((-t : ℝ) : ℂ) * I := by push_cast; ring
      rw [norm_mul, norm_cpow_eq_rpow_re_of_pos ht', Complex.norm_exp, e, add_re, ofReal_re, re_ofReal_mul, I_re, mul_zero, add_zero, sub_re, one_re, one_mul]
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by nlinarith [sq_nonneg (t / x)])) (Real.rpow_nonneg ht'.le _)
    · exact integrableOn_rpow_exp (by linarith) one_pos
    · refine Eventually.of_forall fun t => ?_
      have h1 : Tendsto (fun x : ℝ => ((t / x : ℝ) : ℂ)) atTop (𝓝 ((0 : ℝ) : ℂ)) := (continuous_ofReal.tendsto 0).comp (tendsto_const_nhds.div_atTop tendsto_id)
      have h2 := (tendsto_const_nhds (x := -((1 + I) * (t : ℂ)))).sub ((h1.pow 2).div_const 2)
      rw [ofReal_zero, zero_pow two_ne_zero, zero_div, sub_zero] at h2
      exact h2.cexp.const_mul _
  refine key.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with x hx using (scaled s hx).symm

/-- The number `1 + i` is an eighth of a turn. -/
theorem eighth : arg ((1 : ℂ) + I) = Real.pi / 4 ∧ ‖(1 : ℂ) + I‖ = √2 ∧ (1 : ℂ) + I ≠ 0 := by
  have r0 : (0 : ℝ) < √2 := by positivity
  have r2 : ((√2 : ℝ) : ℂ) * ((√2 : ℝ) : ℂ) = 2 := by rw [← ofReal_mul, Real.mul_self_sqrt two_pos.le]; norm_num
  have e : (1 : ℂ) + I = ((√2 : ℝ) : ℂ) * (Complex.cos ((Real.pi / 4 : ℝ) : ℂ) + Complex.sin ((Real.pi / 4 : ℝ) : ℂ) * I) := by
    rw [← ofReal_cos, ← ofReal_sin, Real.cos_pi_div_four, Real.sin_pi_div_four]; push_cast
    linear_combination (-(1 + I) / 2) * r2
  have a : arg ((1 : ℂ) + I) = Real.pi / 4 := by
    rw [e]; exact arg_mul_cos_add_sin_mul_I r0 ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  have n : ‖(1 : ℂ) + I‖ = √2 := by
    rw [← Real.sqrt_sq (norm_nonneg ((1 : ℂ) + I)), ← normSq_eq_norm_sq, normSq_apply]
    congr 1; simp; norm_num
  exact ⟨a, n, norm_pos_iff.1 (by rw [n]; exact r0)⟩

theorem tilt (b : ℝ) : ‖((1 : ℂ) + I) ^ (-sp b)‖ ^ 2 = (√2)⁻¹ * Real.exp (Real.pi * b / 4) := by
  obtain ⟨a, n, n0⟩ := eighth
  have r0 : (0 : ℝ) < √2 := by positivity
  rw [norm_cpow_of_ne_zero n0, a, n, neg_re, neg_im, sp_re, sp_im, div_pow, ← Real.rpow_natCast, ← Real.rpow_mul r0.le, ← Real.exp_nat_mul, div_eq_mul_inv, ← Real.exp_neg]
  congr 1
  · rw [show (-(1 / 2) : ℝ) * ((2 : ℕ) : ℝ) = -1 by norm_num, Real.rpow_neg_one]
  · congr 1; push_cast; ring

/-- **Two eighths, one each way, are a quarter-turn**, and it lowers a power by `e^(−π Im s)`. -/
theorem tilt_conj (s : ℂ) : ‖((1 : ℂ) + I) ^ (-(starRingEnd ℂ) s)‖ ^ 2 = Real.exp (-(Real.pi * s.im)) * ‖((1 : ℂ) + I) ^ (-s)‖ ^ 2 := by
  obtain ⟨a, n, n0⟩ := eighth
  have k : Real.exp (-(Real.pi * s.im)) * Real.exp (Real.pi / 4 * - -s.im) ^ 2 = Real.exp (Real.pi / 4 * -s.im) ^ 2 := by
    rw [← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_add]; congr 1; push_cast; ring
  rw [norm_cpow_of_ne_zero n0, norm_cpow_of_ne_zero n0, a, n, neg_re, neg_im, neg_re, neg_im, conj_re, conj_im, div_pow, div_pow, ← k]
  have e1 := Real.exp_pos (-(Real.pi * s.im))
  have e2 := Real.exp_pos (Real.pi / 4 * - -s.im)
  field_simp

/-- What flows in the solution. -/
def q (b : ℝ) : ℝ := (√2)⁻¹ * Real.exp (Real.pi * b / 4) * ‖Gamma (sp b)‖ ^ 2

theorem q_pos (b : ℝ) : 0 < q b := by
  have := norm_pos_iff.2 (Gamma_ne_zero_of_re_pos (sp_pos b).1)
  rw [q]; positivity

/-- **A quarter-turn of the time takes `b` to `−b`, and the flow falls by `e^(−πb/2)`.** -/
theorem q_flip (b : ℝ) : q (-b) = Real.exp (-(Real.pi * b / 2)) * q b := by
  have e : Real.exp (Real.pi * -b / 4) = Real.exp (-(Real.pi * b / 2)) * Real.exp (Real.pi * b / 4) := by rw [← Real.exp_add]; congr 1; ring
  rw [q, q, sp_neg, Gamma_conj, norm_conj, e]; ring

theorem f_norm (b x : ℝ) : ‖f b x‖ = ‖F (sp b) x‖ := by rw [f, norm_mul, norm_turn, one_mul]

theorem f_edge (b : ℝ) : Tendsto (fun x => x * ‖f b x‖ ^ 2) atTop (𝓝 (q b)) := by
  have h := (watson (sp_pos b).1).norm.pow 2
  rw [norm_mul, mul_pow, tilt] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with x hx
  have r : (x ^ (1 / 2 : ℝ)) ^ 2 = x := by rw [← Real.rpow_natCast, ← Real.rpow_mul hx.le]; norm_num
  rw [norm_mul, mul_pow, norm_cpow_eq_rpow_re_of_pos hx, sp_re, r, f_norm]

theorem f_small (b : ℝ) : Tendsto (f b) atTop (𝓝 0) := by
  refine tendsto_zero_iff_norm_tendsto_zero.2 ?_
  exact (tendsto_zero_iff_norm_tendsto_zero.1 (F_small (sp_pos b).1)).congr fun x => (f_norm b x).symm

theorem rest_small (b : ℝ) : Tendsto (rest b) atTop (𝓝 0) := by
  refine tendsto_zero_iff_norm_tendsto_zero.2 ?_
  have h := (tendsto_zero_iff_norm_tendsto_zero.1 (F_small (sp_pos b).2)).const_mul ‖(1 : ℂ) + I‖
  rw [mul_zero] at h
  exact h.congr fun x => by rw [rest, norm_mul, norm_mul, norm_turn, one_mul]

/-- **What flows is known from how the wave goes far away.** -/
theorem charge_f (b x : ℝ) : charge (f b) (f1 b) x = q b := by
  have e : ∀ y, charge (f b) (f1 b) y = y * ‖f b y‖ ^ 2 + (star (f b y) * rest b y).im := fun y => by
    rw [charge, f1, ← normSq_eq_norm_sq, normSq_apply]
    simp only [star_def, mul_im, mul_re, sub_im, sub_re, neg_re, neg_im, conj_re, conj_im, ofReal_re, ofReal_im, I_re, I_im]
    ring
  have s : Tendsto (fun y => (star (f b y) * rest b y).im) atTop (𝓝 0) := by
    have h1 := (f_small b).star.mul (rest_small b)
    rw [star_zero, zero_mul] at h1
    exact (continuous_im.tendsto 0).comp h1
  have h1 := (f_edge b).add s
  rw [add_zero] at h1
  have h2 : Tendsto (fun _ : ℝ => charge (f b) (f1 b) x) atTop (𝓝 (q b)) := h1.congr fun y => by rw [← e]; exact (f_flat b).charge_kept y x
  exact tendsto_nhds_unique tendsto_const_nhds h2

/-! ## 3. Every wave, far away -/

section every
variable {b : ℝ} {φ φ₁ : ℝ → ℂ}

/-- What a wave has in common with the solution turned over, and with the solution. -/
def mirror (b : ℝ) (φ φ₁ : ℝ → ℂ) : ℂ := star (f b 0) * φ₁ 0 - star (f1 b 0) * φ 0

def straight (b : ℝ) (φ φ₁ : ℝ → ℂ) : ℂ := f b 0 * φ₁ 0 - f1 b 0 * φ 0

theorem Flat.parts (h : Flat b φ φ₁) {x : ℝ} (hx : 0 ≤ x) : star (f b x) * (φ₁ x - I * ((|x| : ℝ) : ℂ) * φ x) = mirror b φ φ₁ - star (rest b x) * φ x ∧
    f b x * (φ₁ x + I * ((|x| : ℝ) : ℂ) * φ x) = straight b φ φ₁ - rest b x * φ x := by
  have h1 := (f_flat b).conj.cross h x 0
  have h2 := (f_flat b).cross h x 0
  have e : star (f1 b x) = I * x * star (f b x) - star (rest b x) := by
    rw [f1, star_sub, star_neg, star_mul', star_mul', star_def, conj_I, conj_ofReal]; ring
  rw [abs_of_nonneg hx, mirror, straight]
  constructor
  · rw [← h1, e]; ring
  · rw [← h2, f1]; ring

/-- Every wave is bounded. -/
theorem Flat.bounded (h : Flat b φ φ₁) : ∃ C, ∀ᶠ x in atTop, ‖φ x‖ ≤ C := by
  have q0 := q_pos b
  have g0 := tendsto_zero_iff_norm_tendsto_zero.1 (f_small b)
  have g1 := g0.mul (tendsto_zero_iff_norm_tendsto_zero.1 (rest_small b))
  rw [zero_mul] at g1
  refine ⟨2 * (‖straight b φ φ₁‖ + ‖mirror b φ φ₁‖) / q b, ?_⟩
  filter_upwards [eventually_gt_atTop 0, (f_edge b).eventually (lt_mem_nhds (half_lt_self q0)), g0.eventually (gt_mem_nhds one_pos), g1.eventually (gt_mem_nhds (show 0 < q b / 4 by positivity))] with x hx h1 h2 h3
  obtain ⟨p1, p2⟩ := h.parts hx.le
  have e : 2 * I * x * (star (f b x) * f b x) * φ x = star (f b x) * (straight b φ φ₁ - rest b x * φ x) - f b x * (mirror b φ φ₁ - star (rest b x) * φ x) := by
    rw [← p1, ← p2, abs_of_pos hx]; ring
  have nl : ‖2 * I * x * (star (f b x) * f b x) * φ x‖ = 2 * (x * ‖f b x‖ ^ 2) * ‖φ x‖ := by
    rw [norm_mul, norm_mul, norm_mul, norm_mul, norm_mul, norm_I, norm_star, norm_real, Real.norm_of_nonneg hx.le, Complex.norm_two]; ring
  have nr : ‖star (f b x) * (straight b φ φ₁ - rest b x * φ x) - f b x * (mirror b φ φ₁ - star (rest b x) * φ x)‖ ≤ ‖f b x‖ * (‖straight b φ φ₁‖ + ‖rest b x‖ * ‖φ x‖) + ‖f b x‖ * (‖mirror b φ φ₁‖ + ‖rest b x‖ * ‖φ x‖) := by
    refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
    · rw [norm_mul, norm_star]
      exact mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans (by rw [norm_mul])) (norm_nonneg _)
    · rw [norm_mul]
      exact mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans (by rw [norm_mul, norm_star])) (norm_nonneg _)
  rw [← e, nl] at nr
  have k0 := norm_nonneg (φ x)
  have k1 := mul_le_mul_of_nonneg_right h1.le k0
  have k2 := mul_le_mul_of_nonneg_right h3.le k0
  have k3 : ‖f b x‖ * (‖straight b φ φ₁‖ + ‖mirror b φ φ₁‖) ≤ ‖straight b φ φ₁‖ + ‖mirror b φ φ₁‖ := mul_le_of_le_one_left (by positivity) h2.le
  rw [le_div_iff₀ q0]
  nlinarith

theorem far_part {g X r : ℝ → ℂ} {c : ℂ} (hg : ∀ x, ‖g x‖ = ‖f b x‖) (hr : Tendsto r atTop (𝓝 0)) (h : ∀ x, 0 < x → g x * X x = c - r x) : Tendsto (fun x => ‖X x‖ ^ 2 / (4 * |x|)) atTop (𝓝 (‖c‖ ^ 2 / (4 * q b))) := by
  have q0 := q_pos b
  have h1 := (tendsto_const_nhds (x := c)).sub hr
  rw [sub_zero] at h1
  refine ((h1.norm.pow 2).div ((f_edge b).const_mul 4) (by positivity)).congr' ?_
  filter_upwards [eventually_gt_atTop 0, (f_edge b).eventually (lt_mem_nhds q0)] with x hx h2
  have f0 : 0 < ‖f b x‖ ^ 2 := by
    by_contra h3
    have h4 : ‖f b x‖ ^ 2 = 0 := le_antisymm (not_lt.1 h3) (sq_nonneg _)
    rw [h4, mul_zero] at h2
    exact lt_irrefl _ h2
  show ‖c - r x‖ ^ 2 / (4 * (x * ‖f b x‖ ^ 2)) = ‖X x‖ ^ 2 / (4 * |x|)
  rw [← h x hx, norm_mul, hg, mul_pow, abs_of_pos hx, show 4 * (x * ‖f b x‖ ^ 2) = ‖f b x‖ ^ 2 * (4 * x) by ring, mul_div_mul_left _ _ f0.ne']

/-- **The two parts of every wave at the end.** -/
theorem Flat.far (h : Flat b φ φ₁) : Tendsto (ahead φ φ₁) atTop (𝓝 (‖mirror b φ φ₁‖ ^ 2 / (4 * q b))) ∧ Tendsto (back φ φ₁) atTop (𝓝 (‖straight b φ φ₁‖ ^ 2 / (4 * q b))) := by
  obtain ⟨C, hC⟩ := h.bounded
  have small : ∀ {r : ℝ → ℂ}, (∀ x, ‖r x‖ = ‖rest b x‖) → Tendsto (fun x => r x * φ x) atTop (𝓝 0) := fun {r} hr => by
    have h1 := (tendsto_zero_iff_norm_tendsto_zero.1 (rest_small b)).mul_const C
    rw [zero_mul] at h1
    refine squeeze_zero_norm' ?_ h1
    filter_upwards [hC] with x hx
    rw [norm_mul, hr]; exact mul_le_mul_of_nonneg_left hx (norm_nonneg _)
  exact ⟨far_part (fun x => norm_star (f b x)) (small fun x => norm_star (rest b x)) fun x hx => (h.parts hx.le).1,
    far_part (fun _ => rfl) (small fun _ => rfl) fun x hx => (h.parts hx.le).2⟩

/-! ## 4. The middle, and the quarter-turn -/

theorem conj_zero {s : ℂ} (hs : 0 < s.re) : F ((starRingEnd ℂ) s) 0 = (starRingEnd ℂ) (F s 0) := by
  have h2 : (starRingEnd ℂ) s / 2 = (starRingEnd ℂ) (s / 2) := by rw [map_div₀, map_ofNat]
  have h3 : ((2 : ℝ) : ℂ) ^ ((starRingEnd ℂ) (s / 2)) = (starRingEnd ℂ) (((2 : ℝ) : ℂ) ^ (s / 2)) := by
    rw [cpow_conj _ _ (by rw [arg_ofReal_of_nonneg two_pos.le]; exact Real.pi_pos.ne), conj_ofReal]
  rw [F_zero hs, F_zero (by rwa [conj_re]), h2, h3, Gamma_conj, map_mul, map_mul, map_div₀, map_one, map_ofNat]

theorem turn_zero : turn 0 = 1 := by rw [turn]; simp

theorem f_zero (b : ℝ) : f b 0 = F (sp b) 0 ∧ f1 b 0 = -((1 + I) * F (sp b + 1) 0) := by
  constructor
  · rw [f, turn_zero, one_mul]
  · rw [f1, rest, turn_zero, one_mul, ofReal_zero]; ring

/-- **In the middle the wave for `−b` is the wave for `b`, turned over, with a quarter-turn in its slope.** -/
theorem flip_zero (b : ℝ) : f (-b) 0 = star (f b 0) ∧ f1 (-b) 0 = I * star (f1 b 0) := by
  have e2 : sp (-b) + 1 = (starRingEnd ℂ) (sp b + 1) := by rw [map_add, map_one, sp_neg]
  constructor
  · rw [(f_zero (-b)).1, (f_zero b).1, sp_neg, conj_zero (sp_pos b).1, star_def]
  · rw [(f_zero (-b)).2, (f_zero b).2, e2, conj_zero (sp_pos b).2, star_def, map_neg, map_mul, map_add, map_one, conj_I]
    linear_combination (-((starRingEnd ℂ) (F (sp b + 1) 0))) * I_sq

/-- **In the middle the two flows are the two parts of one number.** -/
theorem middle (b : ℝ) : (star (f b 0) * f1 b 0).im = -q b ∧ (star (f b 0) * f1 b 0).re = -q (-b) := by
  constructor
  · have h := charge_f b 0
    rw [charge] at h; linarith
  · have h := charge_f (-b) 0
    rw [charge, (flip_zero b).1, (flip_zero b).2, star_star] at h
    rw [← h]
    simp only [star_def, mul_im, mul_re, conj_re, conj_im, I_re, I_im]
    ring

/-! ## 5. Every wave that starts forward -/

/-- **More goes on than was sent.** A wave that goes only forward in time at first: at the end the part that goes backward is `e^(−πb)`, and the part that goes forward is `1 + e^(−πb)`. -/
theorem no_spin (h : Flat b φ φ₁) (start : Tendsto (back φ φ₁) atBot (𝓝 0)) :
    Tendsto (back φ φ₁) atTop (𝓝 (Real.exp (-(Real.pi * b)) * charge φ φ₁ 0)) ∧ Tendsto (ahead φ φ₁) atTop (𝓝 ((1 + Real.exp (-(Real.pi * b))) * charge φ φ₁ 0)) := by
  have q0 := q_pos b
  obtain ⟨m1, m2⟩ := middle b
  -- at the start: the wave is the solution turned over and round
  have t : Tendsto (ahead (fun x => φ (-x)) fun x => -φ₁ (-x)) atTop (𝓝 0) := (start.comp tendsto_neg_atTop_atBot).congr fun x => (ahead_reverse x).symm
  have w0 : mirror b (fun x => φ (-x)) (fun x => -φ₁ (-x)) = 0 := by
    have h1 := tendsto_nhds_unique h.reverse.far.1 t
    rw [div_eq_zero_iff] at h1
    rcases h1 with h1 | h1
    · exact norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 h1)
    · exact absurd h1 (by positivity)
  have A : star (f b 0) * φ₁ 0 = -(star (f1 b 0) * φ 0) := by
    have h1 : star (f b 0) * -φ₁ (-0) - star (f1 b 0) * φ (-0) = 0 := w0
    rw [neg_zero] at h1
    linear_combination -h1
  have N0 : 0 < ‖f b 0‖ ^ 2 := by
    refine pow_pos (norm_pos_iff.2 fun h0 => ?_) 2
    rw [h0, star_zero, zero_mul, zero_im] at m1
    linarith
  have nn : ∀ z : ℂ, star z * z = ((‖z‖ ^ 2 : ℝ) : ℂ) := fun z => by rw [star_def, conj_mul']; push_cast; rfl
  -- the two sizes, by the middle
  have e1 : star (f b 0) * straight b φ φ₁ = ((2 * q (-b) : ℝ) : ℂ) * φ 0 := by
    have h1 := add_conj (star (f b 0) * f1 b 0)
    rw [m2] at h1
    have h2 : (starRingEnd ℂ) (star (f b 0) * f1 b 0) = f b 0 * star (f1 b 0) := by rw [map_mul, star_def, conj_conj]
    rw [h2] at h1
    rw [straight]; push_cast at h1 ⊢
    linear_combination f b 0 * A - φ 0 * h1
  have n1 : ‖f b 0‖ ^ 2 * ‖straight b φ φ₁‖ ^ 2 = 4 * q (-b) ^ 2 * ‖φ 0‖ ^ 2 := by
    have h1 := congrArg (fun z => ‖z‖ ^ 2) e1
    simp only [norm_mul, norm_star, norm_real, Real.norm_eq_abs, mul_pow, sq_abs] at h1
    rw [h1]; norm_num
  have n2 : ‖f b 0‖ ^ 2 * charge φ φ₁ 0 = ‖φ 0‖ ^ 2 * q b := by
    have h1 : ((‖f b 0‖ ^ 2 : ℝ) : ℂ) * (star (φ 0) * φ₁ 0) = ((-(‖φ 0‖ ^ 2) : ℝ) : ℂ) * (f b 0 * star (f1 b 0)) := by
      have h2 := nn (φ 0)
      rw [← nn, ofReal_neg, ← h2]
      linear_combination f b 0 * star (φ 0) * A
    have h3 := congrArg im h1
    have h4 : (f b 0 * star (f1 b 0)).im = -(star (f b 0) * f1 b 0).im := by
      simp only [star_def, mul_im, conj_re, conj_im]; ring
    rw [im_ofReal_mul, im_ofReal_mul, h4, m1] at h3
    rw [charge]; linarith
  have E : Real.exp (-(Real.pi * b / 2)) ^ 2 = Real.exp (-(Real.pi * b)) := by rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
  have val : ‖straight b φ φ₁‖ ^ 2 / (4 * q b) = Real.exp (-(Real.pi * b)) * charge φ φ₁ 0 := by
    rw [div_eq_iff (by positivity)]
    refine mul_left_cancel₀ N0.ne' ?_
    rw [n1, q_flip, mul_pow, E]
    linear_combination (-4 * Real.exp (-(Real.pi * b)) * q b) * n2
  have b1 := h.far.2
  rw [val] at b1
  refine ⟨b1, ?_⟩
  have b2 := b1.add_const (charge φ φ₁ 0)
  rw [show Real.exp (-(Real.pi * b)) * charge φ φ₁ 0 + charge φ φ₁ 0 = (1 + Real.exp (-(Real.pi * b))) * charge φ φ₁ 0 by ring] at b2
  refine b2.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with x hx
  have h1 := charge_split (φ := φ) (φ₁ := φ₁) hx.ne'
  rw [h.charge_kept x 0] at h1
  linarith

/-- **There are such waves**, and not only the empty one. -/
theorem starts (b : ℝ) : ∃ φ φ₁, Flat b φ φ₁ ∧ Tendsto (back φ φ₁) atBot (𝓝 0) ∧ 0 < charge φ φ₁ 0 := by
  refine ⟨_, _, (f_flat b).conj.reverse, ?_, ?_⟩
  · have h1 := (f_flat b).conj.far.1
    have h2 : mirror b (fun x => star (f b x)) (fun x => star (f1 b x)) = 0 := by rw [mirror]; ring
    rw [h2, norm_zero, zero_pow two_ne_zero, zero_div] at h1
    refine (h1.comp tendsto_neg_atBot_atTop).congr fun x => ?_
    have h3 := ahead_reverse (φ := fun x => star (f b (-x))) (φ₁ := fun x => -star (f1 b (-x))) (-x)
    simp only [neg_neg] at h3
    exact h3
  · obtain ⟨m1, -⟩ := middle b
    have q0 := q_pos b
    show 0 < -(star (star (f b (-0))) * -star (f1 b (-0))).im
    rw [neg_zero, star_star]
    have h4 : (f b 0 * -star (f1 b 0)).im = (star (f b 0) * f1 b 0).im := by
      simp only [star_def, mul_im, neg_re, neg_im, conj_re, conj_im]; ring
    rw [h4, m1]; linarith

end every

/-! ## 6. In the field -/

/-- **A plane wave of a particle without spin** of mass `m`, with the momentum `p`, in a uniform field of force `ε` along the third direction: `χ'' = −(m² + p₁² + p₂² + (p₃ + εt)²) χ`. -/
structure InField (m ε : ℝ) (p : Fin 3 → ℝ) (χ χ₁ : ℝ → ℂ) : Prop where
  one : ∀ t, HasDerivAt χ (χ₁ t) t
  two : ∀ t, HasDerivAt χ₁ (-((m ^ 2 + p 0 ^ 2 + p 1 ^ 2 + (p 2 + ε * t) ^ 2 : ℝ) : ℂ) * χ t) t

/-- The part that goes forward in time, and the part that goes backward. -/
def forth (ε k : ℝ) (χ χ₁ : ℝ → ℂ) (t : ℝ) : ℝ := ‖χ₁ t - I * ((|k + ε * t| : ℝ) : ℂ) * χ t‖ ^ 2 / (4 * |k + ε * t|)

def away (ε k : ℝ) (χ χ₁ : ℝ → ℂ) (t : ℝ) : ℝ := ‖χ₁ t + I * ((|k + ε * t| : ℝ) : ℂ) * χ t‖ ^ 2 / (4 * |k + ε * t|)

/-- **The number for a particle without spin is the electron's.** Of every wave that goes only forward in time at first, `share` comes to go backward: as many pairs are made. What goes on is `1 + share`, where the electron has `1 − share`. -/
theorem without_spin {m ε : ℝ} (hε : 0 < ε) {p : Fin 3 → ℝ} {χ χ₁ : ℝ → ℂ} (h : InField m ε p χ χ₁) (start : Tendsto (away ε (p 2) χ χ₁) atBot (𝓝 0)) :
    Tendsto (away ε (p 2) χ χ₁) atTop (𝓝 (HowOften.share m ε (p 0) (p 1) * charge χ χ₁ 0)) ∧
      Tendsto (forth ε (p 2) χ χ₁) atTop (𝓝 ((1 + HowOften.share m ε (p 0) (p 1)) * charge χ χ₁ 0)) := by
  obtain ⟨a, a0, ha⟩ : ∃ a : ℝ, 0 < a ∧ a * a = ε := ⟨√ε, Real.sqrt_pos.2 hε, Real.mul_self_sqrt hε.le⟩
  have a0' := a0.ne'
  set τ : ℝ → ℝ := fun x => x / a - p 2 / ε with hτ
  have t1 : ∀ x, p 2 + ε * τ x = a * x := fun x => by
    rw [hτ]; simp only [← ha]; field_simp; ring
  have dτ : ∀ x, HasDerivAt τ a⁻¹ x := fun x => by
    have := ((hasDerivAt_id x).div_const a).sub_const (p 2 / ε)
    rwa [one_div] at this
  set φ : ℝ → ℂ := fun x => χ (τ x) with hφ
  set φ₁ : ℝ → ℂ := fun x => ((a⁻¹ : ℝ) : ℂ) * χ₁ (τ x) with hφ₁
  have key : ∀ x, a⁻¹ * (a⁻¹ * (m ^ 2 + p 0 ^ 2 + p 1 ^ 2 + (p 2 + ε * τ x) ^ 2)) = (m ^ 2 + p 0 ^ 2 + p 1 ^ 2) / ε + x ^ 2 := fun x => by
    rw [t1, ← ha]; field_simp
  have H : Flat ((m ^ 2 + p 0 ^ 2 + p 1 ^ 2) / ε) φ φ₁ := by
    constructor
    · intro x
      refine ((h.one (τ x)).scomp x (dτ x)).congr_deriv ?_
      rw [real_smul]
    · intro x
      refine (((h.two (τ x)).scomp x (dτ x)).const_mul ((a⁻¹ : ℝ) : ℂ)).congr_deriv ?_
      rw [real_smul, ← key x, ofReal_mul a⁻¹, ofReal_mul a⁻¹]; ring
  have size : ∀ (σ : ℂ) (x : ℝ), ‖φ₁ x + σ * (I * ((|x| : ℝ) : ℂ) * φ x)‖ ^ 2 / (4 * |x|) = a⁻¹ * (‖χ₁ (τ x) + σ * (I * ((|p 2 + ε * τ x| : ℝ) : ℂ) * χ (τ x))‖ ^ 2 / (4 * |p 2 + ε * τ x|)) := fun σ x => by
    have e : φ₁ x + σ * (I * ((|x| : ℝ) : ℂ) * φ x) = ((a⁻¹ : ℝ) : ℂ) * (χ₁ (τ x) + σ * (I * ((|p 2 + ε * τ x| : ℝ) : ℂ) * χ (τ x))) := by
      have hc : (a : ℂ) ≠ 0 := ofReal_ne_zero.2 a0'
      rw [t1, abs_mul, abs_of_pos a0, hφ, hφ₁]; push_cast; field_simp
    rw [e, norm_mul, mul_pow, norm_real, Real.norm_of_nonneg (inv_pos.2 a0).le, t1, abs_mul, abs_of_pos a0]
    generalize ‖χ₁ (τ x) + σ * (I * ((a * |x| : ℝ) : ℂ) * χ (τ x))‖ ^ 2 = N
    rw [div_eq_mul_inv, div_eq_mul_inv, mul_inv, mul_inv, mul_inv]; ring
  have sb : ∀ x, back φ φ₁ x = a⁻¹ * away ε (p 2) χ χ₁ (τ x) := fun x => by
    have := size 1 x
    simp only [one_mul] at this
    exact this
  have sa : ∀ x, ahead φ φ₁ x = a⁻¹ * forth ε (p 2) χ χ₁ (τ x) := fun x => by
    have := size (-1) x
    simp only [neg_one_mul, ← sub_eq_add_neg] at this
    exact this
  have top : Tendsto (fun t : ℝ => a * t + p 2 / a) atTop atTop := tendsto_atTop_add_const_right _ _ (tendsto_id.const_mul_atTop a0)
  have bot : Tendsto τ atBot atBot := by
    have := tendsto_atBot_add_const_right atBot (-(p 2 / ε)) (tendsto_id.atBot_div_const a0)
    exact this
  have inv : ∀ t, τ (a * t + p 2 / a) = t := fun t => by
    have := t1 (a * t + p 2 / a)
    have e : a * (a * t + p 2 / a) = ε * t + p 2 := by rw [← ha]; field_simp
    rw [e] at this
    exact mul_left_cancel₀ hε.ne' (by linarith)
  have s0 : Tendsto (back φ φ₁) atBot (𝓝 0) := by
    have := (start.comp bot).const_mul a⁻¹
    rw [mul_zero] at this
    exact this.congr fun x => (sb x).symm
  have c0 : charge φ φ₁ 0 = a⁻¹ * charge χ χ₁ 0 := by
    rw [H.charge_kept 0 (a * 0 + p 2 / a), charge, charge]
    show -(star (χ (τ (a * 0 + p 2 / a))) * (((a⁻¹ : ℝ) : ℂ) * χ₁ (τ (a * 0 + p 2 / a)))).im = _
    rw [inv, mul_left_comm, im_ofReal_mul]; ring
  obtain ⟨r1, r2⟩ := no_spin H s0
  rw [c0] at r1 r2
  have fin : ∀ {u v : ℝ → ℝ} {N : ℝ}, (∀ x, u x = a⁻¹ * v (τ x)) → Tendsto u atTop (𝓝 (N * (a⁻¹ * charge χ χ₁ 0))) → Tendsto v atTop (𝓝 (N * charge χ χ₁ 0)) := fun {u v N} huv hu => by
    have h1 := (hu.comp top).const_mul a
    rw [show a * (N * (a⁻¹ * charge χ χ₁ 0)) = N * charge χ χ₁ 0 by field_simp] at h1
    refine h1.congr fun t => ?_
    show a * u (a * t + p 2 / a) = v t
    rw [huv, inv, mul_inv_cancel_left₀ a0']
  exact ⟨fin sb r1, fin sa r2⟩

end RH.ShrinkingPair.SpinlessField

end

#print axioms RH.ShrinkingPair.SpinlessField.charge_split
#print axioms RH.ShrinkingPair.SpinlessField.Flat.charge_kept
#print axioms RH.ShrinkingPair.SpinlessField.watson
#print axioms RH.ShrinkingPair.SpinlessField.tilt_conj
#print axioms RH.ShrinkingPair.SpinlessField.q_flip
#print axioms RH.ShrinkingPair.SpinlessField.flip_zero
#print axioms RH.ShrinkingPair.SpinlessField.charge_f
#print axioms RH.ShrinkingPair.SpinlessField.middle
#print axioms RH.ShrinkingPair.SpinlessField.no_spin
#print axioms RH.ShrinkingPair.SpinlessField.starts
#print axioms RH.ShrinkingPair.SpinlessField.without_spin
