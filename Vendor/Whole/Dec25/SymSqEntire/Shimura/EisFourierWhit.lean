import Vendor.Whole.Dec25.SymSqEntire.Shimura.Interface
import OAI.NumberTheory.ExtendedRiemannHypothesis.HolomorphicIntegral
import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# The Whittaker integrals of the weight-½ Eisenstein series, continued by integration by parts

With `hW a b t = (t + i)^{−a} (t − i)^{−b}` and `whW a b T = ∫ hW a b t · e(−Tt) dt`, the interface's `whitInt T u` is
`whW (u + ½) u T` (`whitInt_eq`). The derivative of `hW a b` is `−a hW (a+1) b − b hW a (b+1)`, so one integration by parts
raises `a + b` by one. Iterated (`wS k`), this continues `whW` in `u` as far to the left as wanted when `T ≠ 0`:
* `wS_succ_eq`: `wS (k+1) = wS k` where `Re (a+b) + k > 1`;
* `wS_bound`: `‖wS k a b T‖ ≤ C |T|^{−k}`, `C` uniform for `a, b` bounded and `Re (a+b) + k ≥ r > 1`;
* `wS_differentiableOn`, `wS_continuousOn`: holomorphic in `u`, continuous in `T ≠ 0`.
At `T = 0` the same integration by parts with `(t + i) − (t − i) = 2i` gives the recurrence `whW_zero_rec`,
`(a + b) W(a+1, b, 0) = −2ib W(a+1, b+1, 0)`, whose only pole on the way to `Re u > 0` is `u = ¼`.

`vS T u` is the continued Whittaker integral: `vS_eq` (`= whitInt T u` for `Re u > 1`), `vS_bound`, `vS_zero_differentiableOn`,
`vS_differentiableOn`.

**Used by name.** `whitInt` (`Interface.lean`); dominated holomorphy under the integral
`OAI.NumberTheory.ExtendedRiemannHypothesis.HolomorphicIntegral.differentiableAt_integral`
(`Ports/OpenaiErh/OAI/NumberTheory/ExtendedRiemannHypothesis/HolomorphicIntegral.lean`); Mathlib's
`integral_eq_zero_of_hasDerivAt_of_integrable`, `integrable_rpow_neg_one_add_norm_sq`. **New**: the rest.
-/

set_option autoImplicit false

namespace RH.GravityLaw.SymSqEntireProof.Shimura.EisF

open Complex MeasureTheory Filter Topology Set

noncomputable section

/-- `(t + i)^{−a} (t − i)^{−b}`. -/
def hW (a b : ℂ) (t : ℝ) : ℂ := ((t : ℂ) + I) ^ (-a) * ((t : ℂ) - I) ^ (-b)

/-- `e(−Tt)`. -/
def eN (T t : ℝ) : ℂ := cexp (-(2 * Real.pi * I * ((T * t : ℝ) : ℂ)))

/-- `∫ (t + i)^{−a} (t − i)^{−b} e(−Tt) dt`. -/
def whW (a b : ℂ) (T : ℝ) : ℂ := ∫ t : ℝ, hW a b t * eN T t

theorem tI_ne (t : ℝ) : (t : ℂ) + I ≠ 0 := fun h => by simpa using congrArg Complex.im h

theorem tI_ne' (t : ℝ) : (t : ℂ) - I ≠ 0 := fun h => by simpa using congrArg Complex.im h

theorem norm_tI (t : ℝ) : ‖(t : ℂ) + I‖ = Real.sqrt (1 + ‖t‖ ^ 2) := by
  have := Complex.norm_add_mul_I t 1
  rw [Real.norm_eq_abs, sq_abs]
  simpa [add_comm] using this

theorem norm_tI' (t : ℝ) : ‖(t : ℂ) - I‖ = Real.sqrt (1 + ‖t‖ ^ 2) := by
  have := Complex.norm_add_mul_I t (-1)
  rw [Real.norm_eq_abs, sq_abs]
  simpa [add_comm, sub_eq_add_neg] using this

theorem norm_eN (T t : ℝ) : ‖eN T t‖ = 1 := by
  unfold eN
  rw [show -(2 * (Real.pi : ℂ) * I * ((T * t : ℝ) : ℂ)) = ((-(2 * Real.pi * (T * t)) : ℝ) : ℂ) * I by push_cast; ring]
  exact Complex.norm_exp_ofReal_mul_I _

theorem norm_cpow_bound {z : ℂ} (hz : z ≠ 0) (w : ℂ) :
    ‖z ^ (-w)‖ ≤ ‖z‖ ^ (-w.re) * Real.exp (Real.pi * |w.im|) := by
  rw [Complex.norm_cpow_of_ne_zero hz, div_eq_mul_inv, ← Real.exp_neg, Complex.neg_re]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (by positivity)
  have h1 : |Complex.arg z * w.im| ≤ Real.pi * |w.im| := by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_right (Complex.abs_arg_le_pi z) (abs_nonneg _)
  have := le_abs_self (Complex.arg z * w.im)
  simp only [Complex.neg_im]
  linarith

theorem norm_hW_le (a b : ℂ) (t : ℝ) {r : ℝ} (hr : r ≤ a.re + b.re) :
    ‖hW a b t‖ ≤ Real.exp (Real.pi * (|a.im| + |b.im|)) * (1 + ‖t‖ ^ 2) ^ (-r / 2) := by
  have hp : (1 : ℝ) ≤ 1 + ‖t‖ ^ 2 := by nlinarith [sq_nonneg ‖t‖]
  have h0 : (0 : ℝ) < 1 + ‖t‖ ^ 2 := by linarith
  unfold hW
  rw [norm_mul]
  have ha := norm_cpow_bound (tI_ne t) a
  have hb := norm_cpow_bound (tI_ne' t) b
  rw [norm_tI, Real.sqrt_eq_rpow, ← Real.rpow_mul h0.le] at ha
  rw [norm_tI', Real.sqrt_eq_rpow, ← Real.rpow_mul h0.le] at hb
  refine (mul_le_mul ha hb (norm_nonneg _) (by positivity)).trans ?_
  have e : (1 + ‖t‖ ^ 2) ^ (1 / 2 * -a.re) * Real.exp (Real.pi * |a.im|) *
      ((1 + ‖t‖ ^ 2) ^ (1 / 2 * -b.re) * Real.exp (Real.pi * |b.im|)) =
      Real.exp (Real.pi * (|a.im| + |b.im|)) * (1 + ‖t‖ ^ 2) ^ (-(a.re + b.re) / 2) := by
    rw [mul_add, Real.exp_add, show -(a.re + b.re) / 2 = 1 / 2 * -a.re + 1 / 2 * -b.re by ring, Real.rpow_add h0]
    ring
  rw [e]
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hp (by linarith)) (by positivity)

theorem hasDerivAt_hW (a b : ℂ) (t : ℝ) :
    HasDerivAt (hW a b) (-a * hW (a + 1) b t - b * hW a (b + 1) t) t := by
  have h1 : HasDerivAt (fun t : ℝ => (t : ℂ) + I) 1 t := (Complex.ofRealCLM.hasDerivAt (x := t)).add_const I
  have h2 : HasDerivAt (fun t : ℝ => (t : ℂ) - I) 1 t := (Complex.ofRealCLM.hasDerivAt (x := t)).sub_const I
  have s1 : (t : ℂ) + I ∈ Complex.slitPlane := Or.inr (by simp)
  have s2 : (t : ℂ) - I ∈ Complex.slitPlane := Or.inr (by simp)
  have k1 := ((hasDerivAt_id' ((t : ℂ) + I)).cpow_const (c := -a) s1).comp t h1
  have k2 := ((hasDerivAt_id' ((t : ℂ) - I)).cpow_const (c := -b) s2).comp t h2
  have := k1.mul k2
  refine this.congr_deriv ?_
  unfold hW
  simp only [Function.comp]
  rw [show -(a + 1) = -a - 1 by ring, show -(b + 1) = -b - 1 by ring]
  ring

theorem continuous_hW (a b : ℂ) : Continuous (hW a b) :=
  continuous_iff_continuousAt.2 fun t => (hasDerivAt_hW a b t).continuousAt

theorem hasDerivAt_eN (T t : ℝ) : HasDerivAt (eN T) (-(2 * Real.pi * I * T) * eN T t) t := by
  have h1 : HasDerivAt (fun t : ℝ => (t : ℂ)) 1 t := Complex.ofRealCLM.hasDerivAt (x := t)
  have h2 : HasDerivAt (fun t : ℝ => -(2 * (Real.pi : ℂ) * I * ((T * t : ℝ) : ℂ))) (-(2 * Real.pi * I * T)) t := by
    have := h1.const_mul (-(2 * (Real.pi : ℂ) * I * T))
    rw [mul_one] at this
    refine this.congr_of_eventuallyEq (Eventually.of_forall fun x => ?_)
    push_cast
    ring
  refine h2.cexp.congr_deriv ?_
  unfold eN
  ring

theorem continuous_eN (T : ℝ) : Continuous (eN T) :=
  continuous_iff_continuousAt.2 fun t => (hasDerivAt_eN T t).continuousAt

theorem integrable_jap {r : ℝ} (hr : 1 < r) : Integrable (fun t : ℝ => (1 + ‖t‖ ^ 2) ^ (-r / 2)) :=
  integrable_rpow_neg_one_add_norm_sq (by simpa using hr)

theorem norm_hW_eN_le (a b : ℂ) (T t : ℝ) {r : ℝ} (hr : r ≤ a.re + b.re) :
    ‖hW a b t * eN T t‖ ≤ Real.exp (Real.pi * (|a.im| + |b.im|)) * (1 + ‖t‖ ^ 2) ^ (-r / 2) := by
  rw [norm_mul, norm_eN, mul_one]
  exact norm_hW_le a b t hr

theorem integrable_hW (a b : ℂ) (T : ℝ) (h : 1 < a.re + b.re) : Integrable (fun t => hW a b t * eN T t) :=
  ((integrable_jap h).const_mul _).mono' ((continuous_hW a b).mul (continuous_eN T)).aestronglyMeasurable
    (Eventually.of_forall fun t => norm_hW_eN_le a b T t le_rfl)

/-- `|whW a b T| ≤ e^{π(|Im a| + |Im b|)} ∫ (1 + t²)^{−r/2}`. -/
theorem norm_whW_le (a b : ℂ) (T : ℝ) {r : ℝ} (h1 : 1 < r) (hr : r ≤ a.re + b.re) :
    ‖whW a b T‖ ≤ Real.exp (Real.pi * (|a.im| + |b.im|)) * ∫ t : ℝ, (1 + ‖t‖ ^ 2) ^ (-r / 2) := by
  rw [← integral_const_mul]
  exact norm_integral_le_of_norm_le ((integrable_jap h1).const_mul _)
    (Eventually.of_forall fun t => norm_hW_eN_le a b T t hr)

/-- One integration by parts. -/
theorem whW_parts (a b : ℂ) (T : ℝ) (h : 1 < a.re + b.re) :
    (2 * Real.pi * I * T) * whW a b T = -a * whW (a + 1) b T - b * whW a (b + 1) T := by
  have i0 := integrable_hW a b T h
  have i1 := integrable_hW (a + 1) b T (by simp; linarith)
  have i2 := integrable_hW a (b + 1) T (by simp; linarith)
  have hd : ∀ t : ℝ, HasDerivAt (fun t => hW a b t * eN T t)
      (-a * (hW (a + 1) b t * eN T t) - b * (hW a (b + 1) t * eN T t)
        - (2 * Real.pi * I * T) * (hW a b t * eN T t)) t := fun t => by
    refine ((hasDerivAt_hW a b t).mul (hasDerivAt_eN T t)).congr_deriv ?_
    ring
  have hs : Integrable (fun t => -a * (hW (a + 1) b t * eN T t) - b * (hW a (b + 1) t * eN T t)) :=
    (i1.const_mul _).sub (i2.const_mul _)
  have hz := integral_eq_zero_of_hasDerivAt_of_integrable hd
    (hs.sub (i0.const_mul _)) i0
  rw [integral_sub hs (i0.const_mul _),
    integral_sub (i1.const_mul _) (i2.const_mul _), integral_const_mul, integral_const_mul, integral_const_mul] at hz
  unfold whW
  linear_combination -hz

/-- At `T = 0`: `(a + b) W(a+1, b) = −2ib W(a+1, b+1)`. -/
theorem whW_zero_rec (a b : ℂ) (h : 1 < a.re + b.re) :
    (a + b) * whW (a + 1) b 0 = -(2 * I * b) * whW (a + 1) (b + 1) 0 := by
  have h0 := whW_parts a b 0 h
  have i1 := integrable_hW (a + 1) b 0 (by simp; linarith)
  have i2 := integrable_hW (a + 1) (b + 1) 0 (by simp; linarith)
  have e : whW a (b + 1) 0 = whW (a + 1) b 0 + 2 * I * whW (a + 1) (b + 1) 0 := by
    unfold whW
    rw [← integral_const_mul, ← integral_add i1 (i2.const_mul _)]
    refine integral_congr_ae (Eventually.of_forall fun t => ?_)
    simp only [hW]
    have e1 : ((t : ℂ) + I) ^ (-a) = ((t : ℂ) + I) ^ (-(a + 1)) * ((t : ℂ) + I) := by
      rw [show -a = -(a + 1) + 1 by ring, Complex.cpow_add _ _ (tI_ne t), Complex.cpow_one]
    have e2 : ((t : ℂ) - I) ^ (-b) = ((t : ℂ) - I) ^ (-(b + 1)) * ((t : ℂ) - I) := by
      rw [show -b = -(b + 1) + 1 by ring, Complex.cpow_add _ _ (tI_ne' t), Complex.cpow_one]
    rw [e1, e2]
    ring
  rw [e] at h0
  simp only [ofReal_zero, mul_zero, zero_mul] at h0
  linear_combination h0

/-! ## The iterated integrations by parts -/

/-- `whW` after `k` integrations by parts. -/
def wS : ℕ → ℂ → ℂ → ℝ → ℂ
  | 0, a, b, T => whW a b T
  | k + 1, a, b, T => (2 * Real.pi * I * T)⁻¹ * (-a * wS k (a + 1) b T - b * wS k a (b + 1) T)

theorem twoPiT_ne {T : ℝ} (hT : T ≠ 0) : (2 * Real.pi * I * T : ℂ) ≠ 0 := by
  have : (T : ℂ) ≠ 0 := ofReal_ne_zero.2 hT
  have := Complex.two_pi_I_ne_zero
  exact mul_ne_zero this ‹_›

theorem wS_succ_eq {T : ℝ} (hT : T ≠ 0) (k : ℕ) :
    ∀ a b : ℂ, 1 < a.re + b.re + k → wS (k + 1) a b T = wS k a b T := by
  induction k with
  | zero =>
    intro a b h
    have := whW_parts a b T (by simpa using h)
    simp only [wS]
    rw [← this, inv_mul_cancel_left₀ (twoPiT_ne hT)]
  | succ k ih =>
    intro a b h
    push_cast at h
    rw [wS, ih (a + 1) b (by simp; linarith), ih a (b + 1) (by simp; linarith), ← wS]

/-- All the continuations agree with the first one. -/
theorem wS_one_eq {T : ℝ} (hT : T ≠ 0) (a b : ℂ) (h : 0 < a.re + b.re) (k : ℕ) : wS (k + 1) a b T = wS 1 a b T := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [wS_succ_eq hT (k + 1) a b (by push_cast; have : (0 : ℝ) ≤ k := k.cast_nonneg; linarith), ih]

theorem wS_bound (k : ℕ) : ∀ (M r : ℝ), 1 < r → ∃ C : ℝ, 0 ≤ C ∧ ∀ (a b : ℂ) (T : ℝ), T ≠ 0 → ‖a‖ ≤ M → ‖b‖ ≤ M →
    r ≤ a.re + b.re + k → ‖wS k a b T‖ ≤ C * (|T| ^ k)⁻¹ := by
  induction k with
  | zero =>
    intro M r hr
    refine ⟨Real.exp (Real.pi * (M + M)) * ∫ t : ℝ, (1 + ‖t‖ ^ 2) ^ (-r / 2),
      mul_nonneg (Real.exp_nonneg _) (integral_nonneg fun t => by positivity), fun a b T _ ha hb h => ?_⟩
    simp only [wS, pow_zero, inv_one, mul_one]
    refine (norm_whW_le a b T hr (by simpa using h)).trans
      (mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left ?_ Real.pi_pos.le))
        (integral_nonneg fun t => by positivity))
    exact add_le_add ((Complex.abs_im_le_norm a).trans ha) ((Complex.abs_im_le_norm b).trans hb)
  | succ k ih =>
    intro M r hr
    obtain ⟨C, hC, h⟩ := ih (|M| + 1) r hr
    refine ⟨|M| * C + |M| * C, by positivity, fun a b T hT ha hb hab => ?_⟩
    push_cast at hab
    have hM := le_abs_self M
    have n1 : ∀ c : ℂ, ‖c‖ ≤ M → ‖c + 1‖ ≤ |M| + 1 := fun c hc =>
      (norm_add_le _ _).trans (by rw [norm_one]; linarith)
    have b1 := h (a + 1) b T hT (n1 a ha) (by linarith) (by simp; linarith)
    have b2 := h a (b + 1) T hT (by linarith) (n1 b hb) (by simp; linarith)
    have hTp : 0 < |T| := abs_pos.2 hT
    have hn : ‖(2 * Real.pi * I * T : ℂ)⁻¹‖ ≤ |T|⁻¹ := by
      rw [norm_inv]
      refine inv_anti₀ hTp ?_
      simp only [norm_mul, Complex.norm_I, Complex.norm_real, Real.norm_eq_abs, Complex.norm_ofNat, mul_one,
        abs_of_pos Real.pi_pos]
      nlinarith [Real.pi_gt_three]
    rw [wS, norm_mul]
    have hs : ‖-a * wS k (a + 1) b T - b * wS k a (b + 1) T‖ ≤ (|M| * C + |M| * C) * (|T| ^ k)⁻¹ := by
      refine (norm_sub_le _ _).trans ?_
      rw [norm_mul, norm_mul, norm_neg, add_mul, mul_assoc |M|]
      exact add_le_add (mul_le_mul (ha.trans hM) b1 (norm_nonneg _) (abs_nonneg _))
        (mul_le_mul (hb.trans hM) b2 (norm_nonneg _) (abs_nonneg _))
    refine (mul_le_mul hn hs (norm_nonneg _) (by positivity)).trans (le_of_eq ?_)
    rw [pow_succ, mul_inv]
    ring

theorem whW_differentiableOn (α β : ℂ) (T : ℝ) :
    DifferentiableOn ℂ (fun u => whW (α + u) (β + u) T) {u | 1 < (α + u).re + (β + u).re} := by
  intro u₀ hu₀
  simp only [mem_setOf_eq, add_re] at hu₀
  obtain ⟨r, hr1, hr2⟩ := exists_between hu₀
  have hs : {u : ℂ | r < (α.re + u.re) + (β.re + u.re)} ∩ Metric.ball u₀ 1 ∈ 𝓝 u₀ := by
    refine inter_mem ((isOpen_lt continuous_const (by fun_prop)).mem_nhds hr2) (Metric.ball_mem_nhds _ one_pos)
  refine (OAI.NumberTheory.ExtendedRiemannHypothesis.HolomorphicIntegral.differentiableAt_integral hs
    (f := fun u t => hW (α + u) (β + u) t * eN T t)
    (b := fun t => Real.exp (Real.pi * ((|α.im| + (|u₀.im| + 1)) + (|β.im| + (|u₀.im| + 1)))) *
      (1 + ‖t‖ ^ 2) ^ (-r / 2))
    (fun z _ => ((continuous_hW _ _).mul (continuous_eN T)).aestronglyMeasurable)
    ((integrable_jap hr1).const_mul _) (Eventually.of_forall fun t z hz => ⟨?_, ?_⟩)).differentiableWithinAt
  · unfold hW
    refine ((DifferentiableAt.const_cpow (by fun_prop) (Or.inl (tI_ne t))).mul
      (DifferentiableAt.const_cpow (by fun_prop) (Or.inl (tI_ne' t)))).mul_const _
  · have hz1 : r < (α.re + z.re) + (β.re + z.re) := hz.1
    have hz2 : |z.im| ≤ |u₀.im| + 1 := by
      have h1 : ‖z - u₀‖ < 1 := by simpa [dist_eq_norm] using hz.2
      have h2 := Complex.abs_im_le_norm (z - u₀)
      have h3 := abs_sub_abs_le_abs_sub z.im u₀.im
      rw [Complex.sub_im] at h2
      linarith
    refine (norm_hW_eN_le _ _ T t (by simpa using hz1.le)).trans
      (mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left ?_ Real.pi_pos.le)) (by positivity))
    simp only [add_im]
    have h1 := abs_add_le α.im z.im
    have h2 := abs_add_le β.im z.im
    linarith

theorem wS_differentiableOn (T : ℝ) (k : ℕ) : ∀ α β : ℂ,
    DifferentiableOn ℂ (fun u => wS k (α + u) (β + u) T) {u | 1 < (α + u).re + (β + u).re + k} := by
  induction k with
  | zero =>
    intro α β
    simpa [wS] using whW_differentiableOn α β T
  | succ k ih =>
    intro α β
    have h1 := (ih (α + 1) β).mono (s := {u : ℂ | 1 < (α + u).re + (β + u).re + ((k + 1 : ℕ) : ℝ)}) (by
      intro u hu; simp at hu ⊢; linarith)
    have h2 := (ih α (β + 1)).mono (s := {u : ℂ | 1 < (α + u).re + (β + u).re + ((k + 1 : ℕ) : ℝ)}) (by
      intro u hu; simp at hu ⊢; linarith)
    simp only [wS]
    simp only [add_right_comm _ (1 : ℂ)] at h1 h2
    refine DifferentiableOn.const_mul (((DifferentiableOn.neg (by fun_prop)).mul h1).sub
      (DifferentiableOn.mul (by fun_prop) h2)) _

theorem whW_continuous (a b : ℂ) (h : 1 < a.re + b.re) : Continuous (whW a b) := by
  refine continuous_of_dominated (fun T => ((continuous_hW a b).mul (continuous_eN T)).aestronglyMeasurable)
    (fun T => Eventually.of_forall fun t => norm_hW_eN_le a b T t le_rfl) ((integrable_jap h).const_mul _)
    (Eventually.of_forall fun t => ?_)
  unfold eN
  fun_prop

theorem wS_continuousOn (k : ℕ) : ∀ a b : ℂ, 1 < a.re + b.re + k → ContinuousOn (wS k a b) {T | T ≠ 0} := by
  induction k with
  | zero =>
    intro a b h
    exact (whW_continuous a b (by simpa using h)).continuousOn
  | succ k ih =>
    intro a b h
    push_cast at h
    have h1 := ih (a + 1) b (by simp; linarith)
    have h2 := ih a (b + 1) (by simp; linarith)
    refine ContinuousOn.mul (ContinuousOn.inv₀ (by fun_prop) fun T hT => twoPiT_ne hT) ?_
    exact (continuousOn_const.mul h1).sub (continuousOn_const.mul h2)

/-! ## The interface's Whittaker integral and its continuation -/

theorem tI_cpow (t : ℝ) (u : ℂ) :
    ((t ^ 2 + 1 : ℝ) : ℂ) ^ (-u) = ((t : ℂ) + I) ^ (-u) * ((t : ℂ) - I) ^ (-u) := by
  have e : ((t ^ 2 + 1 : ℝ) : ℂ) = ((t : ℂ) + I) * ((t : ℂ) - I) := by
    push_cast
    linear_combination Complex.I_sq
  have hc : (t : ℂ) - I = (starRingEnd ℂ) ((t : ℂ) + I) := by simp [sub_eq_add_neg]
  have ha : Complex.arg ((t : ℂ) + I) ≠ Real.pi := by
    intro h
    have := (Complex.arg_eq_pi_iff.1 h).2
    simp at this
  have hs : Complex.arg ((t : ℂ) + I) + Complex.arg ((t : ℂ) - I) ∈ Set.Ioc (-Real.pi) Real.pi := by
    rw [hc, Complex.arg_conj, if_neg ha, add_neg_cancel]
    exact ⟨by linarith [Real.pi_pos], Real.pi_pos.le⟩
  rw [e, Complex.cpow_def_of_ne_zero (mul_ne_zero (tI_ne t) (tI_ne' t)), Complex.log_mul (tI_ne t) (tI_ne' t) hs,
    Complex.cpow_def_of_ne_zero (tI_ne t), Complex.cpow_def_of_ne_zero (tI_ne' t), ← Complex.exp_add]
  congr 1
  ring

theorem whitInt_eq (T : ℝ) (u : ℂ) : whitInt T u = whW (1 / 2 + u) (0 + u) T := by
  unfold whitInt whW
  refine integral_congr_ae (Eventually.of_forall fun t => ?_)
  simp only [hW, eN]
  rw [tI_cpow, zero_add, show -(1 / 2 + u) = -(1 / 2) + -u by ring, Complex.cpow_add _ _ (tI_ne t)]
  ring

/-- The Whittaker integral `whitInt T u`, continued to `Re u > 0` (for `T = 0` with the pole at `¼`). -/
def vS (T : ℝ) (u : ℂ) : ℂ :=
  if T = 0 then -(2 * I * u) * whW (1 / 2 + u) (1 + u) 0 / (2 * u - 1 / 2) else wS 1 (1 / 2 + u) (0 + u) T

theorem vS_eq (T : ℝ) (u : ℂ) (hu : 1 < u.re) : vS T u = whitInt T u := by
  rw [whitInt_eq]
  unfold vS
  split_ifs with hT
  · subst hT
    have h := whW_zero_rec (u - 1 / 2) u (by simp; norm_num; linarith)
    have hne : 2 * u - 1 / 2 ≠ 0 := by
      intro h0
      have := congrArg Complex.re h0
      norm_num at this
      linarith
    rw [show u - 1 / 2 + 1 = 1 / 2 + u by ring, show u - 1 / 2 + u = 2 * u - 1 / 2 by ring,
      show u + 1 = 1 + u by ring] at h
    rw [← h, zero_add, mul_div_cancel_left₀ _ hne]
  · exact wS_succ_eq hT 0 _ _ (by simp; norm_num; linarith)

theorem vS_zero_differentiableOn : DifferentiableOn ℂ (vS 0) {u | 0 < u.re ∧ u ≠ 1 / 4} := by
  have h := (whW_differentiableOn (1 / 2) 1 0).mono (s := {u : ℂ | 0 < u.re ∧ u ≠ 1 / 4}) (by
    intro u hu; have := hu.1; simp; norm_num; linarith)
  have e : vS 0 = fun u => -(2 * I * u) * whW (1 / 2 + u) (1 + u) 0 / (2 * u - 1 / 2) := by
    funext u; simp [vS]
  rw [e]
  refine DifferentiableOn.div (DifferentiableOn.mul (by fun_prop) h) (by fun_prop) fun u hu h0 => hu.2 ?_
  linear_combination (1 / 2 : ℂ) * h0

theorem vS_differentiableOn {T : ℝ} (hT : T ≠ 0) : DifferentiableOn ℂ (vS T) {u | 0 < u.re} := by
  have h := (wS_differentiableOn T 1 (1 / 2) 0).mono (s := {u : ℂ | 0 < u.re}) (by
    intro u (hu : 0 < u.re); simp; norm_num; linarith)
  have e : vS T = fun u => wS 1 (1 / 2 + u) (0 + u) T := by
    funext u; simp [vS, hT]
  rw [e]
  exact h

theorem vS_continuousOn (u : ℂ) (hu : 0 < u.re) : ContinuousOn (fun T => vS T u) {T | T ≠ 0} := by
  refine (wS_continuousOn 1 (1 / 2 + u) (0 + u) (by simp; norm_num; linarith)).congr fun T hT => ?_
  simp [vS, show T ≠ 0 from hT]

/-- **Decay of every order**, uniform for `u` bounded with `Re u ≥ 0`: `|vS T u| ≤ C |T|^{−(k+1)}`, `T ≠ 0`. -/
theorem vS_bound (k : ℕ) (M : ℝ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ (T : ℝ) (u : ℂ), T ≠ 0 → 0 < u.re → ‖u‖ ≤ M →
    ‖vS T u‖ ≤ C * (|T| ^ (k + 1))⁻¹ := by
  obtain ⟨C, hC, h⟩ := wS_bound (k + 1) (1 / 2 + M) (3 / 2) (by norm_num)
  refine ⟨C, hC, fun T u hT hu hM => ?_⟩
  have e : vS T u = wS (k + 1) (1 / 2 + u) (0 + u) T := by
    rw [wS_one_eq hT _ _ (by simp; norm_num; linarith) k]
    simp [vS, hT]
  rw [e]
  refine h _ _ T hT ((norm_add_le _ _).trans ?_) (by rw [zero_add]; linarith) ?_
  · have : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by norm_num
    linarith
  · have : (0 : ℝ) ≤ k := k.cast_nonneg
    simp
    norm_num
    linarith

end

end RH.GravityLaw.SymSqEntireProof.Shimura.EisF

#print axioms RH.GravityLaw.SymSqEntireProof.Shimura.EisF.vS_eq
#print axioms RH.GravityLaw.SymSqEntireProof.Shimura.EisF.vS_bound
#print axioms RH.GravityLaw.SymSqEntireProof.Shimura.EisF.vS_differentiableOn
#print axioms RH.GravityLaw.SymSqEntireProof.Shimura.EisF.vS_zero_differentiableOn
#print axioms RH.GravityLaw.SymSqEntireProof.Shimura.EisF.vS_continuousOn
