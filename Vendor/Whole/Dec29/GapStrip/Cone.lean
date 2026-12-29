import Mathlib

/-!
# Averages against a complex weight whose phase hardly moves

The scalar half of the zero-free strip (`Strip.lean`). A weight `ρ : V → ℂ` with `∫ ρ = 1` whose values lie pairwise within the angle `θ` of each other (`Near`).

* `mass_le`: its total mass is at most `1 / cos θ`.
* **`im_mass_le`**: its imaginary part has mass at most `sin θ (∫|ρ|)² / 2`. The factor `½` is the point: the imaginary part has mean zero, so half of it sits on each side.
* **`avg_le`**: an average of `k` with `|k| ≤ c`, `|Im k| ≤ s` is at most `q c`, and its imaginary part at most `q (c sin θ / 2 + s)`, `q = 1 / cos² θ`.
* `exists_log`: a function along `[0, 1]` that does not vanish has a logarithm, whose size and imaginary part are bounded by those of the logarithmic derivative.
-/

set_option autoImplicit false

noncomputable section

namespace RH.GapStrip

open MeasureTheory Set ComplexConjugate

/-- `z` and `w` point the same way up to the angle `θ`. -/
def Near (θ : ℝ) (z w : ℂ) : Prop := Real.cos θ * (‖z‖ * ‖w‖) ≤ (z * conj w).re ∧ (z * conj w).im ≤ Real.sin θ * (‖z‖ * ‖w‖)

theorem near_of_exp {θ : ℝ} (hθ : θ ≤ Real.pi / 2) {w u : ℂ} (hw : |w.im| ≤ θ) : Near θ (Complex.exp w * u) u := by
  have h0 : 0 ≤ θ := (abs_nonneg _).trans hw
  have hp := Real.pi_pos
  have e : Complex.exp w * u * conj u = ((‖u‖ * ‖u‖ : ℝ) : ℂ) * Complex.exp w := by
    rw [mul_assoc, Complex.mul_conj, Complex.normSq_eq_norm_sq, sq, mul_comm]
  have n1 : ‖Complex.exp w * u‖ * ‖u‖ = ‖u‖ * ‖u‖ * Real.exp w.re := by rw [norm_mul, Complex.norm_exp]; ring
  have hE : 0 ≤ ‖u‖ * ‖u‖ * Real.exp w.re := by positivity
  unfold Near
  rw [e, n1, Complex.re_ofReal_mul, Complex.im_ofReal_mul, Complex.exp_re, Complex.exp_im]
  constructor
  · have : Real.cos θ ≤ Real.cos w.im := by
      rw [← Real.cos_abs w.im]
      exact Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (by linarith) hw
    calc Real.cos θ * (‖u‖ * ‖u‖ * Real.exp w.re) ≤ Real.cos w.im * (‖u‖ * ‖u‖ * Real.exp w.re) := mul_le_mul_of_nonneg_right this hE
      _ = _ := by ring
  · have : Real.sin w.im ≤ Real.sin θ := Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [(abs_le.1 hw).1]) hθ (abs_le.1 hw).2
    calc ‖u‖ * ‖u‖ * (Real.exp w.re * Real.sin w.im) = Real.sin w.im * (‖u‖ * ‖u‖ * Real.exp w.re) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right this hE

theorem Near.mul_right {θ : ℝ} {z w : ℂ} (h : Near θ z w) (c : ℂ) : Near θ (z * c) (w * c) := by
  have e : z * c * conj (w * c) = ((‖c‖ * ‖c‖ : ℝ) : ℂ) * (z * conj w) := by
    rw [map_mul, show z * c * (conj w * conj c) = c * conj c * (z * conj w) by ring, Complex.mul_conj, Complex.normSq_eq_norm_sq, sq]
  have n1 : ‖z * c‖ * ‖w * c‖ = ‖c‖ * ‖c‖ * (‖z‖ * ‖w‖) := by rw [norm_mul, norm_mul]; ring
  have hc : 0 ≤ ‖c‖ * ‖c‖ := by positivity
  unfold Near
  rw [e, n1, Complex.re_ofReal_mul, Complex.im_ofReal_mul]
  exact ⟨by nlinarith [mul_le_mul_of_nonneg_left h.1 hc], by nlinarith [mul_le_mul_of_nonneg_left h.2 hc]⟩

section avg

variable {V : Type*} [MeasurableSpace V] {μ : Measure V} {ρ : V → ℂ} {θ : ℝ}

/-- A weight that keeps its direction does not cancel. -/
theorem no_cancel [IsProbabilityMeasure μ] (hi : Integrable ρ μ) (hn : ∀ u v, Near θ (ρ u) (ρ v)) (v : V) : Real.cos θ * ((∫ u, ‖ρ u‖ ∂μ) * ‖ρ v‖) ≤ ((∫ u, ρ u ∂μ) * conj (ρ v)).re := by
  have h1 : ∫ u, Real.cos θ * (‖ρ u‖ * ‖ρ v‖) ∂μ ≤ ∫ u, (ρ u * conj (ρ v)).re ∂μ :=
    integral_mono ((hi.norm.mul_const _).const_mul _) (hi.mul_const _).re fun u => (hn u v).1
  rw [integral_const_mul, integral_mul_const] at h1
  have h2 : ∫ u, (ρ u * conj (ρ v)).re ∂μ = (∫ u, ρ u * conj (ρ v) ∂μ).re := integral_re (hi.mul_const _)
  rwa [h2, integral_mul_const] at h1

theorem int_ne_zero [IsProbabilityMeasure μ] (hi : Integrable ρ μ) (hc : 0 < Real.cos θ) (h0 : ∀ v, ρ v ≠ 0) (hn : ∀ u v, Near θ (ρ u) (ρ v)) : ∫ u, ρ u ∂μ ≠ 0 := fun h => by
  obtain ⟨v⟩ : Nonempty V := nonempty_of_isProbabilityMeasure μ
  have h1 := no_cancel hi hn v
  rw [h, zero_mul, Complex.zero_re] at h1
  have h2 : 0 < ∫ u, ‖ρ u‖ ∂μ := by
    rw [integral_pos_iff_support_of_nonneg (fun _ => norm_nonneg _) hi.norm]
    have : Function.support (fun u => ‖ρ u‖) = univ := eq_univ_of_forall fun u => (norm_pos_iff.2 (h0 u)).ne'
    rw [this, measure_univ]; exact one_pos
  have h3 := norm_pos_iff.2 (h0 v)
  nlinarith [mul_pos hc (mul_pos h2 h3)]

variable [IsProbabilityMeasure μ] (hi : Integrable ρ μ) (hc : 0 < Real.cos θ) (h1 : ∫ u, ρ u ∂μ = 1) (hn : ∀ u v, Near θ (ρ u) (ρ v))
include hi hc h1 hn

theorem mass_le : ∫ u, ‖ρ u‖ ∂μ ≤ 1 / Real.cos θ := by
  obtain ⟨v, hv⟩ : ∃ v, ρ v ≠ 0 := by
    by_contra h
    push Not at h
    simp [h] at h1
  have h2 := no_cancel hi hn v
  rw [h1, one_mul, Complex.conj_re] at h2
  have h3 := norm_pos_iff.2 hv
  have h4 := (h2.trans (Complex.re_le_norm (ρ v)))
  rw [le_div_iff₀ hc]
  by_contra hcon
  push Not at hcon
  nlinarith

/-- **The imaginary part has mean zero, so only half of the spread counts.** -/
theorem im_mass_le (hm : Measurable ρ) : ∫ u, |(ρ u).im| ∂μ ≤ Real.sin θ * (∫ u, ‖ρ u‖ ∂μ) ^ 2 / 2 := by
  set S : Set V := {u | 0 ≤ (ρ u).im} with hS
  have mS : MeasurableSet S := measurableSet_le measurable_const (Complex.measurable_im.comp hm)
  have iI : Integrable (fun u => (ρ u).im) μ := hi.im
  have iR : Integrable (fun u => (ρ u).re) μ := hi.re
  have iN := hi.norm
  set a := ∫ u in S, (ρ u).im ∂μ
  set a' := ∫ u in Sᶜ, (ρ u).im ∂μ
  set R := ∫ u in S, (ρ u).re ∂μ
  set R' := ∫ u in Sᶜ, (ρ u).re ∂μ
  set r := ∫ u in S, ‖ρ u‖ ∂μ
  set r' := ∫ u in Sᶜ, ‖ρ u‖ ∂μ
  have e1 : a + a' = 0 := by
    rw [integral_add_compl mS iI]
    have := integral_im hi
    simp only [RCLike.im_to_complex] at this
    rw [this, h1, Complex.one_im]
  have e2 : R + R' = 1 := by
    rw [integral_add_compl mS iR]
    have := integral_re hi
    simp only [RCLike.re_to_complex] at this
    rw [this, h1, Complex.one_re]
  have e3 : r + r' = ∫ u, ‖ρ u‖ ∂μ := integral_add_compl mS iN
  have e4 : ∫ u, |(ρ u).im| ∂μ = a - a' := by
    rw [← integral_add_compl mS iI.abs, setIntegral_congr_fun mS (g := fun u => (ρ u).im) fun u hu => abs_of_nonneg hu,
      setIntegral_congr_fun mS.compl (g := fun u => -(ρ u).im) fun u hu => abs_of_neg (not_le.1 hu), integral_neg, sub_eq_add_neg]
  -- one variable on each side
  have k1 : ∀ v ∈ Sᶜ, a * (ρ v).re - R * (ρ v).im ≤ Real.sin θ * r * ‖ρ v‖ := fun v _ => by
    have h := setIntegral_mono_on (μ := μ) (s := S) (f := fun u => (ρ u).im * (ρ v).re - (ρ u).re * (ρ v).im) (g := fun u => Real.sin θ * (‖ρ u‖ * ‖ρ v‖))
      ((iI.integrableOn.mul_const _).sub (iR.integrableOn.mul_const _)) ((iN.integrableOn.mul_const _).const_mul _) mS fun u _ => by
        refine le_trans (le_of_eq ?_) (hn u v).2
        rw [Complex.mul_im, Complex.conj_re, Complex.conj_im]; ring
    rw [integral_sub (iI.integrableOn.mul_const _) (iR.integrableOn.mul_const _), integral_mul_const, integral_mul_const, integral_const_mul, integral_mul_const] at h
    linarith
  have k2 : a * R' - R * a' ≤ Real.sin θ * r * r' := by
    have h := setIntegral_mono_on (μ := μ) (s := Sᶜ) (f := fun v => a * (ρ v).re - R * (ρ v).im) (g := fun v => Real.sin θ * r * ‖ρ v‖)
      ((iR.integrableOn.const_mul _).sub (iI.integrableOn.const_mul _)) (iN.integrableOn.const_mul _) mS.compl k1
    rwa [integral_sub (iR.integrableOn.const_mul _) (iI.integrableOn.const_mul _), integral_const_mul, integral_const_mul, integral_const_mul] at h
  have k3 : a ≤ Real.sin θ * (r * r') := by
    have : a * R' - R * a' = a := by rw [show a' = -a by linarith, show R' = 1 - R by linarith]; ring
    linarith
  have k4 : 0 ≤ a := setIntegral_nonneg mS fun u hu => hu
  have r0 : 0 ≤ r := setIntegral_nonneg mS fun u _ => norm_nonneg _
  have r0' : 0 ≤ r' := setIntegral_nonneg mS.compl fun u _ => norm_nonneg _
  rw [e4, ← e3]
  rcases le_total 0 (Real.sin θ) with hs | hs
  · nlinarith [mul_nonneg hs (sq_nonneg (r - r'))]
  · have z1 : Real.sin θ * (r * r') ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hs (mul_nonneg r0 r0')
    have z2 : a = 0 := le_antisymm (k3.trans z1) k4
    -- a negative sine cannot occur unless the weight vanishes
    obtain ⟨v, hv⟩ : ∃ v, ρ v ≠ 0 := by
      by_contra h
      push Not at h
      simp [h] at h1
    have w1 := (hn v v).2
    rw [Complex.mul_conj, Complex.ofReal_im] at w1
    have w2 := norm_pos_iff.2 hv
    have w3 : Real.sin θ = 0 := le_antisymm hs (by by_contra hh; push Not at hh; nlinarith [mul_pos w2 w2])
    rw [w3, show a' = 0 by linarith, z2]; simp

/-- **An average against the weight.** -/
theorem avg_le (hs : 0 ≤ Real.sin θ) (hm : Measurable ρ) {k : V → ℂ} (hk : AEStronglyMeasurable k μ) {c s : ℝ} (hc0 : 0 ≤ c) (hs0 : 0 ≤ s) (hkc : ∀ v, ‖k v‖ ≤ c) (hks : ∀ v, |(k v).im| ≤ s) :
    ‖∫ v, k v * ρ v ∂μ‖ ≤ 1 / Real.cos θ ^ 2 * c ∧ |(∫ v, k v * ρ v ∂μ).im| ≤ 1 / Real.cos θ ^ 2 * (c * (Real.sin θ / 2) + s) := by
  have m1 := mass_le hi hc h1 hn
  have m2 := im_mass_le hi hc h1 hn hm
  have ik : Integrable (fun v => k v * ρ v) μ := hi.bdd_mul hk (Filter.Eventually.of_forall hkc)
  have iA : Integrable (fun v => |(ρ v).im|) μ := hi.im.abs
  have m0 : 0 ≤ ∫ u, ‖ρ u‖ ∂μ := integral_nonneg fun _ => norm_nonneg _
  have cle : Real.cos θ ≤ 1 := Real.cos_le_one θ
  have q1 : 1 / Real.cos θ ≤ 1 / Real.cos θ ^ 2 := one_div_le_one_div_of_le (by positivity) (by nlinarith)
  have m3 : (∫ u, ‖ρ u‖ ∂μ) ^ 2 ≤ 1 / Real.cos θ ^ 2 := by
    have := pow_le_pow_left₀ m0 m1 2
    rwa [div_pow, one_pow] at this
  constructor
  · calc ‖∫ v, k v * ρ v ∂μ‖ ≤ ∫ v, ‖k v * ρ v‖ ∂μ := norm_integral_le_integral_norm _
      _ ≤ ∫ v, c * ‖ρ v‖ ∂μ := integral_mono ik.norm (hi.norm.const_mul _) fun v => by
          show ‖k v * ρ v‖ ≤ c * ‖ρ v‖
          rw [norm_mul]; exact mul_le_mul_of_nonneg_right (hkc v) (norm_nonneg _)
      _ = c * ∫ v, ‖ρ v‖ ∂μ := integral_const_mul _ _
      _ ≤ c * (1 / Real.cos θ ^ 2) := mul_le_mul_of_nonneg_left (m1.trans q1) hc0
      _ = _ := mul_comm _ _
  · have e : (∫ v, k v * ρ v ∂μ).im = ∫ v, (k v * ρ v).im ∂μ := by
      have := integral_im ik
      simp only [RCLike.im_to_complex] at this
      exact this.symm
    rw [e]
    calc |∫ v, (k v * ρ v).im ∂μ| ≤ ∫ v, |(k v * ρ v).im| ∂μ := abs_integral_le_integral_abs
      _ ≤ ∫ v, (c * |(ρ v).im| + s * ‖ρ v‖) ∂μ := integral_mono ik.im.abs ((iA.const_mul _).add (hi.norm.const_mul _)) fun v => by
          show |(k v * ρ v).im| ≤ c * |(ρ v).im| + s * ‖ρ v‖
          rw [Complex.mul_im]
          refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
          · rw [abs_mul]; exact mul_le_mul_of_nonneg_right ((Complex.abs_re_le_norm _).trans (hkc v)) (abs_nonneg _)
          · rw [abs_mul]; exact mul_le_mul (hks v) (Complex.abs_re_le_norm _) (abs_nonneg _) hs0
      _ = c * ∫ v, |(ρ v).im| ∂μ + s * ∫ v, ‖ρ v‖ ∂μ := by
          rw [integral_add (iA.const_mul _) (hi.norm.const_mul _), integral_const_mul, integral_const_mul]
      _ ≤ c * (Real.sin θ * (1 / Real.cos θ ^ 2) / 2) + s * (1 / Real.cos θ ^ 2) := by
          refine add_le_add (mul_le_mul_of_nonneg_left (m2.trans ?_) hc0) (mul_le_mul_of_nonneg_left (m1.trans q1) hs0)
          have := mul_le_mul_of_nonneg_left m3 hs
          linarith
      _ = _ := by ring

end avg

/-- **A logarithm along a path without zeros.** -/
theorem exists_log {Z Z' : ℝ → ℂ} (hd : ∀ t, HasDerivAt Z (Z' t) t) (hc : Continuous Z') (h0 : ∀ t ∈ Icc (0 : ℝ) 1, Z t ≠ 0) {M θ : ℝ} (hM : ∀ t ∈ Icc (0 : ℝ) 1, ‖Z' t / Z t‖ ≤ M) (hθ : ∀ t ∈ Icc (0 : ℝ) 1, |(Z' t / Z t).im| ≤ θ) :
    ∃ w : ℂ, Z 1 = Complex.exp w * Z 0 ∧ ‖w‖ ≤ M ∧ |w.im| ≤ θ := by
  have cZ : Continuous Z := continuous_iff_continuousAt.2 fun t => (hd t).continuousAt
  set h : ℝ → ℂ := IccExtend zero_le_one fun t : Icc (0 : ℝ) 1 => Z' t / Z t with hh
  have ch : Continuous h := Continuous.Icc_extend' ((hc.comp continuous_subtype_val).div (cZ.comp continuous_subtype_val) fun t => h0 t t.2)
  have eh : ∀ t ∈ Icc (0 : ℝ) 1, h t = Z' t / Z t := fun t ht => IccExtend_of_mem _ _ ht
  have hH : ∀ t, HasDerivAt (fun t => ∫ s in (0 : ℝ)..t, h s) (h t) t := fun t => (ch.integral_hasStrictDerivAt 0 t).hasDerivAt
  have key := constant_of_has_deriv_right_zero (f := fun t => Z t * Complex.exp (-∫ s in (0 : ℝ)..t, h s)) (a := 0) (b := 1)
    (fun t _ => ((hd t).continuousAt.mul (hH t).continuousAt.neg.cexp).continuousWithinAt) (fun t ht => by
      have ht' : t ∈ Icc (0 : ℝ) 1 := ⟨ht.1, ht.2.le⟩
      have := ((hd t).mul (hH t).neg.cexp)
      refine (this.congr_deriv ?_).hasDerivWithinAt
      rw [eh t ht']
      have := h0 t ht'
      field_simp
      ring) 1 ⟨zero_le_one, le_rfl⟩
  simp only [intervalIntegral.integral_same, neg_zero, Complex.exp_zero, mul_one] at key
  refine ⟨∫ s in (0 : ℝ)..1, h s, ?_, ?_, ?_⟩
  · rw [← key, mul_left_comm, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero, mul_one]
  · have := intervalIntegral.norm_integral_le_of_norm_le_const (f := h) (a := 0) (b := 1) (C := M) fun s hs => by
      rw [uIoc_of_le zero_le_one] at hs
      rw [eh s ⟨hs.1.le, hs.2⟩]; exact hM s ⟨hs.1.le, hs.2⟩
    simpa using this
  · have e : (∫ s in (0 : ℝ)..1, h s).im = ∫ s in (0 : ℝ)..1, (h s).im :=
      (Complex.imCLM.intervalIntegral_comp_comm (ch.intervalIntegrable 0 1)).symm
    rw [e]
    have := intervalIntegral.norm_integral_le_of_norm_le_const (f := fun s => (h s).im) (a := 0) (b := 1) (C := θ) fun s hs => by
      rw [uIoc_of_le zero_le_one] at hs
      rw [eh s ⟨hs.1.le, hs.2⟩]; exact hθ s ⟨hs.1.le, hs.2⟩
    simpa using this

/-- The derivative of a partition function along a line of actions. -/
theorem hasDerivAt_int {X : Type*} [TopologicalSpace X] [CompactSpace X] [MeasurableSpace X] [OpensMeasurableSpace X] [SecondCountableTopology X] {ν : Measure X} [IsFiniteMeasure ν] {a b : X → ℂ} (ha : Continuous a) (hb : Continuous b) (t : ℝ) :
    HasDerivAt (fun t : ℝ => ∫ x, Complex.exp (a x + t * b x) ∂ν) (∫ x, b x * Complex.exp (a x + t * b x) ∂ν) t := by
  have ic : ∀ {F : X → ℂ}, Continuous F → Integrable F ν := fun hF => hF.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have icR : ∀ {F : X → ℝ}, Continuous F → Integrable F ν := fun hF => hF.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have cF : ∀ s : ℝ, Continuous fun x => Complex.exp (a x + s * b x) := fun s => (ha.add (continuous_const.mul hb)).cexp
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := fun (s : ℝ) x => Complex.exp (a x + s * b x)) (F' := fun (s : ℝ) x => b x * Complex.exp (a x + s * b x)) (bound := fun x => ‖b x‖ * Real.exp (‖a x‖ + (|t| + 1) * ‖b x‖))
    (Metric.ball_mem_nhds t one_pos) (Filter.Eventually.of_forall fun s => (cF s).aestronglyMeasurable) (ic (cF t)) (hb.mul (cF t)).aestronglyMeasurable ?_ (icR (by fun_prop)) ?_).2
  · refine Filter.Eventually.of_forall fun x s hs => ?_
    rw [norm_mul, Complex.norm_exp]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (norm_nonneg _)
    refine (Complex.re_le_norm _).trans ((norm_add_le _ _).trans (add_le_add le_rfl ?_))
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    rw [Metric.mem_ball, Real.dist_eq] at hs
    have := abs_sub_abs_le_abs_sub s t
    linarith
  · refine Filter.Eventually.of_forall fun x s _ => ?_
    have h1 : HasDerivAt (fun s : ℝ => a x + s * b x) (b x) s := by
      have := ((Complex.ofRealCLM.hasDerivAt (x := s)).mul_const (b x)).const_add (a x)
      simpa using this
    have := h1.cexp
    rwa [mul_comm] at this

end RH.GapStrip

end
