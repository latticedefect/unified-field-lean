import Vendor.Whole.Dec28.HopfLink.Monopole
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Gauss's integral is always a whole number

Tom, 2026-12-28: "Prove Gauss's integral is always a whole number".

* `circ a γ δ u`: the circulation round `γ` of the potential of a monopole at the point `δ u`, with the string along `−a`. **`circ_deriv`**: when the monopole moves along `δ`, it changes at the rate `∮ W`, the inner
  integral of Gauss's.
* **`gauss_whole`**: for any two closed curves of class `C¹` in space that do not touch, `gaussLink γ δ` is a whole number. The phase `e^{i circ/2}` does not depend on the string (`dirac_string`), so it comes back when the
  monopole has gone once round `δ`; and it has turned by half of `4π gaussLink`.
* `gaussLink_symm`: it does not matter which curve comes first.
-/

set_option autoImplicit false

noncomputable section

namespace RH.HopfLink

open Set MeasureTheory Filter Topology

theorem W_cont {A : Type*} [TopologicalSpace A] {r v w : A → V3} (hr : Continuous r) (hv : Continuous v) (hw : Continuous w) (h : ∀ t, r t ≠ 0) : Continuous fun t => W (r t) (v t) (w t) :=
  (det3_cont.comp (hr.prodMk (hv.prodMk hw))).div ((len_cont.comp hr).pow 3) fun t => (pow_pos (Real.sqrt_pos.2 (nsq_pos (h t))) 3).ne'

/-- Two closed curves that do not touch. -/
structure Pair (γ δ : ℝ → V3) : Prop where
  smooth₁ : ContDiff ℝ 1 γ
  smooth₂ : ContDiff ℝ 1 δ
  closed₁ : ∀ t, γ (t + 2 * Real.pi) = γ t
  closed₂ : ∀ t, δ (t + 2 * Real.pi) = δ t
  apart : ∀ t u, γ t ≠ δ u

namespace Pair

variable {γ δ : ℝ → V3} (P : Pair γ δ)
include P

theorem d₁ (t : ℝ) : HasDerivAt γ (deriv γ t) t := ((P.smooth₁.differentiable (by norm_num)) t).hasDerivAt
theorem d₂ (t : ℝ) : HasDerivAt δ (deriv δ t) t := ((P.smooth₂.differentiable (by norm_num)) t).hasDerivAt
theorem c₁ : Continuous (deriv γ) := P.smooth₁.continuous_deriv (by norm_num)
theorem c₂ : Continuous (deriv δ) := P.smooth₂.continuous_deriv (by norm_num)
theorem ne (t u : ℝ) : γ t - δ u ≠ 0 := sub_ne_zero.2 (P.apart t u)

theorem swap : Pair δ γ := ⟨P.smooth₂, P.smooth₁, P.closed₂, P.closed₁, fun t u h => P.apart u t h.symm⟩

/-- Seen from a point of the second curve, the first is a closed curve that misses the origin. -/
theorem loop (u : ℝ) : Loop (fun t => γ t - δ u) (deriv γ) (2 * Real.pi) :=
  ⟨fun t => (P.d₁ t).sub_const _, P.c₁, by have := P.closed₁ 0; rw [zero_add] at this; simp only [this]⟩

theorem element_cont : Continuous fun p : ℝ × ℝ => W (γ p.1 - δ p.2) (deriv γ p.1) (deriv δ p.2) :=
  W_cont ((P.smooth₁.continuous.comp continuous_fst).sub (P.smooth₂.continuous.comp continuous_snd)) (P.c₁.comp continuous_fst) (P.c₂.comp continuous_snd) fun p => P.ne p.1 p.2

/-- A string that misses the whole first curve, for the monopole at `δ u`. -/
theorem string (u : ℝ) : ∃ a : V3, nsq a = 1 ∧ ∀ t, 0 < free a (γ t - δ u) := by
  obtain ⟨c, h1, h2, -⟩ := exists_free (r := fun t => γ t - δ u) (P.smooth₁.sub contDiff_const) (fun t => P.ne t u) (a := ![1, 0, 0]) (b := ![1, 0, 0]) (by simp [nsq]) (by simp [nsq])
  exact ⟨c, h1, h2⟩

end Pair

/-- The circulation round `γ` of the potential of a monopole at `δ u`. -/
def circ (a : V3) (γ δ : ℝ → V3) (u : ℝ) : ℝ := ∫ t in (0 : ℝ)..2 * Real.pi, Apot a (γ t - δ u) (deriv γ t)

/-- The inner integral of Gauss's. -/
def rate (γ δ : ℝ → V3) (u : ℝ) : ℝ := ∫ t in (0 : ℝ)..2 * Real.pi, W (γ t - δ u) (deriv γ t) (deriv δ u)

theorem dApot_contAt {A : Type*} [TopologicalSpace A] {a : V3} {r w v : A → V3} {p : A} (hr : Continuous r) (hw : Continuous w) (hv : Continuous v) (h : 0 < free a (r p)) : ContinuousAt (fun t => dApot a (r t) (w t) (v t)) p := by
  have hl := len_pos_of_free h
  have cl : ContinuousAt (fun t => len (r t)) p := (len_cont.comp hr).continuousAt
  have cf : ContinuousAt (fun t => free a (r t)) p := ((free_cont a).comp hr).continuousAt
  have d1 : ContinuousAt (fun t => det3 a (w t) (v t)) p := (det3_cont.comp (continuous_const.prodMk (hw.prodMk hv))).continuousAt
  have d2 : ContinuousAt (fun t => det3 a (r t) (v t)) p := (det3_cont.comp (continuous_const.prodMk (hr.prodMk hv))).continuousAt
  have d3 : ContinuousAt (fun t => dot3 (r t) (w t)) p := (dot3_cont.comp (hr.prodMk hw)).continuousAt
  have d4 : ContinuousAt (fun t => dot3 a (w t)) p := (dot3_cont.comp (continuous_const.prodMk hw)).continuousAt
  have q := d3.div cl hl.ne'
  exact (d1.div (cl.mul cf) (mul_pos hl h).ne').sub ((d2.mul ((q.mul cf).add (cl.mul (q.add d4)))).div ((cl.mul cf).pow 2) (pow_pos (mul_pos hl h) 2).ne')

/-- **When the monopole moves, the circulation changes at the rate of Gauss's inner integral.** -/
theorem circ_deriv {γ δ : ℝ → V3} (P : Pair γ δ) {a : V3} (ha : nsq a = 1) {u₀ : ℝ} (h : ∀ t, 0 < free a (γ t - δ u₀)) : HasDerivAt (circ a γ δ) (rate γ δ u₀) u₀ := by
  have hπ := Real.two_pi_pos
  have cr : Continuous fun p : ℝ × ℝ => γ p.2 - δ p.1 := (P.smooth₁.continuous.comp continuous_snd).sub (P.smooth₂.continuous.comp continuous_fst)
  -- the string stays free for a while
  have near : ∀ᶠ u in 𝓝 u₀, ∀ t ∈ Icc (0 : ℝ) (2 * Real.pi), 0 < free a (γ t - δ u) :=
    isCompact_Icc.eventually_forall_of_forall_eventually fun t _ => (((free_cont a).comp cr).continuousAt (x := (u₀, t))).eventually (lt_mem_nhds (h t))
  obtain ⟨ε, hε, hb⟩ := Metric.eventually_nhds_iff_ball.1 near
  have hs : Metric.closedBall u₀ (ε / 2) ⊆ Metric.ball u₀ ε := Metric.closedBall_subset_ball (by linarith)
  -- the derivative is bounded there
  have cd : ContinuousOn (fun p : ℝ × ℝ => dApot a (γ p.2 - δ p.1) (-deriv δ p.1) (deriv γ p.2)) (Metric.closedBall u₀ (ε / 2) ×ˢ Icc 0 (2 * Real.pi)) := fun p hp =>
    (dApot_contAt cr (P.c₂.comp continuous_fst).neg (P.c₁.comp continuous_snd) (hb _ (hs hp.1) _ hp.2)).continuousWithinAt
  obtain ⟨C, hC⟩ := ((isCompact_closedBall u₀ (ε / 2)).prod isCompact_Icc).exists_bound_of_continuousOn cd
  have sub : ∀ t, t ∈ uIoc 0 (2 * Real.pi) → t ∈ Icc (0 : ℝ) (2 * Real.pi) := fun t ht => by rw [uIoc_of_le hπ.le] at ht; exact ⟨ht.1.le, ht.2⟩
  have meas : ∀ u, AEStronglyMeasurable (fun t => Apot a (γ t - δ u) (deriv γ t)) (volume.restrict (uIoc 0 (2 * Real.pi))) := fun u => by
    have m1 : Measurable fun t => γ t - δ u := (P.smooth₁.continuous.sub continuous_const).measurable
    have m2 := P.c₁.measurable
    exact ((det3_cont.measurable.comp (measurable_const.prodMk (m1.prodMk m2))).div ((len_cont.measurable.comp m1).mul ((free_cont a).measurable.comp m1))).aestronglyMeasurable
  have D := (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume) (F := fun u t => Apot a (γ t - δ u) (deriv γ t)) (F' := fun u t => dApot a (γ t - δ u) (-deriv δ u) (deriv γ t))
    (x₀ := u₀) (s := Metric.closedBall u₀ (ε / 2)) (bound := fun _ => C) (a := 0) (b := 2 * Real.pi) (Metric.closedBall_mem_nhds _ (by positivity)) (Eventually.of_forall meas)
    ((Apot_cont (P.loop u₀).continuous P.c₁ h).intervalIntegrable _ _)
    ((continuous_iff_continuousAt.2 fun t => dApot_contAt (P.loop u₀).continuous continuous_const P.c₁ (h t)).aestronglyMeasurable)
    (Eventually.of_forall fun t ht u hu => hC (u, t) ⟨hu, sub t ht⟩) intervalIntegrable_const
    (Eventually.of_forall fun t ht u hu => Apot_deriv ((P.d₂ u).const_sub (γ t)) (hb _ (hs hu) _ (sub t ht)))).2
  refine D.congr_deriv ?_
  -- the rest is the change round a closed curve
  have ex : ∀ t, dApot a (γ t - δ u₀) (-deriv δ u₀) (deriv γ t) = W (γ t - δ u₀) (deriv γ t) (deriv δ u₀) + dApot a (γ t - δ u₀) (deriv γ t) (-deriv δ u₀) := fun t => by
    have c := curl_Apot ha (h t) (-deriv δ u₀) (deriv γ t)
    have w : W (γ t - δ u₀) (-deriv δ u₀) (deriv γ t) = W (γ t - δ u₀) (deriv γ t) (deriv δ u₀) := by simp only [W, det3, Pi.neg_apply]; ring
    rw [w] at c; linarith
  have i1 : Continuous fun t => W (γ t - δ u₀) (deriv γ t) (deriv δ u₀) := P.element_cont.comp (continuous_id.prodMk continuous_const)
  have i2 : Continuous fun t => dApot a (γ t - δ u₀) (deriv γ t) (-deriv δ u₀) := continuous_iff_continuousAt.2 fun t => dApot_contAt (P.loop u₀).continuous P.c₁ continuous_const (h t)
  have z : ∫ t in (0 : ℝ)..2 * Real.pi, dApot a (γ t - δ u₀) (deriv γ t) (-deriv δ u₀) = 0 := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => Apot_deriv ((P.loop u₀).deriv t) (h t)) (i2.intervalIntegrable _ _), (P.loop u₀).closed, sub_self]
  simp_rw [ex]
  rw [intervalIntegral.integral_add (i1.intervalIntegrable _ _) (i2.intervalIntegrable _ _), z, add_zero]; rfl

theorem rate_cont {γ δ : ℝ → V3} (P : Pair γ δ) : Continuous (rate γ δ) :=
  intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (f := fun u t => W (γ t - δ u) (deriv γ t) (deriv δ u)) (P.element_cont.comp continuous_swap) 0 (2 * Real.pi)

theorem link_eq_rate {γ δ : ℝ → V3} (P : Pair γ δ) : gaussLink γ δ = (4 * Real.pi)⁻¹ * ∫ u in (0 : ℝ)..2 * Real.pi, rate γ δ u := by
  rw [gaussLink]
  congr 1
  refine intervalIntegral_intervalIntegral_swap ?_
  have hc := P.element_cont
  have k : IntegrableOn (fun p : ℝ × ℝ => W (γ p.1 - δ p.2) (deriv γ p.1) (deriv δ p.2)) (uIcc 0 (2 * Real.pi) ×ˢ uIcc 0 (2 * Real.pi)) (volume.prod volume) :=
    hc.continuousOn.integrableOn_compact (isCompact_uIcc.prod isCompact_uIcc)
  exact k.mono_set (prod_mono uIoc_subset_uIcc uIoc_subset_uIcc)

/-- **Gauss's integral is a whole number** for any two closed curves in space that do not touch. -/
theorem gauss_whole {γ δ : ℝ → V3} (P : Pair γ δ) : ∃ k : ℤ, gaussLink γ δ = k := by
  choose a ha hf using P.string
  -- the phase of a charge carried round `γ`, for the monopole at `δ u`
  let E : ℝ → ℂ := fun u => Complex.exp ((circ (a u) γ δ u / 2 : ℝ) * Complex.I)
  have same : ∀ (u : ℝ) (b : V3), nsq b = 1 → (∀ t, 0 < free b (γ t - δ u)) → E u = Complex.exp ((circ b γ δ u / 2 : ℝ) * Complex.I) := fun u b hb hbf => by
    obtain ⟨k, hk⟩ := dirac_string (P.loop u) (ha u) hb (hf u) hbf
    have hk' : circ (a u) γ δ u - circ b γ δ u = 4 * Real.pi * k := hk
    refine Complex.exp_eq_exp_iff_exists_int.2 ⟨k, ?_⟩
    have : ((circ (a u) γ δ u : ℝ) : ℂ) = circ b γ δ u + 4 * Real.pi * k := by rw [← sub_eq_iff_eq_add']; exact_mod_cast hk'
    push_cast; rw [this]; ring
  have dE : ∀ u, HasDerivAt E ((rate γ δ u / 2 : ℝ) * Complex.I * E u) u := fun u₀ => by
    have d := ((((circ_deriv P (ha u₀) (hf u₀)).div_const 2).ofReal_comp).mul_const Complex.I).cexp
    have near : ∀ᶠ u in 𝓝 u₀, ∀ t, 0 < free (a u₀) (γ t - δ u) := by
      have cr : Continuous fun p : ℝ × ℝ => γ p.2 - δ p.1 := (P.smooth₁.continuous.comp continuous_snd).sub (P.smooth₂.continuous.comp continuous_fst)
      have n := (isCompact_Icc (a := (0 : ℝ)) (b := 2 * Real.pi)).eventually_forall_of_forall_eventually (x₀ := u₀) (P := fun u t => 0 < free (a u₀) (γ t - δ u)) fun t _ =>
        (((free_cont (a u₀)).comp cr).continuousAt (x := (u₀, t))).eventually (lt_mem_nhds (hf u₀ t))
      filter_upwards [n] with u hu t
      obtain ⟨s, hs, e⟩ := (show Function.Periodic γ (2 * Real.pi) from P.closed₁).exists_mem_Ico₀ Real.two_pi_pos t
      rw [e]; exact hu s ⟨hs.1, hs.2.le⟩
    refine (d.congr_of_eventuallyEq ?_).congr_deriv ?_
    · filter_upwards [near] with u hu using same u (a u₀) (ha u₀) hu
    · show _ = _ * Complex.exp _; ring
  -- divide by the phase that Gauss's integral predicts
  have cR := rate_cont P
  let Φ : ℝ → ℝ := fun s => ∫ u in (0 : ℝ)..s, rate γ δ u
  have dΦ : ∀ s, HasDerivAt Φ (rate γ δ s) s := fun s => intervalIntegral.integral_hasDerivAt_right (cR.intervalIntegrable _ _) (cR.stronglyMeasurableAtFilter _ _) cR.continuousAt
  have dH : ∀ s, HasDerivAt (fun s => E s * Complex.exp (-((Φ s / 2 : ℝ) * Complex.I))) 0 s := fun s => by
    refine ((dE s).mul (((((dΦ s).div_const 2).ofReal_comp).mul_const Complex.I).neg.cexp)).congr_deriv ?_
    ring
  have c := is_const_of_deriv_eq_zero (fun s => (dH s).differentiableAt) (fun s => (dH s).deriv) (2 * Real.pi) 0
  -- the phase comes back when the monopole has gone once round
  have back : E (2 * Real.pi) = E 0 := by
    have e : δ (2 * Real.pi) = δ 0 := by have := P.closed₂ 0; rwa [zero_add] at this
    have h1 := same 0 (a (2 * Real.pi)) (ha _) (fun t => by have := hf (2 * Real.pi) t; rwa [e] at this)
    rw [h1]
    show Complex.exp ((circ (a (2 * Real.pi)) γ δ (2 * Real.pi) / 2 : ℝ) * Complex.I) = _
    rw [show circ (a (2 * Real.pi)) γ δ (2 * Real.pi) = circ (a (2 * Real.pi)) γ δ 0 by simp only [circ, e]]
  have Φ0 : Φ 0 = 0 := intervalIntegral.integral_same
  simp only [back, Φ0, zero_div, Complex.ofReal_zero, zero_mul, neg_zero, Complex.exp_zero, mul_one] at c
  have one : Complex.exp (-((Φ (2 * Real.pi) / 2 : ℝ) * Complex.I)) = 1 := mul_left_cancel₀ (Complex.exp_ne_zero _) (c.trans (mul_one _).symm)
  obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.1 one
  have h2 : Φ (2 * Real.pi) = 4 * Real.pi * (-n : ℤ) := by
    have h3 : ((Φ (2 * Real.pi) : ℝ) : ℂ) * Complex.I = (4 * Real.pi * (-n : ℤ)) * Complex.I := by push_cast at hn ⊢; linear_combination -2 * hn
    exact_mod_cast mul_right_cancel₀ Complex.I_ne_zero h3
  refine ⟨-n, ?_⟩
  rw [link_eq_rate P, show ∫ u in (0 : ℝ)..2 * Real.pi, rate γ δ u = Φ (2 * Real.pi) from rfl, h2]
  have := Real.pi_pos
  field_simp

/-- It does not matter which curve comes first. -/
theorem gaussLink_symm {γ δ : ℝ → V3} (P : Pair γ δ) : gaussLink δ γ = gaussLink γ δ := by
  rw [link_eq_rate P, gaussLink]
  congr 1
  refine intervalIntegral.integral_congr fun u _ => intervalIntegral.integral_congr fun t _ => ?_
  have e : δ u - γ t = -(γ t - δ u) := by abel
  have n : nsq (-(γ t - δ u)) = nsq (γ t - δ u) := by simp only [nsq, Pi.neg_apply]; ring
  simp only [W]
  rw [e, n]
  congr 1
  simp only [det3, Pi.neg_apply]; ring

end RH.HopfLink
