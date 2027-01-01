import Mathlib.Analysis.Fourier.AddCircleMulti
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# One clock fills the torus: Weyl's and Kronecker's theorems for any number of rates

Tom, 2027-01-01: "Wire the primes". `RH.HoleQuasicrystal.fills` has the spiral of two rates and says that more needs Kronecker's theorem. Here it is, with Weyl's stronger form.

* `Free ω`: no whole-number combination of the rates vanishes, except the empty one.
* **`time_mean`** (Weyl): along `t ↦ (ω₁ t, …, ωₙ t)` the mean over time of every continuous function is its mean over the torus.
* **`visits`** (Kronecker): the line comes back into every open set at arbitrarily late times. **`late_sequence`**: to every point there are times `tₙ → ∞` at which it arrives there.

**Triviality check.** Classical (Kronecker 1884, Weyl 1916). Proved from the density of the trigonometric polynomials, which Mathlib has; no such theorem for several rates was found in Mathlib or in the tree.
-/

set_option autoImplicit false

noncomputable section

namespace RH.LightVortex

open Filter Topology Set MeasureTheory UnitAddTorus

local instance : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance : Measure.IsAddHaarMeasure (volume : Measure UnitAddCircle) := inferInstanceAs (Measure.IsAddHaarMeasure AddCircle.haarAddCircle)
local instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) := inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

variable {d : Type*} [Fintype d]

/-- **No whole-number combination of the rates vanishes.** -/
def Free (ω : d → ℝ) : Prop := ∀ k : d → ℤ, ∑ i, (k i : ℝ) * ω i = 0 → k = 0

/-- **The line on the torus**, in turns. -/
def line (ω : d → ℝ) (t : ℝ) : UnitAddTorus d := fun i => ((ω i * t : ℝ) : UnitAddCircle)

omit [Fintype d] in
theorem line_cont (ω : d → ℝ) : Continuous (line ω) := continuous_pi fun _ => (AddCircle.continuous_mk' _).comp (by fun_prop)

theorem mFourier_line (k : d → ℤ) (ω : d → ℝ) (t : ℝ) : mFourier k (line ω t) = Complex.exp ((2 * Real.pi * Complex.I * ((∑ i, (k i : ℝ) * ω i : ℝ) : ℂ)) * t) := by
  show ∏ i, fourier (k i) ((ω i * t : ℝ) : UnitAddCircle) = _
  simp only [fourier_coe_apply]
  rw [← Complex.exp_sum]
  congr 1
  push_cast
  rw [Finset.mul_sum, Finset.sum_mul]
  exact Finset.sum_congr rfl fun i _ => by ring

/-- The mean over the time from `0` to `T`. -/
def mean (ω : d → ℝ) (f : UnitAddTorus d → ℂ) (T : ℝ) : ℂ := (T : ℂ)⁻¹ * ∫ t in (0 : ℝ)..T, f (line ω t)

theorem mean_sub (ω : d → ℝ) (f g : C(UnitAddTorus d, ℂ)) (T : ℝ) : mean ω (f - g) T = mean ω f T - mean ω g T := by
  have c : ∀ f : C(UnitAddTorus d, ℂ), IntervalIntegrable (fun t => f (line ω t)) volume 0 T := fun f => (f.continuous.comp (line_cont ω)).intervalIntegrable _ _
  simp only [mean, ContinuousMap.coe_sub, Pi.sub_apply]
  rw [intervalIntegral.integral_sub (c f) (c g), mul_sub]

theorem mean_le (ω : d → ℝ) (f : C(UnitAddTorus d, ℂ)) {T : ℝ} (hT : 0 < T) : ‖mean ω f T‖ ≤ ‖f‖ := by
  have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := T) (f := fun t => f (line ω t)) (C := ‖f‖) fun t _ => f.norm_coe_le_norm _
  rw [sub_zero, abs_of_pos hT] at h
  rw [mean, norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hT.le, inv_mul_le_iff₀ hT, mul_comm]
  exact h

theorem integral_mFourier (k : d → ℤ) (hk : k ≠ 0) : ∫ x : UnitAddTorus d, mFourier k x = 0 := by
  obtain ⟨i, hi⟩ := Function.ne_iff.1 hk
  show ∫ x : d → UnitAddCircle, ∏ i, fourier (k i) (x i) = 0
  rw [integral_fintype_prod_volume_eq_prod fun i => fun x : UnitAddCircle => fourier (k i) x]
  refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
  have h := fourierCoeff_fourier (T := 1) (k i)
  have h0 := congrFun h 0
  rw [Pi.single_eq_of_ne (by simpa using hi.symm)] at h0
  have h1 : ∫ x : UnitAddCircle, fourier (k i) x ∂AddCircle.haarAddCircle = 0 := by simpa [fourierCoeff] using h0
  exact h1

/-- **Weyl's theorem**: the mean over time is the mean over the torus. -/
theorem time_mean {ω : d → ℝ} (h : Free ω) (f : C(UnitAddTorus d, ℂ)) : Tendsto (mean ω f) atTop (𝓝 (∫ x, f x)) := by
  have hint : ∀ f : C(UnitAddTorus d, ℂ), Integrable f := fun f => f.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace f)
  -- the characters
  have hchar : ∀ k : d → ℤ, Tendsto (mean ω (mFourier k)) atTop (𝓝 (∫ x, mFourier k x)) := fun k => by
    by_cases hk : k = 0
    · subst hk
      have e : ∫ x : UnitAddTorus d, mFourier (0 : d → ℤ) x = 1 := by simp [mFourier_zero]
      rw [e]
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_gt_atTop 0] with T hT
      have hT' : (T : ℂ) ≠ 0 := by exact_mod_cast hT.ne'
      simp [mean, mFourier_zero, hT']
    · rw [integral_mFourier k hk]
      have hc : (2 * Real.pi * Complex.I * ((∑ i, (k i : ℝ) * ω i : ℝ) : ℂ)) ≠ 0 := by
        have h1 : (∑ i, (k i : ℝ) * ω i) ≠ 0 := fun h0 => hk (h k h0)
        have h2 : (((∑ i, (k i : ℝ) * ω i : ℝ)) : ℂ) ≠ 0 := by exact_mod_cast h1
        exact mul_ne_zero Complex.two_pi_I_ne_zero h2
      obtain ⟨c, hcd⟩ : ∃ c, c = (2 * Real.pi * Complex.I * ((∑ i, (k i : ℝ) * ω i : ℝ) : ℂ)) := ⟨_, rfl⟩
      rw [← hcd] at hc
      refine squeeze_zero_norm' (a := fun T : ℝ => T⁻¹ * (2 / ‖c‖)) ?_ (by simpa using tendsto_inv_atTop_zero.mul_const (2 / ‖c‖))
      filter_upwards [eventually_gt_atTop 0] with T hT
      have e1 : ∀ t : ℝ, ‖Complex.exp (c * t)‖ = 1 := fun t => by
        rw [hcd, show (2 * Real.pi * Complex.I * ((∑ i, (k i : ℝ) * ω i : ℝ) : ℂ)) * t = ((2 * Real.pi * (∑ i, (k i : ℝ) * ω i) * t : ℝ) : ℂ) * Complex.I by push_cast; ring, Complex.norm_exp_ofReal_mul_I]
      simp only [mean, mFourier_line, ← hcd]
      rw [integral_exp_mul_complex hc, norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hT.le, norm_div]
      refine mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right ?_ (norm_nonneg _)) (inv_nonneg.2 hT.le)
      refine (norm_sub_le _ _).trans ?_
      rw [e1, e1]; norm_num
  -- the set of functions for which it holds is a closed subspace
  have hspan : ∀ g ∈ Submodule.span ℂ (range (mFourier (d := d))), Tendsto (mean ω g) atTop (𝓝 (∫ x, g x)) := fun g hg => by
    induction hg using Submodule.span_induction with
    | mem g hg => obtain ⟨k, rfl⟩ := hg; exact hchar k
    | zero =>
      have e : ∫ x : UnitAddTorus d, (0 : C(UnitAddTorus d, ℂ)) x = 0 := by simp
      rw [e]
      exact tendsto_const_nhds.congr fun T => by simp [mean]
    | add g g' _ _ h1 h2 =>
      have e : ∫ x, (g + g') x = (∫ x, g x) + ∫ x, g' x := integral_add (hint g) (hint g')
      rw [e]
      refine (h1.add h2).congr fun T => ?_
      have := mean_sub ω (g + g') g' T
      rw [show (⇑(g + g') - ⇑g') = ⇑g by ext x; simp] at this
      rw [this]; ring
    | smul a g _ h1 =>
      have e : ∫ x, (a • g) x = a * ∫ x, g x := integral_const_mul a _
      rw [e]
      refine (h1.const_mul a).congr fun T => ?_
      simp only [mean, ContinuousMap.coe_smul, Pi.smul_apply, smul_eq_mul, intervalIntegral.integral_const_mul]; ring
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hf : f ∈ (Submodule.span ℂ (range (mFourier (d := d)))).topologicalClosure := by rw [span_mFourier_closure_eq_top]; trivial
  obtain ⟨g, hg, hfg⟩ := Metric.mem_closure_iff.1 hf (ε / 3) (by positivity)
  rw [dist_eq_norm] at hfg
  obtain ⟨T₀, hT₀⟩ := Metric.tendsto_atTop.1 (hspan g hg) (ε / 3) (by positivity)
  refine ⟨max T₀ 1, fun T hT => ?_⟩
  have h1 : 0 < T := by linarith [(le_max_right T₀ 1).trans hT]
  have a := mean_le ω (f - g) h1
  have e0 := mean_sub ω f g T
  have b := hT₀ T ((le_max_left _ _).trans hT)
  have c : ‖(∫ x, f x) - ∫ x, g x‖ ≤ ‖f - g‖ := by
    rw [← integral_sub (hint f) (hint g)]
    refine (norm_integral_le_of_norm_le_const (Eventually.of_forall fun x => (f - g).norm_coe_le_norm x)).trans ?_
    simp
  rw [dist_eq_norm] at b ⊢
  have e : mean ω f T - ∫ x, f x = (mean ω f T - mean ω g T) + (mean ω g T - ∫ x, g x) - ((∫ x, f x) - ∫ x, g x) := by ring
  rw [e]
  have a' : ‖mean ω f T - mean ω g T‖ ≤ ‖f - g‖ := by rw [← e0]; exact a
  calc _ ≤ ‖mean ω f T - mean ω g T‖ + ‖mean ω g T - ∫ x, g x‖ + ‖(∫ x, f x) - ∫ x, g x‖ := (norm_sub_le _ _).trans (add_le_add_left (norm_add_le _ _) _)
    _ < ε := by linarith

/-- **Kronecker's theorem, at late times**: the line is in every open set again and again. -/
theorem visits {ω : d → ℝ} (h : Free ω) {U : Set (UnitAddTorus d)} (hU : IsOpen U) (hne : U.Nonempty) : ∃ᶠ t in atTop, line ω t ∈ U := by
  intro hn
  obtain ⟨z, hz⟩ := hne
  obtain ⟨r, hr, hb⟩ := Metric.isOpen_iff.1 hU z hz
  obtain ⟨T₁, hT₁⟩ := eventually_atTop.1 hn
  -- a bump in `U`
  let b : UnitAddTorus d → ℝ := fun x => max 0 (r - dist x z)
  have bc : Continuous b := continuous_const.max (continuous_const.sub (continuous_id.dist continuous_const))
  have b0 : ∀ x, 0 ≤ b x := fun x => le_max_left _ _
  have bz : ∀ x, x ∉ U → b x = 0 := fun x hx => max_eq_left (by
    have : r ≤ dist x z := not_lt.1 fun h' => hx (hb h')
    linarith)
  let f : C(UnitAddTorus d, ℂ) := ⟨fun x => (b x : ℂ), Complex.continuous_ofReal.comp bc⟩
  have hpos : 0 < ∫ x, b x := bc.integral_pos_of_hasCompactSupport_nonneg_nonzero (HasCompactSupport.of_compactSpace b) b0 (x := z) (by
    show max 0 (r - dist z z) ≠ 0
    rw [dist_self, sub_zero, max_eq_right hr.le]; exact hr.ne')
  have h1 := time_mean h f
  have h2 : Tendsto (mean ω f) atTop (𝓝 0) := by
    obtain ⟨c, hc⟩ : ∃ c : ℂ, c = ∫ t in (0 : ℝ)..T₁, f (line ω t) := ⟨_, rfl⟩
    have h3 : Tendsto (fun T : ℝ => (T : ℂ)⁻¹ * c) atTop (𝓝 0) := by
      have h4 : Tendsto (fun T : ℝ => ((T⁻¹ : ℝ) : ℂ)) atTop (𝓝 ((0 : ℝ) : ℂ)) := (Complex.continuous_ofReal.tendsto 0).comp tendsto_inv_atTop_zero
      simpa using h4.mul_const c
    refine h3.congr' ?_
    filter_upwards [eventually_ge_atTop T₁] with T hT
    have ii : ∀ a b : ℝ, IntervalIntegrable (fun t => f (line ω t)) volume a b := fun a b => (f.continuous.comp (line_cont ω)).intervalIntegrable _ _
    have h5 : ∫ t in T₁..T, f (line ω t) = 0 := by
      refine intervalIntegral.integral_zero_ae (Eventually.of_forall fun t ht => ?_)
      rw [uIoc_of_le hT] at ht
      show ((b (line ω t) : ℝ) : ℂ) = 0
      rw [bz _ (hT₁ t ht.1.le), Complex.ofReal_zero]
    rw [mean, ← intervalIntegral.integral_add_adjacent_intervals (ii 0 T₁) (ii T₁ T), h5, add_zero, hc]
  have h6 : ∫ x, f x = ((∫ x, b x : ℝ) : ℂ) := integral_ofReal
  have h7 := tendsto_nhds_unique h1 h2
  rw [h6] at h7
  exact hpos.ne' (by exact_mod_cast h7)

/-- **There are times, later and later, at which the line arrives at any given point.** -/
theorem late_sequence {ω : d → ℝ} (h : Free ω) (z : UnitAddTorus d) : ∃ s : ℕ → ℝ, Tendsto s atTop atTop ∧ Tendsto (fun n => line ω (s n)) atTop (𝓝 z) := by
  have hn : ∀ n : ℕ, ∃ t : ℝ, (n : ℝ) ≤ t ∧ dist (line ω t) z < 1 / ((n : ℝ) + 1) := fun n => by
    obtain ⟨t, h1, h2⟩ := ((visits h Metric.isOpen_ball ⟨z, Metric.mem_ball_self (show (0 : ℝ) < 1 / ((n : ℝ) + 1) by positivity)⟩).and_eventually (eventually_ge_atTop (n : ℝ))).exists
    exact ⟨t, h2, h1⟩
  choose s h1 h2 using hn
  exact ⟨s, tendsto_atTop_mono h1 tendsto_natCast_atTop_atTop, tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ => dist_nonneg) (fun n => (h2 n).le) tendsto_one_div_add_atTop_nhds_zero_nat)⟩

end RH.LightVortex

end

#print axioms RH.LightVortex.time_mean
#print axioms RH.LightVortex.visits
#print axioms RH.LightVortex.late_sequence
