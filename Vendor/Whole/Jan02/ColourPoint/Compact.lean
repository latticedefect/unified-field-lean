import Vendor.Whole.Jan02.ColourPoint.Form

/-!
# Bounded energy is compact when the energy confines

Rellich's theorem on `ℝ^ι` for the form of `Form.lean`. Mathlib has none at this pin.

* `shift_le`: moving a test function by `h` changes it in `L²` by at most `|h|` times its gradient.
* `avg δ N`: the average over cubes of side `δ`, as many as fill a large box: an operator of finite rank on the states.
* `avg_near`: on a test function it is wrong by what lies outside the box and by `2ⁿ n δ²` times the square of the gradient.
* `Confines W`: states of bounded energy have little weight far out.
* **`compact_form`**: if the energy confines and there is motion, the form domain embeds compactly.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace RH.ColourPoint

open MeasureTheory Filter Topology Complex Set RH.GravityLaw.ManyPoints
open scoped InnerProductSpace ContDiff ComplexConjugate ENNReal

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]

/-- Cauchy and Schwarz, for the mean. -/
theorem sq_lintegral_le {α : Type*} [MeasurableSpace α] (μ : Measure α) {g : α → ℝ≥0∞} (hg : AEMeasurable g μ) :
    (∫⁻ x, g x ∂μ) ^ 2 ≤ μ univ * ∫⁻ x, g x ^ 2 ∂μ := by
  have h := ENNReal.lintegral_mul_le_Lp_mul_Lq μ Real.HolderConjugate.two_two (f := fun _ => 1) aemeasurable_const hg
  simp only [Pi.mul_apply, one_mul, ENNReal.one_rpow, lintegral_const] at h
  have h2 := pow_le_pow_left' h 2
  refine h2.trans (le_of_eq ?_)
  have e : ∀ a : ℝ≥0∞, (a ^ (1 / (2 : ℝ))) ^ 2 = a := fun a => by
    rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]; norm_num
  rw [mul_pow, e, e]
  congr 1
  exact lintegral_congr fun x => ENNReal.rpow_two _

/-- The square of the gradient. -/
def grad (f : Test ι) : ℝ := ∑ k, ∫ x, ‖(pd k f).1 x‖ ^ 2

theorem integrable_sq (f : Test ι) : Integrable fun x => ‖f.1 x‖ ^ 2 := (memLp_two_iff_integrable_sq_norm (memLp f).1).1 (memLp f)

theorem grad_nonneg (f : Test ι) : 0 ≤ grad f := Finset.sum_nonneg fun _ _ => integral_nonneg fun _ => sq_nonneg _

theorem slope_le (f : Test ι) (h y : ι → ℝ) : ‖fderiv ℝ f.1 y h‖ ^ 2 ≤ (∑ k, h k ^ 2) * ∑ k, ‖(pd k f).1 y‖ ^ 2 := by
  have e : fderiv ℝ f.1 y h = ∑ k, h k • (pd k f).1 y := by
    conv_lhs => rw [← Finset.univ_sum_single h, map_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [pd_apply, ← map_smul, ← Pi.single_smul, smul_eq_mul, mul_one]
  have h1 : ‖fderiv ℝ f.1 y h‖ ≤ ∑ k, |h k| * ‖(pd k f).1 y‖ := by
    rw [e]
    refine (norm_sum_le _ _).trans (le_of_eq (Finset.sum_congr rfl fun k _ => ?_))
    rw [norm_smul, Real.norm_eq_abs]
  calc ‖fderiv ℝ f.1 y h‖ ^ 2 ≤ (∑ k, |h k| * ‖(pd k f).1 y‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
    _ ≤ (∑ k, |h k| ^ 2) * ∑ k, ‖(pd k f).1 y‖ ^ 2 := Finset.sum_mul_sq_le_sq_mul_sq _ _ _
    _ = _ := by simp only [sq_abs]

theorem cont_slope (f : Test ι) (h : ι → ℝ) : Continuous fun y => fderiv ℝ f.1 y h :=
  ((smooth f).continuous_fderiv (by simp)).clm_apply continuous_const

theorem slope_int (f : Test ι) (h : ι → ℝ) : ∫⁻ y, ‖fderiv ℝ f.1 y h‖ₑ ^ 2 ≤ ENNReal.ofReal ((∑ k, h k ^ 2) * grad f) := by
  have hi : Integrable fun y => (∑ k, h k ^ 2) * ∑ k, ‖(pd k f).1 y‖ ^ 2 :=
    (integrable_finset_sum _ fun k _ => integrable_sq (pd k f)).const_mul _
  have e : (∑ k, h k ^ 2) * grad f = ∫ y, (∑ k, h k ^ 2) * ∑ k, ‖(pd k f).1 y‖ ^ 2 := by
    rw [integral_const_mul, integral_finset_sum _ fun k _ => integrable_sq (pd k f)]; rfl
  rw [e, ofReal_integral_eq_lintegral_ofReal hi (.of_forall fun y => by positivity)]
  refine lintegral_mono fun y => ?_
  rw [← ofReal_norm_eq_enorm, ← ENNReal.ofReal_pow (norm_nonneg _)]
  exact ENNReal.ofReal_le_ofReal (slope_le f h y)

/-- **Moving a function costs its gradient.** -/
theorem shift_le (f : Test ι) (h : ι → ℝ) : ∫⁻ x, ‖f.1 (x + h) - f.1 x‖ₑ ^ 2 ≤ ENNReal.ofReal ((∑ k, h k ^ 2) * grad f) := by
  have hc : Continuous fun p : (ι → ℝ) × ℝ => fderiv ℝ f.1 (p.1 + p.2 • h) h := (cont_slope f h).comp (by fun_prop)
  have h1 : ∀ x, ‖f.1 (x + h) - f.1 x‖ₑ ^ 2 ≤ ∫⁻ t in Ioc (0 : ℝ) 1, ‖fderiv ℝ f.1 (x + t • h) h‖ₑ ^ 2 := fun x => by
    have hd : ∀ t : ℝ, HasDerivAt (fun t : ℝ => f.1 (x + t • h)) (fderiv ℝ f.1 (x + t • h) h) t := fun t => by
      have a : HasDerivAt (fun t : ℝ => x + t • h) h t := by simpa using ((hasDerivAt_id t).smul_const h).const_add x
      exact (diff f _).hasFDerivAt.comp_hasDerivAt t a
    have hx : Continuous fun t : ℝ => fderiv ℝ f.1 (x + t • h) h := hc.comp (by fun_prop : Continuous fun t : ℝ => (x, t))
    have e := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := 1) (fun t _ => hd t) (hx.intervalIntegrable _ _)
    rw [one_smul, zero_smul, add_zero, intervalIntegral.integral_of_le zero_le_one] at e
    rw [← e]
    refine (pow_le_pow_left' (enorm_integral_le_lintegral_enorm _) 2).trans ?_
    refine (sq_lintegral_le _ hx.enorm.measurable.aemeasurable).trans (le_of_eq ?_)
    simp
  calc ∫⁻ x, ‖f.1 (x + h) - f.1 x‖ₑ ^ 2 ≤ ∫⁻ x, ∫⁻ t in Ioc (0 : ℝ) 1, ‖fderiv ℝ f.1 (x + t • h) h‖ₑ ^ 2 := lintegral_mono h1
    _ = ∫⁻ t in Ioc (0 : ℝ) 1, ∫⁻ x, ‖fderiv ℝ f.1 (x + t • h) h‖ₑ ^ 2 :=
      lintegral_lintegral_swap (hc.measurable.enorm.pow_const 2).aemeasurable
    _ = ∫⁻ _ in Ioc (0 : ℝ) 1, ∫⁻ x, ‖fderiv ℝ f.1 x h‖ₑ ^ 2 :=
      lintegral_congr fun t => lintegral_add_right_eq_self (fun y => ‖fderiv ℝ f.1 y h‖ₑ ^ 2) (t • h)
    _ = ∫⁻ x, ‖fderiv ℝ f.1 x h‖ₑ ^ 2 := by simp
    _ ≤ _ := slope_int f h

/-! ## 2. The average over cubes -/

/-- The cube with corner `δ k` and side `δ`. -/
def cube (δ : ℝ) (k : ι → ℤ) : Set (ι → ℝ) := Set.pi univ fun i => Ico (δ * k i) (δ * k i + δ)

theorem measurableSet_cube (δ : ℝ) (k : ι → ℤ) : MeasurableSet (cube δ k) := MeasurableSet.univ_pi fun _ => measurableSet_Ico

theorem volume_cube (δ : ℝ) (k : ι → ℤ) : volume (cube δ k) = ENNReal.ofReal δ ^ Fintype.card ι := by
  rw [cube, Real.volume_pi_Ico]; simp

theorem mem_cube {δ : ℝ} (hδ : 0 < δ) {k : ι → ℤ} {x : ι → ℝ} : x ∈ cube δ k ↔ ∀ i, ⌊x i / δ⌋ = k i := by
  simp only [cube, mem_univ_pi, mem_Ico, Int.floor_eq_iff, le_div_iff₀ hδ, div_lt_iff₀ hδ]
  refine forall_congr' fun i => ?_
  rw [mul_comm δ, add_mul, one_mul]

theorem cube_ne_top (δ : ℝ) (k : ι → ℤ) : volume (cube δ k) ≠ ⊤ := by
  rw [volume_cube]; exact ENNReal.pow_ne_top ENNReal.ofReal_ne_top

/-- The corners of a large box of cubes. -/
def corners (ι : Type*) [Fintype ι] [DecidableEq ι] (N : ℕ) : Finset (ι → ℤ) := Fintype.piFinset fun _ => Finset.Icc (-(N : ℤ)) N

/-- The cube as a state. -/
def cubeSt (δ : ℝ) (k : ι → ℤ) : St ι := indicatorConstLp 2 (measurableSet_cube δ k) (cube_ne_top δ k) 1

/-- **The average over the cubes of a box**, an operator of finite rank. -/
def avg (δ : ℝ) (N : ℕ) : St ι →L[ℂ] St ι :=
  ∑ k ∈ corners ι N, ((δ ^ Fintype.card ι : ℝ) : ℂ)⁻¹ • (innerSL ℂ (cubeSt δ k)).smulRight (cubeSt δ k)

theorem compact_avg (δ : ℝ) (N : ℕ) : IsCompactOperator (avg (ι := ι) δ N) := by
  have h : avg (ι := ι) δ N ∈ compactOperator (RingHom.id ℂ) (St ι) (St ι) := by
    refine Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _ ?_
    show IsCompactOperator ((ContinuousLinearMap.toSpanSingleton ℂ (cubeSt δ k)) ∘ (innerSL ℂ (cubeSt (ι := ι) δ k)))
    exact IsCompactOperator.clm_comp (f := innerSL ℂ (cubeSt (ι := ι) δ k))
      (isCompactOperator_of_locallyCompactSpace_dom (ContinuousLinearMap.id ℂ ℂ) |>.comp_clm (innerSL ℂ (cubeSt (ι := ι) δ k))) _
  exact h

theorem avg_ae (δ : ℝ) (N : ℕ) (f : Test ι) : (avg δ N (toSt f) : (ι → ℝ) → ℂ) =ᵐ[volume]
    fun x => ∑ k ∈ corners ι N, (((δ ^ Fintype.card ι : ℝ) : ℂ)⁻¹ * ∫ y in cube δ k, f.1 y) * (cube δ k).indicator (fun _ => 1) x := by
  have e : avg δ N (toSt f) = ∑ k ∈ corners ι N, (((δ ^ Fintype.card ι : ℝ) : ℂ)⁻¹ * ∫ y in cube δ k, f.1 y) • cubeSt δ k := by
    rw [avg, ContinuousLinearMap.sum_apply]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [ContinuousLinearMap.smul_apply, ContinuousLinearMap.smulRight_apply, innerSL_apply_apply, cubeSt, L2.inner_indicatorConstLp_one, smul_smul]
    congr 2
    exact setIntegral_congr_ae (measurableSet_cube δ k) ((toSt_ae f).mono fun x h _ => h)
  rw [e]
  refine (Lp.coeFn_finsetSum _ _).trans ?_
  have h : ∀ᵐ x, ∀ k ∈ corners ι N, ((((δ ^ Fintype.card ι : ℝ) : ℂ)⁻¹ * ∫ y in cube δ k, f.1 y) • cubeSt δ k : St ι) x =
      (((δ ^ Fintype.card ι : ℝ) : ℂ)⁻¹ * ∫ y in cube δ k, f.1 y) * (cube δ k).indicator (fun _ => 1) x := by
    refine (ae_ball_iff (Finset.countable_toSet _)).2 fun k _ => ?_
    filter_upwards [Lp.coeFn_smul (((δ ^ Fintype.card ι : ℝ) : ℂ)⁻¹ * ∫ y in cube δ k, f.1 y) (cubeSt δ k),
      indicatorConstLp_coeFn (p := 2) (hs := measurableSet_cube δ k) (hμs := cube_ne_top δ k) (c := (1 : ℂ))] with x a b
    rw [a, Pi.smul_apply, cubeSt, b, smul_eq_mul]
  filter_upwards [h] with x hx
  rw [Finset.sum_apply]
  exact Finset.sum_congr rfl hx

/-- Inside the box the average is wrong by the mean change over a distance `δ`. -/
theorem avg_inside {δ : ℝ} (hδ : 0 < δ) {N : ℕ} (f : Test ι) {x : ι → ℝ} (hx : (fun i => ⌊x i / δ⌋) ∈ corners ι N) :
    ‖f.1 x - ∑ k ∈ corners ι N, (((δ ^ Fintype.card ι : ℝ) : ℂ)⁻¹ * ∫ y in cube δ k, f.1 y) * (cube δ k).indicator (fun _ => 1) x‖ₑ ^ 2 ≤
      (ENNReal.ofReal δ ^ Fintype.card ι)⁻¹ * ∫⁻ h in Set.pi univ fun _ : ι => Ico (-δ) δ, ‖f.1 (x + h) - f.1 x‖ₑ ^ 2 := by
  set k₀ : ι → ℤ := fun i => ⌊x i / δ⌋ with hk
  have hx0 : x ∈ cube δ k₀ := (mem_cube hδ).2 fun _ => rfl
  have v0 : (δ ^ Fintype.card ι : ℝ) ≠ 0 := (pow_pos hδ _).ne'
  have hv : volume.real (cube δ k₀) = δ ^ Fintype.card ι := by
    rw [Measure.real, volume_cube, ENNReal.toReal_pow, ENNReal.toReal_ofReal hδ.le]
  have e1 : ∑ k ∈ corners ι N, (((δ ^ Fintype.card ι : ℝ) : ℂ)⁻¹ * ∫ y in cube δ k, f.1 y) * (cube δ k).indicator (fun _ => 1) x =
      ((δ ^ Fintype.card ι : ℝ) : ℂ)⁻¹ * ∫ y in cube δ k₀, f.1 y := by
    rw [Finset.sum_eq_single_of_mem k₀ hx fun k _ hne => ?_]
    · rw [indicator_of_mem hx0, mul_one]
    · rw [indicator_of_notMem (fun h => hne (funext fun i => ((mem_cube hδ).1 h i).symm)), mul_zero]
  have hfi : IntegrableOn f.1 (cube δ k₀) := ((cont f).integrable_of_hasCompactSupport (cpt f)).integrableOn
  have e2 : f.1 x - ((δ ^ Fintype.card ι : ℝ) : ℂ)⁻¹ * ∫ y in cube δ k₀, f.1 y =
      ((δ ^ Fintype.card ι : ℝ) : ℂ)⁻¹ * ∫ y in cube δ k₀, (f.1 x - f.1 y) := by
    rw [integral_sub (integrableOn_const (C := f.1 x) (cube_ne_top δ k₀) enorm_ne_top) hfi, setIntegral_const, hv, real_smul, mul_sub, ← mul_assoc,
      inv_mul_cancel₀ (ofReal_ne_zero.2 v0), one_mul]
  have hv2 : ‖((δ ^ Fintype.card ι : ℝ) : ℂ)⁻¹‖ₑ = (ENNReal.ofReal δ ^ Fintype.card ι)⁻¹ := by
    rw [enorm_inv (ofReal_ne_zero.2 v0), ← ofReal_norm_eq_enorm, norm_real, Real.norm_of_nonneg (pow_pos hδ _).le, ENNReal.ofReal_pow hδ.le]
  set v : ℝ≥0∞ := ENNReal.ofReal δ ^ Fintype.card ι with hvdef
  have v1 : v ≠ 0 := pow_ne_zero _ (ENNReal.ofReal_pos.2 hδ).ne'
  have v2 : v ≠ ⊤ := ENNReal.pow_ne_top ENNReal.ofReal_ne_top
  rw [e1, e2, enorm_mul, hv2, mul_pow]
  have h1 : ‖∫ y in cube δ k₀, (f.1 x - f.1 y)‖ₑ ^ 2 ≤ v * ∫⁻ y in cube δ k₀, ‖f.1 y - f.1 x‖ₑ ^ 2 := by
    refine (pow_le_pow_left' (enorm_integral_le_lintegral_enorm _) 2).trans ?_
    refine (sq_lintegral_le _ (continuous_const.sub (cont f)).enorm.measurable.aemeasurable).trans (le_of_eq ?_)
    rw [Measure.restrict_apply_univ, volume_cube]
    refine congrArg _ (lintegral_congr fun y => ?_)
    rw [← enorm_sub_rev]; rfl
  have h2 : ∫⁻ y in cube δ k₀, ‖f.1 y - f.1 x‖ₑ ^ 2 ≤ ∫⁻ h in Set.pi univ fun _ : ι => Ico (-δ) δ, ‖f.1 (x + h) - f.1 x‖ₑ ^ 2 := by
    rw [← lintegral_indicator (measurableSet_cube δ k₀), ← lintegral_indicator (MeasurableSet.univ_pi fun _ => measurableSet_Ico),
      ← lintegral_add_right_eq_self _ x]
    refine lintegral_mono fun h => ?_
    refine indicator_apply_le' (fun hm => ?_) fun _ => zero_le
    rw [indicator_of_mem, add_comm x h]
    rw [mem_univ_pi]
    intro i
    have a := mem_univ_pi.1 hm i
    have b := mem_univ_pi.1 hx0 i
    simp only [Pi.add_apply, mem_Ico] at a b ⊢
    constructor <;> linarith [a.1, a.2, b.1, b.2]
  calc v⁻¹ ^ 2 * ‖∫ y in cube δ k₀, (f.1 x - f.1 y)‖ₑ ^ 2 ≤ v⁻¹ ^ 2 * (v * ∫⁻ y in cube δ k₀, ‖f.1 y - f.1 x‖ₑ ^ 2) := by gcongr
    _ = v⁻¹ * ∫⁻ y in cube δ k₀, ‖f.1 y - f.1 x‖ₑ ^ 2 := by
      rw [pow_two, mul_assoc, ← mul_assoc v⁻¹ v, ENNReal.inv_mul_cancel v1 v2, one_mul]
    _ ≤ _ := by gcongr

/-- What lies outside a box of side `2R`. -/
def outside (ι : Type*) (R : ℝ) : Set (ι → ℝ) := {x | ∃ i, R ≤ |x i|}

theorem measurableSet_outside (R : ℝ) : MeasurableSet (outside ι R) := by
  have : outside ι R = ⋃ i, {x | R ≤ |x i|} := by ext; simp [outside]
  rw [this]
  exact MeasurableSet.iUnion fun i => measurableSet_le measurable_const (measurable_pi_apply i).abs

theorem not_corner {δ : ℝ} (hδ : 0 < δ) {N : ℕ} {x : ι → ℝ} (h : (fun i => ⌊x i / δ⌋) ∉ corners ι N) : x ∈ outside ι (N * δ) := by
  simp only [corners, Fintype.mem_piFinset, not_forall, Finset.mem_Icc, not_and_or, not_le] at h
  obtain ⟨i, h⟩ := h
  refine ⟨i, ?_⟩
  rcases h with h | h
  · have h1 : x i / δ < -(N : ℝ) := by
      have := Int.floor_lt.1 h; push_cast at this; exact this
    rw [div_lt_iff₀ hδ] at h1
    exact le_abs.2 (Or.inr (by linarith))
  · have h1 : ((N : ℤ) : ℝ) ≤ x i / δ := Int.le_floor.1 h.le
    rw [le_div_iff₀ hδ] at h1
    exact le_abs.2 (Or.inl (by exact_mod_cast h1))

/-- **How far the average is from the function.** -/
theorem avg_near {δ : ℝ} (hδ : 0 < δ) (N : ℕ) (f : Test ι) : ‖toSt f - avg δ N (toSt f)‖ ^ 2 ≤
    (∫ x in outside ι (N * δ), ‖f.1 x‖ ^ 2) + 2 ^ Fintype.card ι * (Fintype.card ι * δ ^ 2 * grad f) := by
  set n := Fintype.card ι with hn
  set F : (ι → ℝ) → ℂ := fun x => ∑ k ∈ corners ι N, (((δ ^ n : ℝ) : ℂ)⁻¹ * ∫ y in cube δ k, f.1 y) * (cube δ k).indicator (fun _ => 1) x with hF
  set v : ℝ≥0∞ := ENNReal.ofReal δ ^ n with hvdef
  have v1 : v ≠ 0 := pow_ne_zero _ (ENNReal.ofReal_pos.2 hδ).ne'
  have v2 : v ≠ ⊤ := ENNReal.pow_ne_top ENNReal.ofReal_ne_top
  set B : Set (ι → ℝ) := Set.pi univ fun _ : ι => Ico (-δ) δ with hB
  have hcj : Measurable fun p : (ι → ℝ) × (ι → ℝ) => ‖f.1 (p.1 + p.2) - f.1 p.1‖ₑ ^ 2 :=
    (((cont f).comp (continuous_fst.add continuous_snd)).sub ((cont f).comp continuous_fst)).measurable.enorm.pow_const 2
  have hae : ((toSt f - avg δ N (toSt f) : St ι) : (ι → ℝ) → ℂ) =ᵐ[volume] fun x => f.1 x - F x := by
    filter_upwards [Lp.coeFn_sub (toSt f) (avg δ N (toSt f)), toSt_ae f, avg_ae δ N f] with x a b c
    rw [a, Pi.sub_apply, b, c]
  have h1 : ENNReal.ofReal (‖toSt f - avg δ N (toSt f)‖ ^ 2) = ∫⁻ x, ‖f.1 x - F x‖ₑ ^ 2 := by
    rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm_eq_enorm, Lp.enorm_def, eLpNorm_congr_ae hae,
      eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num), ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
    norm_num
  have h2 : ∀ x, ‖f.1 x - F x‖ₑ ^ 2 ≤ (outside ι (N * δ)).indicator (fun x => ‖f.1 x‖ₑ ^ 2) x + v⁻¹ * ∫⁻ h in B, ‖f.1 (x + h) - f.1 x‖ₑ ^ 2 := by
    intro x
    by_cases hx : (fun i => ⌊x i / δ⌋) ∈ corners ι N
    · exact (avg_inside hδ f hx).trans le_add_self
    · have e : F x = 0 := Finset.sum_eq_zero fun k hk => by
        rw [indicator_of_notMem (fun h => hx (by rwa [funext ((mem_cube hδ).1 h)])), mul_zero]
      rw [e, sub_zero, indicator_of_mem (not_corner hδ hx)]
      exact le_self_add
  have hvB : volume B = 2 ^ n * v := by
    rw [hB, Real.volume_pi_Ico]
    simp only [sub_neg_eq_add, Finset.prod_const, Finset.card_univ]
    rw [← two_mul, ENNReal.ofReal_mul zero_le_two, mul_pow, ENNReal.ofReal_ofNat]
  have h3 : ∫⁻ x, ∫⁻ h in B, ‖f.1 (x + h) - f.1 x‖ₑ ^ 2 ≤ volume B * ENNReal.ofReal (n * δ ^ 2 * grad f) := by
    rw [lintegral_lintegral_swap hcj.aemeasurable]
    calc ∫⁻ h in B, ∫⁻ x, ‖f.1 (x + h) - f.1 x‖ₑ ^ 2 ≤ ∫⁻ _ in B, ENNReal.ofReal (n * δ ^ 2 * grad f) := by
          refine setLIntegral_mono measurable_const fun h hh => (shift_le f h).trans (ENNReal.ofReal_le_ofReal ?_)
          refine mul_le_mul_of_nonneg_right ?_ (grad_nonneg f)
          calc ∑ k, h k ^ 2 ≤ ∑ _k : ι, δ ^ 2 := Finset.sum_le_sum fun k _ => by
                have a := mem_univ_pi.1 hh k
                exact sq_le_sq' a.1 a.2.le
            _ = n * δ ^ 2 := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ = _ := by rw [setLIntegral_const, mul_comm]
  have h4 : ∫⁻ x in outside ι (N * δ), ‖f.1 x‖ₑ ^ 2 = ENNReal.ofReal (∫ x in outside ι (N * δ), ‖f.1 x‖ ^ 2) := by
    rw [ofReal_integral_eq_lintegral_ofReal (integrable_sq f).integrableOn (.of_forall fun x => sq_nonneg _)]
    refine lintegral_congr fun x => ?_
    rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm_eq_enorm]
  have h0 : 0 ≤ ∫ x in outside ι (N * δ), ‖f.1 x‖ ^ 2 := integral_nonneg fun _ => sq_nonneg _
  have hg : 0 ≤ n * δ ^ 2 * grad f := mul_nonneg (by positivity) (grad_nonneg f)
  refine (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 ?_
  rw [h1, ENNReal.ofReal_add h0 (by positivity), ← h4, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow zero_le_two, ENNReal.ofReal_ofNat]
  calc ∫⁻ x, ‖f.1 x - F x‖ₑ ^ 2 ≤ ∫⁻ x, ((outside ι (N * δ)).indicator (fun x => ‖f.1 x‖ₑ ^ 2) x + v⁻¹ * ∫⁻ h in B, ‖f.1 (x + h) - f.1 x‖ₑ ^ 2) := lintegral_mono h2
    _ = (∫⁻ x in outside ι (N * δ), ‖f.1 x‖ₑ ^ 2) + v⁻¹ * ∫⁻ x, ∫⁻ h in B, ‖f.1 (x + h) - f.1 x‖ₑ ^ 2 := by
      rw [lintegral_add_left (((cont f).measurable.enorm.pow_const 2).indicator (measurableSet_outside _)),
        lintegral_indicator (measurableSet_outside _), lintegral_const_mul' _ _ (ENNReal.inv_ne_top.2 v1)]
    _ ≤ (∫⁻ x in outside ι (N * δ), ‖f.1 x‖ₑ ^ 2) + v⁻¹ * (volume B * ENNReal.ofReal (n * δ ^ 2 * grad f)) := by gcongr
    _ = _ := by
      rw [hvB, mul_comm (2 ^ n) v, mul_assoc v, ← mul_assoc v⁻¹, ENNReal.inv_mul_cancel v1 v2, one_mul]

/-! ## 3. Rellich -/

/-- States of bounded energy have little weight far out. -/
def Confines (W : Pot ι κ) : Prop := ∀ ε : ℝ, 0 < ε → ∃ R : ℝ, ∀ f : Test ι, ∫ x in outside ι R, ‖f.1 x‖ ^ 2 ≤ ε * ‖ofTest W f‖ ^ 2

theorem grad_le (W : Pot ι κ) (f : Test ι) : W.s ^ 2 * grad f ≤ ‖ofTest W f‖ ^ 2 := by
  rw [norm_eq_energy, energy_ofTest]
  have h : 0 ≤ ∑ c, ∫ x, W.P c x ^ 2 * ‖f.1 x‖ ^ 2 := Finset.sum_nonneg fun _ _ => integral_nonneg fun _ => by positivity
  have h2 := sq_nonneg ‖(form W).emb (ofTest W f)‖
  unfold grad
  linarith

/-- An operator near compact ones is compact. -/
theorem compact_of_near {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]
    (A : E →L[ℂ] F) (h : ∀ η : ℝ, 0 < η → ∃ T : E →L[ℂ] F, IsCompactOperator T ∧ ∀ u, ‖A u - T u‖ ≤ η * ‖u‖) : IsCompactOperator A := by
  choose T h1 h2 using fun m : ℕ => h (1 / ((m : ℝ) + 1)) (by positivity)
  refine isCompactOperator_of_tendsto (l := atTop) (F := T) ?_ (.of_forall h1)
  refine tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero (fun _ => norm_nonneg _) (fun m => ?_) tendsto_one_div_add_atTop_nhds_zero_nat)
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun u => ?_
  rw [ContinuousLinearMap.sub_apply, norm_sub_rev]
  exact h2 m u

/-- **Bounded energy is compact**, when the energy confines. -/
theorem compact_form (W : Pot ι κ) (hs : W.s ≠ 0) (hW : Confines W) : IsCompactOperator (form W).emb := by
  refine compact_of_near _ fun η hη => ?_
  have hs2 : 0 < W.s ^ 2 := by positivity
  set n : ℝ := (Fintype.card ι : ℝ)
  have hn : 0 ≤ n := Nat.cast_nonneg _
  obtain ⟨R, hR⟩ := hW (η ^ 2 / 8) (by positivity)
  -- cubes so small that the gradient does not matter
  obtain ⟨δ, hδ, hδ2⟩ : ∃ δ : ℝ, 0 < δ ∧ 2 ^ Fintype.card ι * (n * δ ^ 2) ≤ W.s ^ 2 * (η ^ 2 / 8) := by
    have ht : Tendsto (fun δ : ℝ => 2 ^ Fintype.card ι * (n * δ ^ 2)) (𝓝[>] 0) (𝓝 (2 ^ Fintype.card ι * (n * 0 ^ 2))) :=
      ((by fun_prop : Continuous fun δ : ℝ => 2 ^ Fintype.card ι * (n * δ ^ 2)).tendsto 0).mono_left nhdsWithin_le_nhds
    have h0 : 2 ^ Fintype.card ι * (n * (0 : ℝ) ^ 2) < W.s ^ 2 * (η ^ 2 / 8) := by
      rw [zero_pow two_ne_zero, mul_zero, mul_zero]; positivity
    obtain ⟨δ, a, b⟩ := ((ht.eventually (gt_mem_nhds h0)).and self_mem_nhdsWithin).exists
    exact ⟨δ, b, a.le⟩
  obtain ⟨N, hN⟩ := exists_nat_ge (R / δ)
  have hN' : R ≤ N * δ := (div_le_iff₀ hδ).1 hN
  refine ⟨avg δ N ∘L (form W).emb, (compact_avg δ N).comp_clm _, ?_⟩
  intro u
  refine (dense_ofTest W).induction_on (p := fun u => ‖(form W).emb u - (avg δ N ∘L (form W).emb) u‖ ≤ η * ‖u‖) u
    (isClosed_le (by fun_prop) (by fun_prop)) fun f => ?_
  have h1 := avg_near hδ N f
  have h2 : ∫ x in outside ι (N * δ), ‖f.1 x‖ ^ 2 ≤ η ^ 2 / 8 * ‖ofTest W f‖ ^ 2 := by
    refine le_trans (setIntegral_mono_set (integrable_sq f).integrableOn (.of_forall fun _ => sq_nonneg _) ?_) (hR f)
    exact HasSubset.Subset.eventuallyLE fun x ⟨i, hi⟩ => ⟨i, hN'.trans hi⟩
  have h3 := grad_le W f
  have h4 : 2 ^ Fintype.card ι * (n * δ ^ 2 * grad f) ≤ η ^ 2 / 8 * ‖ofTest W f‖ ^ 2 := by
    calc 2 ^ Fintype.card ι * (n * δ ^ 2 * grad f) = 2 ^ Fintype.card ι * (n * δ ^ 2) * grad f := by ring
      _ ≤ W.s ^ 2 * (η ^ 2 / 8) * grad f := mul_le_mul_of_nonneg_right hδ2 (grad_nonneg f)
      _ = η ^ 2 / 8 * (W.s ^ 2 * grad f) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left h3 (by positivity)
  refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).1 ?_
  have e : (form W).emb (ofTest W f) - (avg δ N ∘L (form W).emb) (ofTest W f) = toSt f - avg δ N (toSt f) := rfl
  rw [e, mul_pow]
  nlinarith [sq_nonneg (η * ‖ofTest W f‖)]

end RH.ColourPoint

end
