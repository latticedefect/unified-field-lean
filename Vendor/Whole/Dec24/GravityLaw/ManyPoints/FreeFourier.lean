import Vendor.Whole.Dec24.GravityLaw.ManyPoints.Clauses
import Mathlib.Analysis.Fourier.AddCircle

/-!
# Fourier coefficients of the test functions on the circle

For a smooth real function `h` of period `L`, `fc h k` is its `k`-th Fourier coefficient.

* `fc_add`, `fc_neg`, `fc_smul`, `fc_conj`, `fc_shift`, `fc_deriv`: they are additive, `conj (fc h k) = fc h (−k)`, moving `h` by `a`
  multiplies by `e^{−2πika/L}`, and the derivative multiplies by `2πik/L`.
* `parseval`: `∑_k conj(fc h k) fc f k = (1/L) ∫_0^L h f`.
* `Test.D`: the derivative of a test function.
* `bump`: a smooth nonnegative periodic function, positive exactly at the points at distance less than `r` from `q`.

On the proof path: the one-quantum states of the free field with which the clauses of the continuum theory are tested.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace RH.GravityLaw.ManyPoints

open MeasureTheory Set Filter AddCircle

open scoped Topology ENNReal ComplexConjugate Real InnerProductSpace NNReal

variable {L : ℝ}

/-- The test function as a complex continuous function on the circle. -/
def cf (h : Test L) : C(AddCircle L, ℂ) :=
  ⟨fun x => ((h.2.2.lift x : ℝ) : ℂ), Complex.continuous_ofReal.comp (continuous_coinduced_dom.2 h.2.1.continuous)⟩

theorem cf_coe (h : Test L) (x : ℝ) : cf h (x : AddCircle L) = (h.1 x : ℂ) := rfl

/-- The derivative of a test function. -/
def Test.D (h : Test L) : Test L :=
  ⟨deriv h.1, (contDiff_infty_iff_deriv.1 h.2.1).2, fun x => by
    have e : (fun y => h.1 (y + L)) = h.1 := funext h.2.2
    rw [← deriv_comp_add_const, e]⟩

theorem Test.hasDerivAt (h : Test L) (x : ℝ) : HasDerivAt h.1 ((Test.D h).1 x) x :=
  ((h.2.1.differentiable (by simp)) x).hasDerivAt

section fourier

variable [hL : Fact (0 < L)]

/-- The `k`-th Fourier coefficient. -/
def fc (h : Test L) (k : ℤ) : ℂ := fourierCoeff (cf h) k

theorem integrable_cf (h : Test L) : Integrable (cf h) (haarAddCircle (T := L)) :=
  (cf h).continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

theorem fc_add (h f : Test L) (k : ℤ) : fc (h + f) k = fc h k + fc f k := by
  have e : (cf (h + f) : AddCircle L → ℂ) = cf h + cf f := by
    funext x
    induction x using QuotientAddGroup.induction_on with
    | H x => exact (Complex.ofReal_add _ _)
  rw [fc, e, fourierCoeff.add (integrable_cf h) (integrable_cf f)]
  rfl

theorem fc_smul (s : ℝ) (h : Test L) (k : ℤ) : fc (s • h) k = s * fc h k := by
  have e : (cf (s • h) : AddCircle L → ℂ) = fun x => (s : ℂ) * cf h x := by
    funext x
    induction x using QuotientAddGroup.induction_on with
    | H x => exact (Complex.ofReal_mul _ _)
  rw [fc, e, fourierCoeff.const_mul]
  rfl

theorem fc_neg (h : Test L) (k : ℤ) : fc (-h) k = -fc h k := by
  rw [show -h = (-1 : ℝ) • h from (neg_one_smul ℝ h).symm, fc_smul]; push_cast; ring

theorem fc_conj (h : Test L) (k : ℤ) : conj (fc h k) = fc h (-k) := by
  rw [fc, fc, fourierCoeff, fourierCoeff, ← integral_conj]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  induction x using QuotientAddGroup.induction_on with
  | H x =>
    show conj (fourier (-k) (x : AddCircle L) • cf h (x : AddCircle L)) = fourier (- -k) (x : AddCircle L) • cf h (x : AddCircle L)
    rw [smul_eq_mul, smul_eq_mul, map_mul, cf_coe, Complex.conj_ofReal, ← fourier_neg]

theorem fc_eq (h : Test L) (k : ℤ) :
    fc h k = (1 / L : ℝ) • ∫ x in (0 : ℝ)..L, fourier (-k) (x : AddCircle L) * (h.1 x : ℂ) := by
  have := fourierCoeff_eq_intervalIntegral (T := L) (cf h) k 0
  rw [zero_add] at this
  exact this

/-- **Moving the test function multiplies the coefficients by phases.** -/
theorem fc_shift (a : ℝ) (h : Test L) (k : ℤ) :
    fc (Test.shift a h) k = Complex.exp (-(2 * π * Complex.I * k * a / L)) * fc h k := by
  have e : ∀ x : AddCircle L, cf (Test.shift a h) x = cf h (x - (a : AddCircle L)) := fun x => by
    induction x using QuotientAddGroup.induction_on with
    | H x => rfl
  have h1 : fourierCoeff (cf (Test.shift a h)) k =
      ∫ t : AddCircle L, (fun s => fourier (-k) (s + (a : AddCircle L)) • cf h s) (t - (a : AddCircle L)) ∂haarAddCircle := by
    refine integral_congr_ae (ae_of_all _ fun t => ?_)
    simp only [sub_add_cancel, e]
  rw [fc, h1, integral_sub_right_eq_self (fun s : AddCircle L => fourier (-k) (s + (a : AddCircle L)) • cf h s), fc,
    fourierCoeff, ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun t => ?_)
  have h2 : fourier (-k) (t + (a : AddCircle L)) = fourier (-k) t * fourier (-k) (a : AddCircle L) := by
    rw [fourier_apply, fourier_apply, fourier_apply, smul_add, toCircle_add, Circle.coe_mul]
  have h3 : fourier (-k) (a : AddCircle L) = Complex.exp (-(2 * π * Complex.I * k * a / L)) := by
    rw [fourier_coe_apply]
    congr 1
    push_cast
    ring
  simp only [h2, h3, smul_eq_mul]
  ring

/-- **The derivative multiplies the coefficients by `2πik/L`.** -/
theorem fc_deriv (h : Test L) (k : ℤ) : fc (Test.D h) k = 2 * π * Complex.I * k / L * fc h k := by
  have hL0 : (L : ℂ) ≠ 0 := by exact_mod_cast hL.out.ne'
  let F : ℝ → ℂ := fun x => fourier (-k) (x : AddCircle L)
  let c : ℂ := -2 * π * Complex.I * k / L
  have hF : ∀ x, HasDerivAt F (c * F x) x := fun x => hasDerivAt_fourier_neg L k x
  have hFc : Continuous F := continuous_iff_continuousAt.2 fun x => (hF x).continuousAt
  have hh : ∀ x, HasDerivAt (fun x => (h.1 x : ℂ)) (((Test.D h).1 x : ℝ) : ℂ) x := fun x => (Test.hasDerivAt h x).ofReal_comp
  have hhc : Continuous fun x => (h.1 x : ℂ) := Complex.continuous_ofReal.comp h.2.1.continuous
  have hDc : Continuous fun x => ((Test.D h).1 x : ℂ) := Complex.continuous_ofReal.comp (Test.D h).2.1.continuous
  have i1 : IntervalIntegrable (fun x => c * F x * (h.1 x : ℂ)) volume 0 L :=
    ((continuous_const.mul hFc).mul hhc).intervalIntegrable _ _
  have i2 : IntervalIntegrable (fun x => F x * ((Test.D h).1 x : ℂ)) volume 0 L := (hFc.mul hDc).intervalIntegrable _ _
  have h1 := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := L) (f := fun x => F x * (h.1 x : ℂ))
    (fun x _ => (hF x).mul (hh x)) (i1.add i2)
  have h2 : F L * (h.1 L : ℂ) - F 0 * (h.1 0 : ℂ) = 0 := by
    have e1 : ((L : ℝ) : AddCircle L) = ((0 : ℝ) : AddCircle L) := by rw [coe_period, QuotientAddGroup.mk_zero]
    have e2 : h.1 L = h.1 0 := by have := h.2.2 0; rwa [zero_add] at this
    simp only [F]
    rw [e1, e2, sub_self]
  rw [h2, intervalIntegral.integral_add i1 i2] at h1
  have h3 : ∫ x in (0 : ℝ)..L, c * F x * (h.1 x : ℂ) = c * ∫ x in (0 : ℝ)..L, F x * (h.1 x : ℂ) := by
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr fun x _ => by ring
  rw [h3] at h1
  rw [fc_eq, fc_eq, Complex.real_smul, Complex.real_smul]
  have h4 : ∫ x in (0 : ℝ)..L, F x * ((Test.D h).1 x : ℂ) = -c * ∫ x in (0 : ℝ)..L, F x * (h.1 x : ℂ) := by
    linear_combination h1
  show _ * ∫ x in (0 : ℝ)..L, F x * ((Test.D h).1 x : ℂ) = _
  rw [h4]
  simp only [c, F]
  ring

/-- The integral `∫_0^L h f`. -/
def br (h f : Test L) : ℝ := ∫ x in (0 : ℝ)..L, h.1 x * f.1 x

/-- **Parseval**: `∑_k conj(fc h k) fc f k = (1/L) ∫_0^L h f`. -/
theorem parseval (h f : Test L) : HasSum (fun k => conj (fc h k) * fc f k) ((br h f / L : ℝ) : ℂ) := by
  let X := ContinuousMap.toLp (E := ℂ) 2 (haarAddCircle (T := L)) ℂ (cf h)
  let Y := ContinuousMap.toLp (E := ℂ) 2 (haarAddCircle (T := L)) ℂ (cf f)
  have h1 := lp.hasSum_inner (𝕜 := ℂ) (fourierBasis.repr X) (fourierBasis.repr Y)
  have e1 : ∀ k, ⟪fourierBasis.repr X k, fourierBasis.repr Y k⟫_ℂ = conj (fc h k) * fc f k := fun k => by
    rw [fourierBasis_repr, fourierBasis_repr, fourierCoeff_toLp, fourierCoeff_toLp, RCLike.inner_apply, mul_comm]
    rfl
  simp only [e1] at h1
  have e2 : ⟪fourierBasis.repr X, fourierBasis.repr Y⟫_ℂ = ((br h f / L : ℝ) : ℂ) := by
    rw [LinearIsometryEquiv.inner_map_map, ContinuousMap.inner_toLp]
    have e3 := AddCircle.integral_haarAddCircle (T := L) (f := fun x => cf f x * conj (cf h x))
    rw [e3, ← AddCircle.intervalIntegral_preimage L 0, zero_add, br, div_eq_inv_mul, Complex.ofReal_mul,
      ← intervalIntegral.integral_ofReal, Complex.real_smul]
    congr 1
    refine intervalIntegral.integral_congr fun x _ => ?_
    simp only [cf_coe, Complex.conj_ofReal]
    push_cast
    ring
  rwa [e2] at h1

theorem summable_fc (h : Test L) : Summable fun k => ‖fc h k‖ ^ 2 := by
  have h1 := (parseval h h).summable.norm
  refine h1.congr fun k => ?_
  rw [norm_mul, RCLike.norm_conj, sq]

/-- `∑ ‖fc h k‖² ≤ δ²` if `|h| ≤ δ`. -/
theorem tsum_fc_le (h : Test L) {δ : ℝ} (hδ : ∀ x, |h.1 x| ≤ δ) : ∑' k, ‖fc h k‖ ^ 2 ≤ δ ^ 2 := by
  have hL0 := hL.out
  have h1 : HasSum (fun k => ((‖fc h k‖ ^ 2 : ℝ) : ℂ)) ((br h h / L : ℝ) : ℂ) := by
    refine (parseval h h).congr_fun fun k => ?_
    rw [Complex.conj_mul']; push_cast; rfl
  rw [(Complex.hasSum_ofReal.1 h1).tsum_eq, div_le_iff₀ hL0]
  have hc : Continuous fun x => h.1 x * h.1 x := h.2.1.continuous.mul h.2.1.continuous
  have h2 := intervalIntegral.integral_mono_on (μ := volume) hL0.le (hc.intervalIntegrable 0 L)
    (continuous_const.intervalIntegrable 0 L) (g := fun _ => δ ^ 2) fun x _ => by
      have := hδ x
      rw [← abs_mul_abs_self, ← sq]
      exact pow_le_pow_left₀ (abs_nonneg _) this 2
  rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at h2
  rw [br]
  linarith

end fourier

/-! ## Bumps -/

/-- A smooth function of period `L`, positive at the points nearer than `r` to `q` along the circle and `0` at the others. -/
def bump (hL : 0 < L) (q r : ℝ) : Test L :=
  ⟨fun x => expNegInvGlue (Real.cos (2 * π * (x - q) / L) - Real.cos (2 * π * r / L)),
    expNegInvGlue.contDiff.comp (by fun_prop), fun x => by
      have e : 2 * π * (x + L - q) / L = 2 * π * (x - q) / L + 2 * π := by field_simp; ring
      show expNegInvGlue _ = expNegInvGlue _
      rw [e, Real.cos_add_two_pi]⟩

theorem bump_nonneg (hL : 0 < L) (q r x : ℝ) : 0 ≤ (bump hL q r).1 x := expNegInvGlue.nonneg _

theorem cos_circ (hL : 0 < L) (x q : ℝ) : Real.cos (2 * π * (x - q) / L) = Real.cos (2 * π * circDist L x q / L) := by
  rw [circDist, AddCircle.norm_eq]
  set n := round (L⁻¹ * (x - q))
  have h1 : Real.cos (2 * π * (x - q) / L) = Real.cos (2 * π * (x - q - n * L) / L) := by
    rw [show 2 * π * (x - q - n * L) / L = 2 * π * (x - q) / L - n * (2 * π) by field_simp, Real.cos_sub_int_mul_two_pi]
  rw [h1]
  rcases abs_choice (x - q - n * L) with h | h <;> rw [h]
  rw [show 2 * π * -(x - q - n * L) / L = -(2 * π * (x - q - n * L) / L) by ring, Real.cos_neg]

theorem circDist_nonneg (x y : ℝ) : 0 ≤ circDist L x y := norm_nonneg _

theorem circDist_le_half (hL : 0 < L) (x y : ℝ) : circDist L x y ≤ L / 2 := by
  have := AddCircle.norm_le_half_period L (x := ((x - y : ℝ) : AddCircle L)) hL.ne'
  rwa [abs_of_pos hL] at this

theorem circDist_triangle (x y z : ℝ) : circDist L x z ≤ circDist L x y + circDist L y z := by
  have h := norm_add_le ((x - y : ℝ) : AddCircle L) ((y - z : ℝ) : AddCircle L)
  rwa [← AddCircle.coe_add, sub_add_sub_cancel] at h

theorem circDist_comm (x y : ℝ) : circDist L x y = circDist L y x := by
  rw [circDist, circDist, ← norm_neg, ← AddCircle.coe_neg, neg_sub]

theorem circDist_le_abs (x y : ℝ) : circDist L x y ≤ |x - y| := by
  have := QuotientAddGroup.norm_mk_le_norm (S := AddSubgroup.zmultiples L) (m := x - y)
  rwa [Real.norm_eq_abs] at this

/-- **Where the bump is positive.** -/
theorem bump_pos_iff (hL : 0 < L) (q : ℝ) {r : ℝ} (hr0 : 0 ≤ r) (hr : r ≤ L / 2) (x : ℝ) :
    (bump hL q r).1 x ≠ 0 ↔ circDist L x q < r := by
  have k : ∀ d : ℝ, 0 ≤ d → d ≤ L / 2 → 2 * π * d / L ∈ Icc 0 π := fun d h1 h2 => by
    refine ⟨by positivity, ?_⟩
    rw [div_le_iff₀ hL]
    nlinarith [Real.pi_pos]
  have h1 : (bump hL q r).1 x ≠ 0 ↔ Real.cos (2 * π * r / L) < Real.cos (2 * π * circDist L x q / L) := by
    show expNegInvGlue _ ≠ 0 ↔ _
    rw [Ne, expNegInvGlue.zero_iff_nonpos, not_le, sub_pos, cos_circ hL]
  rw [h1, Real.strictAntiOn_cos.lt_iff_gt (k r hr0 hr) (k _ (circDist_nonneg _ _) (circDist_le_half hL _ _)),
    div_lt_div_iff_of_pos_right hL]
  exact mul_lt_mul_iff_right₀ (by positivity)

end RH.GravityLaw.ManyPoints
