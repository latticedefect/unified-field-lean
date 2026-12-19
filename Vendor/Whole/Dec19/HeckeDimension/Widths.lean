import Mathlib
import Vendor.Whole.Dec19.HeckeDimension.WidthFour

/-!
# Hecke's spaces above the cusp: invariant functions at the widths `√N`

With `Σ = logSum`, `L(z) = 2πi z + 24 Σ(z)` (`logDelta`) is a logarithm of `Δ` on the upper half-plane
(`exp_logDelta`) and satisfies `L(−1/τ) = L(τ) + 12 log(−iτ)` (`logDelta_S`). For `a₁, a₂ > 0` the function
`U(τ) = 12 c + 24 ((a₂ − a₂⁻¹)(Σ(a₁τ) − Σ(τ/a₁)) − (a₁ − a₁⁻¹)(Σ(a₂τ) − Σ(τ/a₂)))` (`pairLog`), with
`c = (a₂ − a₂⁻¹) log a₁ − (a₁ − a₁⁻¹) log a₂` (`pairConst`), changes sign under `τ ↦ −1/τ` (`pairLog_S`), vanishes at
`i` (`pairLog_I`), and has period `λ` when `λ aᵢ` and `λ / aᵢ` are natural numbers (`pairLog_vadd`). Its square is a
Hecke form of width `λ`, weight `0` and sign `1` (`isHeckeForm_pairLog_sq`); it is not constant when `c ≠ 0`, which
holds for distinct `a₁, a₂ > 1` because `sinh t / t` is strictly increasing on `t > 0` (`pairConst_ne_zero`).

So there is a non-constant weight-zero form of width `√N` whenever `N = m₁ n₁ = m₂ n₂` with `nᵢ < mᵢ` and `m₁ ≠ m₂`
(`hasWeightZeroForm_sqrt`), in particular when `N` has a divisor `d > 1` with `d² < N` (`hasWeightZeroForm_sqrt_of_dvd`);
then `M(√N, 0, 1)` is not finite-dimensional (`not_finite_heckeSpace_zero_sqrt`). At every even width `2n ≥ 4`,
`M(2n, m/2, 1)` is not finite-dimensional for every natural `m` (`not_finite_heckeSpace_even`).

On the proof path: it supplies the invariant function that the reduction above the cusp needs at every width whose square
is a natural number with two factorizations, the smallest being `√6`, and so the part of Hecke's dimension theorem above
the cusp at those widths in weight zero, and at every even width `≥ 4` in half-integral weight.
-/

set_option autoImplicit false

open Complex UpperHalfPlane

namespace RH.HeckeDimension

/-! ## The logarithm of `Δ` -/

/-- `L(z) = 2πi z + 24 Σ(z)`. -/
noncomputable def logDelta (z : ℂ) : ℂ := 2 * Real.pi * Complex.I * z + 24 * logSum z

/-- `exp L(τ) = Δ(τ)` on the upper half-plane. -/
theorem exp_logDelta (τ : ℍ) : Complex.exp (logDelta (τ : ℂ)) = ModularForm.discriminant τ := by
  rw [logDelta, Complex.exp_add, discriminant_eq_exp]

/-- `L` is holomorphic on the upper half-plane. -/
theorem differentiableOn_logDelta : DifferentiableOn ℂ logDelta {z : ℂ | 0 < z.im} := by
  show DifferentiableOn ℂ (fun z : ℂ => 2 * Real.pi * Complex.I * z + 24 * logSum z) _
  exact ((differentiableOn_const _).mul differentiableOn_id).add
    ((differentiableOn_const _).mul differentiableOn_logSum)

/-- `z ↦ −1/z` is continuous on the upper half-plane. -/
theorem continuousOn_neg_inv : ContinuousOn (fun z : ℂ => -z⁻¹) {z : ℂ | 0 < z.im} := by
  refine (continuousOn_inv₀.mono fun z hz => ?_).neg
  have hz' : 0 < z.im := hz
  show z ≠ 0
  intro h0
  rw [h0, Complex.zero_im] at hz'
  exact lt_irrefl 0 hz'

/-- A continuous function on the upper half-plane with `exp g = 1` and `g(i) = 0` vanishes. -/
theorem eq_zero_of_exp_eq_one {g : ℂ → ℂ} (hc : ContinuousOn g {z : ℂ | 0 < z.im})
    (h1 : ∀ z : ℂ, 0 < z.im → Complex.exp (g z) = 1) (hI : g Complex.I = 0) {z : ℂ} (hz : 0 < z.im) :
    g z = 0 := by
  have hval : ∀ w : ℂ, 0 < w.im → ∃ n : ℤ, g w = n * (2 * Real.pi * Complex.I) := fun w hw =>
    Complex.exp_eq_one_iff.mp (h1 w hw)
  set f : ℂ → ℝ := fun w => (g w).im / (2 * Real.pi) with hf
  have hfval : ∀ w : ℂ, ∀ n : ℤ, g w = n * (2 * Real.pi * Complex.I) → f w = n := by
    intro w n hn
    rw [hf]
    simp only [hn, mul_im, intCast_re, intCast_im, mul_re, ofReal_re, ofReal_im, Complex.I_re,
      Complex.I_im, Complex.re_ofNat, Complex.im_ofNat]
    field_simp
    ring
  have hfc : ContinuousOn f {w : ℂ | 0 < w.im} := (continuous_im.comp_continuousOn hc).div_const _
  have hmaps : Set.MapsTo f {w : ℂ | 0 < w.im} (AddSubgroup.zmultiples (1 : ℝ) : Set ℝ) := by
    intro w hw
    obtain ⟨n, hn⟩ := hval w hw
    rw [hfval w n hn]
    exact ⟨n, by simp⟩
  have hdisc : IsDiscrete (AddSubgroup.zmultiples (1 : ℝ) : Set ℝ) :=
    SetLike.isDiscrete_iff_discreteTopology.mpr inferInstance
  have hconst := isPreconnected_upperHalfPlaneSet.constant_of_mapsTo hdisc hfc hmaps
    (x := z) (y := Complex.I) hz (by simp)
  obtain ⟨n, hn⟩ := hval z hz
  have hI' : f Complex.I = 0 := by simp [hf, hI]
  rw [hfval _ n hn, hI'] at hconst
  have hn0 : n = 0 := by exact_mod_cast hconst
  rw [hn, hn0, Int.cast_zero, zero_mul]

/-- `D(z) = L(−1/z) − L(z) − 12 log(−iz)`. -/
noncomputable def logDeltaDefect (z : ℂ) : ℂ :=
  logDelta (-z⁻¹) - logDelta z - 12 * Complex.log (-Complex.I * z)

theorem negI_mul_mem_slitPlane {z : ℂ} (hz : 0 < z.im) : -Complex.I * z ∈ Complex.slitPlane := by
  rw [Complex.mem_slitPlane_iff]
  left
  simpa using hz

theorem continuousOn_logDeltaDefect : ContinuousOn logDeltaDefect {z : ℂ | 0 < z.im} := by
  have hc := differentiableOn_logDelta.continuousOn
  have hlog : ContinuousOn (fun z : ℂ => Complex.log (-Complex.I * z)) {z : ℂ | 0 < z.im} :=
    (continuousOn_const.mul continuousOn_id).clog fun z hz => negI_mul_mem_slitPlane hz
  exact ((hc.comp continuousOn_neg_inv fun z hz => im_neg_inv_pos hz).sub hc).sub
    (continuousOn_const.mul hlog)

theorem negI_pow_twelve : (-Complex.I) ^ 12 = 1 := by
  rw [show (12 : ℕ) = 2 * 6 from rfl, pow_mul]
  norm_num

theorem exp_logDeltaDefect {z : ℂ} (hz : 0 < z.im) : Complex.exp (logDeltaDefect z) = 1 := by
  have h1 := exp_logDelta (ModularGroup.S • (UpperHalfPlane.mk z hz))
  rw [coe_S_smul, discriminant_S_smul, ← exp_logDelta (UpperHalfPlane.mk z hz),
    UpperHalfPlane.coe_mk] at h1
  have hz0 : z ≠ 0 := fun h => by rw [h, zero_im] at hz; exact lt_irrefl 0 hz
  have hw : -Complex.I * z ≠ 0 := mul_ne_zero (neg_ne_zero.mpr Complex.I_ne_zero) hz0
  have h12 : Complex.exp (12 * Complex.log (-Complex.I * z)) = z ^ 12 := by
    rw [show (12 : ℂ) = ((12 : ℕ) : ℂ) by norm_num, Complex.exp_nat_mul, Complex.exp_log hw, mul_pow,
      negI_pow_twelve, one_mul]
  rw [logDeltaDefect, Complex.exp_sub, Complex.exp_sub, h1, h12]
  have := Complex.exp_ne_zero (logDelta z)
  have hz12 : z ^ 12 ≠ 0 := pow_ne_zero _ hz0
  field_simp

theorem logDeltaDefect_I : logDeltaDefect Complex.I = 0 := by
  simp [logDeltaDefect, Complex.inv_I]

/-- `L(−1/τ) = L(τ) + 12 log(−iτ)`. -/
theorem logDelta_S (τ : ℍ) :
    logDelta ((ModularGroup.S • τ : ℍ) : ℂ) = logDelta (τ : ℂ) + 12 * Complex.log (-Complex.I * (τ : ℂ)) := by
  have h := eq_zero_of_exp_eq_one continuousOn_logDeltaDefect (fun z hz => exp_logDeltaDefect hz)
    logDeltaDefect_I τ.im_pos
  rw [logDeltaDefect] at h
  rw [coe_S_smul]
  linear_combination h

/-! ## The function `U` -/

/-- The constant `(a₂ − a₂⁻¹) log a₁ − (a₁ − a₁⁻¹) log a₂`. -/
noncomputable def pairConst (a₁ a₂ : ℝ) : ℝ := (a₂ - a₂⁻¹) * Real.log a₁ - (a₁ - a₁⁻¹) * Real.log a₂

/-- `U(τ) = 12 c + 24 ((a₂ − a₂⁻¹)(Σ(a₁τ) − Σ(τ/a₁)) − (a₁ − a₁⁻¹)(Σ(a₂τ) − Σ(τ/a₂)))`, with `c = pairConst a₁ a₂`. -/
noncomputable def pairLog (a₁ a₂ : ℝ) (τ : ℍ) : ℂ :=
  12 * (pairConst a₁ a₂ : ℂ) +
    24 * (((a₂ - a₂⁻¹ : ℝ) : ℂ) * (logSum ((a₁ : ℂ) * (τ : ℂ)) - logSum ((τ : ℂ) / (a₁ : ℂ))) -
      ((a₁ - a₁⁻¹ : ℝ) : ℂ) * (logSum ((a₂ : ℂ) * (τ : ℂ)) - logSum ((τ : ℂ) / (a₂ : ℂ))))

/-- `Σ(a·(−1/τ)) − Σ((−1/τ)/a) + Σ(aτ) − Σ(τ/a) = −log a − (2πi/24)(a − a⁻¹)(τ − τ⁻¹)` for `a > 0`. -/
theorem logSum_pair_S {a : ℝ} (ha : 0 < a) (τ : ℍ) :
    logSum ((a : ℂ) * -(τ : ℂ)⁻¹) - logSum (-(τ : ℂ)⁻¹ / a) +
        (logSum ((a : ℂ) * τ) - logSum ((τ : ℂ) / a)) =
      -(Real.log a : ℂ) - 2 * Real.pi * Complex.I / 24 * ((a : ℂ) - (a : ℂ)⁻¹) * ((τ : ℂ) - (τ : ℂ)⁻¹) := by
  have ha0 : (a : ℂ) ≠ 0 := ofReal_ne_zero.mpr ha.ne'
  have hτ0 : (τ : ℂ) ≠ 0 := τ.ne_zero
  have h1 := logDelta_S (UpperHalfPlane.mk ((τ : ℂ) / a)
    (by rw [Complex.div_ofReal_im]; exact div_pos τ.im_pos ha))
  have h2 := logDelta_S (UpperHalfPlane.mk ((a : ℂ) * τ)
    (by rw [Complex.im_ofReal_mul]; exact mul_pos ha τ.im_pos))
  rw [coe_S_smul, UpperHalfPlane.coe_mk] at h1 h2
  have e1 : -((τ : ℂ) / a)⁻¹ = (a : ℂ) * -(τ : ℂ)⁻¹ := by field_simp
  have e2 : -((a : ℂ) * τ)⁻¹ = -(τ : ℂ)⁻¹ / a := by field_simp
  rw [e1] at h1
  rw [e2] at h2
  have l1 : Complex.log (-Complex.I * ((τ : ℂ) / a)) = -(Real.log a : ℂ) + Complex.log (-Complex.I * τ) := by
    rw [show -Complex.I * ((τ : ℂ) / a) = ((a⁻¹ : ℝ) : ℂ) * (-Complex.I * τ) by push_cast; ring,
      Complex.log_ofReal_mul (inv_pos.mpr ha) (negI_mul_ne_zero τ), Real.log_inv, ofReal_neg]
  have l2 : Complex.log (-Complex.I * ((a : ℂ) * τ)) = (Real.log a : ℂ) + Complex.log (-Complex.I * τ) := by
    rw [show -Complex.I * ((a : ℂ) * τ) = (a : ℂ) * (-Complex.I * τ) by ring,
      Complex.log_ofReal_mul ha (negI_mul_ne_zero τ)]
  rw [l1] at h1
  rw [l2] at h2
  unfold logDelta at h1 h2
  linear_combination (h1 - h2) / 24

theorem pairLog_S {a₁ a₂ : ℝ} (h₁ : 0 < a₁) (h₂ : 0 < a₂) (τ : ℍ) :
    pairLog a₁ a₂ (ModularGroup.S • τ) = -pairLog a₁ a₂ τ := by
  have k1 := logSum_pair_S h₁ τ
  have k2 := logSum_pair_S h₂ τ
  simp only [pairLog, pairConst, coe_S_smul]
  push_cast
  linear_combination 24 * ((a₂ : ℂ) - (a₂ : ℂ)⁻¹) * k1 - 24 * ((a₁ : ℂ) - (a₁ : ℂ)⁻¹) * k2

theorem pairLog_I {a₁ a₂ : ℝ} (h₁ : 0 < a₁) (h₂ : 0 < a₂) : pairLog a₁ a₂ UpperHalfPlane.I = 0 := by
  have h := pairLog_S h₁ h₂ UpperHalfPlane.I
  rw [S_smul_I] at h
  linear_combination h / 2

theorem pairLog_vadd {a₁ a₂ lam : ℝ} (h₁ : 0 < a₁) (h₂ : 0 < a₂) {m₁ n₁ m₂ n₂ : ℕ}
    (hm₁ : lam * a₁ = m₁) (hn₁ : lam / a₁ = n₁) (hm₂ : lam * a₂ = m₂) (hn₂ : lam / a₂ = n₂) (τ : ℍ) :
    pairLog a₁ a₂ (lam +ᵥ τ) = pairLog a₁ a₂ τ := by
  have hmul : ∀ a : ℝ, ∀ m : ℕ, lam * a = m →
      (a : ℂ) * ((lam +ᵥ τ : ℍ) : ℂ) = (a : ℂ) * (τ : ℂ) + ((m : ℕ) : ℂ) := by
    intro a m hm
    rw [UpperHalfPlane.coe_vadd, show ((m : ℕ) : ℂ) = ((lam * a : ℝ) : ℂ) by
      rw [hm, Complex.ofReal_natCast]]
    push_cast
    ring
  have hdiv : ∀ a : ℝ, ∀ n : ℕ, lam / a = n →
      ((lam +ᵥ τ : ℍ) : ℂ) / (a : ℂ) = (τ : ℂ) / (a : ℂ) + ((n : ℕ) : ℂ) := by
    intro a n hn
    rw [UpperHalfPlane.coe_vadd, show ((n : ℕ) : ℂ) = ((lam / a : ℝ) : ℂ) by
      rw [hn, Complex.ofReal_natCast]]
    push_cast
    ring
  simp only [pairLog]
  rw [hmul a₁ m₁ hm₁, hdiv a₁ n₁ hn₁, hmul a₂ m₂ hm₂, hdiv a₂ n₂ hn₂, logSum_add_nat, logSum_add_nat,
    logSum_add_nat, logSum_add_nat]

/-! ## The constant -/

/-- `sinh` is strictly convex on `[0, ∞)`. -/
theorem strictConvexOn_sinh : StrictConvexOn ℝ (Set.Ici 0) Real.sinh := by
  refine strictConvexOn_of_deriv2_pos (convex_Ici 0) Real.continuous_sinh.continuousOn fun x hx => ?_
  rw [interior_Ici] at hx
  show 0 < deriv (deriv Real.sinh) x
  rw [Real.deriv_sinh, Real.deriv_cosh]
  exact Real.sinh_pos_iff.mpr hx

/-- `t sinh s < s sinh t` for `0 < s < t`. -/
theorem mul_sinh_lt {s t : ℝ} (hs : 0 < s) (hst : s < t) : t * Real.sinh s < s * Real.sinh t := by
  have ht : 0 < t := hs.trans hst
  have hb : 0 < s / t := div_pos hs ht
  have ha : 0 < 1 - s / t := by rw [sub_pos, div_lt_one ht]; exact hst
  have h := strictConvexOn_sinh.2 (Set.mem_Ici.mpr le_rfl) (show t ∈ Set.Ici (0 : ℝ) from ht.le) ht.ne ha hb
    (by ring)
  simp only [smul_eq_mul, mul_zero, zero_add, Real.sinh_zero] at h
  rw [div_mul_cancel₀ s ht.ne'] at h
  have := mul_lt_mul_of_pos_left h ht
  rwa [show t * (s / t * Real.sinh t) = s * Real.sinh t by field_simp] at this

theorem sub_inv_eq_two_sinh {a : ℝ} (ha : 0 < a) : a - a⁻¹ = 2 * Real.sinh (Real.log a) := by
  rw [Real.sinh_eq, Real.exp_neg, Real.exp_log ha]
  ring

theorem pairConst_pos {a₁ a₂ : ℝ} (h₁ : 1 < a₁) (h12 : a₁ < a₂) : 0 < pairConst a₁ a₂ := by
  have ha₁ : 0 < a₁ := by linarith
  have ha₂ : 0 < a₂ := by linarith
  rw [pairConst, sub_inv_eq_two_sinh ha₁, sub_inv_eq_two_sinh ha₂]
  have := mul_sinh_lt (Real.log_pos h₁) (Real.log_lt_log ha₁ h12)
  linarith

/-- `sinh t / t` separates distinct points: the constant is non-zero for distinct scalings above 1. -/
theorem pairConst_ne_zero {a₁ a₂ : ℝ} (h₁ : 1 < a₁) (h₂ : 1 < a₂) (hne : a₁ ≠ a₂) : pairConst a₁ a₂ ≠ 0 := by
  rcases lt_or_gt_of_ne hne with h | h
  · exact (pairConst_pos h₁ h).ne'
  · have hs : pairConst a₁ a₂ = -pairConst a₂ a₁ := by simp only [pairConst]; ring
    rw [hs, neg_ne_zero]
    exact (pairConst_pos h₂ h).ne'

/-! ## Holomorphy -/

/-- `U` read on the half-plane in `ℂ`. -/
noncomputable def pairLogC (a₁ a₂ : ℝ) (z : ℂ) : ℂ :=
  12 * (pairConst a₁ a₂ : ℂ) +
    24 * (((a₂ - a₂⁻¹ : ℝ) : ℂ) * (logSum ((a₁ : ℂ) * z) - logSum (z / (a₁ : ℂ))) -
      ((a₁ - a₁⁻¹ : ℝ) : ℂ) * (logSum ((a₂ : ℂ) * z) - logSum (z / (a₂ : ℂ))))

theorem differentiableOn_logSum_mul {a : ℝ} (ha : 0 < a) :
    DifferentiableOn ℂ (fun z : ℂ => logSum ((a : ℂ) * z)) {z : ℂ | 0 < z.im} :=
  differentiableOn_logSum.comp (by fun_prop) fun z hz => by
    show 0 < ((a : ℂ) * z).im
    rw [Complex.im_ofReal_mul]
    exact mul_pos ha hz

theorem differentiableOn_logSum_div {a : ℝ} (ha : 0 < a) :
    DifferentiableOn ℂ (fun z : ℂ => logSum (z / (a : ℂ))) {z : ℂ | 0 < z.im} :=
  differentiableOn_logSum.comp (by fun_prop) fun z hz => by
    show 0 < (z / (a : ℂ)).im
    rw [Complex.div_ofReal_im]
    exact div_pos hz ha

theorem differentiableOn_pairLogC {a₁ a₂ : ℝ} (h₁ : 0 < a₁) (h₂ : 0 < a₂) :
    DifferentiableOn ℂ (pairLogC a₁ a₂) {z : ℂ | 0 < z.im} := by
  unfold pairLogC
  exact (differentiableOn_const _).add ((differentiableOn_const _).mul
    (((differentiableOn_const _).mul ((differentiableOn_logSum_mul h₁).sub (differentiableOn_logSum_div h₁))).sub
      ((differentiableOn_const _).mul ((differentiableOn_logSum_mul h₂).sub (differentiableOn_logSum_div h₂)))))

theorem differentiableOn_pairLog {a₁ a₂ : ℝ} (h₁ : 0 < a₁) (h₂ : 0 < a₂) :
    DifferentiableOn ℂ (pairLog a₁ a₂ ∘ UpperHalfPlane.ofComplex) {z : ℂ | 0 < z.im} :=
  (differentiableOn_pairLogC h₁ h₂).congr fun z hz => by
    simp [Function.comp, pairLog, pairLogC, UpperHalfPlane.ofComplex_apply_of_im_pos hz]

/-! ## Growth -/

/-- `‖Σ(cτ)‖ ≤ 2 (1 + c⁻²)(1 + (Im τ)^{-2})` for `c > 0`. -/
theorem norm_logSum_ofReal_mul_le {c : ℝ} (hc : 0 < c) (τ : ℍ) :
    ‖logSum ((c : ℂ) * τ)‖ ≤ 2 * (1 + (c⁻¹) ^ 2) * (1 + (τ.im⁻¹) ^ 2) := by
  have hy : 0 < c * τ.im := mul_pos hc τ.im_pos
  have hpi := Real.pi_gt_three
  have h := norm_logSum_le_of hy (z := (c : ℂ) * τ)
    (by rw [Complex.im_ofReal_mul, UpperHalfPlane.coe_im]; nlinarith)
  refine h.trans ?_
  rw [mul_inv, mul_pow]
  have h0 : 0 ≤ (c⁻¹) ^ 2 := sq_nonneg _
  have h1 : 0 ≤ (τ.im⁻¹) ^ 2 := sq_nonneg _
  nlinarith [mul_nonneg h0 h1]

/-- `‖Σ(τ/c)‖ ≤ 2 (1 + c²)(1 + (Im τ)^{-2})` for `c > 0`. -/
theorem norm_logSum_div_ofReal_le {c : ℝ} (hc : 0 < c) (τ : ℍ) :
    ‖logSum ((τ : ℂ) / c)‖ ≤ 2 * (1 + c ^ 2) * (1 + (τ.im⁻¹) ^ 2) := by
  have h := norm_logSum_ofReal_mul_le (inv_pos.mpr hc) τ
  rwa [inv_inv, Complex.ofReal_inv, ← div_eq_inv_mul] at h

/-- `‖24 (e₁ (p − q) − e₂ (r − s))‖ ≤ 24 (|e₁| (‖p‖ + ‖q‖) + |e₂| (‖r‖ + ‖s‖))`. -/
theorem norm_pair_rest_le (e₁ e₂ : ℝ) (p q r s : ℂ) :
    ‖24 * ((e₁ : ℂ) * (p - q) - (e₂ : ℂ) * (r - s))‖ ≤
      24 * (|e₁| * (‖p‖ + ‖q‖) + |e₂| * (‖r‖ + ‖s‖)) := by
  have h24 : ‖(24 : ℂ) * ((e₁ : ℂ) * (p - q) - (e₂ : ℂ) * (r - s))‖ =
      24 * ‖(e₁ : ℂ) * (p - q) - (e₂ : ℂ) * (r - s)‖ := by
    rw [norm_mul]; norm_num
  rw [h24]
  gcongr
  calc ‖(e₁ : ℂ) * (p - q) - (e₂ : ℂ) * (r - s)‖ ≤ ‖(e₁ : ℂ) * (p - q)‖ + ‖(e₂ : ℂ) * (r - s)‖ :=
        norm_sub_le _ _
    _ = |e₁| * ‖p - q‖ + |e₂| * ‖r - s‖ := by
        rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs]
    _ ≤ |e₁| * (‖p‖ + ‖q‖) + |e₂| * (‖r‖ + ‖s‖) := by
        gcongr <;> exact norm_sub_le _ _

/-- `‖12 c + R‖ ≤ 12 |c| + ‖R‖`. -/
theorem norm_twelve_add_le (c : ℝ) (R : ℂ) : ‖12 * (c : ℂ) + R‖ ≤ 12 * |c| + ‖R‖ := by
  refine (norm_add_le _ _).trans (le_of_eq ?_)
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
  norm_num

/-- `‖U(τ)‖ ≤ C (1 + (Im τ)^{-2})`. -/
theorem norm_pairLog_le {a₁ a₂ : ℝ} (h₁ : 0 < a₁) (h₂ : 0 < a₂) :
    ∃ C : ℝ, ∀ τ : ℍ, ‖pairLog a₁ a₂ τ‖ ≤ C * (1 + (τ.im⁻¹) ^ 2) := by
  refine ⟨12 * |pairConst a₁ a₂| + 24 * (|a₂ - a₂⁻¹| * (2 * (1 + (a₁⁻¹) ^ 2) + 2 * (1 + a₁ ^ 2)) +
    |a₁ - a₁⁻¹| * (2 * (1 + (a₂⁻¹) ^ 2) + 2 * (1 + a₂ ^ 2))), fun τ => ?_⟩
  set T := 1 + (τ.im⁻¹) ^ 2 with hT
  have hT1 : 1 ≤ T := by rw [hT]; linarith [sq_nonneg τ.im⁻¹]
  have A := norm_logSum_ofReal_mul_le h₁ τ
  have B := norm_logSum_div_ofReal_le h₁ τ
  have C := norm_logSum_ofReal_mul_le h₂ τ
  have D := norm_logSum_div_ofReal_le h₂ τ
  have hR := norm_pair_rest_le (a₂ - a₂⁻¹) (a₁ - a₁⁻¹) (logSum ((a₁ : ℂ) * τ)) (logSum ((τ : ℂ) / a₁))
    (logSum ((a₂ : ℂ) * τ)) (logSum ((τ : ℂ) / a₂))
  have h12 := norm_twelve_add_le (pairConst a₁ a₂) (24 * (((a₂ - a₂⁻¹ : ℝ) : ℂ) *
    (logSum ((a₁ : ℂ) * τ) - logSum ((τ : ℂ) / a₁)) -
      ((a₁ - a₁⁻¹ : ℝ) : ℂ) * (logSum ((a₂ : ℂ) * τ) - logSum ((τ : ℂ) / a₂))))
  have hp : ‖logSum ((a₁ : ℂ) * τ)‖ + ‖logSum ((τ : ℂ) / a₁)‖ ≤
      (2 * (1 + (a₁⁻¹) ^ 2) + 2 * (1 + a₁ ^ 2)) * T := by rw [add_mul]; linarith
  have hq : ‖logSum ((a₂ : ℂ) * τ)‖ + ‖logSum ((τ : ℂ) / a₂)‖ ≤
      (2 * (1 + (a₂⁻¹) ^ 2) + 2 * (1 + a₂ ^ 2)) * T := by rw [add_mul]; linarith
  have hp' := mul_le_mul_of_nonneg_left hp (abs_nonneg (a₂ - a₂⁻¹))
  have hq' := mul_le_mul_of_nonneg_left hq (abs_nonneg (a₁ - a₁⁻¹))
  have hc' : 12 * |pairConst a₁ a₂| ≤ 12 * |pairConst a₁ a₂| * T :=
    le_mul_of_one_le_right (by positivity) hT1
  rw [pairLog]
  calc _ ≤ _ := h12
    _ ≤ 12 * |pairConst a₁ a₂| * T + 24 * (|a₂ - a₂⁻¹| * ((2 * (1 + (a₁⁻¹) ^ 2) + 2 * (1 + a₁ ^ 2)) * T) +
        |a₁ - a₁⁻¹| * ((2 * (1 + (a₂⁻¹) ^ 2) + 2 * (1 + a₂ ^ 2)) * T)) := by linarith
    _ = _ := by ring

/-! ## A point where `U` does not vanish -/

/-- `‖Σ(z)‖ ≤ (Im z)⁻¹` for `Im z ≥ 1`. -/
theorem norm_logSum_le_inv_im {z : ℂ} (hz : 1 ≤ z.im) : ‖logSum z‖ ≤ z.im⁻¹ := by
  have hz0 : 0 < z.im := by linarith
  refine (norm_logSum_le' hz0).trans ?_
  have hpi := Real.pi_gt_three
  set s := 2 * Real.pi * z.im with hs
  have hs6 : 6 * z.im ≤ s := by rw [hs]; nlinarith
  rw [inv_eq_one_div, div_le_div_iff₀ (by positivity) hz0]
  nlinarith

/-- If `12 c + R = 0` then `‖R‖ = 12 |c|`. -/
theorem norm_eq_of_twelve_add_eq_zero {c : ℝ} {R : ℂ} (h : 12 * (c : ℂ) + R = 0) : ‖R‖ = 12 * |c| := by
  rw [eq_neg_of_add_eq_zero_right h, norm_neg, norm_mul, Complex.norm_real, Real.norm_eq_abs]
  norm_num

/-- `U` does not vanish identically when `c ≠ 0`. -/
theorem exists_pairLog_ne_zero {a₁ a₂ : ℝ} (h₁ : 0 < a₁) (h₂ : 0 < a₂) (hc : pairConst a₁ a₂ ≠ 0) :
    ∃ τ : ℍ, pairLog a₁ a₂ τ ≠ 0 := by
  set K := 24 * (|a₂ - a₂⁻¹| * (a₁⁻¹ + a₁) + |a₁ - a₁⁻¹| * (a₂⁻¹ + a₂)) with hK
  have hc0 : 0 < |pairConst a₁ a₂| := abs_pos.mpr hc
  have hK0 : 0 ≤ K := by rw [hK]; positivity
  have hi₁ := inv_pos.mpr h₁
  have hi₂ := inv_pos.mpr h₂
  have hd0 : 0 < 12 * |pairConst a₁ a₂| := by positivity
  set y := (K + 1) / (12 * |pairConst a₁ a₂|) + (a₁ + a₁⁻¹ + a₂ + a₂⁻¹) with hy
  have hq0 : 0 ≤ (K + 1) / (12 * |pairConst a₁ a₂|) := div_nonneg (by linarith) hd0.le
  have hyK : K < 12 * |pairConst a₁ a₂| * y := by
    have h1 : (K + 1) / (12 * |pairConst a₁ a₂|) * (12 * |pairConst a₁ a₂|) = K + 1 :=
      div_mul_cancel₀ _ hd0.ne'
    have h2 : 0 ≤ 12 * |pairConst a₁ a₂| * (a₁ + a₁⁻¹ + a₂ + a₂⁻¹) := by positivity
    rw [hy]
    nlinarith
  have hy0 : 0 < y := by rw [hy]; linarith
  have ya₁ : a₁ ≤ y := by rw [hy]; linarith
  have ya₁' : a₁⁻¹ ≤ y := by rw [hy]; linarith
  have ya₂ : a₂ ≤ y := by rw [hy]; linarith
  have ya₂' : a₂⁻¹ ≤ y := by rw [hy]; linarith
  have hτ : 0 < ((y : ℂ) * Complex.I).im := by simpa using hy0
  refine ⟨UpperHalfPlane.mk ((y : ℂ) * Complex.I) hτ, fun h0 => ?_⟩
  have bmul : ∀ a : ℝ, 0 < a → a⁻¹ ≤ y →
      ‖logSum ((a : ℂ) * ((UpperHalfPlane.mk ((y : ℂ) * Complex.I) hτ : ℍ) : ℂ))‖ ≤ a⁻¹ * y⁻¹ := by
    intro a ha hay
    have him : ((a : ℂ) * ((UpperHalfPlane.mk ((y : ℂ) * Complex.I) hτ : ℍ) : ℂ)).im = a * y := by
      rw [UpperHalfPlane.coe_mk, Complex.im_ofReal_mul]; simp
    have h1 : 1 ≤ a * y := by
      calc (1 : ℝ) = a * a⁻¹ := (mul_inv_cancel₀ ha.ne').symm
        _ ≤ a * y := by gcongr
    have := norm_logSum_le_inv_im (z := (a : ℂ) * ((UpperHalfPlane.mk ((y : ℂ) * Complex.I) hτ : ℍ) : ℂ))
      (by rw [him]; exact h1)
    rwa [him, mul_inv] at this
  have bdiv : ∀ a : ℝ, 0 < a → a ≤ y →
      ‖logSum (((UpperHalfPlane.mk ((y : ℂ) * Complex.I) hτ : ℍ) : ℂ) / a)‖ ≤ a * y⁻¹ := by
    intro a ha hay
    have him : (((UpperHalfPlane.mk ((y : ℂ) * Complex.I) hτ : ℍ) : ℂ) / a).im = y / a := by
      rw [UpperHalfPlane.coe_mk, Complex.div_ofReal_im]; simp
    have h1 : 1 ≤ y / a := by rw [le_div_iff₀ ha]; linarith
    have := norm_logSum_le_inv_im (z := ((UpperHalfPlane.mk ((y : ℂ) * Complex.I) hτ : ℍ) : ℂ) / a)
      (by rw [him]; exact h1)
    rwa [him, inv_div, div_eq_mul_inv] at this
  have b1 := bmul a₁ h₁ ya₁'
  have b2 := bdiv a₁ h₁ ya₁
  have b3 := bmul a₂ h₂ ya₂'
  have b4 := bdiv a₂ h₂ ya₂
  rw [pairLog] at h0
  have hR := norm_eq_of_twelve_add_eq_zero h0
  have hrest := norm_pair_rest_le (a₂ - a₂⁻¹) (a₁ - a₁⁻¹)
    (logSum ((a₁ : ℂ) * ((UpperHalfPlane.mk ((y : ℂ) * Complex.I) hτ : ℍ) : ℂ)))
    (logSum (((UpperHalfPlane.mk ((y : ℂ) * Complex.I) hτ : ℍ) : ℂ) / a₁))
    (logSum ((a₂ : ℂ) * ((UpperHalfPlane.mk ((y : ℂ) * Complex.I) hτ : ℍ) : ℂ)))
    (logSum (((UpperHalfPlane.mk ((y : ℂ) * Complex.I) hτ : ℍ) : ℂ) / a₂))
  rw [hR] at hrest
  have hp' := mul_le_mul_of_nonneg_left (add_le_add b1 b2) (abs_nonneg (a₂ - a₂⁻¹))
  have hq' := mul_le_mul_of_nonneg_left (add_le_add b3 b4) (abs_nonneg (a₁ - a₁⁻¹))
  have hKy : 12 * |pairConst a₁ a₂| ≤ K * y⁻¹ := by
    rw [hK]
    calc _ ≤ _ := hrest
      _ ≤ 24 * (|a₂ - a₂⁻¹| * (a₁⁻¹ * y⁻¹ + a₁ * y⁻¹) + |a₁ - a₁⁻¹| * (a₂⁻¹ * y⁻¹ + a₂ * y⁻¹)) := by
          linarith
      _ = _ := by ring
  have hfin : K * y⁻¹ < 12 * |pairConst a₁ a₂| := by
    rw [← div_eq_mul_inv, div_lt_iff₀ hy0]
    linarith
  linarith

/-! ## The form -/

/-- `U²` is a Hecke form of width `λ`, weight 0 and sign 1, when `λ aᵢ` and `λ / aᵢ` are natural numbers. -/
theorem isHeckeForm_pairLog_sq {a₁ a₂ lam : ℝ} (h₁ : 0 < a₁) (h₂ : 0 < a₂) {m₁ n₁ m₂ n₂ : ℕ}
    (hm₁ : lam * a₁ = m₁) (hn₁ : lam / a₁ = n₁) (hm₂ : lam * a₂ = m₂) (hn₂ : lam / a₂ = n₂) :
    IsHeckeForm lam 0 1 (fun τ : ℍ => pairLog a₁ a₂ τ ^ 2) := by
  refine ⟨?_, fun τ => ?_, fun τ => ?_, ?_⟩
  · exact ((differentiableOn_pairLog h₁ h₂).pow 2).congr fun _ _ => rfl
  · simp only [pairLog_vadd h₁ h₂ hm₁ hn₁ hm₂ hn₂]
  · simp only [pairLog_S h₁ h₂, Complex.ofReal_zero, Complex.cpow_zero, one_mul, neg_sq]
  · obtain ⟨C, hC⟩ := norm_pairLog_le h₁ h₂
    refine ⟨2 * C ^ 2, 4, fun τ => ?_⟩
    have h := hC τ
    set t := (τ.im⁻¹) ^ 2 with ht
    have ht0 : 0 ≤ t := sq_nonneg _
    have h4 : (τ.im⁻¹) ^ 4 = t ^ 2 := by rw [ht, ← pow_mul]
    have hn := norm_nonneg (pairLog a₁ a₂ τ)
    have hsq : ‖pairLog a₁ a₂ τ‖ ^ 2 ≤ (C * (1 + t)) ^ 2 := pow_le_pow_left₀ hn h 2
    rw [norm_pow, h4]
    nlinarith [sq_nonneg (1 - t), sq_nonneg C, mul_nonneg (sq_nonneg C) (sq_nonneg (1 - t))]

/-- `U²` is a non-constant Hecke form of width `λ`, weight 0 and sign 1, for distinct `a₁, a₂ > 1` with `λ aᵢ` and
`λ / aᵢ` natural numbers. -/
theorem isWeightZeroForm_pairLog_sq {a₁ a₂ lam : ℝ} (h₁ : 1 < a₁) (h₂ : 1 < a₂) (hne : a₁ ≠ a₂)
    {m₁ n₁ m₂ n₂ : ℕ} (hm₁ : lam * a₁ = m₁) (hn₁ : lam / a₁ = n₁) (hm₂ : lam * a₂ = m₂)
    (hn₂ : lam / a₂ = n₂) : IsWeightZeroForm lam (fun τ : ℍ => pairLog a₁ a₂ τ ^ 2) := by
  have ha₁ : 0 < a₁ := by linarith
  have ha₂ : 0 < a₂ := by linarith
  refine ⟨isHeckeForm_pairLog_sq ha₁ ha₂ hm₁ hn₁ hm₂ hn₂, fun ⟨c, hc⟩ => ?_⟩
  have h1 : pairLog a₁ a₂ UpperHalfPlane.I ^ 2 = c := hc UpperHalfPlane.I
  rw [pairLog_I ha₁ ha₂] at h1
  obtain ⟨τ, hτ⟩ := exists_pairLog_ne_zero ha₁ ha₂ (pairConst_ne_zero h₁ h₂ hne)
  have h2 : pairLog a₁ a₂ τ ^ 2 = c := hc τ
  rw [← h1] at h2
  exact hτ (pow_eq_zero_iff (n := 2) (by norm_num) |>.mp (by rw [h2]; ring))

/-! ## The widths -/

/-- **Widths `√N` with two factorizations of `N`.** -/
theorem hasWeightZeroForm_sqrt {m₁ n₁ m₂ n₂ : ℕ} (hn₁ : 0 < n₁) (h₁ : n₁ < m₁) (hn₂ : 0 < n₂) (h₂ : n₂ < m₂)
    (hN : m₁ * n₁ = m₂ * n₂) (hne : m₁ ≠ m₂) : HasWeightZeroForm (Real.sqrt ((m₁ * n₁ : ℕ) : ℝ)) := by
  set lam := Real.sqrt ((m₁ * n₁ : ℕ) : ℝ) with hlam
  have hN0 : (0 : ℝ) < ((m₁ * n₁ : ℕ) : ℝ) := by
    exact_mod_cast Nat.mul_pos (by omega) hn₁
  have hlam0 : 0 < lam := Real.sqrt_pos.mpr hN0
  have hlam2 : lam ^ 2 = ((m₁ * n₁ : ℕ) : ℝ) := Real.sq_sqrt hN0.le
  have key : ∀ m n : ℕ, 0 < n → n < m → ((m₁ * n₁ : ℕ) : ℝ) = (m : ℝ) * n →
      1 < (m : ℝ) / lam ∧ lam * ((m : ℝ) / lam) = ((m : ℕ) : ℝ) ∧ lam / ((m : ℝ) / lam) = ((n : ℕ) : ℝ) := by
    intro m n hn hnm hmn
    have hm0 : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
    have hnm' : (n : ℝ) < m := by exact_mod_cast hnm
    refine ⟨?_, ?_, ?_⟩
    · rw [one_lt_div hlam0, hlam, Real.sqrt_lt' hm0, hmn]
      nlinarith
    · field_simp
    · rw [div_div_eq_mul_div, ← sq, hlam2, hmn]
      field_simp
  obtain ⟨a₁1, hm₁', hn₁'⟩ := key m₁ n₁ hn₁ h₁ (by push_cast; ring)
  obtain ⟨a₂1, hm₂', hn₂'⟩ := key m₂ n₂ hn₂ h₂ (by rw [hN]; push_cast; ring)
  have hne' : (m₁ : ℝ) / lam ≠ (m₂ : ℝ) / lam := fun h =>
    hne (by exact_mod_cast (div_left_inj' hlam0.ne').mp h)
  exact ⟨_, isWeightZeroForm_pairLog_sq a₁1 a₂1 hne' hm₁' hn₁' hm₂' hn₂'⟩

/-- **Widths `√N` for `N` with a divisor `1 < d`, `d² < N`.** -/
theorem hasWeightZeroForm_sqrt_of_dvd {N d : ℕ} (hd : 1 < d) (hdN : d ∣ N) (hlt : d * d < N) :
    HasWeightZeroForm (Real.sqrt (N : ℝ)) := by
  obtain ⟨k, rfl⟩ := hdN
  have hk : d < k := Nat.lt_of_mul_lt_mul_left hlt
  have h := hasWeightZeroForm_sqrt (m₁ := d * k) (n₁ := 1) (m₂ := k) (n₂ := d) one_pos (by nlinarith)
    (by omega) hk (by ring) (by intro h; nlinarith)
  rwa [mul_one] at h

/-- At those widths the space of weight zero and sign one is not finite-dimensional. -/
theorem not_finite_heckeSpace_zero_sqrt {N d : ℕ} (hd : 1 < d) (hdN : d ∣ N) (hlt : d * d < N) :
    ¬ Module.Finite ℂ (heckeSpace (Real.sqrt (N : ℝ)) 0 1) :=
  not_finite_of_weightZero (hasWeightZeroForm_sqrt_of_dvd hd hdN hlt)
    ((Submodule.ne_bot_iff _).mpr ⟨1, mem_heckeSpace.mpr (isHeckeForm_one _), one_ne_zero⟩)

/-- Even widths `2n`, `n ≥ 2`. -/
theorem hasWeightZeroForm_even {n : ℕ} (hn : 2 ≤ n) : HasWeightZeroForm ((n : ℝ) * 2) := by
  have h := hasWeightZeroForm_sqrt_of_dvd (N := n * 2 * (n * 2)) (d := 2) (by norm_num)
    ⟨n * (n * 2), by ring⟩ (by nlinarith)
  have e : Real.sqrt (((n * 2 * (n * 2) : ℕ)) : ℝ) = (n : ℝ) * 2 := by
    push_cast
    exact Real.sqrt_mul_self (by positivity)
  rwa [e] at h

/-- **Above the cusp at every even width**: `M(2n, m/2, 1)` is not finite-dimensional for `n ≥ 2` and every natural `m`. -/
theorem not_finite_heckeSpace_even {n : ℕ} (hn : 2 ≤ n) (m : ℕ) :
    ¬ Module.Finite ℂ (heckeSpace ((n : ℝ) * 2) (m * (1 / 2)) 1) :=
  not_finite_even_of_weightZero (m := m) (hasWeightZeroForm_even hn)

end RH.HeckeDimension
