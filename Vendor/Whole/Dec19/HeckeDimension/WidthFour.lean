import Mathlib
import Vendor.Whole.Dec19.HeckeDimension.Reduction

/-!
# Hecke's spaces above the cusp: an invariant function at width 4

With `Σ(z) = Σ_{n ≥ 1} log(1 − e^{2πi n z})` (`logSum`), the function
`U(τ) = 12 log 2 + 24 (5 (Σ(2τ) − Σ(τ/2)) + 2 (Σ(τ/4) − Σ(4τ)))` (`widthFourLog`) is a logarithm of the eta-quotient
`2¹² (Δ(2τ)/Δ(τ/2))⁵ (Δ(τ/4)/Δ(4τ))²` (`exp_widthFourLog`). It is holomorphic on the upper half-plane
(`differentiableOn_widthFourLog`), has period `4` (`widthFourLog_vadd`), changes sign under `τ ↦ −1/τ`
(`widthFourLog_S`), vanishes at `i` (`widthFourLog_I`), does not vanish everywhere (`exists_widthFourLog_ne_zero`), and
grows at most like `(Im τ)^{-2}` (`norm_widthFourLog_le`). So `U²` (`widthFourForm`) is a non-constant Hecke form of
width `4`, weight `0` and sign `1` (`isWeightZeroForm_four`, `hasWeightZeroForm_four`), and `M(4, m/2, 1)` is
infinite-dimensional for every natural `m` (`not_finite_heckeSpace_four`).

On the proof path: it supplies the invariant function that the reduction above the cusp needs, at the first width where an
eta-quotient of this shape exists, and gives the first proved case of the part of Hecke's dimension theorem above the
cusp.
-/

set_option autoImplicit false

open Complex UpperHalfPlane

namespace RH.HeckeDimension

/-- The series `Σ_{n ≥ 1} log(1 − e^{2πi n z})`. -/
noncomputable def logSum (z : ℂ) : ℂ :=
  ∑' n : ℕ, Complex.log (1 - Complex.exp (2 * Real.pi * Complex.I * ((n : ℂ) + 1) * z))

/-- `‖log(1 − w)‖ ≤ ‖w‖/(1 − ‖w‖)` for `‖w‖ < 1`. -/
theorem norm_log_one_sub_le {w : ℂ} (hw : ‖w‖ < 1) :
    ‖Complex.log (1 - w)‖ ≤ ‖w‖ / (1 - ‖w‖) := by
  have h := Complex.norm_log_one_add_le (z := -w) (by simpa using hw)
  rw [norm_neg, ← sub_eq_add_neg] at h
  refine h.trans (le_of_eq_of_le ?_ (div_le_div_of_nonneg_right
    (show ‖w‖ - ‖w‖ ^ 2 / 2 ≤ ‖w‖ by nlinarith [norm_nonneg w]) (by linarith)))
  have h1 : (1 - ‖w‖) ≠ 0 := by linarith
  field_simp
  ring

/-- `x = e^{−2π Im z}`. -/
noncomputable def qAbs (z : ℂ) : ℝ := Real.exp (-2 * Real.pi * z.im)

theorem qAbs_pos (z : ℂ) : 0 < qAbs z := Real.exp_pos _

theorem qAbs_lt_one {z : ℂ} (hz : 0 < z.im) : qAbs z < 1 := by
  rw [qAbs, ← Real.exp_zero]
  exact Real.exp_lt_exp.mpr (by nlinarith [Real.pi_pos])

/-- `‖e^{2πi(n+1)z}‖ = xⁿ⁺¹`. -/
theorem norm_exp_term (n : ℕ) (z : ℂ) :
    ‖Complex.exp (2 * Real.pi * Complex.I * ((n : ℂ) + 1) * z)‖ = qAbs z ^ (n + 1) := by
  rw [Complex.norm_exp, qAbs, ← Real.exp_nat_mul]
  congr 1
  simp only [mul_re, mul_im, ofReal_re, ofReal_im, Complex.I_re, Complex.I_im, add_re, add_im,
    natCast_re, natCast_im, one_re, one_im, Complex.re_ofNat, Complex.im_ofNat]
  push_cast
  ring

/-- The term bound `‖log(1 − e^{2πi(n+1)z})‖ ≤ xⁿ⁺¹/(1 − x)`. -/
theorem norm_logTerm_le (n : ℕ) {z : ℂ} (hz : 0 < z.im) :
    ‖Complex.log (1 - Complex.exp (2 * Real.pi * Complex.I * ((n : ℂ) + 1) * z))‖ ≤
      qAbs z ^ (n + 1) / (1 - qAbs z) := by
  have hx0 := qAbs_pos z
  have hx1 := qAbs_lt_one hz
  have hpow : qAbs z ^ (n + 1) ≤ qAbs z := pow_le_of_le_one hx0.le hx1.le (Nat.succ_ne_zero n)
  have hlt : qAbs z ^ (n + 1) < 1 := lt_of_le_of_lt hpow hx1
  refine (norm_log_one_sub_le (by rwa [norm_exp_term])).trans ?_
  rw [norm_exp_term]
  exact div_le_div_of_nonneg_left (by positivity) (by linarith) (by linarith)

theorem summable_qAbs_pow {z : ℂ} (hz : 0 < z.im) :
    Summable fun n : ℕ => qAbs z ^ (n + 1) / (1 - qAbs z) := by
  have := summable_geometric_of_lt_one (qAbs_pos z).le (qAbs_lt_one hz)
  exact ((summable_nat_add_iff 1).mpr this).div_const _

theorem summable_logTerm {z : ℂ} (hz : 0 < z.im) :
    Summable fun n : ℕ =>
      Complex.log (1 - Complex.exp (2 * Real.pi * Complex.I * ((n : ℂ) + 1) * z)) :=
  Summable.of_norm_bounded (summable_qAbs_pow hz) fun n => norm_logTerm_le n hz

/-- `‖Σ(z)‖ ≤ x/(1 − x)²`. -/
theorem norm_logSum_le {z : ℂ} (hz : 0 < z.im) : ‖logSum z‖ ≤ qAbs z / (1 - qAbs z) ^ 2 := by
  have hx0 := qAbs_pos z
  have hx1 := qAbs_lt_one hz
  have hs : HasSum (fun n : ℕ => qAbs z ^ (n + 1) / (1 - qAbs z)) (qAbs z / (1 - qAbs z) ^ 2) := by
    have h := (hasSum_geometric_of_lt_one hx0.le hx1).mul_left (qAbs z / (1 - qAbs z))
    have e1 : (fun n : ℕ => qAbs z ^ (n + 1) / (1 - qAbs z)) =
        fun i : ℕ => qAbs z / (1 - qAbs z) * qAbs z ^ i := by
      funext n; rw [pow_succ]; ring
    have e2 : qAbs z / (1 - qAbs z) ^ 2 = qAbs z / (1 - qAbs z) * (1 - qAbs z)⁻¹ := by
      rw [div_mul_eq_mul_div, div_eq_mul_inv, div_eq_mul_inv, mul_assoc, ← pow_two, inv_pow]
    rw [e1, e2]; exact h
  exact tsum_of_norm_bounded hs fun n => norm_logTerm_le n hz

/-- `‖Σ(z)‖ ≤ (1 + s)/s²` with `s = 2π Im z`. -/
theorem norm_logSum_le' {z : ℂ} (hz : 0 < z.im) :
    ‖logSum z‖ ≤ (1 + 2 * Real.pi * z.im) / (2 * Real.pi * z.im) ^ 2 := by
  set s := 2 * Real.pi * z.im with hs
  have hs0 : 0 < s := by positivity
  have hx0 := qAbs_pos z
  have hx1 := qAbs_lt_one hz
  have hes : qAbs z * Real.exp s = 1 := by
    rw [qAbs, ← Real.exp_add, hs]; ring_nf; simp
  have hexp : 1 + s ≤ Real.exp s := by linarith [Real.add_one_le_exp s]
  -- `x (1 + s) ≤ 1`
  have hx : qAbs z * (1 + s) ≤ 1 := by nlinarith
  refine (norm_logSum_le hz).trans ?_
  rw [div_le_div_iff₀ (by nlinarith) (by positivity)]
  -- x s² ≤ (1 + s)(1 − x)²
  have h1 : s ≤ (1 + s) * (1 - qAbs z) := by nlinarith
  have h2 : s ^ 2 ≤ (1 + s) ^ 2 * (1 - qAbs z) ^ 2 := by
    have := mul_le_mul h1 h1 hs0.le (by nlinarith)
    nlinarith
  nlinarith

/-! ## Holomorphy -/

theorem one_sub_exp_term_mem_slitPlane (n : ℕ) {z : ℂ} (hz : 0 < z.im) :
    1 - Complex.exp (2 * Real.pi * Complex.I * ((n : ℂ) + 1) * z) ∈ Complex.slitPlane := by
  rw [Complex.mem_slitPlane_iff]
  left
  have h1 := Complex.re_le_norm (Complex.exp (2 * Real.pi * Complex.I * ((n : ℂ) + 1) * z))
  have h2 : qAbs z ^ (n + 1) < 1 :=
    lt_of_le_of_lt (pow_le_of_le_one (qAbs_pos z).le (qAbs_lt_one hz).le (Nat.succ_ne_zero n))
      (qAbs_lt_one hz)
  rw [norm_exp_term] at h1
  simp only [sub_re, one_re]
  linarith

theorem differentiableOn_logTerm (n : ℕ) :
    DifferentiableOn ℂ
      (fun w : ℂ => Complex.log (1 - Complex.exp (2 * Real.pi * Complex.I * ((n : ℂ) + 1) * w)))
      {w : ℂ | 0 < w.im} := by
  intro w hw
  refine DifferentiableAt.differentiableWithinAt ?_
  exact DifferentiableAt.clog (by fun_prop) (one_sub_exp_term_mem_slitPlane n hw)

theorem qAbs_le_of_le {z w : ℂ} (h : z.im ≤ w.im) : qAbs w ≤ qAbs z := by
  rw [qAbs, qAbs]
  exact Real.exp_le_exp.mpr (by nlinarith [Real.pi_pos])

/-- `Σ` is holomorphic on the upper half-plane. -/
theorem differentiableOn_logSum : DifferentiableOn ℂ logSum {z : ℂ | 0 < z.im} := by
  intro z hz
  have hz' : 0 < z.im := hz
  set w₀ : ℂ := ((z.im / 2 : ℝ) : ℂ) * Complex.I with hw₀
  have hw₀im : w₀.im = z.im / 2 := by simp [hw₀]
  have hw₀pos : 0 < w₀.im := by rw [hw₀im]; positivity
  have hU : IsOpen {w : ℂ | z.im / 2 < w.im} := isOpen_lt continuous_const continuous_im
  have hd : DifferentiableOn ℂ logSum {w : ℂ | z.im / 2 < w.im} := by
    refine differentiableOn_tsum_of_summable_norm (summable_qAbs_pow hw₀pos)
      (fun n => (differentiableOn_logTerm n).mono ?_) hU ?_
    · intro w hw
      have : z.im / 2 < w.im := hw
      show 0 < w.im
      linarith
    · intro n w hw
      have hw' : z.im / 2 < w.im := hw
      have hwpos : 0 < w.im := by linarith
      refine (norm_logTerm_le n hwpos).trans ?_
      have hle : qAbs w ≤ qAbs w₀ := qAbs_le_of_le (by rw [hw₀im]; exact hw'.le)
      have h0 := qAbs_pos w
      have h1 := qAbs_lt_one hw₀pos
      exact div_le_div₀ (pow_pos (qAbs_pos _) _).le (pow_le_pow_left₀ h0.le hle _) (by linarith) (by linarith)
  exact (hd.differentiableAt (hU.mem_nhds (by show z.im / 2 < z.im; linarith))).differentiableWithinAt

/-! ## The exponential and the discriminant -/

open ModularForm in
/-- `exp Σ(z) = ∏ (1 − e^{2πi(n+1)z})`. -/
theorem exp_logSum {z : ℂ} (hz : 0 < z.im) : Complex.exp (logSum z) = ∏' n : ℕ, (1 - eta_q n z) := by
  rw [logSum, Complex.cexp_tsum_eq_tprod]
  · simp only [eta_q_eq_cexp]
  · intro n
    have := one_sub_eta_q_ne_zero n (z := z) hz
    rwa [eta_q_eq_cexp] at this
  · exact summable_logTerm hz

open ModularForm in
/-- `Δ(w) = e^{2πiw} exp(24 Σ(w))`. -/
theorem discriminant_eq_exp (w : ℍ) :
    discriminant w = Complex.exp (2 * Real.pi * Complex.I * w) * Complex.exp (24 * logSum w) := by
  rw [discriminant_eq_q_prod]
  congr 1
  · simp [Function.Periodic.qParam]
  · rw [show (24 : ℂ) = ((24 : ℕ) : ℂ) by norm_num, Complex.exp_nat_mul, exp_logSum w.im_pos]
    exact ((multipliableLocallyUniformlyOn_eta.multipliable w.2).tprod_pow _)

/-! ## The function `U` -/

/-- `U(τ) = 12 log 2 + 24 (5 (Σ(2τ) − Σ(τ/2)) + 2 (Σ(τ/4) − Σ(4τ)))`. -/
noncomputable def widthFourLog (τ : ℍ) : ℂ :=
  12 * (Real.log 2 : ℂ) +
    24 * (5 * (logSum (2 * (τ : ℂ)) - logSum ((τ : ℂ) / 2)) + 2 * (logSum ((τ : ℂ) / 4) - logSum (4 * (τ : ℂ))))

/-- The function `U²`. -/
noncomputable def widthFourForm : ℍ → ℂ := fun τ => widthFourLog τ ^ 2

/-- The point `2τ`. -/
noncomputable def twiceH (τ : ℍ) : ℍ := UpperHalfPlane.mk (2 * (τ : ℂ)) (by simpa using τ.im_pos)

/-- The point `τ/2`. -/
noncomputable def halfH (τ : ℍ) : ℍ := UpperHalfPlane.mk ((τ : ℂ) / 2) (by simpa using τ.im_pos)

/-- The point `τ/4`. -/
noncomputable def quarterH (τ : ℍ) : ℍ := UpperHalfPlane.mk ((τ : ℂ) / 4) (by simpa using τ.im_pos)

/-- The point `4τ`. -/
noncomputable def fourH (τ : ℍ) : ℍ := UpperHalfPlane.mk (4 * (τ : ℂ)) (by simpa using τ.im_pos)

@[simp] theorem coe_twiceH (τ : ℍ) : (twiceH τ : ℂ) = 2 * (τ : ℂ) := rfl
@[simp] theorem coe_halfH (τ : ℍ) : (halfH τ : ℂ) = (τ : ℂ) / 2 := rfl
@[simp] theorem coe_quarterH (τ : ℍ) : (quarterH τ : ℂ) = (τ : ℂ) / 4 := rfl
@[simp] theorem coe_fourH (τ : ℍ) : (fourH τ : ℂ) = 4 * (τ : ℂ) := rfl

open ModularForm in
/-- `exp(24 Σ(w)) = Δ(w)/e^{2πiw}`. -/
theorem exp_logSum_eq_div (w : ℍ) :
    Complex.exp (24 * logSum w) = discriminant w / Complex.exp (2 * Real.pi * Complex.I * w) := by
  rw [discriminant_eq_exp, mul_div_cancel_left₀ _ (Complex.exp_ne_zero _)]

open ModularForm in
/-- **`exp U(τ) = 2¹² (Δ(2τ)/Δ(τ/2))⁵ (Δ(τ/4)/Δ(4τ))²`.** -/
theorem exp_widthFourLog (τ : ℍ) :
    Complex.exp (widthFourLog τ) =
      2 ^ 12 * (discriminant (twiceH τ) / discriminant (halfH τ)) ^ 5 *
        (discriminant (quarterH τ) / discriminant (fourH τ)) ^ 2 := by
  have hU : widthFourLog τ = (12 : ℕ) * (Real.log 2 : ℂ) + ((5 : ℕ) * (24 * logSum (twiceH τ)) +
      (2 : ℕ) * (24 * logSum (quarterH τ))) -
      ((5 : ℕ) * (24 * logSum (halfH τ)) + (2 : ℕ) * (24 * logSum (fourH τ))) := by
    simp only [widthFourLog, twiceH, halfH, quarterH, fourH, UpperHalfPlane.coe_mk]
    push_cast
    ring
  have h2 : Complex.exp (Real.log 2 : ℂ) = 2 := by
    rw [Complex.ofReal_log (by norm_num), Complex.exp_log (by norm_num)]
    norm_num
  rw [hU, Complex.exp_sub, Complex.exp_add, Complex.exp_add, Complex.exp_add,
    Complex.exp_nat_mul, Complex.exp_nat_mul, Complex.exp_nat_mul, Complex.exp_nat_mul,
    Complex.exp_nat_mul, h2, exp_logSum_eq_div, exp_logSum_eq_div, exp_logSum_eq_div,
    exp_logSum_eq_div]
  have hq : Complex.exp (2 * Real.pi * Complex.I * (halfH τ : ℂ)) ^ 5 *
      Complex.exp (2 * Real.pi * Complex.I * (fourH τ : ℂ)) ^ 2 =
      Complex.exp (2 * Real.pi * Complex.I * (twiceH τ : ℂ)) ^ 5 *
      Complex.exp (2 * Real.pi * Complex.I * (quarterH τ : ℂ)) ^ 2 := by
    simp only [← Complex.exp_nat_mul, ← Complex.exp_add, twiceH, halfH, quarterH, fourH,
      UpperHalfPlane.coe_mk]
    congr 1
    push_cast
    ring
  have hd1 := discriminant_ne_zero (twiceH τ)
  have hd2 := discriminant_ne_zero (halfH τ)
  have hd3 := discriminant_ne_zero (quarterH τ)
  have hd4 := discriminant_ne_zero (fourH τ)
  have he1 := Complex.exp_ne_zero (2 * Real.pi * Complex.I * (twiceH τ : ℂ))
  have he2 := Complex.exp_ne_zero (2 * Real.pi * Complex.I * (halfH τ : ℂ))
  have he3 := Complex.exp_ne_zero (2 * Real.pi * Complex.I * (quarterH τ : ℂ))
  have he4 := Complex.exp_ne_zero (2 * Real.pi * Complex.I * (fourH τ : ℂ))
  field_simp
  linear_combination hq

/-! ## The inversion -/

open ModularForm in
/-- `Δ(−1/w) = w¹² Δ(w)`. -/
theorem discriminant_S_smul (w : ℍ) :
    discriminant (ModularGroup.S • w) = (w : ℂ) ^ 12 * discriminant w := by
  have h := congrFun discriminant_S_invariant w
  rw [SL_slash_apply, ModularGroup.denom_S] at h
  have hw : (w : ℂ) ≠ 0 := w.ne_zero
  rw [← h, zpow_neg]
  field_simp

theorem coe_S_smul (τ : ℍ) : ((ModularGroup.S • τ : ℍ) : ℂ) = -(τ : ℂ)⁻¹ := by
  rw [modular_S_smul, UpperHalfPlane.coe_mk]
  ring

theorem twiceH_S (τ : ℍ) : twiceH (ModularGroup.S • τ) = ModularGroup.S • halfH τ := by
  ext1
  simp only [twiceH, halfH, coe_S_smul, UpperHalfPlane.coe_mk]
  have : (τ : ℂ) ≠ 0 := τ.ne_zero
  field_simp

theorem halfH_S (τ : ℍ) : halfH (ModularGroup.S • τ) = ModularGroup.S • twiceH τ := by
  ext1
  simp only [twiceH, halfH, coe_S_smul, UpperHalfPlane.coe_mk]
  have : (τ : ℂ) ≠ 0 := τ.ne_zero
  field_simp

theorem quarterH_S (τ : ℍ) : quarterH (ModularGroup.S • τ) = ModularGroup.S • fourH τ := by
  ext1
  simp only [quarterH, fourH, coe_S_smul, UpperHalfPlane.coe_mk]
  have : (τ : ℂ) ≠ 0 := τ.ne_zero
  field_simp

theorem fourH_S (τ : ℍ) : fourH (ModularGroup.S • τ) = ModularGroup.S • quarterH τ := by
  ext1
  simp only [quarterH, fourH, coe_S_smul, UpperHalfPlane.coe_mk]
  have : (τ : ℂ) ≠ 0 := τ.ne_zero
  field_simp

open ModularForm in
/-- `exp U(−1/τ) · exp U(τ) = 1`. -/
theorem exp_widthFourLog_S_mul (τ : ℍ) :
    Complex.exp (widthFourLog (ModularGroup.S • τ)) * Complex.exp (widthFourLog τ) = 1 := by
  rw [exp_widthFourLog, exp_widthFourLog, twiceH_S, halfH_S, quarterH_S, fourH_S,
    discriminant_S_smul, discriminant_S_smul, discriminant_S_smul, discriminant_S_smul]
  have hd1 := discriminant_ne_zero (twiceH τ)
  have hd2 := discriminant_ne_zero (halfH τ)
  have hd3 := discriminant_ne_zero (quarterH τ)
  have hd4 := discriminant_ne_zero (fourH τ)
  have hτ : (τ : ℂ) ≠ 0 := τ.ne_zero
  simp only [coe_twiceH, coe_halfH, coe_quarterH, coe_fourH]
  field_simp
  ring

/-- `U` read on the half-plane in `ℂ`. -/
noncomputable def widthFourLogC (z : ℂ) : ℂ :=
  12 * (Real.log 2 : ℂ) +
    24 * (5 * (logSum (2 * z) - logSum (z / 2)) + 2 * (logSum (z / 4) - logSum (4 * z)))

theorem widthFourLog_eq (τ : ℍ) : widthFourLog τ = widthFourLogC τ := rfl

theorem differentiableOn_widthFourLogC : DifferentiableOn ℂ widthFourLogC {z : ℂ | 0 < z.im} := by
  have h : ∀ c : ℂ, 0 < c.re → c.im = 0 →
      DifferentiableOn ℂ (fun z : ℂ => logSum (c * z)) {z : ℂ | 0 < z.im} := by
    intro c hc hc0
    refine differentiableOn_logSum.comp (by fun_prop) fun z hz => ?_
    have hz' : 0 < z.im := hz
    show 0 < (c * z).im
    rw [Complex.mul_im, hc0, zero_mul, add_zero]
    positivity
  have h2 := h 2 (by norm_num) (by norm_num)
  have h4 := h 4 (by norm_num) (by norm_num)
  have hh := h (1 / 2) (by norm_num) (by norm_num)
  have hq := h (1 / 4) (by norm_num) (by norm_num)
  have e1 : (fun z : ℂ => logSum (z / 2)) = fun z : ℂ => logSum (1 / 2 * z) := by
    funext z; congr 1; ring
  have e2 : (fun z : ℂ => logSum (z / 4)) = fun z : ℂ => logSum (1 / 4 * z) := by
    funext z; congr 1; ring
  rw [← e1] at hh
  rw [← e2] at hq
  unfold widthFourLogC
  exact (differentiableOn_const _).add
    ((differentiableOn_const _).mul (((differentiableOn_const _).mul (h2.sub hh)).add
      ((differentiableOn_const _).mul (hq.sub h4))))

/-- `U` on the half-plane in `ℂ`, composed with `ofComplex`, is `widthFourLogC`. -/
theorem widthFourLog_comp_ofComplex {z : ℂ} (hz : 0 < z.im) :
    (widthFourLog ∘ UpperHalfPlane.ofComplex) z = widthFourLogC z := by
  simp [Function.comp, widthFourLog_eq, UpperHalfPlane.ofComplex_apply_of_im_pos hz]

/-- `U` is holomorphic on the upper half-plane. -/
theorem differentiableOn_widthFourLog :
    DifferentiableOn ℂ (widthFourLog ∘ UpperHalfPlane.ofComplex) {z : ℂ | 0 < z.im} :=
  differentiableOn_widthFourLogC.congr fun _ hz => widthFourLog_comp_ofComplex hz

/-! ## Period `4` -/

/-- `Σ(w + m) = Σ(w)` for natural `m`. -/
theorem logSum_add_nat (w : ℂ) (m : ℕ) : logSum (w + m) = logSum w := by
  unfold logSum
  congr 1
  funext n
  have h : 2 * Real.pi * Complex.I * ((n : ℂ) + 1) * (w + m) =
      2 * Real.pi * Complex.I * ((n : ℂ) + 1) * w + (((n + 1) * m : ℕ) : ℂ) * (2 * Real.pi * Complex.I) := by
    push_cast
    ring
  rw [h, Complex.exp_add, Complex.exp_nat_mul_two_pi_mul_I, mul_one]

/-- `U` has period `4`. -/
theorem widthFourLog_vadd (τ : ℍ) : widthFourLog ((4 : ℝ) +ᵥ τ) = widthFourLog τ := by
  simp only [widthFourLog, UpperHalfPlane.coe_vadd]
  rw [show 2 * (((4 : ℝ) : ℂ) + (τ : ℂ)) = 2 * (τ : ℂ) + ((8 : ℕ) : ℂ) by push_cast; ring,
    show (((4 : ℝ) : ℂ) + (τ : ℂ)) / 2 = (τ : ℂ) / 2 + ((2 : ℕ) : ℂ) by push_cast; ring,
    show (((4 : ℝ) : ℂ) + (τ : ℂ)) / 4 = (τ : ℂ) / 4 + ((1 : ℕ) : ℂ) by push_cast; ring,
    show 4 * (((4 : ℝ) : ℂ) + (τ : ℂ)) = 4 * (τ : ℂ) + ((16 : ℕ) : ℂ) by push_cast; ring,
    logSum_add_nat, logSum_add_nat, logSum_add_nat, logSum_add_nat]

/-! ## The value at `i` -/

/-- The real series `Σ_{n ≥ 1} log(1 − e^{−2π n c})`. -/
noncomputable def logSumR (c : ℝ) : ℝ :=
  ∑' n : ℕ, Real.log (1 - Real.exp (-2 * Real.pi * ((n : ℝ) + 1) * c))

/-- On the imaginary axis `Σ` is real: `Σ(ci) = Σ_{n ≥ 1} log(1 − e^{−2π n c})`. -/
theorem logSum_ofReal_mul_I {c : ℝ} (hc : 0 < c) : logSum ((c : ℂ) * Complex.I) = (logSumR c : ℂ) := by
  rw [logSumR, Complex.ofReal_tsum, logSum]
  congr 1
  funext n
  have he : Complex.exp (2 * Real.pi * Complex.I * ((n : ℂ) + 1) * ((c : ℂ) * Complex.I)) =
      ((Real.exp (-2 * Real.pi * ((n : ℝ) + 1) * c) : ℝ) : ℂ) := by
    rw [Complex.ofReal_exp]
    congr 1
    push_cast
    ring_nf
    rw [Complex.I_sq]
    ring
  have h0 : 0 ≤ 1 - Real.exp (-2 * Real.pi * ((n : ℝ) + 1) * c) := by
    have : 0 ≤ 2 * Real.pi * ((n : ℝ) + 1) * c := by positivity
    have := Real.exp_le_exp.mpr (show -2 * Real.pi * ((n : ℝ) + 1) * c ≤ 0 by linarith)
    rw [Real.exp_zero] at this
    linarith
  rw [he, Complex.ofReal_log h0, Complex.ofReal_sub, Complex.ofReal_one]

/-- `U(i)` is real. -/
theorem widthFourLog_I_eq_ofReal :
    widthFourLog UpperHalfPlane.I =
      ((12 * Real.log 2 + 24 * (5 * (logSumR 2 - logSumR (1 / 2)) +
        2 * (logSumR (1 / 4) - logSumR 4)) : ℝ) : ℂ) := by
  simp only [widthFourLog, UpperHalfPlane.coe_I]
  rw [show 2 * Complex.I = ((2 : ℝ) : ℂ) * Complex.I by push_cast; ring,
    show Complex.I / 2 = ((1 / 2 : ℝ) : ℂ) * Complex.I by push_cast; ring,
    show Complex.I / 4 = ((1 / 4 : ℝ) : ℂ) * Complex.I by push_cast; ring,
    show 4 * Complex.I = ((4 : ℝ) : ℂ) * Complex.I by push_cast; ring,
    logSum_ofReal_mul_I (by norm_num), logSum_ofReal_mul_I (by norm_num),
    logSum_ofReal_mul_I (by norm_num), logSum_ofReal_mul_I (by norm_num)]
  push_cast
  ring

/-- `S • i = i`. -/
theorem S_smul_I : ModularGroup.S • UpperHalfPlane.I = UpperHalfPlane.I := by
  ext1
  rw [coe_S_smul, UpperHalfPlane.coe_I, Complex.inv_I, neg_neg]

/-- `U(i) = 0`. -/
theorem widthFourLog_I : widthFourLog UpperHalfPlane.I = 0 := by
  have h := exp_widthFourLog_S_mul UpperHalfPlane.I
  rw [S_smul_I, widthFourLog_I_eq_ofReal, ← Complex.ofReal_exp, ← Complex.ofReal_mul] at h
  have h' := Complex.ofReal_injective (h.trans Complex.ofReal_one.symm)
  rw [← Real.exp_add, Real.exp_eq_one_iff] at h'
  rw [widthFourLog_I_eq_ofReal]
  exact_mod_cast (by linarith : (12 * Real.log 2 + 24 * (5 * (logSumR 2 - logSumR (1 / 2)) +
        2 * (logSumR (1 / 4) - logSumR 4))) = 0)

/-! ## The sign under `S` -/

theorem im_neg_inv_pos {z : ℂ} (hz : 0 < z.im) : 0 < (-z⁻¹).im := by
  have := (UpperHalfPlane.mk z hz).im_inv_neg_coe_pos
  rwa [UpperHalfPlane.coe_mk, inv_neg] at this

/-- `F(z) = U(−1/z) + U(z)` on the half-plane in `ℂ`. -/
noncomputable def sumS (z : ℂ) : ℂ := widthFourLogC (-z⁻¹) + widthFourLogC z

theorem sumS_eq (τ : ℍ) : sumS τ = widthFourLog (ModularGroup.S • τ) + widthFourLog τ := by
  rw [sumS, widthFourLog_eq, widthFourLog_eq, coe_S_smul]

theorem continuousOn_sumS : ContinuousOn sumS {z : ℂ | 0 < z.im} := by
  have hc := differentiableOn_widthFourLogC.continuousOn
  have hinv : ContinuousOn (fun z : ℂ => -z⁻¹) {z : ℂ | 0 < z.im} := by
    refine (continuousOn_inv₀.mono fun z hz => ?_).neg
    have hz' : 0 < z.im := hz
    show z ≠ 0
    intro h0
    rw [h0, Complex.zero_im] at hz'
    exact lt_irrefl 0 hz'
  exact (hc.comp hinv fun z hz => im_neg_inv_pos hz).add hc

theorem sumS_I : sumS Complex.I = 0 := by
  have := sumS_eq UpperHalfPlane.I
  rw [S_smul_I, widthFourLog_I, add_zero, UpperHalfPlane.coe_I] at this
  exact this

/-- `U(−1/τ) = −U(τ)`. -/
theorem widthFourLog_S (τ : ℍ) : widthFourLog (ModularGroup.S • τ) = -widthFourLog τ := by
  -- the values of `F` lie in `2πiℤ`
  have hval : ∀ z : ℂ, 0 < z.im → ∃ n : ℤ, sumS z = n * (2 * Real.pi * Complex.I) := by
    intro z hz
    rw [← Complex.exp_eq_one_iff, show z = ((UpperHalfPlane.mk z hz : ℍ) : ℂ) from rfl, sumS_eq,
      Complex.exp_add]
    exact exp_widthFourLog_S_mul _
  set g : ℂ → ℝ := fun z => (sumS z).im / (2 * Real.pi) with hg
  have hgval : ∀ z : ℂ, ∀ n : ℤ, sumS z = n * (2 * Real.pi * Complex.I) → g z = n := by
    intro z n hn
    rw [hg]
    simp only [hn, mul_im, intCast_re, intCast_im, mul_re, ofReal_re, ofReal_im, Complex.I_re,
      Complex.I_im, Complex.re_ofNat, Complex.im_ofNat]
    field_simp
    ring
  have hgc : ContinuousOn g {z : ℂ | 0 < z.im} := (continuous_im.comp_continuousOn continuousOn_sumS).div_const _
  have hmaps : Set.MapsTo g {z : ℂ | 0 < z.im} (AddSubgroup.zmultiples (1 : ℝ) : Set ℝ) := by
    intro z hz
    obtain ⟨n, hn⟩ := hval z hz
    rw [hgval z n hn]
    exact ⟨n, by simp⟩
  have hdisc : IsDiscrete (AddSubgroup.zmultiples (1 : ℝ) : Set ℝ) :=
    SetLike.isDiscrete_iff_discreteTopology.mpr inferInstance
  have hconst := isPreconnected_upperHalfPlaneSet.constant_of_mapsTo hdisc hgc hmaps
    (x := (τ : ℂ)) (y := Complex.I) τ.im_pos (by simp)
  obtain ⟨n, hn⟩ := hval τ τ.im_pos
  have hI : g Complex.I = 0 := by simp [hg, sumS_I]
  rw [hgval _ n hn, hI] at hconst
  have hn0 : n = 0 := by exact_mod_cast hconst
  rw [hn0, Int.cast_zero, zero_mul, sumS_eq] at hn
  exact eq_neg_of_add_eq_zero_left hn

/-! ## Growth -/

/-- If `0 < y ≤ 2π Im z` then `‖Σ(z)‖ ≤ 2 (1 + y⁻²)`. -/
theorem norm_logSum_le_of {z : ℂ} {y : ℝ} (hy : 0 < y) (hyz : y ≤ 2 * Real.pi * z.im) :
    ‖logSum z‖ ≤ 2 * (1 + (y⁻¹) ^ 2) := by
  have hz : 0 < z.im := by
    by_contra h
    have h' := not_lt.mp h
    nlinarith [Real.pi_pos]
  refine (norm_logSum_le' hz).trans ?_
  set s := 2 * Real.pi * z.im with hs
  have hs0 : 0 < s := by linarith
  have e : (1 + s) / s ^ 2 = (s⁻¹) ^ 2 + s⁻¹ := by field_simp
  rw [e]
  have h1 : s⁻¹ ≤ y⁻¹ := inv_anti₀ hy hyz
  have h0 : 0 ≤ s⁻¹ := inv_nonneg.mpr hs0.le
  nlinarith [sq_nonneg (y⁻¹ - 1), mul_le_mul h1 h1 h0 (h0.trans h1)]

/-- `‖L + 24 (5 (a − b) + 2 (c − d))‖ ≤ ‖L‖ + 24 (5 (‖a‖ + ‖b‖) + 2 (‖c‖ + ‖d‖))`. -/
theorem norm_combo_le (L a b c d : ℂ) :
    ‖L + 24 * (5 * (a - b) + 2 * (c - d))‖ ≤ ‖L‖ + 24 * (5 * (‖a‖ + ‖b‖) + 2 * (‖c‖ + ‖d‖)) := by
  have h1 : ‖(24 : ℂ) * (5 * (a - b) + 2 * (c - d))‖ = 24 * ‖5 * (a - b) + 2 * (c - d)‖ := by
    rw [norm_mul]; norm_num
  have h2 : ‖(5 : ℂ) * (a - b)‖ = 5 * ‖a - b‖ := by rw [norm_mul]; norm_num
  have h3 : ‖(2 : ℂ) * (c - d)‖ = 2 * ‖c - d‖ := by rw [norm_mul]; norm_num
  have h4 := norm_add_le ((5 : ℂ) * (a - b)) (2 * (c - d))
  have h5 := norm_sub_le a b
  have h6 := norm_sub_le c d
  have h7 := norm_add_le L (24 * (5 * (a - b) + 2 * (c - d)))
  nlinarith

/-- `‖U(τ)‖ ≤ C (1 + (Im τ)^{-2})`. -/
theorem norm_widthFourLog_le : ∃ C : ℝ, ∀ τ : ℍ, ‖widthFourLog τ‖ ≤ C * (1 + (τ.im⁻¹) ^ 2) := by
  refine ⟨684, fun τ => ?_⟩
  have hy := τ.im_pos
  have hpi := Real.pi_gt_three
  set B := 2 * (1 + (τ.im⁻¹) ^ 2) with hB
  have ha : ‖logSum (2 * (τ : ℂ))‖ ≤ B :=
    norm_logSum_le_of hy (by simp; nlinarith)
  have hb : ‖logSum ((τ : ℂ) / 2)‖ ≤ B :=
    norm_logSum_le_of hy (by simp; nlinarith)
  have hc : ‖logSum ((τ : ℂ) / 4)‖ ≤ B :=
    norm_logSum_le_of hy (by simp; nlinarith)
  have hd : ‖logSum (4 * (τ : ℂ))‖ ≤ B :=
    norm_logSum_le_of hy (by simp; nlinarith)
  have hL : ‖12 * ((Real.log 2 : ℝ) : ℂ)‖ ≤ 12 := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.log_pos one_lt_two)]
    have := Real.log_two_lt_d9
    norm_num
    linarith
  have hc0 := norm_combo_le (12 * ((Real.log 2 : ℝ) : ℂ)) (logSum (2 * (τ : ℂ)))
    (logSum ((τ : ℂ) / 2)) (logSum ((τ : ℂ) / 4)) (logSum (4 * (τ : ℂ)))
  have hB1 : 1 ≤ B := by rw [hB]; nlinarith [sq_nonneg τ.im⁻¹]
  rw [widthFourLog]
  nlinarith

/-! ## A point where `U` does not vanish -/

theorem norm_logSum_le_small {z : ℂ} (hz : 25 ≤ z.im) : ‖logSum z‖ ≤ 1 / 75 := by
  have hpi := Real.pi_gt_three
  have hz0 : 0 < z.im := by linarith
  refine (norm_logSum_le' hz0).trans ?_
  set s := 2 * Real.pi * z.im with hs
  have hs150 : 150 ≤ s := by rw [hs]; nlinarith
  rw [div_le_div_iff₀ (by positivity) (by norm_num)]
  nlinarith

/-- The point `100 i`. -/
noncomputable def hundredI : ℍ := UpperHalfPlane.mk (100 * Complex.I) (by simp)

/-- `U` does not vanish identically. -/
theorem exists_widthFourLog_ne_zero : ∃ τ : ℍ, widthFourLog τ ≠ 0 := by
  refine ⟨hundredI, fun h0 => ?_⟩
  have hc : (hundredI : ℂ) = 100 * Complex.I := rfl
  have ha := norm_logSum_le_small (z := 2 * (hundredI : ℂ)) (by rw [hc]; simp; norm_num)
  have hb := norm_logSum_le_small (z := (hundredI : ℂ) / 2) (by rw [hc]; simp; norm_num)
  have hq := norm_logSum_le_small (z := (hundredI : ℂ) / 4) (by rw [hc]; simp; norm_num)
  have hd := norm_logSum_le_small (z := 4 * (hundredI : ℂ)) (by rw [hc]; simp; norm_num)
  set R : ℂ := 24 * (5 * (logSum (2 * (hundredI : ℂ)) - logSum ((hundredI : ℂ) / 2)) +
    2 * (logSum ((hundredI : ℂ) / 4) - logSum (4 * (hundredI : ℂ)))) with hR
  have hR0 := norm_combo_le 0 (logSum (2 * (hundredI : ℂ))) (logSum ((hundredI : ℂ) / 2))
    (logSum ((hundredI : ℂ) / 4)) (logSum (4 * (hundredI : ℂ)))
  rw [zero_add, ← hR, norm_zero, zero_add] at hR0
  have hLR : 12 * ((Real.log 2 : ℝ) : ℂ) = -R := by
    rw [widthFourLog] at h0
    linear_combination h0
  have hL : ‖12 * ((Real.log 2 : ℝ) : ℂ)‖ = 12 * Real.log 2 := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.log_pos one_lt_two)]
    norm_num
  rw [hLR, norm_neg] at hL
  have := Real.log_two_gt_d9
  nlinarith

/-! ## The form -/

/-- `U²` is a Hecke form of width 4, weight 0 and sign 1. -/
theorem widthFourForm_mem : IsHeckeForm 4 0 1 widthFourForm := by
  refine ⟨?_, fun τ => ?_, fun τ => ?_, ?_⟩
  · exact (differentiableOn_widthFourLog.pow 2).congr fun _ _ => rfl
  · simp only [widthFourForm, widthFourLog_vadd]
  · simp only [widthFourForm, widthFourLog_S, Complex.ofReal_zero, Complex.cpow_zero, one_mul,
      neg_sq]
  · obtain ⟨C, hC⟩ := norm_widthFourLog_le
    refine ⟨2 * C ^ 2, 4, fun τ => ?_⟩
    have h := hC τ
    set t := (τ.im⁻¹) ^ 2 with ht
    have ht0 : 0 ≤ t := sq_nonneg _
    have h4 : (τ.im⁻¹) ^ 4 = t ^ 2 := by rw [ht, ← pow_mul]
    have hn := norm_nonneg (widthFourLog τ)
    have hsq : ‖widthFourLog τ‖ ^ 2 ≤ (C * (1 + t)) ^ 2 := pow_le_pow_left₀ hn h 2
    rw [widthFourForm, norm_pow, h4]
    nlinarith [sq_nonneg (1 - t), sq_nonneg C, mul_nonneg (sq_nonneg C) (sq_nonneg (1 - t))]

/-- `U²` is a non-constant Hecke form of width 4, weight 0 and sign 1. -/
theorem isWeightZeroForm_four : IsWeightZeroForm 4 widthFourForm := by
  refine ⟨widthFourForm_mem, fun ⟨c, hc⟩ => ?_⟩
  have h1 := hc UpperHalfPlane.I
  rw [widthFourForm, widthFourLog_I] at h1
  obtain ⟨τ, hτ⟩ := exists_widthFourLog_ne_zero
  have h2 := hc τ
  rw [widthFourForm, ← h1] at h2
  exact hτ (pow_eq_zero_iff (n := 2) (by norm_num) |>.mp (by rw [h2]; ring))

/-- **At width 4 there is a non-constant invariant function.** -/
theorem hasWeightZeroForm_four : HasWeightZeroForm 4 := ⟨widthFourForm, isWeightZeroForm_four⟩

/-- **Above the cusp, at width 4**: `M(4, m/2, 1)` is not finite-dimensional, for every natural `m`. -/
theorem not_finite_heckeSpace_four (m : ℕ) : ¬ Module.Finite ℂ (heckeSpace 4 (m * (1 / 2)) 1) := by
  have h4 : ((2 : ℕ) : ℝ) * 2 = 4 := by norm_num
  have := not_finite_even_of_weightZero (n := 2) (m := m) (by rw [h4]; exact hasWeightZeroForm_four)
  rwa [h4] at this

end RH.HeckeDimension
