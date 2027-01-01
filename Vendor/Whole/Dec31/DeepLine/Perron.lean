import Vendor.Whole.Dec31.DeepLine.Zeros
import Vendor.Whole.Dec25.ZetaDirac.PerronSharp
import Vendor.P2M.Theorems.Thm_Zeta23_RvM_norm_riemannZeta_le_of_re_pos

/-!
# DeepLine.Perron: the sharp truncated Perron formula

The tree's explicit formulas use the Riesz kernel `x^{s+1}/(s(s+1))`, absolutely convergent (`RH.PrimeErrors.riesz_perron`).
The sharp count `Σ_{n ≤ u} a(n)` needs the kernel `u^s/s`, truncated at height `T`:

* **`perron_sharp`**: for coefficients `|a(n)| ≤ Λ(n)`, `u ≥ 2`, `T ≥ 2` and `c = 1 + 1/log u`,
  `|Σ_{n ≤ u} a(n) − (1/2π) ∫_{−T}^{T} L(a, c + it) u^{c+it}/(c + it) dt| ≤ C (u log² u / T + log u)`, one `C` for all.

Per term: `|(1/2πi) ∫_{c−iT}^{c+iT} y^s/s ds − 1_{y>1}| ≤ y^c min(1, 1/(T |log y|))` (`y ≠ 1`), and at `y = 1` the
error is at most `1`; summed against `Λ(n)` with `y = u/n`, `u^c = e u`.
-/

set_option autoImplicit false

noncomputable section

namespace RH.DeepLine

open Complex

/-- The truncated Perron integral `(1/2π) ∫_{−T}^{T} L(a, c + it) u^{c+it}/(c + it) dt`. -/
def perronInt (a : ℕ → ℂ) (u c T : ℝ) : ℂ :=
  (1 / (2 * Real.pi) : ℂ) * ∫ t in (-T)..T,
    LSeries a (c + t * I) * (u : ℂ) ^ ((c : ℂ) + t * I) / ((c : ℂ) + t * I)

open OAI.NumberTheory.ExtendedRiemannHypothesis.Rectangle (verticalEdge xy)
open RH.ZetaDirac (perronKernel perron_one_term norm_perronKernel differentiableAt_perronKernel)
open MeasureTheory Filter Set

/-! ### One term, near `y = 1` -/

/-- `I(y) = (1/2π) ∫_{−T}^{T} y^{c+it}/(c+it) dt`. -/
abbrev pI (y c T : ℝ) : ℂ := verticalEdge (perronKernel y) c (-T) T

/-- `J(L) = (1/2π) ∫_{−T}^{T} e^{itL}/(c+it) dt`, so that `I(y) = y^c J(log y)`. -/
def pJ (L c T : ℝ) : ℂ := (∫ t in (-T)..T, Complex.exp (I * ((t * L : ℝ) : ℂ)) / xy c t) / (2 * Real.pi)

theorem xy_ne_zero {c : ℝ} (hc : 0 < c) (t : ℝ) : xy c t ≠ 0 := fun h => by
  have := congrArg Complex.re h; simp at this; linarith

theorem continuous_xy (c : ℝ) : Continuous fun t : ℝ => xy c t := by unfold xy; fun_prop

theorem kernel_eq {y : ℝ} (hy : 0 < y) (c t : ℝ) :
    perronKernel y (xy c t) =
      ((y ^ c : ℝ) : ℂ) * (Complex.exp (I * ((t * Real.log y : ℝ) : ℂ)) / xy c t) := by
  unfold perronKernel
  rw [Complex.cpow_def_of_ne_zero (ofReal_ne_zero.mpr hy.ne'), Real.rpow_def_of_pos hy, ofReal_exp,
    ← ofReal_log hy.le, ← mul_div_assoc, ← Complex.exp_add]
  congr 2
  unfold xy; push_cast; ring

theorem pI_eq {y : ℝ} (hy : 0 < y) (c T : ℝ) : pI y c T = ((y ^ c : ℝ) : ℂ) * pJ (Real.log y) c T := by
  unfold pI verticalEdge pJ
  simp_rw [kernel_eq hy]
  rw [intervalIntegral.integral_const_mul, mul_div_assoc]

theorem continuous_pJ_integrand {c : ℝ} (hc : 0 < c) (L : ℝ) :
    Continuous fun t : ℝ => Complex.exp (I * ((t * L : ℝ) : ℂ)) / xy c t :=
  Continuous.div (by fun_prop) (continuous_xy c) (xy_ne_zero hc)

theorem norm_pJ_sub_le {c : ℝ} (hc : 0 < c) {T : ℝ} (hT : 0 ≤ T) (L L' : ℝ) :
    ‖pJ L c T - pJ L' c T‖ ≤ T * |L - L'| / Real.pi := by
  unfold pJ
  rw [← sub_div, ← intervalIntegral.integral_sub ((continuous_pJ_integrand hc L).intervalIntegrable _ _)
    ((continuous_pJ_integrand hc L').intervalIntegrable _ _), norm_div, RH.ZetaDirac.norm_two_pi]
  have hb : ‖∫ t in (-T)..T, (Complex.exp (I * ((t * L : ℝ) : ℂ)) / xy c t -
      Complex.exp (I * ((t * L' : ℝ) : ℂ)) / xy c t)‖ ≤ |L - L'| * |T - (-T)| := by
    refine intervalIntegral.norm_integral_le_of_norm_le_const fun t _ => ?_
    rw [← sub_div, norm_div]
    have hx : 0 < ‖xy c t‖ := norm_pos_iff.mpr (xy_ne_zero hc t)
    have ht : |t| ≤ ‖xy c t‖ := by
      have := Complex.abs_im_le_norm (xy c t); simpa using this
    have he : Complex.exp (I * ((t * L : ℝ) : ℂ)) - Complex.exp (I * ((t * L' : ℝ) : ℂ)) =
        Complex.exp (I * ((t * L' : ℝ) : ℂ)) * (Complex.exp (I * ((t * (L - L') : ℝ) : ℂ)) - 1) := by
      rw [mul_sub, mul_one, ← Complex.exp_add]; congr 2; push_cast; ring
    rw [he, norm_mul, Complex.norm_exp_I_mul_ofReal, one_mul, div_le_iff₀ hx]
    calc ‖Complex.exp (I * ((t * (L - L') : ℝ) : ℂ)) - 1‖ ≤ ‖t * (L - L')‖ :=
          Real.norm_exp_I_mul_ofReal_sub_one_le
      _ = |L - L'| * |t| := by rw [Real.norm_eq_abs, abs_mul, mul_comm]
      _ ≤ |L - L'| * ‖xy c t‖ := by gcongr
  rw [show |T - -T| = 2 * T by rw [sub_neg_eq_add, abs_of_nonneg (by linarith)]; ring] at hb
  calc _ ≤ |L - L'| * (2 * T) / (2 * Real.pi) := by gcongr
    _ = T * |L - L'| / Real.pi := by field_simp

/-- `[1 ≤ y]`. -/
def ind (y : ℝ) : ℂ := if 1 ≤ y then 1 else 0

/-- **Near `y = 1`**: if `T |log y| ≤ 1` then `|I(y)| ≤ 2 y^c`. Compare `J(log y)` with `J(1/T)`
(`norm_pJ_sub_le`), and bound `J(1/T)` by `perron_one_term` at `y' = e^{1/T}`. -/
theorem norm_pI_le_of_near {y : ℝ} (hy : 0 < y) {c : ℝ} (hc : 0 < c) {T : ℝ} (hT : 0 < T)
    (hn : T * |Real.log y| ≤ 1) : ‖pI y c T‖ ≤ 2 * y ^ c := by
  set y' := Real.exp (1 / T) with hy'def
  have hy' : 0 < y' := Real.exp_pos _
  have hly' : Real.log y' = 1 / T := Real.log_exp _
  have hy'1 : 1 < y' := Real.one_lt_exp_iff.mpr (by positivity)
  have h1 := perron_one_term hy' hy'1.ne' hc hT
  rw [if_pos hy'1, hly', abs_of_pos (by positivity : (0:ℝ) < 1 / T),
    show Real.pi * T * (1 / T) = Real.pi by field_simp] at h1
  have hyc' : 1 ≤ y' ^ c := Real.one_le_rpow hy'1.le hc.le
  have hpi := Real.pi_gt_three
  have hJ' : ‖pJ (1 / T) c T‖ ≤ 1 + 1 / Real.pi := by
    have e := pI_eq hy' c T
    rw [hly'] at e
    have h2 : ‖pI y' c T‖ ≤ 1 + y' ^ c / Real.pi := by
      have := norm_sub_norm_le (pI y' c T) 1
      rw [norm_one] at this; linarith
    rw [e, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)] at h2
    have h3 : ‖pJ (1 / T) c T‖ ≤ 1 / y' ^ c + 1 / Real.pi := by
      rw [div_add_div _ _ (by positivity) (by positivity), le_div_iff₀ (by positivity)]
      have h2' := mul_le_mul_of_nonneg_right h2 Real.pi_pos.le
      rw [add_mul, div_mul_cancel₀ _ Real.pi_pos.ne'] at h2'
      linarith
    have : 1 / y' ^ c ≤ 1 := by rw [div_le_one (by positivity)]; exact hyc'
    linarith
  have hd := norm_pJ_sub_le hc hT.le (Real.log y) (1 / T)
  have hd2 : T * |Real.log y - 1 / T| ≤ 2 := by
    have : |Real.log y - 1 / T| ≤ |Real.log y| + 1 / T := by
      refine (abs_sub _ _).trans ?_; rw [abs_of_pos (by positivity : (0:ℝ) < 1 / T)]
    calc T * |Real.log y - 1 / T| ≤ T * (|Real.log y| + 1 / T) := by gcongr
      _ = T * |Real.log y| + 1 := by field_simp
      _ ≤ 2 := by linarith
  have hJ : ‖pJ (Real.log y) c T‖ ≤ 2 := by
    have h4 : ‖pJ (Real.log y) c T‖ ≤ ‖pJ (1 / T) c T‖ + T * |Real.log y - 1 / T| / Real.pi := by
      have := norm_sub_norm_le (pJ (Real.log y) c T) (pJ (1 / T) c T); linarith
    have h5 : T * |Real.log y - 1 / T| / Real.pi ≤ 2 / Real.pi := by gcongr
    have h6 : 1 / Real.pi + 2 / Real.pi ≤ 1 := by
      rw [← add_div, div_le_one (by positivity)]; linarith
    linarith
  rw [pI_eq hy, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
  have : 0 ≤ y ^ c := by positivity
  nlinarith

/-- The per-term bound: `3 y^c` if `T |log y| ≤ 1`, else `y^c/(T |log y|)`. -/
def bnd (y c T : ℝ) : ℝ := if T * |Real.log y| ≤ 1 then 3 * y ^ c else y ^ c / (T * |Real.log y|)

theorem bnd_nonneg {y : ℝ} (hy : 0 < y) (c : ℝ) {T : ℝ} (hT : 0 < T) : 0 ≤ bnd y c T := by
  unfold bnd; split_ifs <;> positivity

/-- **One term of Perron**: `|I(y) − [1 ≤ y]| ≤ bnd y c T` for every `y > 0`. -/
theorem perron_term_le {y : ℝ} (hy : 0 < y) {c : ℝ} (hc : 0 < c) {T : ℝ} (hT : 0 < T) :
    ‖pI y c T - ind y‖ ≤ bnd y c T := by
  unfold bnd
  split_ifs with h
  · have h1 := norm_pI_le_of_near hy hc hT h
    have hind : ‖ind y‖ ≤ y ^ c := by
      unfold ind; split_ifs with h2
      · simpa using Real.one_le_rpow h2 hc.le
      · simp only [norm_zero]; positivity
    calc _ ≤ ‖pI y c T‖ + ‖ind y‖ := norm_sub_le _ _
      _ ≤ 2 * y ^ c + y ^ c := add_le_add h1 hind
      _ = 3 * y ^ c := by ring
  · push Not at h
    have hy1 : y ≠ 1 := by rintro rfl; simp at h; linarith
    have hl : 0 < |Real.log y| := abs_pos.mpr (Real.log_ne_zero_of_pos_of_ne_one hy hy1)
    have h1 := perron_one_term hy hy1 hc hT
    have hiff : (1 ≤ y) ↔ (1 < y) := ⟨fun h => lt_of_le_of_ne h (Ne.symm hy1), le_of_lt⟩
    have hind : ind y = if 1 < y then 1 else 0 := by simp only [ind, hiff]
    rw [hind]
    refine h1.trans ?_
    have hpi := Real.pi_gt_three
    have : 0 ≤ y ^ c := by positivity
    rw [mul_assoc]
    exact div_le_div_of_nonneg_left this (by positivity) (by nlinarith [mul_pos hT hl])

/-! ### The sum and the integral -/

theorem perronInt_eq (a : ℕ → ℂ) (u c T : ℝ) :
    perronInt a u c T = verticalEdge (fun s => LSeries a s * perronKernel u s) c (-T) T := by
  unfold perronInt verticalEdge perronKernel xy
  simp only [mul_div_assoc]
  rw [one_div, inv_mul_eq_div]

theorem term_mul_kernel (a : ℕ → ℂ) {x : ℝ} (hx : 0 < x) {n : ℕ} (hn : 0 < n) (s : ℂ) :
    LSeries.term a s n * perronKernel x s = a n * perronKernel (x / n) s := by
  have hp : (0 : ℝ) < n := by exact_mod_cast hn
  have he : (((x / (n : ℝ)) : ℝ) : ℂ) ^ s = (x : ℂ) ^ s / (n : ℂ) ^ s := by
    rw [cpow_def_of_ne_zero (ofReal_ne_zero.mpr (div_pos hx hp).ne'),
      ← ofReal_log (div_pos hx hp).le, Real.log_div hx.ne' hp.ne', ofReal_sub,
      ofReal_log hx.le, ofReal_log hp.le, ofReal_natCast, sub_mul, exp_sub,
      cpow_def_of_ne_zero (ofReal_ne_zero.mpr hx.ne'),
      cpow_def_of_ne_zero (by exact_mod_cast hn.ne' : (n : ℂ) ≠ 0)]
  rw [LSeries.term_of_ne_zero hn.ne', perronKernel, perronKernel, he]
  ring

theorem lseriesSummable_of_le_vonMangoldt (a : ℕ → ℂ) (ha : ∀ n, ‖a n‖ ≤ ArithmeticFunction.vonMangoldt n)
    {s : ℂ} (hs : 1 < s.re) : LSeriesSummable a s := by
  have hΛ := ArithmeticFunction.LSeriesSummable_vonMangoldt hs
  refine Summable.of_norm_bounded hΛ.norm fun n => ?_
  simp only [LSeries.norm_term_eq]
  split_ifs
  · exact le_rfl
  · gcongr
    simpa using ha n

/-- **Termwise**: `perronInt a u c T = Σ_n a(n) I(u/n)` (dominated convergence on `[−T, T]`). -/
theorem hasSum_perronInt (a : ℕ → ℂ) (ha : ∀ n, ‖a n‖ ≤ ArithmeticFunction.vonMangoldt n) {u : ℝ}
    (hu : 0 < u) {c : ℝ} (hc : 1 < c) (T : ℝ) :
    HasSum (fun n : ℕ => if n = 0 then (0 : ℂ) else a n * pI (u / n) c T) (perronInt a u c T) := by
  have hμ : LSeriesSummable a c := lseriesSummable_of_le_vonMangoldt a ha (by simpa using hc)
  set F : ℕ → ℝ → ℂ := fun n t => LSeries.term a (xy c t) n * perronKernel u (xy c t) with hF
  have hs0 : ∀ t : ℝ, xy c t ≠ 0 := xy_ne_zero (by linarith)
  have hFeq : ∀ n t, F n t = if n = 0 then 0 else a n * perronKernel (u / n) (xy c t) := by
    intro n t
    rcases n.eq_zero_or_pos with rfl | hn
    · simp [hF, LSeries.term]
    · rw [if_neg hn.ne', hF]; exact term_mul_kernel a hu hn _
  have hpc : ∀ y : ℝ, 0 < y → Continuous fun t : ℝ => perronKernel y (xy c t) := fun y hy =>
    continuous_iff_continuousAt.mpr fun t =>
      (differentiableAt_perronKernel hy (hs0 t)).continuousAt.comp (continuous_xy c).continuousAt
  have hFc : ∀ n, Continuous (F n) := by
    intro n
    have e : F n = fun t => if n = 0 then 0 else a n * perronKernel (u / n) (xy c t) := funext (hFeq n)
    rw [e]
    rcases n.eq_zero_or_pos with rfl | hn
    · exact continuous_const
    · simp only [if_neg hn.ne']
      exact continuous_const.mul (hpc _ (div_pos hu (by exact_mod_cast hn)))
  set bound : ℕ → ℝ → ℝ := fun n _ => ‖LSeries.term a (c : ℂ) n‖ * (u ^ c / c) with hbound
  have hbd : ∀ n t, ‖F n t‖ ≤ bound n t := by
    intro n t
    simp only [hF, hbound, norm_mul]
    have h1 : ‖LSeries.term a (xy c t) n‖ = ‖LSeries.term a (c : ℂ) n‖ := by
      simp only [LSeries.norm_term_eq]; simp
    rw [h1, norm_perronKernel hu]
    have hre : (xy c t).re = c := by simp
    rw [hre]
    have hn : c ≤ ‖xy c t‖ := by
      have := Complex.abs_re_le_norm (xy c t); rwa [hre, abs_of_pos (by linarith)] at this
    gcongr
  have hsumb : ∀ t : ℝ, Summable fun n => bound n t := fun t => (Summable.norm hμ).mul_right _
  have hlim : ∀ t, HasSum (fun n => F n t) (LSeries a (xy c t) * perronKernel u (xy c t)) := by
    intro t
    have hs : LSeriesSummable a (xy c t) := (LSeriesSummable_iff_of_re_eq_re (by simp)).mp hμ
    exact hs.LSeriesHasSum.mul_right (perronKernel u (xy c t))
  have hint := intervalIntegral.hasSum_integral_of_dominated_convergence (a := -T) (b := T)
    (F := F) (f := fun t => LSeries a (xy c t) * perronKernel u (xy c t)) bound
    (fun n => (hFc n).aestronglyMeasurable) (fun n => Eventually.of_forall fun t _ => hbd n t)
    (Eventually.of_forall fun t _ => hsumb t)
    (show IntervalIntegrable (fun t => ∑' n, bound n t) volume (-T) T by
      simp only [hbound]; exact intervalIntegrable_const)
    (Eventually.of_forall fun t _ => hlim t)
  have h2 := hint.div_const (2 * (Real.pi : ℂ))
  have hfun : (fun n : ℕ => if n = 0 then (0 : ℂ) else a n * pI (u / n) c T) =
      fun n => (∫ t in (-T)..T, F n t) / (2 * (Real.pi : ℂ)) := by
    funext n
    rcases n.eq_zero_or_pos with rfl | hn
    · simp [hFeq]
    · rw [if_neg hn.ne']
      simp only [hFeq, if_neg hn.ne']
      rw [intervalIntegral.integral_const_mul, pI, verticalEdge, mul_div_assoc]
  rw [hfun, perronInt_eq]
  exact h2

/-! ### Sizes at `c = 1 + 1/log u` -/

theorem u_rpow_c {u : ℝ} (hu : 1 < u) : u ^ (1 + 1 / Real.log u) = Real.exp 1 * u := by
  have hu0 : 0 < u := by linarith
  have hl : 0 < Real.log u := Real.log_pos hu
  rw [Real.rpow_add hu0, Real.rpow_one, Real.rpow_def_of_pos hu0, mul_one_div_cancel hl.ne', mul_comm]

/-- `(u/n)^c ≤ e u/n` for `n ≥ 1`. -/
theorem rpow_c_le {u : ℝ} (hu : 1 < u) {n : ℝ} (hn : 1 ≤ n) :
    (u / n) ^ (1 + 1 / Real.log u) ≤ Real.exp 1 * (u / n) := by
  have hu0 : 0 < u := by linarith
  have hl : 0 < Real.log u := Real.log_pos hu
  have hy : 0 < u / n := div_pos hu0 (by linarith)
  rw [Real.rpow_add hy, Real.rpow_one, mul_comm]
  gcongr
  calc (u / n) ^ (1 / Real.log u) ≤ u ^ (1 / Real.log u) :=
        Real.rpow_le_rpow hy.le (div_le_self hu0.le hn) (by positivity)
    _ = Real.exp 1 := by rw [Real.rpow_def_of_pos hu0, mul_one_div_cancel hl.ne']

/-- `Σ n^{−σ} ≤ 3/2 + 1/(σ − 1)` (`Zeta23.RvM.norm_riemannZeta_le_of_re_pos`). -/
theorem tsum_rpow_inv_le {σ : ℝ} (hσ : 1 < σ) :
    ∑' n : ℕ, ((n : ℝ) ^ σ)⁻¹ ≤ 3 / 2 + 1 / (σ - 1) := by
  have hz := Zeta23.RvM.norm_riemannZeta_le_of_re_pos (s := (σ : ℂ)) (by simp; linarith)
    (fun h => by have := congrArg Complex.re h; simp at this; linarith)
  have he : riemannZeta (σ : ℂ) = ((∑' n : ℕ, ((n : ℝ) ^ σ)⁻¹ : ℝ) : ℂ) := by
    rw [zeta_eq_tsum_one_div_nat_cpow (by simpa using hσ), ofReal_tsum]
    refine tsum_congr fun n => ?_
    rw [one_div, ofReal_inv, ofReal_cpow (Nat.cast_nonneg n), ofReal_natCast]
  rw [he, Complex.norm_real, Real.norm_eq_abs] at hz
  have h1 : ‖(1 : ℂ) - σ‖ = σ - 1 := by
    rw [← ofReal_one, ← ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_of_neg (by linarith)]; ring
  have h2 : ‖(σ : ℂ)‖ / (σ : ℂ).re = 1 := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith), ofReal_re, div_self (by linarith)]
  rw [h1, h2] at hz
  have := le_abs_self (∑' n : ℕ, ((n : ℝ) ^ σ)⁻¹)
  linarith

/-- `Σ Λ(n) n^{−c} ≤ 10 log² u` at `c = 1 + 1/log u`, `u ≥ 2`. -/
theorem vonMangoldt_dirichlet_le {u : ℝ} (hu : 2 ≤ u) :
    Summable (fun n : ℕ => ArithmeticFunction.vonMangoldt n * ((n : ℝ) ^ (1 + 1 / Real.log u))⁻¹) ∧
    ∑' n : ℕ, ArithmeticFunction.vonMangoldt n * ((n : ℝ) ^ (1 + 1 / Real.log u))⁻¹ ≤
      10 * Real.log u ^ 2 := by
  set L := Real.log u with hL
  have hL2 : Real.log 2 ≤ L := Real.log_le_log (by norm_num) hu
  have hlog2 : 1 / 2 < Real.log 2 := by
    have := Real.log_two_gt_d9; linarith
  have hL0 : 0 < L := by linarith
  set δ := 1 / (2 * L) with hδ
  have hδ0 : 0 < δ := by positivity
  have hc : 1 + 1 / L = δ + (1 + δ) := by rw [hδ]; field_simp; ring
  have hpt : ∀ n : ℕ, ArithmeticFunction.vonMangoldt n * ((n : ℝ) ^ (1 + 1 / L))⁻¹ ≤
      1 / δ * ((n : ℝ) ^ (1 + δ))⁻¹ := by
    intro n
    rcases n.eq_zero_or_pos with rfl | hn
    · simp only [ArithmeticFunction.map_zero, zero_mul]; positivity
    have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
    have h1 : ArithmeticFunction.vonMangoldt n ≤ (n : ℝ) ^ δ / δ :=
      ArithmeticFunction.vonMangoldt_le_log.trans (Real.log_le_rpow_div hn0.le hδ0)
    rw [hc, Real.rpow_add hn0, mul_inv]
    calc ArithmeticFunction.vonMangoldt n * (((n : ℝ) ^ δ)⁻¹ * ((n : ℝ) ^ (1 + δ))⁻¹)
        ≤ (n : ℝ) ^ δ / δ * (((n : ℝ) ^ δ)⁻¹ * ((n : ℝ) ^ (1 + δ))⁻¹) := by gcongr
      _ = 1 / δ * ((n : ℝ) ^ (1 + δ))⁻¹ := by
          have : (n : ℝ) ^ δ ≠ 0 := (Real.rpow_pos_of_pos hn0 δ).ne'
          field_simp
  have hnn : ∀ n : ℕ, 0 ≤ ArithmeticFunction.vonMangoldt n * ((n : ℝ) ^ (1 + 1 / L))⁻¹ := fun n => by
    have := ArithmeticFunction.vonMangoldt_nonneg (n := n); positivity
  have hs : Summable fun n : ℕ => 1 / δ * ((n : ℝ) ^ (1 + δ))⁻¹ :=
    (Real.summable_nat_rpow_inv.mpr (by linarith)).mul_left _
  have hsum := Summable.of_nonneg_of_le hnn hpt hs
  refine ⟨hsum, ?_⟩
  calc ∑' n : ℕ, ArithmeticFunction.vonMangoldt n * ((n : ℝ) ^ (1 + 1 / L))⁻¹
      ≤ ∑' n : ℕ, 1 / δ * ((n : ℝ) ^ (1 + δ))⁻¹ := hsum.tsum_le_tsum hpt hs
    _ = 1 / δ * ∑' n : ℕ, ((n : ℝ) ^ (1 + δ))⁻¹ := tsum_mul_left
    _ ≤ 1 / δ * (3 / 2 + 1 / (1 + δ - 1)) := by
        gcongr; exact tsum_rpow_inv_le (by linarith)
    _ = 2 * L * (3 / 2 + 2 * L) := by rw [hδ]; field_simp; ring
    _ ≤ 10 * L ^ 2 := by nlinarith

/-! ### Harmonic sums round `k` -/

theorem sum_range_inv_succ_le (m : ℕ) : ∑ j ∈ Finset.range m, (1 : ℝ) / (j + 1) ≤ 1 + Real.log m := by
  have h := harmonic_le_one_add_log m
  have e : ((harmonic m : ℚ) : ℝ) = ∑ j ∈ Finset.range m, (1 : ℝ) / (j + 1) := by
    simp [harmonic]
  rw [← e]; exact h

/-- `Σ_{n ≤ N} 1/(|n − k| + 1) ≤ 2 (1 + log(N + 1))`. -/
theorem sum_dist_inv_le (k N : ℕ) (hk : k ≤ N) :
    ∑ n ∈ Finset.range (N + 1), (1 : ℝ) / (|(n : ℝ) - k| + 1) ≤ 2 * (1 + Real.log (N + 1)) := by
  have hH := sum_range_inv_succ_le (N + 1)
  push_cast at hH
  rw [← Finset.sum_range_add_sum_Ico _ (by omega : k ≤ N + 1)]
  have h1 : ∑ n ∈ Finset.Ico k (N + 1), (1 : ℝ) / (|(n : ℝ) - k| + 1) ≤ 1 + Real.log (N + 1) := by
    rw [Finset.sum_Ico_eq_sum_range]
    refine le_trans ?_ hH
    refine le_trans (le_of_eq (Finset.sum_congr rfl fun j _ => ?_))
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_subset_range.mpr (by omega))
        (fun _ _ _ => by positivity))
    push_cast
    rw [show ((k : ℝ) + j - k) = j by ring, abs_of_nonneg (Nat.cast_nonneg j)]
  have h2 : ∑ n ∈ Finset.range k, (1 : ℝ) / (|(n : ℝ) - k| + 1) ≤ 1 + Real.log (N + 1) := by
    rw [← Finset.sum_range_reflect]
    refine le_trans ?_ hH
    refine le_trans (Finset.sum_le_sum fun j hj => ?_)
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_subset_range.mpr (by omega))
        (fun _ _ _ => by positivity))
    have hj := Finset.mem_range.mp hj
    have e : (((k - 1 - j : ℕ) : ℝ)) - k = -(j + 1) := by
      rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; push_cast; ring
    rw [e, abs_neg, abs_of_nonneg (by positivity)]
    gcongr; linarith
  linarith

/-! ### The terms with `n ≤ 2u` -/

/-- `|u − n| ≤ 2u |log(u/n)|` for `0 < n ≤ 2u`. -/
theorem abs_sub_le_log {u n : ℝ} (hu : 0 < u) (hn : 0 < n) (hn2 : n ≤ 2 * u) :
    |u - n| ≤ 2 * u * |Real.log (u / n)| := by
  rcases le_or_gt n u with h | h
  · have h1 := Real.one_sub_inv_le_log_of_pos (div_pos hu hn)
    rw [inv_div] at h1
    have hl : 0 ≤ Real.log (u / n) := Real.log_nonneg (by rw [le_div_iff₀ hn]; linarith)
    rw [abs_of_nonneg (by linarith : 0 ≤ u - n), abs_of_nonneg hl]
    have e : u - n = u * (1 - n / u) := by field_simp
    rw [e]; nlinarith
  · have h1 := Real.one_sub_inv_le_log_of_pos (div_pos hn hu)
    rw [inv_div] at h1
    have e : Real.log (u / n) = -Real.log (n / u) := by rw [← Real.log_inv, inv_div]
    have hl : 0 ≤ Real.log (n / u) := Real.log_nonneg (by rw [le_div_iff₀ hu]; linarith)
    rw [abs_of_neg (by linarith : u - n < 0), e, abs_neg, abs_of_nonneg hl]
    have e2 : n - u = n * (1 - u / n) := by field_simp
    rw [neg_sub, e2]
    have : 0 ≤ 1 - u / n := by rw [sub_nonneg, div_le_one hn]; linarith
    nlinarith

/-- `(u/n) · 2u/(T|n − u|) ≤ (2u/T)(1/n + 4/(|n − k| + 1))` when `|n − u| ≥ 1`, `k ≤ u < k + 1`. -/
theorem shape_le {u n k T : ℝ} (hu : 0 < u) (hn : 0 < n) (hT : 0 < T) (hD : 1 ≤ |n - u|)
    (hk : k ≤ u) (hk1 : u < k + 1) :
    u / n * (2 * u / (T * |n - u|)) ≤ 2 * u / T * (1 / n + 4 / (|n - k| + 1)) := by
  set D := |n - u| with hDdef
  have hD0 : 0 < D := by linarith
  have h1 : u ≤ n + D := by
    have := le_abs_self (u - n); rw [abs_sub_comm] at this; linarith
  have h2 : |n - k| + 1 ≤ 4 * D := by
    have : |n - k| ≤ D + 1 := by
      calc |n - k| = |(n - u) + (u - k)| := by ring_nf
        _ ≤ |n - u| + |u - k| := abs_add_le _ _
        _ ≤ D + 1 := by rw [abs_of_nonneg (by linarith : 0 ≤ u - k)]; linarith
    linarith
  have h3 : u / (n * D) ≤ 1 / n + 4 / (|n - k| + 1) := by
    have h4 : 1 / D ≤ 4 / (|n - k| + 1) := by
      rw [div_le_div_iff₀ hD0 (by positivity)]; linarith
    have h5 : u / (n * D) ≤ 1 / n + 1 / D := by
      rw [div_add_div _ _ hn.ne' hD0.ne', div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith [mul_pos hn hD0]
    linarith
  calc u / n * (2 * u / (T * D)) = 2 * u / T * (u / (n * D)) := by field_simp
    _ ≤ 2 * u / T * (1 / n + 4 / (|n - k| + 1)) := by gcongr

/-- **A term with `1 ≤ n ≤ 2u`**: `bnd (u/n) ≤ 3e (2([n = k] + [n = k + 1]) + (2u/T)(1/n + 4/(|n − k| + 1)))`,
`k = ⌊u⌋`. -/
theorem bnd_near_le {u : ℝ} (hu : 2 ≤ u) {T : ℝ} (hT : 0 < T) {n : ℕ} (hn : 1 ≤ n)
    (hn2 : (n : ℝ) ≤ 2 * u) :
    bnd (u / n) (1 + 1 / Real.log u) T ≤ 3 * Real.exp 1 *
      (2 * ((if n = ⌊u⌋₊ then 1 else 0) + (if n = ⌊u⌋₊ + 1 then 1 else 0)) +
        2 * u / T * (1 / n + 4 / (|(n : ℝ) - ⌊u⌋₊| + 1))) := by
  set k := ⌊u⌋₊ with hkdef
  have hu0 : 0 < u := by linarith
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hy : 0 < u / n := div_pos hu0 hn0
  have hk : (k : ℝ) ≤ u := Nat.floor_le hu0.le
  have hk1 : u < k + 1 := Nat.lt_floor_add_one u
  have hE : 0 < Real.exp 1 := Real.exp_pos 1
  have hyc := rpow_c_le (by linarith : 1 < u) (by exact_mod_cast hn : (1 : ℝ) ≤ n)
  set c := 1 + 1 / Real.log u
  set y := u / (n : ℝ) with hydef
  have hind0 : 0 ≤ ((if n = k then (1 : ℝ) else 0) + (if n = k + 1 then 1 else 0)) := by
    split_ifs <;> norm_num
  have hrest0 : 0 ≤ 2 * u / T * (1 / (n : ℝ) + 4 / (|(n : ℝ) - k| + 1)) := by positivity
  -- in every case `bnd ≤ 3 e y`
  have hb3 : bnd y c T ≤ 3 * Real.exp 1 * y := by
    unfold bnd; split_ifs with h
    · linarith
    · push Not at h
      have hyc0 : 0 ≤ y ^ c := by positivity
      calc y ^ c / (T * |Real.log y|) ≤ y ^ c := div_le_self hyc0 h.le
        _ ≤ 3 * Real.exp 1 * y := by nlinarith
  by_cases hnear : |(n : ℝ) - u| < 1
  · have hnk : n = k ∨ n = k + 1 := by
      have a1 := (abs_lt.mp hnear).1
      have a2 := (abs_lt.mp hnear).2
      have b1 : (n : ℝ) < k + 2 := by linarith
      have b2 : (k : ℝ) < n + 1 := by linarith
      have c1 : n < k + 2 := by exact_mod_cast b1
      have c2 : k < n + 1 := by exact_mod_cast b2
      omega
    have hind1 : 1 ≤ ((if n = k then (1 : ℝ) else 0) + (if n = k + 1 then 1 else 0)) := by
      rcases hnk with h | h
      · rw [if_pos h]; split_ifs <;> norm_num
      · rw [if_pos h, if_neg (by omega)]; norm_num
    have hy2 : y ≤ 2 := by
      rw [hydef, div_le_iff₀ hn0]; have := (abs_lt.mp hnear).1; linarith
    calc bnd y c T ≤ 3 * Real.exp 1 * y := hb3
      _ ≤ 3 * Real.exp 1 * (2 * ((if n = k then (1 : ℝ) else 0) + (if n = k + 1 then 1 else 0)) +
          2 * u / T * (1 / (n : ℝ) + 4 / (|(n : ℝ) - k| + 1))) := by
        gcongr; nlinarith
  · push Not at hnear
    have hD0 : 0 < |(n : ℝ) - u| := by linarith
    have hlog := abs_sub_le_log hu0 hn0 hn2
    rw [abs_sub_comm] at hlog
    -- `bnd ≤ 3 e y · 2u/(T|n − u|)`
    have hmain : bnd y c T ≤ 3 * Real.exp 1 * (y * (2 * u / (T * |(n : ℝ) - u|))) := by
      unfold bnd; split_ifs with h
      · have h1 : 1 ≤ 2 * u / (T * |(n : ℝ) - u|) := by
          rw [le_div_iff₀ (by positivity)]; nlinarith
        have : 3 * y ^ c ≤ 3 * Real.exp 1 * y := by linarith
        calc 3 * y ^ c ≤ 3 * Real.exp 1 * y := this
          _ = 3 * Real.exp 1 * (y * 1) := by ring
          _ ≤ 3 * Real.exp 1 * (y * (2 * u / (T * |(n : ℝ) - u|))) := by gcongr
      · push Not at h
        have hl0 : 0 < T * |Real.log y| := by linarith
        have h1 : 1 / (T * |Real.log y|) ≤ 2 * u / (T * |(n : ℝ) - u|) := by
          rw [div_le_div_iff₀ hl0 (by positivity)]; nlinarith
        calc y ^ c / (T * |Real.log y|) = y ^ c * (1 / (T * |Real.log y|)) := by ring
          _ ≤ (Real.exp 1 * y) * (2 * u / (T * |(n : ℝ) - u|)) := by gcongr
          _ ≤ 3 * Real.exp 1 * (y * (2 * u / (T * |(n : ℝ) - u|))) := by
            have : 0 ≤ y * (2 * u / (T * |(n : ℝ) - u|)) := by positivity
            nlinarith
    have hs := shape_le hu0 hn0 hT hnear hk hk1
    calc bnd y c T ≤ 3 * Real.exp 1 * (y * (2 * u / (T * |(n : ℝ) - u|))) := hmain
      _ ≤ 3 * Real.exp 1 * (2 * ((if n = k then (1 : ℝ) else 0) + (if n = k + 1 then 1 else 0)) +
          2 * u / T * (1 / (n : ℝ) + 4 / (|(n : ℝ) - k| + 1))) := by
        gcongr; linarith

/-- **A term with `n > 2u`**: `bnd (u/n) ≤ e u/(T log 2) · n^{−c}`. -/
theorem bnd_far_le {u : ℝ} (hu : 2 ≤ u) {T : ℝ} (hT : 2 ≤ T) {n : ℕ} (hn2 : 2 * u < n) :
    bnd (u / n) (1 + 1 / Real.log u) T ≤
      Real.exp 1 * u / (T * Real.log 2) * ((n : ℝ) ^ (1 + 1 / Real.log u))⁻¹ := by
  have hu0 : 0 < u := by linarith
  have hn0 : (0 : ℝ) < n := by linarith
  have hlog2 : 1 / 2 < Real.log 2 := by have := Real.log_two_gt_d9; linarith
  have hl : Real.log 2 ≤ |Real.log (u / n)| := by
    have e : Real.log (u / n) = -Real.log (n / u) := by rw [← Real.log_inv, inv_div]
    rw [e, abs_neg, abs_of_nonneg (Real.log_nonneg (by rw [le_div_iff₀ hu0]; linarith))]
    exact Real.log_le_log (by norm_num) (by rw [le_div_iff₀ hu0]; linarith)
  have hgt : ¬ (T * |Real.log (u / n)| ≤ 1) := by push Not; nlinarith
  unfold bnd; rw [if_neg hgt, Real.div_rpow hu0.le hn0.le, u_rpow_c (by linarith)]
  have hl0 : 0 < Real.log 2 := by linarith
  calc Real.exp 1 * u / (n : ℝ) ^ (1 + 1 / Real.log u) / (T * |Real.log (u / n)|)
      = Real.exp 1 * u / (T * |Real.log (u / n)|) * ((n : ℝ) ^ (1 + 1 / Real.log u))⁻¹ := by ring
    _ ≤ Real.exp 1 * u / (T * Real.log 2) * ((n : ℝ) ^ (1 + 1 / Real.log u))⁻¹ := by
        gcongr

/-- **The terms with `n ≤ 2u`**: `Σ_{n ≤ 2u} Λ(n) bnd(u/n) ≤ 24 e log u + 864 e u log² u/T`. -/
theorem finite_part_le {u : ℝ} (hu : 2 ≤ u) {T : ℝ} (hT : 0 < T) :
    ∑ n ∈ Finset.range (⌊2 * u⌋₊ + 1),
        ArithmeticFunction.vonMangoldt n * bnd (u / n) (1 + 1 / Real.log u) T ≤
      24 * Real.exp 1 * Real.log u + 864 * Real.exp 1 * (u * Real.log u ^ 2 / T) := by
  set N := ⌊2 * u⌋₊ with hNdef
  set k := ⌊u⌋₊ with hkdef
  set L := Real.log u with hLdef
  set E := Real.exp 1 with hEdef
  have hu0 : 0 < u := by linarith
  have hE : 0 < E := Real.exp_pos 1
  have hL2 : Real.log 2 ≤ L := Real.log_le_log (by norm_num) hu
  have hlog2 : 0.69 < Real.log 2 := by have := Real.log_two_gt_d9; linarith
  have hL0 : 0 < L := by linarith
  have hN : (N : ℝ) ≤ 2 * u := Nat.floor_le (by linarith)
  have hkN : k ≤ N := Nat.floor_le_floor (by linarith)
  -- pointwise
  have hpt : ∀ n ∈ Finset.range (N + 1),
      ArithmeticFunction.vonMangoldt n * bnd (u / n) (1 + 1 / L) T ≤
        6 * E * L * (2 * ((if n = k then (1 : ℝ) else 0) + (if n = k + 1 then 1 else 0)) +
          2 * u / T * (2 * (1 / (|(n : ℝ) - (0 : ℕ)| + 1)) + 4 * (1 / (|(n : ℝ) - k| + 1)))) := by
    intro n hn
    have hnN : n ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hn)
    have hind0 : 0 ≤ ((if n = k then (1 : ℝ) else 0) + (if n = k + 1 then 1 else 0)) := by
      split_ifs <;> norm_num
    rcases n.eq_zero_or_pos with rfl | hn1
    · simp only [ArithmeticFunction.map_zero, zero_mul]; positivity
    have hn0 : (0 : ℝ) < n := by exact_mod_cast hn1
    have hn2 : (n : ℝ) ≤ 2 * u := le_trans (by exact_mod_cast hnN) hN
    have hΛ : ArithmeticFunction.vonMangoldt n ≤ 2 * L := by
      refine ArithmeticFunction.vonMangoldt_le_log.trans ?_
      calc Real.log n ≤ Real.log (2 * u) := Real.log_le_log hn0 hn2
        _ = Real.log 2 + L := Real.log_mul (by norm_num) hu0.ne'
        _ ≤ 2 * L := by linarith
    have hb := bnd_near_le hu hT hn1 hn2
    have hinv : 1 / (n : ℝ) ≤ 2 * (1 / (|(n : ℝ) - (0 : ℕ)| + 1)) := by
      rw [Nat.cast_zero, sub_zero, abs_of_pos hn0, div_le_iff₀ hn0]
      rw [show 2 * (1 / ((n : ℝ) + 1)) * n = 2 * n / (n + 1) by ring, le_div_iff₀ (by positivity)]
      have : (1 : ℝ) ≤ n := by exact_mod_cast hn1
      linarith
    have hb2 : bnd (u / n) (1 + 1 / L) T ≤ 3 * E *
        (2 * ((if n = k then (1 : ℝ) else 0) + (if n = k + 1 then 1 else 0)) +
          2 * u / T * (2 * (1 / (|(n : ℝ) - (0 : ℕ)| + 1)) + 4 * (1 / (|(n : ℝ) - k| + 1)))) := by
      refine hb.trans ?_
      gcongr
      rw [mul_one_div]
    have hbn := bnd_nonneg (div_pos hu0 hn0) (1 + 1 / L) hT
    calc ArithmeticFunction.vonMangoldt n * bnd (u / n) (1 + 1 / L) T
        ≤ (2 * L) * (3 * E *
        (2 * ((if n = k then (1 : ℝ) else 0) + (if n = k + 1 then 1 else 0)) +
          2 * u / T * (2 * (1 / (|(n : ℝ) - (0 : ℕ)| + 1)) + 4 * (1 / (|(n : ℝ) - k| + 1))))) :=
          mul_le_mul hΛ hb2 hbn (by positivity)
      _ = _ := by ring
  refine (Finset.sum_le_sum hpt).trans ?_
  -- the sums
  have hA : ∑ n ∈ Finset.range (N + 1), (if n = k then (1 : ℝ) else 0) ≤ 1 := by
    rw [Finset.sum_ite_eq']; split_ifs <;> norm_num
  have hB : ∑ n ∈ Finset.range (N + 1), (if n = k + 1 then (1 : ℝ) else 0) ≤ 1 := by
    rw [Finset.sum_ite_eq']; split_ifs <;> norm_num
  have hlogN : 1 + Real.log (N + 1) ≤ 6 * L := by
    have h3 : Real.log 3 ≤ 2 := by
      have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 3); linarith
    have : Real.log ((N : ℝ) + 1) ≤ Real.log 3 + L := by
      rw [← Real.log_mul (by norm_num) hu0.ne']
      exact Real.log_le_log (by positivity) (by linarith)
    linarith
  have hP := sum_dist_inv_le 0 N (Nat.zero_le _)
  have hQ := sum_dist_inv_le k N hkN
  rw [← Finset.mul_sum]
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
  have hT' : 0 ≤ 2 * u / T := by positivity
  have hPn : 0 ≤ ∑ n ∈ Finset.range (N + 1), (1 : ℝ) / (|(n : ℝ) - (0 : ℕ)| + 1) :=
    Finset.sum_nonneg fun _ _ => by positivity
  have hQn : 0 ≤ ∑ n ∈ Finset.range (N + 1), (1 : ℝ) / (|(n : ℝ) - k| + 1) :=
    Finset.sum_nonneg fun _ _ => by positivity
  have hX : 2 * (∑ n ∈ Finset.range (N + 1), (1 : ℝ) / (|(n : ℝ) - (0 : ℕ)| + 1)) +
      4 * (∑ n ∈ Finset.range (N + 1), (1 : ℝ) / (|(n : ℝ) - k| + 1)) ≤ 72 * L := by
    linarith
  have hY : 2 * u / T * (2 * (∑ n ∈ Finset.range (N + 1), (1 : ℝ) / (|(n : ℝ) - (0 : ℕ)| + 1)) +
      4 * (∑ n ∈ Finset.range (N + 1), (1 : ℝ) / (|(n : ℝ) - k| + 1))) ≤ 2 * u / T * (72 * L) :=
    mul_le_mul_of_nonneg_left hX hT'
  have hZ : 6 * E * L * (2 * ((∑ n ∈ Finset.range (N + 1), (if n = k then (1 : ℝ) else 0)) +
      ∑ n ∈ Finset.range (N + 1), (if n = k + 1 then (1 : ℝ) else 0)) +
      2 * u / T * (2 * (∑ n ∈ Finset.range (N + 1), (1 : ℝ) / (|(n : ℝ) - (0 : ℕ)| + 1)) +
      4 * (∑ n ∈ Finset.range (N + 1), (1 : ℝ) / (|(n : ℝ) - k| + 1)))) ≤
      6 * E * L * (2 * (1 + 1) + 2 * u / T * (72 * L)) := by
    have : 0 ≤ 6 * E * L := by positivity
    exact mul_le_mul_of_nonneg_left (by linarith) this
  refine le_trans (le_of_eq ?_) (hZ.trans (le_of_eq ?_))
  · simp only [Finset.mul_sum]
  · field_simp; ring

theorem perron_sharp : ∃ C : ℝ, 0 ≤ C ∧ ∀ (a : ℕ → ℂ), (∀ n, ‖a n‖ ≤ ArithmeticFunction.vonMangoldt n) →
    ∀ u T : ℝ, 2 ≤ u → 2 ≤ T →
      ‖(∑ n ∈ Finset.Icc 1 ⌊u⌋₊, a n) - perronInt a u (1 + 1 / Real.log u) T‖ ≤
        C * (u * Real.log u ^ 2 / T + Real.log u) := by
  refine ⟨904 * Real.exp 1, by positivity, fun a ha u T hu hT => ?_⟩
  set L := Real.log u with hLdef
  set c := 1 + 1 / L with hcdef
  set E := Real.exp 1 with hEdef
  have hu0 : 0 < u := by linarith
  have hE : 0 < E := Real.exp_pos 1
  have hL2 : Real.log 2 ≤ L := Real.log_le_log (by norm_num) hu
  have hlog2 : 1 / 2 < Real.log 2 := by have := Real.log_two_gt_d9; linarith
  have hL0 : 0 < L := by linarith
  have hc1 : 1 < c := by rw [hcdef]; have : 0 < 1 / L := by positivity
                         linarith
  have hT0 : 0 < T := by linarith
  set k := ⌊u⌋₊ with hkdef
  set M := ⌊2 * u⌋₊ + 1 with hMdef
  -- the sum as a sum over all `n`
  set G : ℕ → ℂ := fun n => if n = 0 then 0 else a n * ind (u / n) with hG
  have hGs : HasSum G (∑ n ∈ Finset.Icc 1 k, a n) := by
    have hzero : ∀ n ∉ Finset.Icc 1 k, G n = 0 := by
      intro n hn
      simp only [Finset.mem_Icc, not_and_or, not_le] at hn
      simp only [hG]
      rcases hn with h | h
      · rw [if_pos (by omega)]
      · have hn0 : (0 : ℝ) < n := by have : 0 < n := by omega
                                     exact_mod_cast this
        have hun : u < n := by
          have := Nat.lt_of_floor_lt h; exact this
        rw [if_neg (by omega), ind, if_neg, mul_zero]
        rw [not_le, div_lt_one hn0]; exact hun
    have hsum : ∑ n ∈ Finset.Icc 1 k, G n = ∑ n ∈ Finset.Icc 1 k, a n := by
      refine Finset.sum_congr rfl fun n hn => ?_
      obtain ⟨h1, h2⟩ := Finset.mem_Icc.mp hn
      have hn0 : (0 : ℝ) < n := by exact_mod_cast h1
      have hnu : (n : ℝ) ≤ u := (Nat.le_floor_iff hu0.le).mp h2
      simp only [hG, if_neg (by omega : n ≠ 0), ind]
      rw [if_pos (by rw [le_div_iff₀ hn0]; linarith), mul_one]
    rw [← hsum]; exact hasSum_sum_of_ne_finset_zero hzero
  have hF := hasSum_perronInt a ha hu0 hc1 T
  -- the bound
  set g : ℕ → ℝ := fun n => ArithmeticFunction.vonMangoldt n * bnd (u / n) c T with hg
  have hg0 : ∀ n, 0 ≤ g n := by
    intro n
    rcases n.eq_zero_or_pos with rfl | hn
    · simp [hg]
    · have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
      exact mul_nonneg ArithmeticFunction.vonMangoldt_nonneg (bnd_nonneg (div_pos hu0 hn0) c hT0)
  set K := E * u / (T * Real.log 2) with hK
  have hK0 : 0 ≤ K := by rw [hK]; positivity
  have htail : ∀ j : ℕ, g (j + M) ≤
      K * (ArithmeticFunction.vonMangoldt (j + M) * (((j + M : ℕ) : ℝ) ^ c)⁻¹) := by
    intro j
    have h2u : 2 * u < ((j + M : ℕ) : ℝ) := by
      have := Nat.lt_floor_add_one (2 * u)
      push_cast; rw [hMdef]; push_cast; linarith [(Nat.cast_nonneg j : (0 : ℝ) ≤ j)]
    have hb := bnd_far_le hu hT h2u
    simp only [hg]
    calc ArithmeticFunction.vonMangoldt (j + M) * bnd (u / ((j + M : ℕ) : ℝ)) c T
        ≤ ArithmeticFunction.vonMangoldt (j + M) * (K * (((j + M : ℕ) : ℝ) ^ c)⁻¹) :=
          mul_le_mul_of_nonneg_left hb ArithmeticFunction.vonMangoldt_nonneg
      _ = _ := by ring
  obtain ⟨hsD, hD⟩ := vonMangoldt_dirichlet_le hu
  have hsum_tail : Summable fun j : ℕ =>
      K * (ArithmeticFunction.vonMangoldt (j + M) * (((j + M : ℕ) : ℝ) ^ c)⁻¹) :=
    ((summable_nat_add_iff M).mpr hsD).mul_left K
  have hgs : Summable g :=
    (summable_nat_add_iff M).mp (Summable.of_nonneg_of_le (fun j => hg0 _) htail hsum_tail)
  have hbound : ∀ n, ‖(G - fun n : ℕ => if n = 0 then (0 : ℂ) else a n * pI (u / n) c T) n‖ ≤ g n := by
    intro n
    rcases n.eq_zero_or_pos with rfl | hn
    · simp [hG, hg]
    · have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
      simp only [Pi.sub_apply, hG, if_neg hn.ne', hg]
      rw [← mul_sub, norm_mul, norm_sub_rev]
      exact mul_le_mul (ha n) (perron_term_le (div_pos hu0 hn0) (by linarith) hT0) (norm_nonneg _)
        ArithmeticFunction.vonMangoldt_nonneg
  have herr := (hGs.sub hF).norm_le_of_bounded hgs.hasSum hbound
  rw [← hgs.sum_add_tsum_nat_add M] at herr
  -- the tail
  have htl : ∑' j : ℕ, g (j + M) ≤ 20 * E * (u * L ^ 2 / T) := by
    have h1 : ∑' j : ℕ, g (j + M) ≤
        ∑' j : ℕ, K * (ArithmeticFunction.vonMangoldt (j + M) * (((j + M : ℕ) : ℝ) ^ c)⁻¹) :=
      ((summable_nat_add_iff M).mpr hgs).tsum_le_tsum htail hsum_tail
    rw [tsum_mul_left] at h1
    have h2 : ∑' j : ℕ, ArithmeticFunction.vonMangoldt (j + M) * (((j + M : ℕ) : ℝ) ^ c)⁻¹ ≤
        10 * L ^ 2 := by
      refine le_trans ?_ hD
      rw [← hsD.sum_add_tsum_nat_add M]
      have : 0 ≤ ∑ i ∈ Finset.range M, ArithmeticFunction.vonMangoldt i * ((i : ℝ) ^ c)⁻¹ :=
        Finset.sum_nonneg fun i _ => by
          have := ArithmeticFunction.vonMangoldt_nonneg (n := i); positivity
      linarith
    have h3 : K * (10 * L ^ 2) ≤ 20 * E * (u * L ^ 2 / T) := by
      rw [hK, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
      have : 0 ≤ E * u * L ^ 2 := by positivity
      field_simp
      nlinarith
    calc _ ≤ K * (10 * L ^ 2) := h1.trans (mul_le_mul_of_nonneg_left h2 hK0)
      _ ≤ _ := h3
  have hfin := finite_part_le hu hT0
  have hsplit : (∑ n ∈ Finset.range M, g n) ≤
      24 * E * L + 864 * E * (u * L ^ 2 / T) := hfin
  have hx : 0 ≤ u * L ^ 2 / T := by positivity
  calc ‖(∑ n ∈ Finset.Icc 1 k, a n) - perronInt a u c T‖
      ≤ (∑ n ∈ Finset.range M, g n) + ∑' j : ℕ, g (j + M) := herr
    _ ≤ 24 * E * L + 864 * E * (u * L ^ 2 / T) + 20 * E * (u * L ^ 2 / T) := by linarith
    _ ≤ 904 * E * (u * L ^ 2 / T + L) := by nlinarith

end RH.DeepLine
