import Vendor.Whole.Dec25.ZetaDirac.XiDecay
import Vendor.Whole.Dec25.ZetaDirac.SimpleZeros
import Vendor.Whole.Dec24.MetricCodes.SpherePackingRest
import Vendor.P2M.Theorems.Thm_Zeta23_StirlingVert_re_digamma_stirling

/-!
# The weights of the Hilbert–Pólya metric, exactly: an explicit archimedean factor times `|ζ′(ρ)|` (2026-12-26)

Tom: "Make weights exact", "Size Γℝ on the critical line; leaves only |ζ′(ρ)| in the metric".

* **`krein_weight_eq`**: at a real zero `γ`, `|[Y_γ, Y_γ]_J| = |Ξ′(γ)| = (γ² + ¼)/2 · |Γℝ(½ + iγ)| · |ζ′(½ + iγ)|`, exactly
  (`SimpleZeros.deriv_xiLine_zOf`, with `ρ(ρ - 1) = -(γ² + ¼)` on the line).
* **`norm_Gammaℝ_mul`**: `|Γℝ(½ + iγ)| · |Γℝ(3/2 + iγ)| = √2/√cosh(πγ)`, exactly: Mathlib's `Γℝ(s)Γℝ(s + 1) = Γℂ(s)` and
  the tree's `|Γ(½ + ix)|² = π/cosh(πx)` (`norm_gamma_half_add_imaginary_sq`).
* `logratio`: `log|Γ(¾ + it)| - log|Γ(¼ + it)| = ½ log|t| + O(1/t²)`, by the mean value theorem in the real direction and
  Zeta23's Stirling for the digamma function on vertical lines (`Zeta23.StirlingVert.re_digamma_stirling`).
* **`log_norm_Gammaℝ_sq`**: for `|γ| ≥ 1`, `|Γℝ(½ + iγ)|² = √(2π)/√(cosh(πγ) · |γ|/2) · e^{θ}` with `|θ| ≤ 12/γ²`.
* **`hpForm_span_arith`**: on a finite span of real zeros, the Hilbert–Pólya metric is `∑ |a_γ|² A(γ) |ζ′(ρ_γ)|` with
  `A(γ) = (γ² + ¼)/2 · |Γℝ(½ + iγ)|`; rescaling each eigenfunction by `A(γ)^{-1/2}` (`hpForm_span_zeta`) leaves
  `∑ |b_γ|² |ζ′(ρ_γ)|`: only the arithmetic factor.

**What it teaches.** The Hilbert–Pólya metric for Laugesen's operator factors as archimedean times arithmetic. The
archimedean factor is now explicit, `A(γ) ≈ (γ²/2)(2π)^{1/4}(cosh(πγ) |γ|/2)^{-1/4}`, so `A(γ) ≈ |γ|^{7/4} e^{-π|γ|/4}`
up to a constant: the rate `π/4` of `XiDecay` is attained by this factor. Divide it out and what is left of the metric is
`|ζ′(ρ)|` at each zero, nothing else. So the Hilbert–Pólya space of Laugesen's operator, normalised at the archimedean
place, is `ℓ²` over the zeros with weight `|ζ′(ρ)|`: whether those weights stay away from zero, and how they are
distributed (the Gonek–Hejhal moments `∑ |ζ′(ρ)|^{2k}`), is the arithmetic content of Hilbert–Pólya for this operator.
-/

namespace RH.ZetaDirac

open Complex MeasureTheory Filter Topology Set
open RH.Thesis.Polya

noncomputable section

/-! ### The exact factorisation -/

theorem zOf_line (γ : ℝ) : RH.Plans.FillDeBruijn.zOf (1 / 2 + γ * I) = γ := by
  unfold RH.Plans.FillDeBruijn.zOf
  linear_combination (-(γ : ℂ)) * I_mul_I

theorem nontrivial_of_xiLine {γ : ℝ} (h : xiLine γ = 0) : Zeta23.IsNontrivialZero (1 / 2 + γ * I) :=
  (RH.Thesis.Xi.xi_zero_iff _).mp h

/-- **`|Ξ′(γ)| = (γ² + ¼)/2 · |Γℝ(½ + iγ)| · |ζ′(½ + iγ)|`** at a real zero. -/
theorem norm_deriv_xiLine_eq {γ : ℝ} (h : xiLine γ = 0) :
    ‖deriv xiLine γ‖ =
      (γ ^ 2 + 1 / 4) / 2 * ‖Gammaℝ (1 / 2 + γ * I)‖ * ‖deriv riemannZeta (1 / 2 + γ * I)‖ := by
  have hd := deriv_xiLine_zOf (nontrivial_of_xiLine h)
  rw [zOf_line] at hd
  rw [hd, norm_mul, norm_mul, norm_mul, norm_I, mul_one]
  have e : (1 / 2 + (γ : ℂ) * I) * (1 / 2 + γ * I - 1) / 2 = ((-(γ ^ 2 + 1 / 4) / 2 : ℝ) : ℂ) := by
    push_cast
    linear_combination ((γ : ℂ) ^ 2 / 2) * I_mul_I
  rw [e, Complex.norm_real, Real.norm_eq_abs, abs_of_nonpos (by nlinarith [sq_nonneg γ])]
  ring

/-- **The weight of the Hilbert–Pólya metric, exactly.** -/
theorem krein_weight_eq {γ : ℝ} (h : xiLine γ = 0) :
    |(krein γ).re| = (γ ^ 2 + 1 / 4) / 2 * ‖Gammaℝ (1 / 2 + γ * I)‖ * ‖deriv riemannZeta (1 / 2 + γ * I)‖ := by
  rw [krein_re h, abs_neg, ← norm_deriv_xiLine_eq h]
  have hn : ‖deriv xiLine γ‖ = |(deriv xiLine γ).re| := by
    rw [deriv_xiLine_ofReal γ]; simp
  exact hn.symm

/-! ### `Γℝ` on the critical line -/

theorem norm_Gammaℝ_eq (s : ℂ) : ‖Gammaℝ s‖ = Real.pi ^ (-s.re / 2) * ‖Gamma (s / 2)‖ := by
  rw [Gammaℝ_def, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos Real.pi_pos]
  congr 2
  simp [Complex.neg_re]

/-- **`|Γℝ(½ + iγ)| · |Γℝ(3/2 + iγ)| = √2/√cosh(πγ)`**, exactly. -/
theorem norm_Gammaℝ_mul (γ : ℝ) :
    ‖Gammaℝ (1 / 2 + γ * I)‖ * ‖Gammaℝ (3 / 2 + γ * I)‖ = Real.sqrt 2 / Real.sqrt (Real.cosh (Real.pi * γ)) := by
  have h := Gammaℝ_mul_Gammaℝ_add_one (1 / 2 + γ * I)
  rw [show (1 / 2 + (γ : ℂ) * I) + 1 = 3 / 2 + γ * I by ring, Gammaℂ_def] at h
  rw [← norm_mul, h, norm_mul, norm_mul]
  have h1 : ‖(2 * (Real.pi : ℂ)) ^ (-(1 / 2 + (γ : ℂ) * I))‖ = (2 * Real.pi) ^ (-(1 / 2 : ℝ)) := by
    rw [show (2 * (Real.pi : ℂ)) = ((2 * Real.pi : ℝ) : ℂ) by push_cast; rfl,
      Complex.norm_cpow_eq_rpow_re_of_pos (by positivity)]
    congr 1; simp
  have h2 : ‖Gamma (1 / 2 + (γ : ℂ) * I)‖ = Real.sqrt (Real.pi / Real.cosh (Real.pi * γ)) := by
    have := CohnElkies.norm_gamma_half_add_imaginary_sq γ
    rw [show (1 / 2 : ℂ) + I * γ = 1 / 2 + γ * I by ring] at this
    rw [← this, Real.sqrt_sq (norm_nonneg _)]
  rw [h1, h2, show ‖(2 : ℂ)‖ = 2 by simp]
  have hc : 0 < Real.cosh (Real.pi * γ) := Real.cosh_pos _
  have h22 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  have hpi : 0 < Real.sqrt Real.pi := Real.sqrt_pos.mpr Real.pi_pos
  have hs2 : 0 < Real.sqrt 2 := by positivity
  have hsc : 0 < Real.sqrt (Real.cosh (Real.pi * γ)) := Real.sqrt_pos.mpr hc
  rw [Real.rpow_neg (by positivity), ← Real.sqrt_eq_rpow, Real.sqrt_mul (by norm_num), Real.sqrt_div Real.pi_pos.le]
  field_simp
  linear_combination -h22

/-! ### The ratio `|Γ(¾ + it)|/|Γ(¼ + it)|` from Stirling -/

/-- `log |Γ(a + it)|`, as `½ log |Γ|²`. -/
def lg (t a : ℝ) : ℝ := Real.log (‖Gamma ((a : ℂ) + I * t)‖ ^ 2) / 2

theorem hasDerivAt_lg (t : ℝ) {a : ℝ} (ha : 0 < a) : HasDerivAt (lg t) (Complex.digamma ((a : ℂ) + I * t)).re a := by
  set s : ℂ := (a : ℂ) + I * t with hs
  have hsre : 0 < s.re := by simp [hs, ha]
  have hΓ : Gamma s ≠ 0 := Gamma_ne_zero_of_re_pos hsre
  have hd : DifferentiableAt ℂ Gamma s := by
    refine differentiableAt_Gamma s fun m hm => ?_
    have := congrArg Complex.re hm
    simp [hs] at this
    linarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)]
  have hg : HasDerivAt (fun x : ℝ => Gamma ((x : ℂ) + I * t)) (deriv Gamma s) a := by
    have h1 : HasDerivAt (fun z : ℂ => Gamma (z + I * t)) (deriv Gamma s) (a : ℂ) :=
      HasDerivAt.comp_add_const (a : ℂ) (I * t) hd.hasDerivAt
    exact h1.comp_ofReal
  have hn : ‖Gamma s‖ ≠ 0 := norm_ne_zero_iff.mpr hΓ
  have hpos : 0 < ‖Gamma s‖ ^ 2 := pow_pos (norm_pos_iff.mpr hΓ) 2
  have hl := (hg.norm_sq.log hpos.ne').div_const 2
  unfold lg
  refine hl.congr_deriv ?_
  rw [← hs, Complex.digamma_def, logDeriv_apply, Complex.inner, Complex.div_re, Complex.normSq_eq_norm_sq]
  simp only [Complex.mul_re, Complex.conj_re, Complex.conj_im]
  field_simp
  ring

theorem continuousOn_lg (t : ℝ) : ContinuousOn (lg t) (Icc (1 / 4) (3 / 4)) := fun a ha =>
  (hasDerivAt_lg t (by linarith [ha.1])).continuousAt.continuousWithinAt

/-- **`log|Γ(¾ + it)| - log|Γ(¼ + it)| = ¼ log t² + O(1/t²)`** for `|t| ≥ ½`. -/
theorem logratio {t : ℝ} (ht : 1 / 2 ≤ |t|) : |lg t (3 / 4) - lg t (1 / 4) - Real.log (t ^ 2) / 4| ≤ 3 / t ^ 2 := by
  obtain ⟨c, hc, hcd⟩ := exists_hasDerivAt_eq_slope (lg t) (fun a => (Complex.digamma ((a : ℂ) + I * t)).re)
    (by norm_num : (1 / 4 : ℝ) < 3 / 4) (continuousOn_lg t) (fun a ha => hasDerivAt_lg t (by linarith [ha.1]))
  have hc0 : 0 < c := by linarith [hc.1]
  have hc1 : c ≤ 1 := by linarith [hc.2]
  have hst := Zeta23.StirlingVert.re_digamma_stirling hc0 hc1 ht
  have ht2 : 0 < t ^ 2 := by rw [← sq_abs]; nlinarith
  have hdiff : lg t (3 / 4) - lg t (1 / 4) = (Complex.digamma ((c : ℂ) + I * t)).re / 2 := by
    rw [hcd]; ring
  have hlo : Real.log (t ^ 2) ≤ Real.log (c ^ 2 + t ^ 2) :=
    Real.log_le_log ht2 (by nlinarith [sq_nonneg c])
  have hhi : Real.log (c ^ 2 + t ^ 2) ≤ Real.log (t ^ 2) + 9 / 16 / t ^ 2 := by
    have hpos : 0 < c ^ 2 + t ^ 2 := by positivity
    have hl := Real.log_le_sub_one_of_pos (show 0 < (c ^ 2 + t ^ 2) / t ^ 2 by positivity)
    rw [Real.log_div hpos.ne' ht2.ne', add_div, div_self ht2.ne'] at hl
    have hc2 : c ^ 2 ≤ 9 / 16 := by nlinarith [hc.2, hc0]
    have : c ^ 2 / t ^ 2 ≤ 9 / 16 / t ^ 2 := div_le_div_of_nonneg_right hc2 ht2.le
    linarith
  have h4 : 4 / t ^ 2 / 2 + 9 / 16 / t ^ 2 / 4 ≤ 3 / t ^ 2 := by
    rw [div_div, div_div, div_add_div _ _ (by positivity) (by positivity), div_le_div_iff₀ (by positivity) ht2]
    nlinarith
  rw [hdiff]
  rw [abs_le] at hst ⊢
  constructor
  · have : -(4 / t ^ 2 / 2) ≤ (Complex.digamma ((c : ℂ) + I * t)).re / 2 - Real.log (t ^ 2) / 4 := by linarith [hst.1]
    have : 0 ≤ 9 / 16 / t ^ 2 / 4 := by positivity
    linarith
  · have : (Complex.digamma ((c : ℂ) + I * t)).re / 2 - Real.log (t ^ 2) / 4 ≤ 4 / t ^ 2 / 2 + 9 / 16 / t ^ 2 / 4 := by
      linarith [hst.2]
    linarith

/-! ### The size of `Γℝ(½ + iγ)` -/

theorem lg_eq_log_norm (t a : ℝ) : lg t a = Real.log ‖Gamma ((a : ℂ) + I * t)‖ := by
  unfold lg; rw [Real.log_pow]; push_cast; ring

/-- **`|Γℝ(½ + iγ)|² = √(2π)/√(cosh(πγ) |γ|/2) · e^{θ}` with `|θ| ≤ 12/γ²`**, in log form, for `|γ| ≥ 1`. -/
theorem log_norm_Gammaℝ_sq {γ : ℝ} (hγ : 1 ≤ |γ|) :
    |Real.log (‖Gammaℝ (1 / 2 + γ * I)‖ ^ 2) -
        (Real.log (2 * Real.pi) / 2 - Real.log (Real.cosh (Real.pi * γ)) / 2 - Real.log ((γ / 2) ^ 2) / 4)| ≤
      12 / γ ^ 2 := by
  set t := γ / 2 with htdef
  have ht : 1 / 2 ≤ |t| := by rw [htdef, abs_div, abs_two]; linarith
  have hr := logratio ht
  have hΓ1 : Gamma ((1 / 4 : ℝ) + I * t) ≠ 0 := Gamma_ne_zero_of_re_pos (by simp)
  have hΓ3 : Gamma ((3 / 4 : ℝ) + I * t) ≠ 0 := Gamma_ne_zero_of_re_pos (by simp)
  -- `|Γℝ(½ + iγ)| = π^{-1/4} |Γ(¼ + it)|`, `|Γℝ(3/2 + iγ)| = π^{-3/4} |Γ(¾ + it)|`
  have e1 : ‖Gammaℝ (1 / 2 + γ * I)‖ = Real.pi ^ (-(1 / 4 : ℝ)) * ‖Gamma ((1 / 4 : ℝ) + I * t)‖ := by
    rw [norm_Gammaℝ_eq]; congr 2
    · simp; norm_num
    · congr 1; rw [htdef]; push_cast; ring
  have e3 : ‖Gammaℝ (3 / 2 + γ * I)‖ = Real.pi ^ (-(3 / 4 : ℝ)) * ‖Gamma ((3 / 4 : ℝ) + I * t)‖ := by
    rw [norm_Gammaℝ_eq]; congr 2
    · simp; norm_num
    · congr 1; rw [htdef]; push_cast; ring
  have hprod := norm_Gammaℝ_mul γ
  have hc : 0 < Real.cosh (Real.pi * γ) := Real.cosh_pos _
  have hn1 : 0 < ‖Gamma ((1 / 4 : ℝ) + I * t)‖ := norm_pos_iff.mpr hΓ1
  have hn3 : 0 < ‖Gamma ((3 / 4 : ℝ) + I * t)‖ := norm_pos_iff.mpr hΓ3
  have hp1 : 0 < Real.pi ^ (-(1 / 4 : ℝ)) := by positivity
  have hp3 : 0 < Real.pi ^ (-(3 / 4 : ℝ)) := by positivity
  -- take logs of the product
  have hlogprod : Real.log ‖Gammaℝ (1 / 2 + γ * I)‖ + Real.log ‖Gammaℝ (3 / 2 + γ * I)‖ =
      Real.log 2 / 2 - Real.log (Real.cosh (Real.pi * γ)) / 2 := by
    rw [← Real.log_mul (by rw [e1]; positivity) (by rw [e3]; positivity), hprod,
      Real.log_div (by positivity) (Real.sqrt_pos.mpr hc).ne', Real.log_sqrt (by norm_num), Real.log_sqrt hc.le]
  have hl1 : Real.log ‖Gammaℝ (1 / 2 + γ * I)‖ = -(1 / 4) * Real.log Real.pi + lg t (1 / 4) := by
    rw [e1, Real.log_mul hp1.ne' hn1.ne', Real.log_rpow Real.pi_pos, lg_eq_log_norm]
  have hl3 : Real.log ‖Gammaℝ (3 / 2 + γ * I)‖ = -(3 / 4) * Real.log Real.pi + lg t (3 / 4) := by
    rw [e3, Real.log_mul hp3.ne' hn3.ne', Real.log_rpow Real.pi_pos, lg_eq_log_norm]
  have hsq : Real.log (‖Gammaℝ (1 / 2 + γ * I)‖ ^ 2) = 2 * Real.log ‖Gammaℝ (1 / 2 + γ * I)‖ := by
    rw [Real.log_pow]; push_cast; ring
  have h2pi : Real.log (2 * Real.pi) = Real.log 2 + Real.log Real.pi := Real.log_mul (by norm_num) Real.pi_pos.ne'
  have ht2 : 3 / t ^ 2 = 12 / γ ^ 2 := by rw [htdef]; field_simp; ring
  rw [hsq, h2pi, ← ht2]
  rw [abs_le] at hr ⊢
  constructor <;> linarith [hr.1, hr.2]

/-! ### Only `|ζ′(ρ)|` is left -/

/-- The archimedean factor of the weight, `A(γ) = (γ² + ¼)/2 · |Γℝ(½ + iγ)|`. -/
def archA (γ : ℝ) : ℝ := (γ ^ 2 + 1 / 4) / 2 * ‖Gammaℝ (1 / 2 + γ * I)‖

theorem archA_pos (γ : ℝ) : 0 < archA γ := by
  unfold archA
  have : Gammaℝ (1 / 2 + γ * I) ≠ 0 := Gammaℝ_ne_zero_of_re_pos (by simp)
  have : 0 < ‖Gammaℝ (1 / 2 + γ * I)‖ := norm_pos_iff.mpr this
  positivity

/-- **The Hilbert–Pólya metric on a finite span of real zeros is `∑ |a_γ|² A(γ) |ζ′(ρ_γ)|`.** -/
theorem hpForm_span_arith (S : Finset ℝ) (hS : ∀ γ ∈ S, xiLine γ = 0) (a : ℝ → ℂ) :
    kreinForm (spanU S fun γ => kreinSign γ * a γ) (spanV S fun γ => kreinSign γ * a γ) (spanU S a) (spanV S a) =
      ∑ γ ∈ S, ((‖a γ‖ ^ 2 * archA γ * ‖deriv riemannZeta (1 / 2 + γ * I)‖ : ℝ) : ℂ) := by
  rw [hpForm_span S hS]
  refine Finset.sum_congr rfl fun γ hγ => ?_
  rw [krein_weight_eq (hS γ hγ)]
  unfold archA
  push_cast; ring

/-- **Normalised at the archimedean place, only `|ζ′(ρ)|` is left**: with `a_γ = A(γ)^{-1/2} b_γ`, the metric is
`∑ |b_γ|² |ζ′(ρ_γ)|`. -/
theorem hpForm_span_zeta (S : Finset ℝ) (hS : ∀ γ ∈ S, xiLine γ = 0) (b : ℝ → ℂ) :
    kreinForm (spanU S fun γ => kreinSign γ * (b γ / (Real.sqrt (archA γ) : ℂ)))
        (spanV S fun γ => kreinSign γ * (b γ / (Real.sqrt (archA γ) : ℂ)))
        (spanU S fun γ => b γ / (Real.sqrt (archA γ) : ℂ)) (spanV S fun γ => b γ / (Real.sqrt (archA γ) : ℂ)) =
      ∑ γ ∈ S, ((‖b γ‖ ^ 2 * ‖deriv riemannZeta (1 / 2 + γ * I)‖ : ℝ) : ℂ) := by
  rw [hpForm_span_arith S hS]
  refine Finset.sum_congr rfl fun γ _ => ?_
  have hA := archA_pos γ
  have hsA : 0 < Real.sqrt (archA γ) := Real.sqrt_pos.mpr hA
  congr 1
  rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hsA, div_pow, Real.sq_sqrt hA.le]
  field_simp

end

end RH.ZetaDirac
