import Vendor.Whole.Dec25.InputJoins.DedekindFEWeil

/-!
# The Weil form of `ζ_K` is the tree's at `K = ℚ` and `K = ℚ(i)`

`RH.InputJoins.DedekindFE.weilFormField K` (`DedekindFEWeil.lean`) is written for a general number field. Its value at the
two fields where the tree already had a Weil form of `ζ_K`:
* `weilFormField_rat`: at `ℚ` it is the thesis's `RH.Thesis.weilForm` (every level, every function `g`);
* `weilFormField_gaussian`: at `ℚ(i) = CyclotomicField 4 ℚ` it is `RH.Plans.DedekindGaussian.weilFormK = weilForm +
  weilFormChi`, on windows.
So `weil_nonneg_field` contains the thesis's stability (`stability_rat`) and `RH.FieldWeilLevels.pfLevelK` (`pfLevelK'`).

Used by name: `RH.OpenAIERH.dedekindZeta_rat`, `RH.ShtukaRH.dedekindZeta_eq_gaussLFun`,
`RH.CyclotomicStitch.FE.discr_four`, `nrRealPlaces_four`, `nrComplexPlaces_four`, `RH.FieldWeilLevels.chiC_re`, `chiC_real`,
Mathlib's `LSeries.eq_of_LSeries_eventually_eq` (uniqueness of Dirichlet coefficients).
New: `vonMangoldtK_eq_of_LSeries`, `vonMangoldtK_rat` (`Λ_ℚ = Λ`), `vonMangoldtK_gaussian`
(`Λ_{ℚ(i)}(n) = Λ(n) (1 + χ₋₄(n))`) and the two comparisons.
-/

set_option autoImplicit false

noncomputable section

namespace RH.InputJoins.DedekindFE

open NumberField NumberField.InfinitePlace Complex
open RH.Thesis RH.FieldWeilLevels.ExplicitFormulaWindows
open RH.Plans.DedekindGaussian (chiC chi4 weilFormK weilFormChi archKernelChi primeCombChi PFLevelK)
open scoped ArithmeticFunction LSeries.notation

/-- A sequence whose Dirichlet series is `−ζ_K′/ζ_K` on `Re s > 1` is `Λ_K`. -/
theorem vonMangoldtK_eq_of_LSeries (K : Type) [Field K] [NumberField K] (c : ℕ → ℂ)
    (hsum : LSeriesSummable c 2)
    (h : ∀ s : ℂ, 1 < s.re → LSeries c s = -deriv (dedekindZeta K) s / dedekindZeta K s) {n : ℕ} (hn : n ≠ 0) :
    ((RH.NFIdeals.vonMangoldtK K n : ℝ) : ℂ) = c n := by
  rw [vonMangoldtK_eq_port]
  refine LSeries.eq_of_LSeries_eventually_eq (f := fun n => ((v648205.v481545.w253713 K n : ℝ) : ℂ)) (g := c)
    ((v648205.v481545.w661222 (K := K) (s := 2) (by norm_num)).abscissaOfAbsConv_le.trans_lt (EReal.coe_lt_top _))
    (hsum.abscissaOfAbsConv_le.trans_lt (EReal.coe_lt_top _)) ?_ hn
  filter_upwards [Filter.eventually_gt_atTop (1:ℝ)] with x hx
  have hx' : 1 < (x : ℂ).re := by simpa using hx
  rw [h _ hx', v648205.v481545.w870563 (K := K) hx']

theorem deriv_congr_right {f g : ℂ → ℂ} (h : ∀ s : ℂ, 1 < s.re → f s = g s) {s : ℂ} (hs : 1 < s.re) :
    f =ᶠ[nhds s] g := by
  filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).mem_nhds hs] with z hz
  exact h z hz

/-! ## `K = ℚ` -/

/-- `Λ_ℚ = Λ`. -/
theorem vonMangoldtK_rat {n : ℕ} (hn : n ≠ 0) : RH.NFIdeals.vonMangoldtK ℚ n = Λ n := by
  have h := vonMangoldtK_eq_of_LSeries ℚ (fun n => ((Λ n : ℝ) : ℂ))
    (ArithmeticFunction.LSeriesSummable_vonMangoldt (by norm_num)) (fun s hs => by
      rw [ArithmeticFunction.LSeries_vonMangoldt_eq_deriv_riemannZeta_div hs, RH.OpenAIERH.dedekindZeta_rat s hs,
        (deriv_congr_right RH.OpenAIERH.dedekindZeta_rat hs).deriv_eq]) hn
  exact_mod_cast h

/-- **At `ℚ` the Weil form of `ζ_K` is the thesis's Weil form.** -/
theorem weilFormField_rat (x : ℝ) (g : ℝ → ℝ) : weilFormField ℚ x g = weilForm x g := by
  have hr := card_add_two_mul_card_eq_rank ℚ
  rw [Module.finrank_self] at hr
  have h1 : nrRealPlaces ℚ = 1 := by omega
  have h2 : nrComplexPlaces ℚ = 0 := by omega
  unfold weilFormField weilForm primeComb
  rw [h1, h2, NumberField.discr_rat]
  have hcomb : ∀ n ∈ Finset.Icc 1 ⌊x⌋₊,
      RH.NFIdeals.vonMangoldtK ℚ n / Real.sqrt (n : ℝ) * autocorr g (Real.log (n : ℝ))
        = Λ n / Real.sqrt (n : ℝ) * autocorr g (Real.log (n : ℝ)) := fun n hn => by
    rw [vonMangoldtK_rat (by have := (Finset.mem_Icc.1 hn).1; omega)]
  rw [Finset.sum_congr rfl hcomb]
  simp

/-- The thesis's `StabilityHypothesis` is `weil_nonneg_field` at `K = ℚ`. -/
theorem stability_rat : StabilityHypothesis := fun x hx g hg => by
  rw [← weilFormField_rat]
  exact weil_nonneg_field ℚ x hx g hg

/-! ## `K = ℚ(i)` -/

/-- `Λ_{ℚ(i)}(n) = Λ(n) + Λ(n) χ₋₄(n)`. -/
theorem vonMangoldtK_gaussian {n : ℕ} (hn : n ≠ 0) :
    RH.NFIdeals.vonMangoldtK (CyclotomicField 4 ℚ) n = Λ n + Λ n * chi4 n := by
  have key : ∀ s : ℂ, 1 < s.re → dedekindZeta (CyclotomicField 4 ℚ) s = riemannZeta s * LSeries ↗chiC s := by
    intro s hs
    rw [RH.ShtukaRH.dedekindZeta_eq_gaussLFun hs, DirichletCharacter.LFunction_eq_LSeries chiC hs]
  have hs1 := fun {s : ℂ} (hs : 1 < s.re) => ArithmeticFunction.LSeriesSummable_vonMangoldt hs
  have hs2 := fun {s : ℂ} (hs : 1 < s.re) => DirichletCharacter.LSeriesSummable_twist_vonMangoldt chiC hs
  have h := vonMangoldtK_eq_of_LSeries (CyclotomicField 4 ℚ) ((fun n => ((Λ n : ℝ) : ℂ)) + (↗chiC * ↗Λ))
    ((hs1 (by norm_num)).add (hs2 (by norm_num))) (fun s hs => by
      have hζ : riemannZeta s ≠ 0 := riemannZeta_ne_zero_of_one_lt_re hs
      have hL := DirichletCharacter.LSeries_ne_zero_of_one_lt_re chiC hs
      have hs' : s ≠ 1 := by rintro rfl; simp at hs
      have hLd : DifferentiableAt ℂ (LSeries ↗chiC) s :=
        (DirichletCharacter.differentiableAt_LFunction chiC s (Or.inl hs')).congr_of_eventuallyEq
          (deriv_congr_right (fun z hz => (DirichletCharacter.LFunction_eq_LSeries chiC hz).symm) hs)
      rw [LSeries_add (hs1 hs) (hs2 hs), ArithmeticFunction.LSeries_vonMangoldt_eq_deriv_riemannZeta_div hs,
        DirichletCharacter.LSeries_twist_vonMangoldt_eq chiC hs, (deriv_congr_right key hs).deriv_eq, key s hs,
        show deriv (fun z => riemannZeta z * LSeries ↗chiC z) s = _ from
          deriv_fun_mul (differentiableAt_riemannZeta hs') hLd]
      field_simp
      ring) hn
  have h3 : ((chi4 n : ℝ) : ℂ) = chiC (n : ZMod 4) := by
    rw [← RH.FieldWeilLevels.chiC_re, RH.FieldWeilLevels.chiC_real]
  have h4 : ((RH.NFIdeals.vonMangoldtK (CyclotomicField 4 ℚ) n : ℝ) : ℂ) = ((Λ n + Λ n * chi4 n : ℝ) : ℂ) := by
    rw [h]
    simp only [Pi.add_apply, Pi.mul_apply]
    rw [← h3]
    push_cast
    ring
  exact_mod_cast h4

/-- **At `ℚ(i)` the Weil form of `ζ_K` is the record's `weilFormK = weilForm + weilFormChi`**, on windows. -/
theorem weilFormField_gaussian (x : ℝ) (hx : 1 < x) (g : ℝ → ℝ) (hg : IsWindow x g) :
    weilFormField (CyclotomicField 4 ℚ) x g = weilFormK x g := by
  have i1 : MeasureTheory.IntegrableOn (fun τ : ℝ => cosTransform g τ ^ 2 * archKernel τ) (Set.Ioi 0) := by
    refine ((Formula.arch_integrable le_rfl 0 x hx g hg).congr (Filter.Eventually.of_forall fun τ => ?_)).integrableOn
    simp only
    rw [← Formula.archKernel_eq]
    ring
  have i2 : MeasureTheory.IntegrableOn (fun τ : ℝ => cosTransform g τ ^ 2 * archKernelChi τ) (Set.Ioi 0) := by
    refine ((Formula.arch_integrable zero_le_one (Real.log 4 / 2) x hx g hg).congr
      (Filter.Eventually.of_forall fun τ => ?_)).integrableOn
    have h := RH.FieldWeilLevels.two_re_archFun 1 (Real.log 4 / 2) zero_le_one τ
    have h' := RH.FieldWeilLevels.two_re_archFun 1 0 zero_le_one τ
    rw [← Formula.archOdd_eq] at h'
    simp only
    unfold archKernelChi
    rw [h, h']
    ring
  have hint : (∫ τ in Set.Ioi (0:ℝ), cosTransform g τ ^ 2
        * (Real.log 4 + ((0:ℕ) + (1:ℕ)) * archKernel τ + (1:ℕ) * RH.LPMargin.archOdd τ))
      = (∫ τ in Set.Ioi (0:ℝ), cosTransform g τ ^ 2 * archKernel τ)
        + ∫ τ in Set.Ioi (0:ℝ), cosTransform g τ ^ 2 * archKernelChi τ := by
    rw [← MeasureTheory.integral_add i1 i2]
    refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun τ => ?_)
    simp only [archKernelChi]
    push_cast
    ring
  have hcomb : ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, RH.NFIdeals.vonMangoldtK (CyclotomicField 4 ℚ) n / Real.sqrt (n : ℝ)
        * autocorr g (Real.log (n : ℝ)) = primeComb x g + primeCombChi x g := by
    unfold primeComb primeCombChi
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun n hn => ?_
    rw [vonMangoldtK_gaussian (by have := (Finset.mem_Icc.1 hn).1; omega)]
    ring
  unfold weilFormField weilFormK weilForm weilFormChi
  rw [RH.CyclotomicStitch.FE.discr_four, RH.CyclotomicStitch.FE.nrRealPlaces_four,
    RH.CyclotomicStitch.FE.nrComplexPlaces_four, hint, hcomb]
  ring

/-- `RH.FieldWeilLevels.pfLevelK` is `weil_nonneg_field` at `K = ℚ(i)`. -/
theorem pfLevelK' (x : ℝ) (hx : 1 < x) : PFLevelK x := fun g hg _ => by
  rw [← weilFormField_gaussian x hx g hg]
  exact weil_nonneg_field _ x hx g hg

end RH.InputJoins.DedekindFE

#print axioms RH.InputJoins.DedekindFE.weilFormField_rat
#print axioms RH.InputJoins.DedekindFE.stability_rat
#print axioms RH.InputJoins.DedekindFE.vonMangoldtK_gaussian
#print axioms RH.InputJoins.DedekindFE.weilFormField_gaussian
#print axioms RH.InputJoins.DedekindFE.pfLevelK'
