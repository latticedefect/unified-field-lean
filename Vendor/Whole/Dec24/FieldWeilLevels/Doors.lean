import Vendor.Whole.Dec24.FieldWeilLevels.Levels
import Vendor.Whole.Nov16.QiCriterion
import Vendor.Whole.Nov16.ECriterion
import Vendor.Nov12.ChiZeroFamily

/-!
# The field level-chain doors at every level, and `ExplicitFormulaChi`

The record's three field doors take `PFLevelK`, `PFLevelE`, `PFLevelG` at every level `x > 1` as their open input:
`RH.QiCriterion.riemannHypothesis_of_pfLevelK` and `dedekindGaussian_ne_zero_of_pfLevelK` (`ℚ(i)`),
`RH.EisCriterion.riemannHypothesis_of_pfLevelE` and `leta0_ne_zero_of_pfLevelE` (`ℚ(√−3)`, the photon sector),
`RH.Bootstrap.GoldenChain.riemannHypothesis_of_pfLevelG_levels` and `goldenRH_of_pfLevelG` (`ℚ(√5)`). Here they are
applied to `pfLevelK`, `pfLevelE`, `pfLevelG`. The `ℚ(i)` route's earlier hypothesis `RH.WCK.ExplicitFormulaChi` (the
explicit formula of `L(s, χ₋₄)` on windows over the zeros of `Λ(s, χ₋₄)` counted by `analyticOrderNatAt`) is a theorem
(`explicitFormulaChi`), so `RH.WCK.chiZeroFamily_of_explicitFormulaChi` gives the zero family of `weilFormChi`.
-/

set_option autoImplicit false

noncomputable section

namespace RH.FieldWeilLevels

open RH.Thesis RH.FieldWeilLevels.Xi RH.FieldWeilLevels.Formula RH.FieldWeilLevels.LChi
open RH.FieldWeilLevels.ExplicitFormulaWindows

/-! ## The doors -/

/-- `ℚ(i)`: `ζ(s) L(s, χ₋₄) ≠ 0` for `Re s > ½`, through the `ℚ(i)` door's Landau step on the levels. -/
theorem dedekindGaussian_ne_zero_levels (s : ℂ) (hs : 1 / 2 < s.re) :
    riemannZeta s * DirichletCharacter.LFunction RH.Plans.DedekindGaussian.chiC s ≠ 0 :=
  RH.QiCriterion.dedekindGaussian_ne_zero_of_pfLevelK pfLevelK s hs

/-- `ℚ(i)`: Mathlib's `RiemannHypothesis` through the `ℚ(i)` level-chain door. -/
theorem riemannHypothesis_qi_levels : _root_.RiemannHypothesis :=
  RH.QiCriterion.riemannHypothesis_of_pfLevelK pfLevelK

/-- `ℚ(√−3)`: `L(η₀, s) = ζ(s) L(s, χ₋₃) ≠ 0` for `Re s > ½`, through the photon door on the levels. -/
theorem leta0_ne_zero_levels (s : ℂ) (hs : 1 / 2 < s.re) : RH.PhotonSector.Leta0 s ≠ 0 :=
  RH.EisCriterion.leta0_ne_zero_of_pfLevelE pfLevelE s hs

/-- `ℚ(√−3)`: Mathlib's `RiemannHypothesis` through the photon level-chain door. -/
theorem riemannHypothesis_photon_levels : _root_.RiemannHypothesis :=
  RH.EisCriterion.riemannHypothesis_of_pfLevelE pfLevelE

/-- `ℚ(√5)`: `GoldenRH`, `ζ(s) L(s, χ₅) ≠ 0` for `Re s > ½`, through the golden door on the levels. -/
theorem goldenRH_levels : RH.Golden.GoldenRH :=
  RH.Bootstrap.GoldenChain.goldenRH_of_pfLevelG pfLevelG

/-- `ℚ(√5)`: Mathlib's `RiemannHypothesis` through the golden level-chain door. -/
theorem riemannHypothesis_golden_levels : _root_.RiemannHypothesis :=
  RH.Bootstrap.GoldenChain.riemannHypothesis_of_pfLevelG_levels pfLevelG

/-! ## `ExplicitFormulaChi` -/

section ExplicitChi

open RH.Plans.DedekindGaussian

/-- The zeros of `Ξχ χ₋₄` are the zeros of `Λ(s, χ₋₄)`. -/
theorem Ξχ_chiC_eq_zero_iff (u : ℂ) :
    Ξχ chiC u = 0 ↔ DirichletCharacter.completedLFunction chiC u = 0 := by
  unfold Ξχ
  rw [div_eq_zero_iff, or_iff_left (mul_ne_zero two_ne_zero (Fχ_zero_ne realPrim_chiC)), Fχ_eq_zero_iff]

/-- The zeros of `Λ(s, χ₋₄)` (`RH.WCK.LZeros`) are the zeros of `Ξχ χ₋₄`. -/
def lZerosEquiv : RH.WCK.LZeros ≃ XiZeros (Ξχ chiC) where
  toFun u := ⟨u.1, (Ξχ_chiC_eq_zero_iff u.1).2 u.2⟩
  invFun v := ⟨v.1, (Ξχ_chiC_eq_zero_iff v.1).1 v.2⟩
  left_inv u := rfl
  right_inv v := rfl

/-- The multiplicity of a zero of `Ξχ χ₋₄` (its divisor) is that of `Λ(s, χ₋₄)` (`RH.WCK.lDivisor`). -/
theorem xiDivisor_chiC (u : ℂ) :
    letI := zeroData realPrim_chiC
    ((xiDivisor (Ξχ chiC) u : ℤ) : ℝ) = (RH.WCK.lDivisor u : ℝ) := by
  letI := zeroData realPrim_chiC
  have hdiff := xi_differentiable (Ξχ chiC)
  have hΞan : AnalyticAt ℂ (Ξχ chiC) u := hdiff.analyticAt u
  have hmero : MeromorphicOn (Ξχ chiC) Set.univ := fun w _ => (hdiff.analyticAt w).meromorphicAt
  have hΛd := DirichletCharacter.differentiable_completedLFunction realPrim_chiC.ne_one
  set h : ℂ → ℂ := fun s => (2 * Fχ chiC 0)⁻¹ * Complex.exp (halfLog 4 * s) with hh
  have hfun : Ξχ chiC = h * DirichletCharacter.completedLFunction chiC := by
    funext s
    simp only [Pi.mul_apply, hh, Ξχ, Fχ]
    rw [div_eq_inv_mul]
    ring
  have han : AnalyticAt ℂ h u := by
    have : Differentiable ℂ h := by rw [hh]; fun_prop
    exact this.analyticAt u
  have hne : h u ≠ 0 := by
    rw [hh]
    exact mul_ne_zero (inv_ne_zero (mul_ne_zero two_ne_zero (Fχ_zero_ne realPrim_chiC)))
      (Complex.exp_ne_zero _)
  have hord : analyticOrderAt (Ξχ chiC) u = analyticOrderAt (DirichletCharacter.completedLFunction chiC) u := by
    rw [hfun, analyticOrderAt_mul han (hΛd.analyticAt u), (han.analyticOrderAt_eq_zero).2 hne, zero_add]
  have htop := xi_analyticOrderAt_ne_top (Ξχ chiC) u
  unfold xiDivisor RH.WCK.lDivisor
  rw [MeromorphicOn.divisor_apply hmero (Set.mem_univ _), hΞan.meromorphicOrderAt_eq, analyticOrderNatAt,
    ← hord]
  obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.mp htop
  rw [← hn]
  simp

/-- **`ExplicitFormulaChi` is a theorem**: `Σ_ρ m_ρ/‖ρ‖² < ∞` over the zeros of `Λ(s, χ₋₄)`, and on every window at every
level `x > 1`, `weilFormChi x g = Σ_ρ m_ρ Re Z_g(ρ)`, absolutely convergent. On the proof path it is the hypothesis of the
`ℚ(i)` route's `RH.WCK.chiZeroFamily_of_explicitFormulaChi` and `weilCriterionK_of_explicitFormulaChi`. -/
theorem explicitFormulaChi : RH.WCK.ExplicitFormulaChi := by
  haveI := zeroData realPrim_chiC
  have hdiv : ∀ u : RH.WCK.LZeros,
      ((xiDivisor (Ξχ chiC) (lZerosEquiv u).val : ℤ) : ℝ) = (RH.WCK.lDivisor u.val : ℝ) :=
    fun u => xiDivisor_chiC u.val
  refine ⟨?_, fun x hx g hg => ?_⟩
  · have hS := (lZerosEquiv.summable_iff (f := fun v : XiZeros (Ξχ chiC) =>
        ((xiDivisor (Ξχ chiC) v.val : ℤ) : ℝ) / ‖v.val‖ ^ 2)).mpr (xiZeros_summable_divisor_inv_sq (Ξχ chiC))
    refine hS.congr fun u => ?_
    simp only [Function.comp_apply]
    rw [hdiv u]
    rfl
  · obtain ⟨hS, heq⟩ := explicit_formula_chi4 x hx g hg
    have hS' := (lZerosEquiv.summable_iff (f := fun v : XiZeros (Ξχ chiC) =>
        ((xiDivisor (Ξχ chiC) v.val : ℤ) : ℝ) * (zeroTransform g v.val).re)).mpr hS
    have hcongr : ∀ u : RH.WCK.LZeros,
        ((fun v : XiZeros (Ξχ chiC) => ((xiDivisor (Ξχ chiC) v.val : ℤ) : ℝ) * (zeroTransform g v.val).re)
          ∘ lZerosEquiv) u
        = (RH.WCK.lDivisor u.val : ℝ) * (RH.WCK.zeroTransformK g u.val).re := by
      intro u
      simp only [Function.comp_apply]
      rw [hdiv u]
      rfl
    refine ⟨hS'.congr hcongr, ?_⟩
    rw [heq, ← lZerosEquiv.tsum_eq]
    exact tsum_congr hcongr

/-- The zero family of `weilFormChi` (`RH.WCK.ChiZeroFamily`), from `explicitFormulaChi`. -/
def chiZeroFamily : RH.WCK.ChiZeroFamily := RH.WCK.chiZeroFamily_of_explicitFormulaChi explicitFormulaChi

end ExplicitChi

end RH.FieldWeilLevels
