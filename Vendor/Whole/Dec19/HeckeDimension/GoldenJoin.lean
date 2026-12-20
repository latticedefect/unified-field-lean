import Mathlib
import Vendor.Whole.Dec19.HeckeDimension.WidthSqrtFive
import Vendor.Whole.Dec19.HeckeDimension.LevelOne
import Vendor.Whole.Nov08.GoldenResidue
import Vendor.Whole.Nov08.KnotsPrimes
import Definitions.Def_RH_Triangle_HornWick

/-!
# Width `√5` on the golden objects of the record

The width `√5` form of `WidthSqrtFive` is built from the level-5 units; its exchange constant is `φ` and its
constant term is `20 log φ − 6 log 5`. This file states those numbers through the record's own objects:

* the ladder: `heckeWidth 5 = φ` (the fifth rung's cusp width), `√5 = heckeWidth 5 + (heckeWidth 5)⁻¹`, and
  `√5² = ladderS 5 + (ladderS 5)⁻¹ + 2`; every rung lies below `2` and `√5` above it;
* the golden field `K = ℚ(√5)` of `RH.GoldenResidue`: `φ = exp (Reg K)`, so the exchange of `sqrtFive_exchange` is
  multiplication by `exp (Reg K)`; `sqrtFiveConst = 20 Reg K − 6 log 5 = 10 √5 · Res ζ_K − 6 log 5`; the
  non-vanishing that makes the form non-constant is `exp (20 Reg K) ≠ 5⁶`;
* `RH.KnotsPrimes.golden_selberg_sq`: `√5 = 2 sinh (2 Reg K)`, the width as a hyperbolic length.

On the proof path: these put the width `√5` case of `InfiniteAboveCusp` (`not_finite_heckeSpace_zero_sqrtFive`) on
the same `φ` as the rung `q = 5`, the golden regulator and the golden residue, so a statement about any one of them
reads on the others.
-/

set_option autoImplicit false

namespace RH.HeckeDimension

open Complex RH.GoldenResidue
open scoped Real

/-- **The fifth rung's cusp width is `φ`.** `2 cos (π/5) = φ`. -/
theorem heckeWidth_five : RH.EisensteinPoint.heckeWidth 5 = Real.goldenRatio := by
  unfold RH.EisensteinPoint.heckeWidth
  rw [show ((5 : ℕ) : ℝ) = 5 by norm_num, Real.cos_pi_div_five, Real.goldenRatio]
  ring

/-- `ladderS 5 = φ²`, read from the definition. -/
theorem ladderS_five_eq : RH.HornWick.Cusp.ladderS 5 = Real.goldenRatio ^ 2 := by
  unfold RH.HornWick.Cusp.ladderS
  rw [show ((5 : ℕ) : ℝ) = 5 by norm_num, Real.cos_pi_div_five, Real.goldenRatio]
  ring

/-- **`√5` is the fifth rung's width plus its inverse:** `√5 = φ + φ⁻¹`. -/
theorem sqrt_five_eq_heckeWidth_add_inv :
    Real.sqrt 5 = RH.EisensteinPoint.heckeWidth 5 + (RH.EisensteinPoint.heckeWidth 5)⁻¹ := by
  rw [heckeWidth_five, Real.inv_goldenRatio, Real.goldenRatio, Real.goldenConj]
  ring

/-- `√5² = ladderS 5 + (ladderS 5)⁻¹ + 2`: the width squared is the rung-5 ladder pair plus two. -/
theorem sqrt_five_sq_eq_ladderS :
    Real.sqrt 5 ^ 2 = RH.HornWick.Cusp.ladderS 5 + (RH.HornWick.Cusp.ladderS 5)⁻¹ + 2 := by
  have hφ : Real.goldenRatio ≠ 0 := Real.goldenRatio_ne_zero
  rw [ladderS_five_eq, sqrt_five_eq_heckeWidth_add_inv, heckeWidth_five]
  field_simp
  ring

/-- Every rung's cusp width is below `2`. (At `q = 0`, the cusp `q = ∞`, the definition gives `2`.) -/
theorem heckeWidth_lt_two {q : ℕ} (hq : 0 < q) : RH.EisensteinPoint.heckeWidth q < 2 := by
  unfold RH.EisensteinPoint.heckeWidth
  · have hpos : 0 < Real.pi / q := div_pos Real.pi_pos (by exact_mod_cast hq)
    have hlt : Real.cos (Real.pi / q) < 1 := by
      rcases lt_or_ge (Real.pi / q) (2 * Real.pi) with h | h
      · have hne : Real.cos (Real.pi / q) ≠ 1 := by
          intro h1
          obtain ⟨n, hn⟩ := (Real.cos_eq_one_iff _).1 h1
          have hn0 : (0 : ℝ) < n := by
            by_contra h0
            push Not at h0
            nlinarith [Real.pi_pos]
          have hn1 : (n : ℝ) < 1 := by nlinarith [Real.pi_pos]
          have : (0 : ℤ) < n := by exact_mod_cast hn0
          have : n < (1 : ℤ) := by exact_mod_cast hn1
          omega
        exact lt_of_le_of_ne (Real.cos_le_one _) hne
      · have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast hq
        have : Real.pi / q ≤ Real.pi := div_le_self Real.pi_pos.le hq1
        nlinarith [Real.pi_pos]
    linarith

/-- **`√5` lies above the cusp:** `2 < √5`, while every rung lies below `2`. -/
theorem two_lt_sqrt_five : (2 : ℝ) < Real.sqrt 5 := by
  rw [show (2 : ℝ) = Real.sqrt 4 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
  exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)

/-- **`φ` is the exponential of the golden regulator.** -/
theorem goldenRatio_eq_exp_regulator : Real.goldenRatio = Real.exp (NumberField.Units.regulator K) := by
  rw [regulator_K, Real.exp_log Real.goldenRatio_pos]

/-- **The exchange constant is `exp (Reg ℚ(√5))`.** `sqrtFive_exchange` with `φ` written as the exponential of the
regulator of `ℚ(√5)`. -/
theorem sqrtFive_exchange_regulator {w : ℂ} (hw : 0 < w.im) :
    cexp (NumberField.Units.regulator K) * cexp (2 * π * I * w / 5) * cexp (sfB 1 4 w) * cexp (sfA (2 / 5) (-1 / (5 * w))) =
      cexp (sfA (1 / 5) (-1 / (5 * w))) * cexp (sfB 2 3 w) := by
  have h : cexp (NumberField.Units.regulator K) = (Real.goldenRatio : ℂ) := by
    rw [goldenRatio_eq_exp_regulator, Complex.ofReal_exp]
  rw [h]
  exact sqrtFive_exchange hw

/-- **The constant term through the regulator:** `20 log φ − 6 log 5 = 20 Reg ℚ(√5) − 6 log 5`. -/
theorem sqrtFiveConst_eq_regulator : sqrtFiveConst = 20 * NumberField.Units.regulator K - 6 * Real.log 5 := by
  rw [sqrtFiveConst, regulator_K]

/-- **The constant term through the residue:** `20 log φ − 6 log 5 = 10 √5 · Res_{s=1} ζ_{ℚ(√5)} − 6 log 5`. -/
theorem sqrtFiveConst_eq_residue :
    sqrtFiveConst = 10 * Real.sqrt 5 * NumberField.dedekindZeta_residue K - 6 * Real.log 5 := by
  have h5 : Real.sqrt 5 ≠ 0 := by positivity
  rw [sqrtFiveConst, residue]
  field_simp
  ring

/-- **Why the width-`√5` form is not constant, on the golden field:** `exp (20 Reg ℚ(√5)) ≠ 5⁶`. -/
theorem exp_twenty_regulator_ne : Real.exp (20 * NumberField.Units.regulator K) ≠ 5 ^ 6 := by
  intro h
  apply sqrtFiveConst_ne_zero'
  rw [sqrtFiveConst_eq_regulator]
  have h' := congrArg Real.log h
  rw [Real.log_exp, Real.log_pow] at h'
  rw [h']
  push_cast
  ring

/-- **The width as a hyperbolic length:** `√5 = 2 sinh (2 Reg ℚ(√5))`. -/
theorem sqrt_five_eq_two_sinh_regulator : Real.sqrt 5 = 2 * Real.sinh (2 * NumberField.Units.regulator K) := by
  rw [regulator_K]
  exact RH.KnotsPrimes.golden_selberg_sq.symm

/-- **Width `√5` on the golden objects.** The space of weight zero and sign one at width
`heckeWidth 5 + (heckeWidth 5)⁻¹ = 2 sinh (2 Reg ℚ(√5))` is not finite-dimensional. -/
theorem not_finite_heckeSpace_zero_golden :
    ¬ Module.Finite ℂ (heckeSpace (RH.EisensteinPoint.heckeWidth 5 + (RH.EisensteinPoint.heckeWidth 5)⁻¹) 0 1) ∧
      ¬ Module.Finite ℂ (heckeSpace (2 * Real.sinh (2 * NumberField.Units.regulator K)) 0 1) := by
  rw [← sqrt_five_eq_heckeWidth_add_inv, ← sqrt_five_eq_two_sinh_regulator]
  exact ⟨not_finite_heckeSpace_zero_sqrtFive, not_finite_heckeSpace_zero_sqrtFive⟩

end RH.HeckeDimension
