import Vendor.Whole.Dec26.LightCoupling.DressedLight
import Vendor.Whole.Dec31.ThesisCh4.CharPoly

/-!
# A rule for the `δ` of the α equation with no digits put in: the cusp part of the network at `1/240`

Tom, 2027-01-01: "NO .. derive it", "it will fall between". The α equation is `β = 137 + Tr[B (β − B)⁻¹] + δ`, `B = B₂(167)`. In the tree `δ` is
the sum of eight digits solved from a table whose right side is a definition (`RH.AlphaDigits.rhs`, `delta`). Tom's first file on it
(new-physics `c2c571ea3`, `brandt_resolvent.wl`, 2026-02-17) calls `δ` an expansion over the 240 roots of `E₈` with "spectral weights from the Hecke
action", and writes no rule for the weights. Here is a rule of that kind:

`δ = (1/240) · det'(1 − zB + 2z²)²`, `z = 1/240`, `det'` the determinant without the vacuum, `det(1 − zB + 2z²)/(1 − 3z + 2z²)`.

`1 − zB + 2z²` is Ihara's factor of the walks that never turn straight back, so `det'` is the Euler factor at `2` of the cusp forms of the network.

* `det_eq`: the determinant is `z¹⁵ χ((1 + 2z²)/z)`, `χ` the characteristic polynomial (`RH.ThesisCh4.charpoly_eq`).
* `cusp_value`: `det'` at `1/240`, an exact fraction.
* **`first_digits`**: in base 240 the rule begins `1, −2, 17`; the table has `1, −2, 16`.
* **`cusp_coupling`**: the equation with this `δ` has exactly one solution, `137.0359991494009002…`.
* `between`: it lies between the CODATA values of 2018 and 2022, `137.035999084` and `137.035999177`.

**What the tree had, found only afterwards** (Tom: "can fucking follow the rule 1 and search"). `det(1 − uT) = det((1 + qu²) − uB)` and its five readings, the sum over closed paths, Wilson's loops,
Hecke's harmonics: `RH.OpenEnd.det_one_sub_transfer`, `closed_rounds`. **For every cusp mode, light left out, the sum over all of Tom's shells is `−log(1 − λu + qu²)`**:
`RH.OpenEnd.Shells.cusp_loops`, `every_level_loops`. So this rule is his shell expansion of 30 December, for the 14 cusp modes at 167, at `u = 1/240` and not at `1/12`. New here are
the `u`, the square, the factor in front, and the number.

**What is not proved, and how it was found.** That nature's `δ` is this. Nothing here derives the square, or why the vacuum is left out. The rule is one of a class of 240
of one shape (`det` or Ihara's factor, each sector, each sign, six powers, at `1/240` or at `1/β`), written down before the comparison but with the needed size of `δ`
known. One of the 240 falls in a gap as wide as 2018 to 2022 by luck about one time in eight. Against the single measurements: caesium 2018 `+3.8` errors, rubidium 2020
`−5.2`, Harvard 2023 `−1.1`, CODATA 2022 `−1.3`.

**Triviality check.** The theorems are arithmetic on the characteristic polynomial and the window method of `RH.DressedLight`.
-/

set_option autoImplicit false

noncomputable section

namespace RH.CuspDressing

open Matrix Polynomial RH.AlphaDigits RH.DressedLight RH.GapSurvival
open RH.Thesis.Framework.Brandt (B167)

/-- `B₂(167)` over `ℚ`. -/
def BQ : Matrix (Fin 15) (Fin 15) ℚ := B167.map (Int.castRingHom ℚ)

/-- Ihara's factor of the whole network. -/
def ihara (z : ℚ) : ℚ := ((1 + 2 * z ^ 2) • (1 : Matrix (Fin 15) (Fin 15) ℚ) - z • BQ).det

/-- The same without the vacuum, the eigenvalue `3`. -/
def cuspDet (z : ℚ) : ℚ := ihara z / (1 - 3 * z + 2 * z ^ 2)

/-- The rule for `δ`. -/
def deltaRule : ℚ := 1 / 240 * cuspDet (1 / 240) ^ 2

theorem charpoly_BQ : BQ.charpoly = RH.ThesisCh4.cpZ.map (Int.castRingHom ℚ) := by
  have b : B167 = RH.Connect.BrandtCharpoly.brandt167 := by decide +kernel
  unfold BQ
  rw [Matrix.charpoly_map, b, RH.ThesisCh4.charpoly_eq]

theorem det_eq {z : ℚ} (hz : z ≠ 0) :
    ihara z = z ^ 15 * (RH.ThesisCh4.cpZ.map (Int.castRingHom ℚ)).eval ((1 + 2 * z ^ 2) / z) := by
  have e : (1 + 2 * z ^ 2) • (1 : Matrix (Fin 15) (Fin 15) ℚ) - z • BQ = z • (Matrix.scalar (Fin 15) ((1 + 2 * z ^ 2) / z) - BQ) := by
    have h : Matrix.scalar (Fin 15) ((1 + 2 * z ^ 2) / z) = ((1 + 2 * z ^ 2) / z) • (1 : Matrix (Fin 15) (Fin 15) ℚ) := by
      rw [Matrix.scalar_apply, Matrix.smul_one_eq_diagonal]
    rw [smul_sub, h, smul_smul, mul_div_cancel₀ _ hz]
  rw [ihara, e, Matrix.det_smul, ← charpoly_BQ, Matrix.eval_charpoly, Fintype.card_fin]

/-- **`det'` at `1/240`**, exactly. -/
theorem cusp_value : cuspDet (1 / 240) =
    268993513272305877980809237389269492512594239111338296298611081 / 270081494812182535200938998250864640000000000000000000000000000 := by
  rw [cuspDet, det_eq (by norm_num)]
  simp only [RH.ThesisCh4.cpZ, Polynomial.map_add, Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_ofNat,
    eval_add, eval_sub, eval_mul, eval_pow, eval_X, eval_ofNat]
  norm_num

theorem rule_value : deltaRule = 1 / 240 *
    (268993513272305877980809237389269492512594239111338296298611081 / 270081494812182535200938998250864640000000000000000000000000000) ^ 2 := by
  rw [deltaRule, cusp_value]

/-- **The first digits are `1, −2, 17`**: what is left after them is less than a seventh of a unit of the third. -/
theorem first_digits : |deltaRule - (1 / 240 - 2 / 240 ^ 2 + 17 / 240 ^ 3)| < 1 / 7 / 240 ^ 3 := by
  rw [rule_value, abs_lt]; constructor <;> norm_num

/-- The bare value with the rule. -/
def bareRule : ℝ := 137 + (deltaRule : ℝ)

theorem bare_eq : bareRule = 137 + 1 / 240 *
    (268993513272305877980809237389269492512594239111338296298611081 / 270081494812182535200938998250864640000000000000000000000000000) ^ 2 := by
  unfold bareRule; rw [rule_value]; push_cast; rfl

def lowEnd : ℝ := 137035999149400900 / 10 ^ 15
def highEnd : ℝ := 137035999149400901 / 10 ^ 15

theorem low_lt : lowEnd < bareRule + steps lowEnd := by
  have h := alphaFull_lower (β := lowEnd) (by unfold lowEnd; norm_num) (N := 9) (by decide)
  rw [steps_shift]
  obtain ⟨-, s1, s2, s3, s4, s5, s6, s7, s8, s9, -⟩ := sigma_values
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.reduceAdd, s1, s2, s3, s4, s5, s6, s7, s8, s9] at h
  have : lowEnd < bareRule + (((4 : ℤ) : ℝ) / lowEnd ^ 1 + ((50 : ℤ) : ℝ) / lowEnd ^ 2 + ((34 : ℤ) : ℝ) / lowEnd ^ 3 + ((278 : ℤ) : ℝ) / lowEnd ^ 4 +
      ((284 : ℤ) : ℝ) / lowEnd ^ 5 + ((1844 : ℤ) : ℝ) / lowEnd ^ 6 + ((2440 : ℤ) : ℝ) / lowEnd ^ 7 + ((13342 : ℤ) : ℝ) / lowEnd ^ 8 +
      ((21454 : ℤ) : ℝ) / lowEnd ^ 9) := by rw [bare_eq]; unfold lowEnd; norm_num
  linarith

theorem lt_high : bareRule + steps highEnd < highEnd := by
  have h := alphaFull_upper (β := highEnd) (by unfold highEnd; norm_num) (N := 9) (by decide)
  rw [steps_shift]
  obtain ⟨-, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, -⟩ := sigma_values
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.reduceAdd, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10] at h
  have : bareRule + (((4 : ℤ) : ℝ) / highEnd ^ 1 + ((50 : ℤ) : ℝ) / highEnd ^ 2 + ((34 : ℤ) : ℝ) / highEnd ^ 3 + ((278 : ℤ) : ℝ) / highEnd ^ 4 +
      ((284 : ℤ) : ℝ) / highEnd ^ 5 + ((1844 : ℤ) : ℝ) / highEnd ^ 6 + ((2440 : ℤ) : ℝ) / highEnd ^ 7 + ((13342 : ℤ) : ℝ) / highEnd ^ 8 +
      ((21454 : ℤ) : ℝ) / highEnd ^ 9) + ((101710 : ℤ) : ℝ) / (highEnd ^ 9 * (highEnd - 3)) < highEnd := by rw [bare_eq]; unfold highEnd; norm_num
  linarith

/-- **The equation with the rule has exactly one solution**, `137.0359991494009002…`. The form of the rule was found by a search with the needed size of `δ` known. -/
theorem cusp_coupling : ∃! β, Dressed bareRule β ∧ lowEnd < β ∧ β < highEnd := by
  have h3 : (3 : ℝ) < lowEnd := by unfold lowEnd; norm_num
  have hlh : lowEnd ≤ highEnd := by unfold lowEnd highEnd; norm_num
  have hc : ContinuousOn (fun β => β - (bareRule + steps β)) (Set.Icc lowEnd highEnd) :=
    continuousOn_id.sub (continuousOn_const.add (steps_continuousOn.mono fun b hb => lt_of_lt_of_le h3 hb.1))
  obtain ⟨β, hβ, h0⟩ := intermediate_value_Icc hlh hc (show (0 : ℝ) ∈ Set.Icc _ _ from ⟨by have := low_lt; linarith, by have := lt_high; linarith⟩)
  have h0' : β = bareRule + steps β := by
    have h0 : β - (bareRule + steps β) = 0 := h0
    linarith
  have h1 : lowEnd < β := lt_of_le_of_ne hβ.1 fun h => by have := low_lt; rw [← h] at h0'; linarith
  have h2 : β < highEnd := lt_of_le_of_ne hβ.2 fun h => by have := lt_high; rw [h] at h0'; linarith
  exact ⟨β, ⟨⟨h3.trans h1, h0'⟩, h1, h2⟩, fun y hy => dressed_unique hy.1 ⟨h3.trans h1, h0'⟩⟩

/-- **It lies between the CODATA values of 2018 and 2022.** -/
theorem between {β : ℝ} (h : Dressed bareRule β) : 137.035999084 < β ∧ β < 137.035999177 := by
  obtain ⟨b, ⟨hb, h1, h2⟩, -⟩ := cusp_coupling
  rw [dressed_unique h hb]
  unfold lowEnd at h1; unfold highEnd at h2
  constructor
  · refine lt_trans ?_ h1; norm_num
  · refine lt_trans h2 ?_; norm_num

end RH.CuspDressing

end

#print axioms RH.CuspDressing.det_eq
#print axioms RH.CuspDressing.first_digits
#print axioms RH.CuspDressing.cusp_coupling
#print axioms RH.CuspDressing.between
