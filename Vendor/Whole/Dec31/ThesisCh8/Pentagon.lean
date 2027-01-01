import Mathlib
import Vendor.Whole.Dec31.ComputableEq.ComputableEq

/-!
# Thesis chapter 8 (September text), §8.3.7: Euler's pentagonal number theorem and the pentagonal numbers `7, 12, 15, 22, 57`

Tom, 2027-01-01: "work on the remaining open items". Work list item #93.

**Searched first.** The tree had the pentagonal numbers as integers (`RH.ThesisCh7.Backbones.pentagonal`,
`RH.ThesisCh9.QED.pentagonal`, `Sept.pentagonal`), not the theorem. Mathlib has it (Weiyi Wang, 2025).

**What is proved here.**
* **`euler_pentagonal`**: `∏_{n ≥ 1}(1 − xⁿ) = ∑_{k ∈ ℤ} (−1)^k x^{k(3k−1)/2}` as formal power series over `ℤ`
  (Mathlib's `PowerSeries.WithPiTopology.hasProd_one_sub_X_pow`, `hasSum_pentagonalSeries`): the left side is
  `η(τ)/q^{1/24}`, the chapter's Dedekind eta.
* **`gp_values`**: `7 = GP(−2)`, `12 = GP(3)`, `15 = GP(−3)`, `22 = GP(4)`, `57 = GP(−6)` with Mathlib's `pentagonal`;
  **`coeff_gp`**: in the product the coefficients of `x⁷, x¹², x¹⁵` are `+1, −1, −1`.

The chapter's "golden quasicrystal closure" reading of these numbers is its own (*identification*).
-/

set_option autoImplicit false

namespace RH.ThesisCh8.Sept

open PowerSeries PowerSeries.WithPiTopology

/-- **Euler's pentagonal number theorem.** -/
theorem euler_pentagonal :
    HasProd (fun n : ℕ ↦ (1 - X ^ (n + 1) : ℤ⟦X⟧)) (pentagonalSeries ℤ) ∧
    HasSum (fun k : ℤ ↦ (Int.negOnePow k : ℤ⟦X⟧) * X ^ pentagonal k) (pentagonalSeries ℤ) :=
  ⟨hasProd_one_sub_X_pow ℤ, hasSum_pentagonalSeries ℤ⟩

theorem gp_values : pentagonal (-2) = 7 ∧ pentagonal 3 = 12 ∧ pentagonal (-3) = 15 ∧ pentagonal 4 = 22 ∧
    pentagonal (-6) = 57 := by
  simp [pentagonal_def]

theorem coeff_gp : (pentagonalSeries ℤ).coeff 7 = 1 ∧ (pentagonalSeries ℤ).coeff 12 = -1 ∧
    (pentagonalSeries ℤ).coeff 15 = -1 := by
  refine ⟨?_, ?_, ?_⟩
  · have := coeff_pentagonalSeries_pentagonal ℤ (-2)
    rw [show pentagonal (-2) = 7 by simp [pentagonal_def]] at this; rw [this]; decide
  · have := coeff_pentagonalSeries_pentagonal ℤ 3
    rw [show pentagonal 3 = 12 by simp [pentagonal_def]] at this; rw [this]; decide
  · have := coeff_pentagonalSeries_pentagonal ℤ (-3)
    rw [show pentagonal (-3) = 15 by simp [pentagonal_def]] at this; rw [this]; decide

end RH.ThesisCh8.Sept
