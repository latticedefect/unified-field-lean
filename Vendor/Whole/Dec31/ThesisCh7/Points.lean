import Vendor.Nov01.CoxeterFrobenius
import Vendor.Whole.Dec31.ComputableEq.ComputableEq

/-!
# Chapter 7 §7.2.9, §7.3.1c, §7.7.4: the curve `E₁₉₇` at the muon and tau levels

Thesis chapter 7 (September text); work list `dag/plans/2026-12-31_thesis_ch7_lean_todo.md`, items 65, 146.

On the tree's curve `y² + y = x³ − 5x + 4` (`RH.Connect.CoxeterFrobenius.numPoints`, conductor 197), counted in the kernel
as the tree counts it at 167 (`points_167_vendored`): `#E₁₉₇(𝔽₂₆₃) = 238 = g_n(−1)` (the neutron's alternating sum) and
`#E₁₉₇(𝔽₃₄₉) = 370 = 2·5·37`. So `a₂₆₃ = 26`, `a₃₄₉ = −20`, both inside the Hasse bound.
-/

namespace RH.ThesisCh7.Points

open RH.Connect.CoxeterFrobenius

/-- **`#E₁₉₇(𝔽₂₆₃) = 238`** (item 65). -/
theorem points_263 : numPoints 263 = 238 := by decide +kernel

/-- **`#E₁₉₇(𝔽₃₄₉) = 370 = 2·5·37`** (item 146). -/
theorem points_349 : numPoints 349 = 370 := by decide +kernel

/-- The traces: `a₂₆₃ = 26`, `a₃₄₉ = −20`, and `370 = 2·5·37`, `238 = 2·7·17`. -/
theorem traces : aP 263 = 26 ∧ aP 349 = -20 ∧ (370 : ℕ) = 2 * 5 * 37 ∧ (238 : ℕ) = 2 * 7 * 17 := by
  refine ⟨?_, ?_, by decide, by decide⟩
  · unfold aP; rw [points_263]; norm_num
  · unfold aP; rw [points_349]; norm_num

end RH.ThesisCh7.Points
