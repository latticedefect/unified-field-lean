import Mathlib
import Vendor.Whole.Dec31.ComputableEq.ComputableEq
import Vendor.Whole.Dec30.ThesisCh8.Roots

/-!
# Thesis chapter 8 (September text), §8.3.1, §8.3.4: the colour split of the 240 roots, counted by the kernel

Work list: `dag/plans/2026-12-31_thesis_ch8_lean_todo.md`.

`Dec30/ThesisCh8/Roots` defined the split (`neutral`: `x₀ = x₁ = x₂`; `colourA2`: the six `eᵢ − eⱼ`, `i, j < 3`; `matter`:
the rest) and proved `neutral_iff_orth` (neutral = orthogonal to the colour `A₂`), but left the counts in Python because a
first version peaked at 16 GB. Here each count is one pass over the 240 roots.

**What is proved here.**
* **`colour_split`** (#65, #66, #73): `|neutral| = 72`, `|colourA2| = 6`, `|matter| = 162`, so `240 = 72 + 6 + 162`; and
  `72 = 40 + 32`: 40 integer neutral roots (the `D₅` roots `±eᵢ ± eⱼ`, `3 ≤ i < j ≤ 7`) and 32 half-integer ones.
* **`three_references`** (#74): counting the roots by how many of `[110], [101], [011]` (in the first three coordinates)
  they are orthogonal to gives `40, 96, 66, 38` for `3, 2, 1, 0`: the chapter's table, exact.

**What it teaches.** The neutral 72 is `E₆`'s root count (`78 − 6`), the colour 6 is `A₂`, and `162 = 2·27·3` is the
bifundamental `(27, 3) ⊕ (27̄, 3̄)`: `E₈ ⊃ SU(3) × E₆` at the level of roots.

**Triviality check.** Kernel counts; the content is the choice of sets, which is `Roots.lean`'s.
-/

set_option autoImplicit false

namespace RH.ThesisCh8.Sept

open Finset RH.GluedGenus RH.ThesisCh8

set_option maxHeartbeats 0 in
/-- **`240 = 72 + 6 + 162`, `72 = 40 + 32`.** -/
theorem colour_split : neutral.card = 72 ∧ colourA2.card = 6 ∧ matter.card = 162 ∧
    (neutral.filter fun x => x 0 = 0).card = 40 ∧ (neutral.filter fun x => x 0 ≠ 0).card = 32 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel

/-- The number of the three colour references `[110], [101], [011]` a root is orthogonal to. -/
def orthCount (x : Fin 8 → ℤ) : ℕ :=
  (if x 0 + x 1 = 0 then 1 else 0) + (if x 0 + x 2 = 0 then 1 else 0) + (if x 1 + x 2 = 0 then 1 else 0)

set_option maxHeartbeats 0 in
/-- **The four sectors `40, 96, 66, 38`.** -/
theorem three_references : (e8RootsDbl.filter fun x => orthCount x = 3).card = 40 ∧
    (e8RootsDbl.filter fun x => orthCount x = 2).card = 96 ∧ (e8RootsDbl.filter fun x => orthCount x = 1).card = 66 ∧
    (e8RootsDbl.filter fun x => orthCount x = 0).card = 38 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> decide +kernel

end RH.ThesisCh8.Sept
