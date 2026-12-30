import Vendor.Whole.Dec29.PositroidBoundary.Signs
import Vendor.Whole.Dec29.PositroidBoundary.Complex
import Vendor.Whole.Dec29.PositroidBoundary.LitTwoSix

/-!
# `Gr≥0(2, 6)`: the cells, the diamonds, Euler characteristic 1, and `∂² = 0` over `ℤ`

The checks of `Cells.lean` and `CW.lean` for `Gr≥0(2, 6)`, kept apart because the kernel takes longer over them; `CWThreeSix.lean`
has `Gr≥0(3, 6)`.

* **`card_two_six`**: 473 cells (Williams' triangle, row 6: `1, 63, 473, 883, 473, 63, 1`), f-vector `fvec_two_six`;
  **`euler_two_six`**: Euler characteristic 1.
* **`complex_two_six`**: with the signs of `Signs.lean`, `∂² = 0` over `ℤ` on the 2112 boundary pairs; **`grTwoSix`**: the tree's
  `RegularCWComplex`.
* **`two_paths_two_six`**: every cell of `∂(∂C)` is the boundary of exactly two cells of `∂C` (the paper's `∂² = 0 mod 2`).

**How the kernel is spared.** The kernel does not keep the value of `table 2 6` between lookups, so the check runs on the table
written out (`LitTwoSix.lean`), after `enc_two_six` proves, by evaluating `table 2 6` once, that the written-out rows are its rows
(`eq_dec_of_enc`). Nothing is taken from outside Lean.

**Triviality check.** As in `CW.lean`: the counts come out of the generator, and every diamond must get opposite signs.
-/

set_option autoImplicit false

namespace RH.PositroidBoundary

/-! ### `Gr≥0(2, 6)` -/

theorem card_two_six : (cells 2 6).length = 473 := by decide +kernel

theorem fvec_two_six : fvec 2 6 = [15, 60, 110, 120, 90, 50, 21, 6, 1] := by decide +kernel

theorem euler_two_six : euler 2 6 = 1 := by decide +kernel

/-- The written-out rows are the rows of `table 2 6`. -/
theorem enc_two_six : enc (table 2 6) = encLitTwoSix := by decide +kernel

theorem complexLit_two_six : IsComplex (dec encLitTwoSix) = true := by decide +kernel

/-- **The signed boundary of `Gr≥0(2, 6)` squares to zero.** -/
theorem complex_two_six : IsComplex (table 2 6) = true := by
  rw [eq_dec_of_enc enc_two_six]; exact complexLit_two_six

/-- **`Gr≥0(2, 6)` as the tree's regular CW complex.** -/
def grTwoSix : AmplituhedronABL.RegularCWComplex {c : Nat // c ∈ keys (table 2 6)} := toCW _ complex_two_six

/-- **The diamonds of `Gr≥0(2, 6)`.** -/
theorem two_paths_two_six : twoPathsT (table 2 6) = true := by
  rw [eq_dec_of_enc enc_two_six]; decide +kernel

end RH.PositroidBoundary
