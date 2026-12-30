import Vendor.Whole.Dec29.PositroidBoundary.Signs
import Vendor.Whole.Dec29.PositroidBoundary.Complex
import Vendor.Whole.Dec29.PositroidBoundary.LitThreeSix

/-!
# `Gr≥0(3, 6)`: the cells, the diamonds, Euler characteristic 1, and `∂² = 0` over `ℤ`

As `CWLarge.lean` for `Gr≥0(3, 6)`, the first case with `k ≥ 3`: 883 cells, 4362 boundary pairs, words of length up to 9.

* **`card_three_six`**: 883 cells (Williams' triangle, row 6), f-vector `fvec_three_six`; **`euler_three_six`**: Euler characteristic 1.
* **`complex_three_six`**: with the signs of `Signs.lean`, `∂² = 0` over `ℤ`; **`grThreeSix`**: the tree's `RegularCWComplex`.
* **`two_paths_three_six`**: the diamond property.

The check reads the written-out table (`LitThreeSix.lean`) after `enc_three_six` proves it is `table 3 6`.

**Triviality check.** As in `CW.lean`.
-/

set_option autoImplicit false

namespace RH.PositroidBoundary

theorem card_three_six : (cells 3 6).length = 883 := by decide +kernel

theorem fvec_three_six : fvec 3 6 = [20, 90, 180, 215, 180, 114, 56, 21, 6, 1] := by decide +kernel

theorem euler_three_six : euler 3 6 = 1 := by decide +kernel

/-- The written-out rows are the rows of `table 3 6`. -/
theorem enc_three_six : enc (table 3 6) = encLitThreeSix := by decide +kernel

theorem complexLit_three_six : IsComplex (dec encLitThreeSix) = true := by decide +kernel

/-- **The signed boundary of `Gr≥0(3, 6)` squares to zero.** -/
theorem complex_three_six : IsComplex (table 3 6) = true := by
  rw [eq_dec_of_enc enc_three_six]; exact complexLit_three_six

/-- **`Gr≥0(3, 6)` as the tree's regular CW complex.** -/
def grThreeSix : AmplituhedronABL.RegularCWComplex {c : Nat // c ∈ keys (table 3 6)} := toCW _ complex_three_six

/-- **The diamonds of `Gr≥0(3, 6)`.** -/
theorem two_paths_three_six : twoPathsT (table 3 6) = true := by
  rw [eq_dec_of_enc enc_three_six]; decide +kernel

end RH.PositroidBoundary
