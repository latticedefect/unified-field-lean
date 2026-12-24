import Vendor.Whole.Dec24.PackingJoins.E8Kissing
import Vendor.Whole.Dec24.PackingJoins.CodeCertificate

/-!
# The kissing number in dimension 8 is 240, the first coefficient of `E₄`

What the Lean states:

* **`kissingNumber_eight`**: `SpherePacking.kissingNumber 8 = 240`. The lower bound is `e8_kissing` (the 240 roots of
  `E8`, scaled to the unit sphere, are a spherical code at `1/2`); the upper bound is `kissingNumber_eight_le` (the
  Delsarte certificate `(t + 1)(t + 1/2)² t² (t − 1/2)` through the tree's dual-certificate step).
* `kissingNumber_eight_eq_e8Count`: the kissing number in dimension 8 is `e8Count 1`, the number of norm-2 vectors of
  `E8`.
* `E4_coeff_one_eq_kissingNumber`: the first `q`-coefficient of Mathlib's `E₄` is the kissing number in dimension 8.
* `kissingNumber_eight_eq_card_cA_roots`: the kissing number in dimension 8 is the number of norm-4 vectors of
  construction A of the extended Hamming code (`RH.OpenAIERH.Tensor.cA`, the tree's code `E8`,
  `RH.ColourLattice.card_cA_roots`).

Which objects it joins, and why this is on the path: OpenAI's kissing number (`SpherePacking.kissingNumber`, from
openai/ten-proofs `MetricCodes.lean`), the tree's `E8` (`RH.GluedGenus.e8RootsDbl`, `RH.Thesis.PackingE8.e8Count`), the
`E8` the tree builds from the Hamming code by construction A, and the Eisenstein series `E₄` are one number: the largest
spherical code at `1/2` in dimension 8 is the `E8` root system, its size is the number of shortest vectors of the code
lattice, and it is the coefficient of `q` in the theta series of `E8`, which is `E₄`.
-/

open scoped InnerProductSpace
open ModularForm UpperHalfPlane MatrixGroups EisensteinSeries

namespace RH.PackingJoins

/-- The kissing number in dimension 8 is 240. -/
theorem kissingNumber_eight : SpherePacking.kissingNumber 8 = 240 :=
  le_antisymm kissingNumber_eight_le e8_kissing

/-- The kissing number in dimension 8 is `e8Count 1`, the number of norm-2 vectors of `E8`. -/
theorem kissingNumber_eight_eq_e8Count :
    SpherePacking.kissingNumber 8 = (RH.Thesis.PackingE8.e8Count 1 : ℕ∞) := by
  rw [kissingNumber_eight, RH.Thesis.PackingE8.e8Count_one]
  rfl

/-- The first `q`-coefficient of `E₄` is the kissing number in dimension 8 (as a natural number). -/
theorem E4_coeff_one_eq_kissingNumber :
    PowerSeries.coeff 1 (qExpansion 1 ⇑(E₄ : ModularForm 𝒮ℒ 4)) =
      ((SpherePacking.kissingNumber 8).toNat : ℂ) := by
  rw [E4_coeff_one_eq_e8Count, kissingNumber_eight_eq_e8Count, ENat.toNat_natCast]

/-- The kissing number in dimension 8 is the number of norm-4 vectors of construction A of the extended Hamming code
(the tree's code `E8`, `RH.OpenAIERH.Tensor.cA`). -/
theorem kissingNumber_eight_eq_card_cA_roots :
    SpherePacking.kissingNumber 8 =
      (Nat.card {y : RH.OpenAIERH.Tensor.cA // (y : Fin 8 → ℤ) ⬝ᵥ (y : Fin 8 → ℤ) = 4} : ℕ∞) := by
  rw [kissingNumber_eight, RH.ColourLattice.card_cA_roots]
  rfl

end RH.PackingJoins
