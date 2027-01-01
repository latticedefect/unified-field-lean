import Vendor.Whole.Jan01.Lerch.Stark
import Vendor.Whole.Nov08.GoldenResidue

/-!
# IslandJoins.GoldenEnds: the golden unit at both ends of the strip

`RH.Lerch.stark_five` (2027-01-01) has `L′(χ₅, 0) = log φ`, with `χ₅` the table `0, 1, −1, −1, 1` on `ℤ/5`; `RH.GoldenResidue.LFunction_chi5_one`
(November) has `L(1, χ₅) = 2 log φ/√5`, with `χ₅` the Legendre symbol as a Dirichlet character (`RH.Golden.chi5`). The audit of 2027-01-01
found the Lerch folder joined to nothing.

* **`chi5_eq`**: the two are one function on `ℤ/5`; so **`LFunction_eq`**: one `L`-function.
* **`golden_ends`**: `L′(χ₅, 0) = (√5/2) L(χ₅, 1)`, the relation the functional equation of an even character of conductor `5` gives
  between the two ends of the strip, here from the two values: the regulator `log φ` of `ℚ(√5)` at `s = 0` and the class number formula's
  `2 h log ε/√D` at `s = 1`, with `h = 1`, `ε = φ`, `D = 5`.
-/

set_option autoImplicit false

noncomputable section

namespace RH.IslandJoins

open Complex

/-- **The two `χ₅` of the tree are one function.** -/
theorem chi5_eq : (⇑RH.Golden.chi5 : ZMod 5 → ℂ) = RH.Lerch.chi5 := by
  have key : ∀ b : ZMod 5, quadraticChar (ZMod 5) b = RH.Lerch.tab5 b := by
    intro b
    fin_cases b <;> rfl
  funext a
  rw [RH.GoldenResidue.chi5_apply, key]
  rfl

/-- **One `L`-function.** -/
theorem LFunction_eq : DirichletCharacter.LFunction RH.Golden.chi5 = ZMod.LFunction RH.Lerch.chi5 := by
  funext s
  rw [DirichletCharacter.LFunction, chi5_eq]

/-- **The golden unit at both ends of the strip**: `L′(χ₅, 0) = log φ = (√5/2) L(χ₅, 1)`. -/
theorem golden_ends :
    HasDerivAt (DirichletCharacter.LFunction RH.Golden.chi5)
      (((Real.sqrt 5 / 2 : ℝ) : ℂ) * DirichletCharacter.LFunction RH.Golden.chi5 1) 0 := by
  rw [RH.GoldenResidue.LFunction_chi5_one, LFunction_eq]
  refine RH.Lerch.stark_five.congr_deriv ?_
  have h5 : Real.sqrt 5 ≠ 0 := (Real.sqrt_pos.2 (by norm_num)).ne'
  push_cast
  field_simp

end RH.IslandJoins
