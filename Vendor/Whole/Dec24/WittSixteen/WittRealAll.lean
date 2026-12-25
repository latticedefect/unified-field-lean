import Mathlib
import Vendor.Whole.Dec24.WittSixteen.RealRoots
import Vendor.Whole.Dec24.WittRoots.WittReal

/-!
# Witt's classification for every even unimodular lattice of `ℝ¹⁶`

The two real halves joined: `RH.WittSixteen.rootDataR_of_evenUnimodular` (`RealRoots.lean`: every even unimodular lattice
of `ℝ¹⁶` has 480 roots) and `RH.WittRoots.wittR` (`WittRoots/WittReal.lean`, the session "Connections across Beal,
Schanuel, ABC, BSD": with 480 roots it is isometric to `E8 ⊕ E8` or `D16⁺`). The hypothesis is the tree's
`RH.GlobalShtuka.IsEvenUnimodular` at `n = 16`, written out (`RH.WittRoots.EvenUnimodR`), so this is the class clause of
`RH.GlobalShtuka.IsGenusOfLattices` at rank 16: the class map is onto and has two values.
-/

namespace RH.WittSixteen

open Matrix RH.WittRoots

/-- **Witt's classification over `ℝ`.** Every even unimodular lattice of `ℝ¹⁶` (form `½ x · y`) is isometric to
`E8 ⊕ E8` or to `D16⁺`. -/
theorem wittRank16_real (L : AddSubgroup (Fin 16 → ℝ)) (hL : EvenUnimodR L) :
    IsometricR L e8e8R ∨ IsometricR L d16R := by
  have h := rootDataR_of_evenUnimodular hL.1 hL.2
  exact wittR L hL h.finite h.card

/-- In every shell an even unimodular lattice of `ℝ¹⁶` has `480 σ₇(m)` vectors, whichever of the two it is. -/
theorem shells_real (L : AddSubgroup (Fin 16 → ℝ)) (hL : EvenUnimodR L) (m : ℕ) (hm : 1 ≤ m) :
    Set.ncard {x | x ∈ L ∧ x ⬝ᵥ x = 4 * (m : ℝ)} = 480 * ArithmeticFunction.sigma 7 m :=
  rLR_sixteen hL.1 hL.2 m hm

end RH.WittSixteen

#print axioms RH.WittSixteen.wittRank16_real
#print axioms RH.WittSixteen.shells_real
