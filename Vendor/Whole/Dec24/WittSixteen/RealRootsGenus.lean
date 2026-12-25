import Mathlib
import Vendor.Whole.Dec15.GlobalShtuka.GlobalShtuka
import Vendor.Whole.Dec24.WittSixteen.RealRoots

/-!
# `RootDataR` from `RH.GlobalShtuka.IsEvenUnimodular`

Tom, 2026-12-25 (the `WittRank16` job). `RH.WittSixteen.rootDataR_of_evenUnimodular` and `rLR_sixteen` (`RealRoots.lean`,
which does not import `GlobalShtuka`) with the hypothesis in the form of `RH.GlobalShtuka.IsEvenUnimodular`
(`GlobalShtuka.lean:781`): the roots and the theta clause of `IsGenusOfLattices` at rank 16.
-/

namespace RH.WittSixteen

/-- `RootDataR` for every even unimodular lattice of `ℝ¹⁶` in the sense of `RH.GlobalShtuka.IsEvenUnimodular`. -/
theorem rootDataR_of_isEvenUnimodular {L : AddSubgroup (Fin 16 → ℝ)} (hL : RH.GlobalShtuka.IsEvenUnimodular L) :
    RootDataR L := rootDataR_of_evenUnimodular hL.1 hL.2

/-- The theta clause of `RH.GlobalShtuka.IsGenusOfLattices` at rank 16: `#{x ∈ L : x · x = 4m} = 480 σ₇(m)`, `m ≥ 1`. -/
theorem rLR_sixteen_of_isEvenUnimodular {L : AddSubgroup (Fin 16 → ℝ)} (hL : RH.GlobalShtuka.IsEvenUnimodular L)
    (m : ℕ) (hm : 1 ≤ m) : Set.ncard {x | x ∈ L ∧ x ⬝ᵥ x = 4 * (m : ℝ)} = 480 * ArithmeticFunction.sigma 7 m :=
  rLR_sixteen hL.1 hL.2 m hm

end RH.WittSixteen

#print axioms RH.WittSixteen.rootDataR_of_isEvenUnimodular
#print axioms RH.WittSixteen.rLR_sixteen_of_isEvenUnimodular
