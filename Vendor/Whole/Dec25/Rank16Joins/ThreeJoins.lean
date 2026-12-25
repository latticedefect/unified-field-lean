import Mathlib
import Vendor.Whole.Dec25.Rank16Joins.CountThree
import Vendor.Whole.Dec25.Rank16Joins.GenusRatio
import Vendor.Whole.Dec24.WittSixteen.Witt

/-!
# `CountCL` at `p = 3`, and what it gives

`RH.Rank16Joins.genusNbr_three` (`CountThree.lean`): `E8 ⊕ E8` has `4147200` 3-neighbours in the class of `D16⁺`, from the
lattices. Here it is joined to the rank-16 rung's statements.

* **`nbCount_three`**: as lattices, `N₃(E8 ⊕ E8, D16⁺) = 4147200` (`RH.WittSixteen.genusNbr_zero_one'`).
* **`countCLAt_three`**: `CountCL` at `p = 3` (`RH.Rank16Joins.CountCLAt`, `GenusRatio.lean`), with
  `RH.Rank16Holonomy.tau_three_vendored`; **`countCLAt_lattices`**: `CountCL` at `2` and `3`.
* `cuspT_three`: `t(3) = 10240`; **`tau_three_of_lattice`**: `τ(3) = 1 + 3¹¹ − 691 t(3)/40 = 252`, read from the count.
* **`r16_three`**: the rank-16 walk's spectral ratio at 3 is `315/22427`; `r16_three_eq_mu`: it is `|mu16 3| / N16 3`.
-/

set_option autoImplicit false

namespace RH.Rank16Joins

open Finset Matrix RH.OpenAIERH.Tensor RH.CodeLadder RH.D16Rung RH.GluedGenus RH.Rank16Holonomy

/-- The same, counted as lattices: `N₃(E8 ⊕ E8, D16⁺) = 4147200`. -/
theorem nbCount_three : nbCount 3 (latA H2) (latA d16Gen) = 4147200 := by
  rw [← RH.WittSixteen.genusNbr_zero_one' (p := 3) (by decide), genusNbr_three]

/-- **`CountCL` at `p = 3`, proved from the lattices**: `405 (1 + 3 + 9 + 27)(1 + 3¹¹ − τ(3))/691 = 4147200`. -/
theorem countCLAt_three : CountCLAt genusNbr 3 := by
  unfold CountCLAt
  rw [show (rank16 genusNbr).nbr 3 0 1 = genusNbr 3 0 1 from by simp [rank16], genusNbr_three, tau_three_vendored]
  norm_num

/-- `CountCL` holds for the lattices' own counts at `p = 2` and `p = 3`. -/
theorem countCLAt_lattices : CountCLAt genusNbr 2 ∧ CountCLAt genusNbr 3 := ⟨countCLAt_two genusNbr, countCLAt_three⟩

/-- `t(3) = 4147200 / 405 = 10240`. -/
theorem cuspT_three : cuspT genusNbr 3 = 10240 := by
  show (rank16 genusNbr).nbr 3 0 1 / 405 = 10240
  rw [show (rank16 genusNbr).nbr 3 0 1 = genusNbr 3 0 1 from by simp [rank16], genusNbr_three]

/-- **`τ(3) = 252` read from the 3-neighbours of `E8 ⊕ E8`**: `τ(3) = 1 + 3¹¹ − 691 t(3)/40`, with `t(3) = 10240` the
lattices' count over 405. -/
theorem tau_three_of_lattice : (tau 3 : ℚ) = 1 + 3 ^ 11 - 691 * (cuspT genusNbr 3 : ℚ) / 40 ∧ tau 3 = 252 := by
  refine ⟨?_, tau_three_vendored⟩
  rw [cuspT_three, tau_three_vendored]
  norm_num

/-- **The rank-16 walk's ratio at 3**: `r16 3 = |mu16 3| / N16 3 = 100800 / 7176640 = 315/22427`. -/
theorem r16_three : r16 3 = 315 / 22427 := by
  rw [r16, cuspT_three, show d16Neighbours 3 = 7176640 from by decide]
  norm_num [abs_of_pos]

theorem r16_three_eq_mu : r16 3 = |((mu16 3 : ℚ) : ℝ)| / ((N16 3 : ℚ) : ℝ) :=
  r16_of_countCLAt (by decide) countCLAt_three

end RH.Rank16Joins

#print axioms RH.Rank16Joins.nbCount_three
#print axioms RH.Rank16Joins.countCLAt_three
#print axioms RH.Rank16Joins.countCLAt_lattices
#print axioms RH.Rank16Joins.cuspT_three
#print axioms RH.Rank16Joins.tau_three_of_lattice
#print axioms RH.Rank16Joins.r16_three
#print axioms RH.Rank16Joins.r16_three_eq_mu
