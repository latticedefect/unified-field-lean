import Vendor.Whole.Dec28.CellDefect.Cell
import Vendor.Whole.Dec28.CurvatureBite.SharpStep
import Vendor.Whole.Dec25.YmChainJoins.BlockedLength

/-!
# The lattice's running is the defect of the cell

OpenAI's family of lattice theories runs with the slope `11 C/(24 π²)` in the logarithm of the length, `C` the Casimir of the adjoint (`YM.Gauge.slopeConstant`, `History.Selected.running`; the tree has it in `YmChainJoins.blocked_length_unbounded`).

* **`slope_from_cell`**: that number is `C/(8 π²)` times the integral of the gluons' defect over the cell of `Gr(2, 4)`. `slope_matter`: with `f` fermions and `s` scalars in the adjoint, `22 - 4 f - s` over `6`; `no_slope`: none for light, `C = 0`, and none for the amplituhedron's theory.
* **`doubling_parts`**: over one doubling, for SU(2) (`C = 8`), it is `4 log 2/π²` from the defect less `log 2/(3π²)` for the screening.
* **`bite_between`**: the unfolding's bite at weak coupling, `1/4` (`CurvatureBite.peak_step_sharp`), lies below that total and is more than ten times the screening's part.
* **`bite_beats_screening`**: at every coupling `K ≥ 1` one unfolding takes more than three times the screening's part of a doubling.

**What it is not.** The mass gap. The screening's part here is its one-loop value; that the true lattice's screening stays near it at every scale is not proved.
-/

set_option autoImplicit false

noncomputable section

namespace RH.CellDefect

open Real Set

/-- **The slope of the running is the defect of the cell**, `C/(8π²)` times its integral. -/
theorem slope_from_cell (C : ℝ) : 11 * C / (24 * π ^ 2) = C / (8 * π ^ 2) * ∫ x in (0 : ℝ)..1, density 0 0 x := by
  rw [cell_running]; field_simp; ring

/-- With `f` fermions and `s` scalars in the adjoint. -/
theorem slope_matter (C f s : ℝ) : C / (8 * π ^ 2) * ∫ x in (0 : ℝ)..1, density f s x = C * (22 - 4 * f - s) / (48 * π ^ 2) := by
  rw [cell_running]; field_simp; ring

/-- **No slope** for light, and none for the amplituhedron's theory. -/
theorem no_slope (C f s : ℝ) : (0 / (8 * π ^ 2) * ∫ x in (0 : ℝ)..1, density f s x) = 0 ∧ C / (8 * π ^ 2) * ∫ x in (0 : ℝ)..1, density 4 6 x = 0 := by
  refine ⟨by simp, by rw [slope_matter]; norm_num⟩

/-- **One doubling of SU(2)**: the defect's part less the screening's. -/
theorem doubling_parts : 11 * 8 / (24 * π ^ 2) * log 2 = 4 * log 2 / π ^ 2 - log 2 / (3 * π ^ 2) := by
  field_simp; ring

/-- **The unfolding's bite at weak coupling** is below the whole of the running and above ten times the screening. -/
theorem bite_between : (1 / 4 : ℝ) < 11 * 8 / (24 * π ^ 2) * log 2 ∧ 10 * (log 2 / (3 * π ^ 2)) < 1 / 4 := by
  constructor
  · have h := RH.YmChainJoins.drop_lt_running (C := 8) (by norm_num)
    refine lt_of_eq_of_lt ?_ h
    norm_num
  · have h1 := log_two_lt_d9
    have h2 : 9.8 < π ^ 2 := by nlinarith [pi_gt_d2]
    rw [← mul_div_assoc, div_lt_div_iff₀ (by positivity) (by norm_num)]
    linarith

/-- **At every coupling from 1 up** an unfolding takes more than three times the screening's part of a doubling. -/
theorem bite_beats_screening {K : ℝ} (hK : 1 ≤ K) : 3 * (log 2 / (3 * π ^ 2)) < K - RH.CurvatureBite.fall K := by
  have h1 := log_two_lt_d9
  have h2 : 9.8 < π ^ 2 := by nlinarith [pi_gt_d2]
  have h3 : K - RH.CurvatureBite.fall K = K / (4 * (K + 2)) := by unfold RH.CurvatureBite.fall; ring
  have h4 : 1 / 12 ≤ K / (4 * (K + 2)) := by rw [div_le_div_iff₀ (by norm_num) (by positivity)]; linarith
  have h5 : 3 * (log 2 / (3 * π ^ 2)) < 1 / 12 := by
    rw [← mul_div_assoc, div_lt_div_iff₀ (by positivity) (by norm_num)]
    linarith
  rw [h3]; linarith

end RH.CellDefect

end
