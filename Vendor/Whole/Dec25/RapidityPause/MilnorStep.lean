import Vendor.Whole.Dec24.PlaneJoins.ThetaPair
import Vendor.Whole.Dec24.D16Rung.TwoTableD

/-!
# The step from `E8 ⊕ E8` to `D16⁺` at `p = 2`: the spectrum of the space is blind to it, the spectrum of the step is not

The author of the note, 2026-12-25: "E8+E8 and D16+ are neighbours at p = 2, but they have the same spectrum (Milnor 1964). So a purely
spectral reading would not see that step."

* `milnor_step`: both halves of the sentence, joined from the record. The two lattices are not isometric and have the same number of
  vectors in every shell and the same theta function (`RH.PlaneJoins.theta_pair`), so the two flat tori have one spectrum; and
  `18225` of the `32895` neighbours of `E8 ⊕ E8` at `2` are `D16⁺` (`RH.D16Rung.count2_certH`).
* **`step_eigen`**: the neighbour step at `2` itself, on functions of the two classes, has the eigenvalue `1800` on `(405, −286)`, beside
  `32895` on the constants. That function takes different values on the two lattices: the spectrum of the step sees the pair.
-/

set_option autoImplicit false

namespace RH.RapidityPause

open RH.PlaneJoins RH.D16Rung RH.AbsoluteShtuka RH.OpenAIERH.Tensor RH.CodeLadder RH.LeechLattice RH.GluedGenus RH.Rank16Holonomy

/-- **Milnor's pair is one step apart at `2`**: not isometric, one theta function, and `18225` of `32895` neighbours. -/
theorem milnor_step :
    ¬ IsIsom (latA d16Gen) (latA H2) ∧ (∀ m, rL (latA d16Gen) m = rL (latA H2) m) ∧
      (∀ τ : UpperHalfPlane, thetaA d16Gen τ = thetaA H2 τ) ∧
      count2 certH 1 = 18225 ∧ d16Neighbours 2 = 32895 :=
  ⟨theta_pair.1, theta_pair.2.1, fun τ => (theta_pair.2.2.2.1 τ).1.trans (theta_pair.2.2.2.1 τ).2.symm, count2_certH.2, d16Neighbours_two⟩

/-- **The step at `2` separates them**: eigenvalue `1800` on `(405, −286)`, and the row sum `32895` on the constants. -/
theorem step_eigen :
    (∀ i, ∑ j, (latNbr 2 i j : ℤ) * (![405, -286] : Fin 2 → ℤ) j = 1800 * (![405, -286] : Fin 2 → ℤ) i) ∧
      ∀ i, ∑ j, (latNbr 2 i j : ℤ) * 1 = 32895 := by
  rw [latNbr_two]
  constructor <;> intro i <;> fin_cases i <;> simp [nbr16Two, Fin.sum_univ_two]

end RH.RapidityPause
