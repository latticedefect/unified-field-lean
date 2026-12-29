import Vendor.Whole.Dec28.HurwitzWeil.HurwitzWeil
import Vendor.Whole.Dec28.WeilDischarge.WeilDischarge

/-!
# Sato–Tate for the Hurwitz quaternion angles, on one input

`RH.HurwitzWeil` proves Deligne's bound for the forms of level 2 (`formsRamanujan_of_weil`), square-root cancellation for
the Hurwitz traces (`hurwitzRamanujan_of_weil`) and Sato–Tate for the angles of the Hurwitz quaternions of norm `p`
(`hurwitz_satoTate_of_weil`), each from two hypotheses: the Weil conjectures, `RHIntake.WeilDeligne.WeilConjecturesStatement`,
and the occurrence of the forms in cohomology, `RH.HurwitzWeil.FormsInCohomology`.

The first is AxiomMath's theorem, compiled here as `RH.WeilDischarge.weilConjectures` (`Ports/AxiomWeil`, every dimension).
Here it is discharged, so each of the three rests on the occurrence alone.
-/

set_option autoImplicit false

namespace RH.WeilWired

open RH.HurwitzWeil RH.SpinCharacters
open RH.HeckeAngleLaw (haar)

/-- **Deligne's bound for the forms of level 2**, from the occurrence alone. -/
theorem formsRamanujan_of_occurrence (hC : FormsInCohomology) : FormsRamanujan :=
  formsRamanujan_of_weil RH.WeilDischarge.weilConjectures hC

/-- **Square-root cancellation for the Hurwitz traces**, from the occurrence alone. -/
theorem hurwitzRamanujan_of_occurrence (hC : FormsInCohomology) : HurwitzRamanujan :=
  hurwitzRamanujan_of_weil RH.WeilDischarge.weilConjectures hC

/-- **Sato–Tate for the Hurwitz quaternion angles**, from the occurrence alone: the mean of a continuous `f` over the
`24(p + 1)` angles of the Hurwitz quaternions of norm `p` tends to `∫₀^π f (2/π) sin²θ dθ`. -/
theorem hurwitz_satoTate_of_occurrence (hC : FormsInCohomology) {f : ℝ → ℝ} (hf : Continuous f) :
    ∀ ε : ℝ, 0 < ε → ∃ P : ℕ, ∀ p : ℕ, p.Prime → p ≠ 2 → P ≤ p →
      |hurwitzMean p f - ∫ θ in (0 : ℝ)..Real.pi, f θ * haar θ| < ε :=
  hurwitz_satoTate_of_weil RH.WeilDischarge.weilConjectures hC hf

end RH.WeilWired

#print axioms RH.WeilWired.formsRamanujan_of_occurrence
#print axioms RH.WeilWired.hurwitzRamanujan_of_occurrence
#print axioms RH.WeilWired.hurwitz_satoTate_of_occurrence
