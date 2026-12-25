import Vendor.Whole.Dec14.BealBridge.BealBridge
import Vendor.Whole.Dec14.FreyStitch.Conductor
import Vendor.Whole.Dec13.AlpogeStatements.SerreUniformityQuestion

/-!
# E1, E4 on the Fermat tree's Frey curve: the hypotheses drop, because there is no Frey package

**Used by name.** `RH.BealBridge.isEmpty_freyPackage` (`Vendor/Whole/Dec14/BealBridge/BealBridge.lean`: OpenAI's Beal gives
Fermat over `ℤ`, so `FreyPackage`, the Fermat tree's `aᵖ + bᵖ = cᵖ` with `p ≥ 5`, `Vendor/FLT/Definitions/
Def_FLTPrelim_FreyPackage.lean`, is empty); `RH.FreyStitch.szpiro_frey_of_overRationals` and its statement
(`Vendor/Whole/Dec14/FreyStitch/Conductor.lean`); Alpöge's `GaloisImages.Full`.

**New here, and what it is worth.** The theorems of the Frey route stated on `P : FreyPackage` lose every hypothesis, but
only because they are about an empty type: `szpiro_frey_package` is `szpiro_frey_of_overRationals` without
`OverRationals`, and `freyCurve_full` is the full mod-`p` image of `P.freyCurve` at every `p`, with no bound and no
hypothesis. Both are vacuous; they are recorded so that the record does not list them as open. The content for Frey curves
that exist is in `SerreFreyImage.lean` (`freyAB_full`) and `SerreFreySzpiro.lean` (`szpiro_freyAB`).
-/

set_option autoImplicit false

namespace RH.InputJoins.SerreFrey

/-- `szpiro_frey_of_overRationals` with no hypothesis. **Vacuous**: there is no Frey package (`isEmpty_freyPackage`). -/
theorem szpiro_frey_package (n : ℕ) (P : FreyPackage) (B : ℝ)
    (_hB : B = Alpoge.SzpiroConjecture.Corollaries.sizeRoot (1 / ((n + 5 : ℕ) + 1))
      (Alpoge.SzpiroConjecture.Arithmetic.ExplicitConstantsForm.integerConstant (n + 5))
      (OAI.NumberTheory.ABC.radical (P.a * P.b * P.c).natAbs)) :
    ((max (max (|P.freyCurveInt.c₄| ^ 3) (P.freyCurveInt.c₆ ^ 2)) (1728 * |P.freyCurveInt.Δ|) : ℤ) : ℝ) ≤
      B ^ 12 :=
  (RH.BealBridge.isEmpty_freyPackage.false P).elim

/-- The Fermat tree's Frey curve has full mod-`p` image at every `p`, with no hypothesis. **Vacuous**, as above. -/
theorem freyCurve_full (P : FreyPackage) (p : ℕ) :
    Alpoge.SerreUniformityQuestion.GaloisImages.Full P.freyCurve p :=
  (RH.BealBridge.isEmpty_freyPackage.false P).elim

end RH.InputJoins.SerreFrey

#print axioms RH.BealBridge.isEmpty_freyPackage
#print axioms RH.FreyStitch.szpiro_frey_of_overRationals
#print axioms RH.InputJoins.SerreFrey.szpiro_frey_package
#print axioms RH.InputJoins.SerreFrey.freyCurve_full
