import Vendor.Whole.Dec13.AlpogeStatements.AbcInequalityFields
import Vendor.Whole.Dec13.AlpogeStatements.AbcInequalityRationals
import Vendor.Whole.Dec13.AlpogeStatements.AbcInequalityRelative
import Vendor.Whole.Dec13.AlpogeStatements.ExtendedRiemannHypothesis
import Vendor.Whole.Dec13.AlpogeStatements.SzpiroConjecture
import Vendor.Whole.Dec13.AlpogeStatements.SzpiroConjectureSharp
import Vendor.Whole.Dec14.AbcFormalConjectures.AbcFormalConjectures
import Vendor.Whole.Dec14.ERHBridge.ERHBridge
import Vendor.Whole.Dec19.MordellWeil.NaturalAndRelativeAbc
import Vendor.Whole.Dec19.MordellWeil.WeierstrassCurveHeightOneSpectrum

/-!
# CopiesAlpoge: one definition written in two or three folders

Tom, 2026-12-30: "we have like 2-3 things of math that are the same thing". Alpöge's abc, Szpiro and ERH statements, written in `RH.AlpogeStatements` (Dec13), again in `RH.AbcFormalConjectures` (Dec14) and `RH.ERHBridge` (Dec14), and a third time in the Mordell–Weil folder (Dec19): each set is one definition. Each `copy_k : @A = @B := rfl` is checked by the kernel, so a theorem about one is a theorem about the other.
-/

namespace RH.TreeStitch.CopiesAlpoge

/-- `Alpoge.AbcInequalityRationals.AbcStatement.NaturalInequalityAt` and `RH.AbcFormalConjectures.AbcInequalityRationals.AbcStatement.NaturalInequalityAt` are one definition. -/
theorem copy_1 : @Alpoge.AbcInequalityRationals.AbcStatement.NaturalInequalityAt = @RH.AbcFormalConjectures.AbcInequalityRationals.AbcStatement.NaturalInequalityAt := rfl
/-- `Alpoge.AbcInequalityRationals.AbcStatement.NaturalInequalityAt` and `Alpoge.AbcStatement.NaturalInequalityAt` are one definition. -/
theorem copy_2 : @Alpoge.AbcInequalityRationals.AbcStatement.NaturalInequalityAt = @Alpoge.AbcStatement.NaturalInequalityAt := rfl
/-- `Alpoge.AbcInequalityFields.AbcStatement.logarithmicRadical` and `Alpoge.AbcInequalityRelative.AbcStatement.logarithmicRadical` are one definition. -/
theorem copy_3 : @Alpoge.AbcInequalityFields.AbcStatement.logarithmicRadical = @Alpoge.AbcInequalityRelative.AbcStatement.logarithmicRadical := rfl
/-- `Alpoge.AbcInequalityFields.AbcStatement.logarithmicRadical` and `Alpoge.AbcStatement.logarithmicRadical` are one definition. -/
theorem copy_4 : @Alpoge.AbcInequalityFields.AbcStatement.logarithmicRadical = @Alpoge.AbcStatement.logarithmicRadical := rfl
/-- `Alpoge.SzpiroConjecture.Corollaries.IsGloballyMinimal` and `Alpoge.SzpiroConjectureSharp.Corollaries.IsGloballyMinimal` are one definition. -/
theorem copy_5 : @Alpoge.SzpiroConjecture.Corollaries.IsGloballyMinimal = @Alpoge.SzpiroConjectureSharp.Corollaries.IsGloballyMinimal := rfl
/-- `Alpoge.SzpiroConjecture.Corollaries.IsGloballyMinimal` and `Alpoge.Corollaries.IsGloballyMinimal` are one definition. -/
theorem copy_6 : @Alpoge.SzpiroConjecture.Corollaries.IsGloballyMinimal = @Alpoge.Corollaries.IsGloballyMinimal := rfl
/-- `Alpoge.SzpiroConjecture.Corollaries.DivAt` and `Alpoge.SzpiroConjectureSharp.Corollaries.DivAt` are one definition. -/
theorem copy_7 : @Alpoge.SzpiroConjecture.Corollaries.DivAt = @Alpoge.SzpiroConjectureSharp.Corollaries.DivAt := rfl
/-- `Alpoge.SzpiroConjecture.Corollaries.DivAt` and `Alpoge.Corollaries.DivAt` are one definition. -/
theorem copy_8 : @Alpoge.SzpiroConjecture.Corollaries.DivAt = @Alpoge.Corollaries.DivAt := rfl
/-- `Alpoge.SzpiroConjecture.Corollaries.IntegralAt` and `Alpoge.SzpiroConjectureSharp.Corollaries.IntegralAt` are one definition. -/
theorem copy_9 : @Alpoge.SzpiroConjecture.Corollaries.IntegralAt = @Alpoge.SzpiroConjectureSharp.Corollaries.IntegralAt := rfl
/-- `Alpoge.SzpiroConjecture.Corollaries.IntegralAt` and `Alpoge.Corollaries.IntegralAt` are one definition. -/
theorem copy_10 : @Alpoge.SzpiroConjecture.Corollaries.IntegralAt = @Alpoge.Corollaries.IntegralAt := rfl
/-- `Alpoge.SzpiroConjecture.Corollaries.IsModelAt` and `Alpoge.SzpiroConjectureSharp.Corollaries.IsModelAt` are one definition. -/
theorem copy_11 : @Alpoge.SzpiroConjecture.Corollaries.IsModelAt = @Alpoge.SzpiroConjectureSharp.Corollaries.IsModelAt := rfl
/-- `Alpoge.SzpiroConjecture.Corollaries.IsModelAt` and `Alpoge.Corollaries.IsModelAt` are one definition. -/
theorem copy_12 : @Alpoge.SzpiroConjecture.Corollaries.IsModelAt = @Alpoge.Corollaries.IsModelAt := rfl
/-- `Alpoge.SzpiroConjecture.Corollaries.minDiscOrd` and `Alpoge.SzpiroConjectureSharp.Corollaries.minDiscOrd` are one definition. -/
theorem copy_13 : @Alpoge.SzpiroConjecture.Corollaries.minDiscOrd = @Alpoge.SzpiroConjectureSharp.Corollaries.minDiscOrd := rfl
/-- `Alpoge.SzpiroConjecture.Corollaries.minDiscOrd` and `Alpoge.Corollaries.minDiscOrd` are one definition. -/
theorem copy_14 : @Alpoge.SzpiroConjecture.Corollaries.minDiscOrd = @Alpoge.Corollaries.minDiscOrd := rfl
/-- `Alpoge.SzpiroConjecture.Corollaries.condExp` and `Alpoge.SzpiroConjectureSharp.Corollaries.condExp` are one definition. -/
theorem copy_15 : @Alpoge.SzpiroConjecture.Corollaries.condExp = @Alpoge.SzpiroConjectureSharp.Corollaries.condExp := rfl
/-- `Alpoge.SzpiroConjecture.Corollaries.condExp` and `Alpoge.Corollaries.condExp` are one definition. -/
theorem copy_16 : @Alpoge.SzpiroConjecture.Corollaries.condExp = @Alpoge.Corollaries.condExp := rfl
/-- `Alpoge.SzpiroConjecture.Corollaries.logMinDisc` and `Alpoge.SzpiroConjectureSharp.Corollaries.logMinDisc` are one definition. -/
theorem copy_17 : @Alpoge.SzpiroConjecture.Corollaries.logMinDisc = @Alpoge.SzpiroConjectureSharp.Corollaries.logMinDisc := rfl
/-- `Alpoge.SzpiroConjecture.Corollaries.logMinDisc` and `Alpoge.Corollaries.logMinDisc` are one definition. -/
theorem copy_18 : @Alpoge.SzpiroConjecture.Corollaries.logMinDisc = @Alpoge.Corollaries.logMinDisc := rfl
/-- `Alpoge.SzpiroConjecture.Corollaries.logTameCond` and `Alpoge.SzpiroConjectureSharp.Corollaries.logTameCond` are one definition. -/
theorem copy_19 : @Alpoge.SzpiroConjecture.Corollaries.logTameCond = @Alpoge.SzpiroConjectureSharp.Corollaries.logTameCond := rfl
/-- `Alpoge.SzpiroConjecture.Corollaries.logTameCond` and `Alpoge.Corollaries.logTameCond` are one definition. -/
theorem copy_20 : @Alpoge.SzpiroConjecture.Corollaries.logTameCond = @Alpoge.Corollaries.logTameCond := rfl
/-- `Alpoge.ExtendedRiemannHypothesis.Statement` and `RH.ERHBridge.ExtendedRiemannHypothesis.Statement` are one definition. -/
theorem copy_21 : @Alpoge.ExtendedRiemannHypothesis.Statement = @RH.ERHBridge.ExtendedRiemannHypothesis.Statement := rfl
/-- `Alpoge.AbcInequalityRationals.AbcStatement.AbcInequality` and `RH.AbcFormalConjectures.AbcInequalityRationals.AbcStatement.AbcInequality` are one definition. -/
theorem copy_22 : @Alpoge.AbcInequalityRationals.AbcStatement.AbcInequality = @RH.AbcFormalConjectures.AbcInequalityRationals.AbcStatement.AbcInequality := rfl

end RH.TreeStitch.CopiesAlpoge

