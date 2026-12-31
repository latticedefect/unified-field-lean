import Vendor.Whole.Dec30.TreeStitch.Supply
import Vendor.Whole.Dec14.FreyStitch.FreyStitch
import Vendor.Whole.Dec14.FreyStitch.FreyModularity
import Vendor.Whole.Dec14.AbcEffective.AbcEffective
import Vendor.Whole.Dec25.InputJoins.Modularity
import Vendor.Whole.Dec19.MordellWeil.AbcStatementQualitativeNaturalAbc
import Vendor.Whole.Dec19.MordellWeil.HaffineLogLogHdisc
import Vendor.Whole.Dec19.MordellWeil.QualitativeNaturalAbc
import Vendor.Whole.Dec24.FourRows.FourRows
import Vendor.Whole.Dec19.SelbergCounterexample.SelbergZerosFull
import Vendor.Whole.Dec23.RootFill.RootFill
import Vendor.Whole.Dec24.SorryFill.Hasse3375
import Vendor.Whole.Dec28.SqrtNegSeven.Cm7Split
import Vendor.Whole.Dec25.NumberFieldAbc.Certificates
import OAI.NumberTheory.ABC.Effective.Line.Nonvanishing

/-!
# ArithCopies

Arithmetic copies tied to their proofs: Frey's Szpiro inequality and semistable modularity (`RH.FreyStitch`), the
qualitative abc and Szpiro corollaries of Alpöge's Mordell–Weil folder (`Alpoge.Corollaries`, from `RH.FourRows`), Selberg's
Theorem 11 (`SelbergZeros`, from `RH.RootFill`), the record's `hasse_3375` (`RH.SorryFill`, from `RH.SorryFill.ClosedPolynomial.sqrtNegSevenEnd`
in `Cm7Split`), and the number-field abc certificates (`RH.NumberFieldAbc`, from OpenAI's nonvanishing on the line).

Each `supply` line adds one theorem, checked by the kernel; the hypotheses not proved anywhere stay as their source states them.
-/

namespace RH.TreeStitch.ArithCopies

supply RH.FreyStitch.conjecture_of_freySzpiro using RH.AbcEffective.freySzpiro_effective RH.InputJoins.Modularity.semistableModularity RH.FourRows.qualitativeNaturalAbc RH.FourRows.szpiro_of_abc RH.RootFill.SelbergZeros.theorem11 RH.SorryFill.ClosedPolynomial.sqrtNegSevenEnd OAI.NumberTheory.ABC.Effective.Line.nonvanishing as conjecture_of_freySzpiro
supply RH.FreyStitch.no_freyPackage using RH.AbcEffective.freySzpiro_effective RH.InputJoins.Modularity.semistableModularity RH.FourRows.qualitativeNaturalAbc RH.FourRows.szpiro_of_abc RH.RootFill.SelbergZeros.theorem11 RH.SorryFill.ClosedPolynomial.sqrtNegSevenEnd OAI.NumberTheory.ABC.Effective.Line.nonvanishing as no_freyPackage
supply Alpoge.Corollaries.abcStatementQualitativeNaturalAbc using RH.AbcEffective.freySzpiro_effective RH.InputJoins.Modularity.semistableModularity RH.FourRows.qualitativeNaturalAbc RH.FourRows.szpiro_of_abc RH.RootFill.SelbergZeros.theorem11 RH.SorryFill.ClosedPolynomial.sqrtNegSevenEnd OAI.NumberTheory.ABC.Effective.Line.nonvanishing as abcStatementQualitativeNaturalAbc
supply Alpoge.Corollaries.haffineLogLogHdisc using RH.AbcEffective.freySzpiro_effective RH.InputJoins.Modularity.semistableModularity RH.FourRows.qualitativeNaturalAbc RH.FourRows.szpiro_of_abc RH.RootFill.SelbergZeros.theorem11 RH.SorryFill.ClosedPolynomial.sqrtNegSevenEnd OAI.NumberTheory.ABC.Effective.Line.nonvanishing as haffineLogLogHdisc
supply Alpoge.Corollaries.qualitativeNaturalAbc_15 using RH.AbcEffective.freySzpiro_effective RH.InputJoins.Modularity.semistableModularity RH.FourRows.qualitativeNaturalAbc RH.FourRows.szpiro_of_abc RH.RootFill.SelbergZeros.theorem11 RH.SorryFill.ClosedPolynomial.sqrtNegSevenEnd OAI.NumberTheory.ABC.Effective.Line.nonvanishing as qualitativeNaturalAbc_15
supply SelbergZeros.Theorem11.realCounterexample using RH.AbcEffective.freySzpiro_effective RH.InputJoins.Modularity.semistableModularity RH.FourRows.qualitativeNaturalAbc RH.FourRows.szpiro_of_abc RH.RootFill.SelbergZeros.theorem11 RH.SorryFill.ClosedPolynomial.sqrtNegSevenEnd OAI.NumberTheory.ABC.Effective.Line.nonvanishing as realCounterexample
supply SelbergZeros.Theorem11.refutes using RH.AbcEffective.freySzpiro_effective RH.InputJoins.Modularity.semistableModularity RH.FourRows.qualitativeNaturalAbc RH.FourRows.szpiro_of_abc RH.RootFill.SelbergZeros.theorem11 RH.SorryFill.ClosedPolynomial.sqrtNegSevenEnd OAI.NumberTheory.ABC.Effective.Line.nonvanishing as refutes
supply RH.SorryFill.ClosedPolynomial.hasse_3375_of_sqrtNegSevenEnd using RH.AbcEffective.freySzpiro_effective RH.InputJoins.Modularity.semistableModularity RH.FourRows.qualitativeNaturalAbc RH.FourRows.szpiro_of_abc RH.RootFill.SelbergZeros.theorem11 RH.SorryFill.ClosedPolynomial.sqrtNegSevenEnd OAI.NumberTheory.ABC.Effective.Line.nonvanishing as hasse_3375_of_sqrtNegSevenEnd
supply RH.NumberFieldAbc.certificatesR using RH.AbcEffective.freySzpiro_effective RH.InputJoins.Modularity.semistableModularity RH.FourRows.qualitativeNaturalAbc RH.FourRows.szpiro_of_abc RH.RootFill.SelbergZeros.theorem11 RH.SorryFill.ClosedPolynomial.sqrtNegSevenEnd OAI.NumberTheory.ABC.Effective.Line.nonvanishing as certificatesR
same_statement RH.TreeStitch.ArithCopies.refutes SelbergZeros.not_selbergGRH as refutes_same

end RH.TreeStitch.ArithCopies

#print axioms RH.TreeStitch.ArithCopies.conjecture_of_freySzpiro
#print axioms RH.TreeStitch.ArithCopies.no_freyPackage
#print axioms RH.TreeStitch.ArithCopies.abcStatementQualitativeNaturalAbc
#print axioms RH.TreeStitch.ArithCopies.haffineLogLogHdisc
#print axioms RH.TreeStitch.ArithCopies.qualitativeNaturalAbc_15
#print axioms RH.TreeStitch.ArithCopies.realCounterexample
#print axioms RH.TreeStitch.ArithCopies.refutes
#print axioms RH.TreeStitch.ArithCopies.hasse_3375_of_sqrtNegSevenEnd
#print axioms RH.TreeStitch.ArithCopies.certificatesR
