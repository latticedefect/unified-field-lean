module
-- PORT: AndrewVSutherland/alpoge-anon-claude @91ea0fd9, projects/10-szpiro-over-rationals/src/P/SzpiroConjecture/MinimalDiscriminants/AbcStatementQualitativeNaturalAbc.lean
-- (Apache-2.0; Lean proofs attributed to Levent Alpöge, an anonymous collaborator and Claude). Written by
-- intake/raw/plans_2026-12-19/mordell_weil/prepare.py; the lines marked `-- PORT:` are the only changes.
public import Vendor.Whole.Dec19.MordellWeil.QualitativeNaturalAbc  -- PORT: their `P.SzpiroConjecture.MinimalDiscriminants.QualitativeNaturalAbc`
public import Vendor.Whole.Dec19.MordellWeil.GcdGcdPosOfNeZeroLeft  -- PORT: their `P.SzpiroConjecture.MinimalDiscriminants.GcdGcdPosOfNeZeroLeft`
public import Vendor.Whole.Dec19.MordellWeil.SubNeZeroMax  -- PORT: their `P.SzpiroConjecture.MinimalDiscriminants.SubNeZeroMax`
public import Vendor.Whole.Dec19.MordellWeil.AddPos  -- PORT: their `P.SzpiroConjecture.MinimalDiscriminants.AddPos`
public import Vendor.Whole.Dec19.MordellWeil.SubNeZeroOneLeIffNeZero  -- PORT: their `P.SzpiroConjecture.MinimalDiscriminants.SubNeZeroOneLeIffNeZero`
public import Vendor.Whole.Dec19.MordellWeil.DivLtIffMax  -- PORT: their `P.SzpiroConjecture.MinimalDiscriminants.DivLtIffMax`
public import Vendor.Whole.Dec19.MordellWeil.CRelationKey  -- PORT: their `P.SzpiroConjecture.MinimalDiscriminants.CRelationKey`
public import Vendor.Whole.Dec19.MordellWeil.OnePosFindGreatest  -- PORT: their `P.SzpiroConjecture.MinimalDiscriminants.OnePosFindGreatest`
public import Vendor.Whole.Dec19.MordellWeil.DivPosDivLtIff  -- PORT: their `P.SzpiroConjecture.MinimalDiscriminants.DivPosDivLtIff`
public import Vendor.Whole.Dec19.MordellWeil.LeTransMax  -- PORT: their `P.SzpiroConjecture.MinimalDiscriminants.LeTransMax`
public import Vendor.Whole.Dec19.MordellWeil.OnePosFiniteIcc  -- PORT: their `P.SzpiroConjecture.MinimalDiscriminants.OnePosFiniteIcc`
public import Vendor.Whole.Dec19.MordellWeil.OnePosFinrank  -- PORT: their `P.SzpiroConjecture.MinimalDiscriminants.OnePosFinrank`

@[expose] public section

namespace Alpoge  -- PORT: every name of this file is under `Alpoge`

namespace Corollaries

theorem oneBoundAddPos : QualitativeNaturalAbcCondition_17 :=
  oneBound_148 gcdGcdPosOfNeZeroLeft subNeZeroMax addPos_6

theorem oneBound_152 : QualitativeNaturalAbcCondition_31 :=
  oneBound_236 gcdGcdPosOfNeZeroLeft subNeZeroOneLeIffNeZero divLtIffMax

theorem oneBound_96 : QualitativeNaturalAbcCondition :=
  oneBound_172 gcdGcdPosOfNeZeroLeft subNeZeroOneLeIffNeZero cRelationKey
    onePosFindGreatest divPosDivLtIff

theorem oneBound_451 : QualitativeNaturalAbcCondition_21 :=
  corollariesInProof_331 oneBound_96 leTransMax

theorem abcStatementQualitativeNaturalAbc : AbcStatement.QualitativeNaturalAbc → WeierstrassCurveIsGloballyMinimal_21 :=
  qualitativeNaturalAbc_15 oneBound_96 onePosFiniteIcc

end Corollaries

end Alpoge  -- PORT: see the namespace line
