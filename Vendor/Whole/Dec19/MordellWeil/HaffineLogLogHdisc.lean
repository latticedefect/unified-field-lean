module
-- PORT: AndrewVSutherland/alpoge-anon-claude @91ea0fd9, projects/10-szpiro-over-rationals/src/P/SzpiroConjecture/CanonicalHeightBounds/HaffineLogLogHdisc.lean
-- (Apache-2.0; Lean proofs attributed to Levent Alpöge, an anonymous collaborator and Claude). Written by
-- intake/raw/plans_2026-12-19/mordell_weil/prepare.py; the lines marked `-- PORT:` are the only changes.
public import Vendor.Whole.Dec19.MordellWeil.HEHaffine  -- PORT: their `P.SzpiroConjecture.CanonicalHeightBounds.HEHaffine`
public import Vendor.Whole.Dec19.MordellWeil.CorollariesCondition2  -- PORT: their `P.SzpiroConjecture.CanonicalHeightBounds.CorollariesCondition2`
public import Vendor.Whole.Dec19.MordellWeil.HzeroWeierstrassCurve  -- PORT: their `P.SzpiroConjecture.CanonicalHeightBounds.HzeroWeierstrassCurve`
public import Vendor.Whole.Dec19.MordellWeil.LogMaxHstep  -- PORT: their `P.SzpiroConjecture.CanonicalHeightBounds.LogMaxHstep`
public import Vendor.Whole.Dec19.MordellWeil.PowIdentityAddIdentity  -- PORT: their `P.SzpiroConjecture.CanonicalHeightBounds.PowIdentityAddIdentity`
public import Vendor.Whole.Dec19.MordellWeil.NormPosIffEqOrNe  -- PORT: their `P.SzpiroConjecture.CanonicalHeightBounds.NormPosIffEqOrNe`
public import Vendor.Whole.Dec19.MordellWeil.GcdGcdDvdLeft  -- PORT: their `P.SzpiroConjecture.CanonicalHeightBounds.GcdGcdDvdLeft`
public import Vendor.Whole.Dec19.MordellWeil.OneNeZeroXRep  -- PORT: their `P.SzpiroConjecture.CanonicalHeightBounds.OneNeZeroXRep`
public import Vendor.Whole.Dec19.MordellWeil.NotIsCoprimeZeroZero  -- PORT: their `P.SzpiroConjecture.CanonicalHeightBounds.NotIsCoprimeZeroZero`
public import Vendor.Whole.Dec19.MordellWeil.PowDivisibilityPowLePowRight  -- PORT: their `P.SzpiroConjecture.CanonicalHeightBounds.PowDivisibilityPowLePowRight`
public import Vendor.Whole.Dec19.MordellWeil.PrimePadicValInt  -- PORT: their `P.SzpiroConjecture.CanonicalHeightBounds.PrimePadicValInt`
public import Vendor.Whole.Dec19.MordellWeil.HpropHdet  -- PORT: their `P.SzpiroConjecture.CanonicalHeightBounds.HpropHdet`
public import Vendor.Whole.Dec19.MordellWeil.MaxLogMax  -- PORT: their `P.SzpiroConjecture.CanonicalHeightBounds.MaxLogMax`
public import Vendor.Whole.Dec19.MordellWeil.CastRingHomMvPolynomial  -- PORT: their `P.SzpiroConjecture.CanonicalHeightBounds.CastRingHomMvPolynomial`
public import Vendor.Whole.Dec19.MordellWeil.Corollaries4  -- PORT: their `P.SzpiroConjecture.CanonicalHeightBounds.Corollaries4`
public import Vendor.Whole.Dec19.MordellWeil.LogLogMax  -- PORT: their `P.SzpiroConjecture.CanonicalHeightBounds.LogLogMax`
public import Vendor.Whole.Dec19.MordellWeil.SubmoduleExtSublatticeSub  -- PORT: their `P.SzpiroConjecture.CanonicalHeightBounds.SubmoduleExtSublatticeSub`
public import Vendor.Whole.Dec19.MordellWeil.HaffineLog  -- PORT: their `P.SzpiroConjecture.CanonicalHeightBounds.HaffineLog`
public import Vendor.Whole.Dec19.MordellWeil.LogMaxSubset  -- PORT: their `P.SzpiroConjecture.CanonicalHeightBounds.LogMaxSubset`
public import Vendor.Whole.Dec19.MordellWeil.OnePosLog  -- PORT: their `P.SzpiroConjecture.CanonicalHeightBounds.OnePosLog`
public import Vendor.Whole.Dec19.MordellWeil.PrimePadicValuation  -- PORT: their `P.SzpiroConjecture.CanonicalHeightBounds.PrimePadicValuation`
public import Vendor.Whole.Dec19.MordellWeil.TotalWeightLog  -- PORT: their `P.SzpiroConjecture.CanonicalHeightBounds.TotalWeightLog`
public import Vendor.Whole.Dec19.MordellWeil.HsubDepth  -- PORT: their `P.SzpiroConjecture.CanonicalHeightBounds.HsubDepth`
public import Vendor.Whole.Dec19.MordellWeil.GcdDvdLeftGcdDvdRight  -- PORT: their `P.SzpiroConjecture.CanonicalHeightBounds.GcdDvdLeftGcdDvdRight`
public import Vendor.Whole.Dec19.MordellWeil.SubEqAddNeg  -- PORT: their `P.SzpiroConjecture.CanonicalHeightBounds.SubEqAddNeg`
public import Vendor.Whole.Dec19.MordellWeil.AddEquivOfBijective  -- PORT: their `P.SzpiroConjecture.CanonicalHeightBounds.AddEquivOfBijective`
public import Vendor.Whole.Dec19.MordellWeil.PushNot  -- PORT: their `P.SzpiroConjecture.CanonicalHeightBounds.PushNot`
public import Vendor.Whole.Dec19.MordellWeil.Corollaries  -- PORT: their `P.SzpiroConjecture.CanonicalHeightBounds.Corollaries`
public import Vendor.Whole.Dec19.MordellWeil.LogHdisc  -- PORT: their `P.SzpiroConjecture.CanonicalHeightBounds.LogHdisc`
public import Vendor.Whole.Dec19.MordellWeil.RangeFilter  -- PORT: their `P.SzpiroConjecture.CanonicalHeightBounds.RangeFilter`
public import Vendor.Whole.Dec19.MordellWeil.HDPowIdentity  -- PORT: their `P.SzpiroConjecture.CanonicalHeightBounds.HDPowIdentity`
public import Vendor.Whole.Dec19.MordellWeil.Corollaries3  -- PORT: their `P.SzpiroConjecture.CanonicalHeightBounds.Corollaries3`

@[expose] public section

namespace Alpoge  -- PORT: every name of this file is under `Alpoge`

namespace Corollaries

theorem hpropHdetHsubDepth (h : PrimeConditionMaxCondition_2) : PrimeConditionIsOfFinAddOrder :=
  hEInProof_3 powIdentityAddIdentity oneNeZeroXRep gcdGcdDvdLeft
    normPosIffEqOrNe castRingHomMvPolynomial_2 hpropHdet
    powDivisibilityPowLePowRight gcdDvdLeftGcdDvdRight maxLogMax
    primePadicValInt notIsCoprimeZeroZero logMaxHstep
    subEqAddNeg_3 hsubDepth hzeroWeierstrassCurve
    primePadicValuation onePosLog submoduleExtSublatticeSub
    (corollariesInProof_281 powIdentityAddIdentity.1 logMaxSubset) h

theorem corollariesInProof_527 (h : PrimeConditionMaxCondition_2) : PrimeConditionIsOfFinAddOrder_9 :=
  logLogMax (hpropHdetHsubDepth h)

theorem hpropHdetHsubDepth_2 (h : PrimeConditionMaxCondition_2) : IsOfFinAddOrderAddOrderOfCondition_2 :=
  primeConditionFrame powIdentityAddIdentity oneNeZeroXRep gcdGcdDvdLeft
    normPosIffEqOrNe castRingHomMvPolynomial_2 hpropHdet
    powDivisibilityPowLePowRight gcdDvdLeftGcdDvdRight maxLogMax
    primePadicValInt notIsCoprimeZeroZero logMaxHstep
    subEqAddNeg_3 hsubDepth hzeroWeierstrassCurve
    primePadicValuation onePosLog corollariesInProof_272
    corollariesInProof_126 pushNotInProof_7 hDPowIdentity_2 h

theorem rangeFilter_35 (h : PrimeConditionMaxCondition_2) : IsOfFinAddOrderCardCondition_2 :=
  rangeFilter_34 oneNeZeroXRep (hpropHdetHsubDepth_2 h)

theorem rangeFilter_36 (h : PrimeConditionMaxCondition_2) (hL : LogMaxCondition_2) :
    PrimeConditionAddSubgroupCondition_2 :=
  corollariesInProof_330 hL (hpropHdetHsubDepth h)
    (logMaxHstep powIdentityAddIdentity.1 oneNeZeroXRep gcdGcdDvdLeft
      normPosIffEqOrNe)
    powIdentityAddIdentity.2.2.1 powIdentityAddIdentity.2.1 (rangeFilter_35 h)

theorem haffineLogLogHdisc (hM : WeierstrassCurveIsGloballyMinimal_2) (h : PrimeConditionMaxCondition_2) :
    WeierstrassCurveIsGloballyMinimal_24 :=
  haffineLog (hpropHdetHsubDepth h)
    (logHdisc hM addEquivOfBijective_2) powIdentityAddIdentity
    totalWeightLog

end Corollaries

end Alpoge  -- PORT: see the namespace line
