module
-- PORT: AndrewVSutherland/alpoge-anon-claude @91ea0fd9, projects/10-szpiro-over-rationals/src/P/SzpiroConjecture/CanonicalHeightBounds/CorollariesCondition2.lean
-- (Apache-2.0; Lean proofs attributed to Levent Alpöge, an anonymous collaborator and Claude). Written by
-- intake/raw/plans_2026-12-19/mordell_weil/prepare.py; the lines marked `-- PORT:` are the only changes.
public import Vendor.Whole.Dec19.MordellWeil.NegCubicDiscr  -- PORT: their `P.SzpiroConjecture.CanonicalHeightBounds.NegCubicDiscr`

@[expose] public section

namespace Alpoge  -- PORT: every name of this file is under `Alpoge`

namespace Corollaries

def CorollariesCondition_422 : Prop :=
  TendstoNaiveHeightCondition → NaiveHeightLogMaxCondition → IsOfFinAddOrderCondition → PrimeConditionLogMaxCondition → PrimeConditionIsOfFinAddOrder

theorem corollariesInProof_281 (hL : TendstoNaiveHeightCondition) (h : CorollariesCondition_422) :
    CorollariesCondition_111 :=
  fun hC hZImpl cardCondition_62 ↦ h hL hC hZImpl cardCondition_62

end Corollaries

end Alpoge  -- PORT: see the namespace line
