import Vendor.FLT.Definitions.Def_ModularCurve_HeckeOperator
import Vendor.FLT.Theorems.Thm_AlgebraicCurve_Divisor_correspondence_single
import P2M.Util
-- PORT: the options the Fermat repository's lakefile sets for every file (this repository's Vendor library sets none of them)
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency.types false
namespace P2MW.S_ModularCurve_mapDomain_heckeDivBar_single

open AlgebraicCurve ModularCurve

theorem solution {L : Type*} [Field L] [Algebra ℚ L] {N ℓ : ℕ} [NeZero N] [NeZero ℓ] (hα : HeckeAlphaBarIntegral L N ℓ) (hβ : HeckeBetaBarIntegral L N ℓ) [HasPrincipalDivisors L (laurentBaseChange L (modularFunctionFieldFull (N * ℓ)))] {k F' : Type*} [Field k] [Field F'] [Algebra k F'] (sp : Place L (laurentBaseChange L (modularFunctionFieldFull N)) → Place k F') (v : Place L (laurentBaseChange L (modularFunctionFieldFull N))) (n : ℤ) :
    Finsupp.mapDomain sp (heckeDivBar hα hβ (Finsupp.single v n)) = ∑ W ∈ Place.fiberAlong (heckeBetaBar L N ℓ) hβ v, Finsupp.single (sp (W.restrictAlong (heckeAlphaBar L N ℓ) hα)) (n * (W.ramificationIndexAlong (heckeBetaBar L N ℓ) : ℤ) * (W.inertiaDegAlong (heckeAlphaBar L N ℓ) hα : ℤ)) := by
  rw [heckeDivBar, Divisor.correspondence_single, Finsupp.mapDomain_finsetSum]
  simp only [Finsupp.mapDomain_single]
