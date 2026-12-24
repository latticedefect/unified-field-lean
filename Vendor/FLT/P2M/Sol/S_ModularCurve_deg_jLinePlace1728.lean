import Mathlib
import Vendor.FLT.Definitions.Def_ModularCurve_JLinePlaces
import Vendor.FLT.Definitions.Def_AlgebraicCurve_DivisorPushPull
import Vendor.FLT.Definitions.Def_ModularCurve_GenusNumerics
import P2M.Util
-- PORT: the options the Fermat repository's lakefile sets for every file (this repository's Vendor library sets none of them)
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency.types false
namespace P2MW.S_ModularCurve_deg_jLinePlace1728

set_option autoImplicit false

open IntermediateField AlgebraicCurve AlgebraicCurve.RationalFunctionField

attribute [local instance 2000] RatFunc.instAlgebraOfPolynomial
attribute [local instance] ModularCurve.instDecidableEqRatFuncRat

theorem solution : ModularCurve.jLinePlace1728.deg = 1 := by
  unfold ModularCurve.jLinePlace1728
  rw [Place.deg_congrRingEquiv]
  exact deg_placeOfPoint ℚ 1728
