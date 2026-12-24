import Definitions.Def_U64_ModularCurve_ssPlaces_finite
import Definitions.Def_U64_ModularCurve_smulCommClass_JZero_of_heckeOperatorsCommuteBar
import Definitions.Def_U64_ModularCurve_one_le_placeWidthChar_of_mem_ssPlaces
import Vendor.Whole.Nov19.FltRamanujan.ModularCurve_ssPlaces_nonempty
import Vendor.FLT.Theorems.Thm_ModularCurve_ssPlaces_finite
import Vendor.FLT.Theorems.Thm_ModularCurve_smulCommClass_JZero_of_heckeOperatorsCommuteBar
import Vendor.FLT.Theorems.Thm_ModularCurve_one_le_placeWidthChar_of_mem_ssPlaces
import Vendor.FLT.Theorems.Thm_ModularCurve_ssPlaces_nonempty

universe u

namespace RH.FltInputs

/-- For a prime `q`, a level `N ≠ 0` and an algebraically closed field `K` of characteristic `q`, the set
`ModularCurve.ssPlaces q N K` of supersingular places is finite: the input `RHIntake.FLTInputs.ModularCurve_ssPlaces_finite`,
with no hypothesis, as `ModularCurve.ssPlaces_finite` of the FLT tree states it. On the proof path: the supersingular
places index the finite family that `ssHeckeMatrixC` and the width balance sum over. -/
theorem modularCurve_ssPlaces_finite : RHIntake.FLTInputs.ModularCurve_ssPlaces_finite.{u} :=
  @ModularCurve.ssPlaces_finite

/-- For `q` prime not dividing `N ≠ 0` and an algebraically closed field `k` of characteristic `q`, there is a
supersingular place: the input `RHIntake.FLTInputs.ModularCurve_ssPlaces_nonempty`, with no hypothesis, as
`ModularCurve.ssPlaces_nonempty` of the FLT tree states it. On the proof path: the cascade level built on the
supersingular places is not empty. -/
theorem modularCurve_ssPlaces_nonempty : RHIntake.FLTInputs.ModularCurve_ssPlaces_nonempty.{u} :=
  @ModularCurve.ssPlaces_nonempty

/-- For `q` prime not dividing `N ≠ 0`, `K` algebraically closed of characteristic `q`, and a supersingular place `w`
of the modular function field over `K`, the width `placeWidthChar q N w` is at least 1: the input
`RHIntake.FLTInputs.ModularCurve_one_le_placeWidthChar_of_mem_ssPlaces`, with no hypothesis, as
`ModularCurve.one_le_placeWidthChar_of_mem_ssPlaces` of the FLT tree states it. On the proof path: the widths are
positive, so their inverses are the masses of the supersingular family. -/
theorem modularCurve_one_le_placeWidthChar_of_mem_ssPlaces :
    RHIntake.FLTInputs.ModularCurve_one_le_placeWidthChar_of_mem_ssPlaces.{u} :=
  @ModularCurve.one_le_placeWidthChar_of_mem_ssPlaces

/-- When the Hecke operators commute with Galois on the function field (`ModularCurve.HeckeOperatorsCommuteBar N`),
the action of `Gal(ℚ̄/ℚ)` on `J₀(N)` commutes with that of the Hecke algebra: the input
`RHIntake.FLTInputs.ModularCurve_smulCommClass_JZero_of_heckeOperatorsCommuteBar`, with no hypothesis, as
`ModularCurve.smulCommClass_JZero_of_heckeOperatorsCommuteBar` of the FLT tree states it. On the proof path: it is the
input to Eichler–Shimura on `J₀(N)`. -/
theorem modularCurve_smulCommClass_JZero_of_heckeOperatorsCommuteBar :
    RHIntake.FLTInputs.ModularCurve_smulCommClass_JZero_of_heckeOperatorsCommuteBar :=
  @ModularCurve.smulCommClass_JZero_of_heckeOperatorsCommuteBar

end RH.FltInputs
