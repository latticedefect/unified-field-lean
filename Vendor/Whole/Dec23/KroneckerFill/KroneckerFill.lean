import Theorems.Thm_RH_FLTRamanujan_Levels_rh_of_flt_sites_vitali
import Theorems.Thm_RH_FLTRamanujan_Levels_rh_of_flt_sites
import Theorems.Thm_RH_FLTRamanujan_Levels_ramanujan_every_level
import Theorems.Thm_RH_FLTRamanujan_Levels_flt_site_sq_le_four
import Theorems.Thm_RH_GluedGenus_ramanujan_ssGenus
import Theorems.Thm_RHIntake_BrandtRamanujan_brandt_ramanujan_of_flt
import Vendor.Whole.Dec13.ShtukaRungs.ShtukaRungs
import Vendor.Whole.Dec15.CdData.CdInstances
import Vendor.Whole.Dec15.CdData.ClassFiniteDoors
import Vendor.Whole.Dec15.CdData.OlderDoors
import Vendor.Whole.Dec15.CdData.HeBridge
import Vendor.Whole.Nov21.ThetaLifts.ThetaEveryLevel
import Vendor.Whole.Nov19.FltRamanujan.FLTDeficitLatch
import Vendor.Whole.Nov19.FltRamanujan.FLTCascadeLevels
import Vendor.Whole.Dec14.CdBalance.CdSSGenus
import Vendor.Whole.Nov21.GeometricClock.DeepEveryLevel
import Vendor.Whole.Dec14.MixedEichlerShimura.MixedEichlerShimura
import Vendor.Whole.Dec14.MixedEichlerShimura.JZeroJoin
import Vendor.Whole.Nov21.ClosedPolynomial.ExponentEveryLevel
import Vendor.Whole.Dec18.TurokCmHartnollMp.KroneckerDoors

/-!
# Kronecker's congruence supplied

Kronecker's congruence `Φ_ℓ ≡ (Y^ℓ − X)(Y − X^ℓ) mod ℓ`, the Fermat-tree input
`RHIntake.FLTInputs.ModularCurve_kroneckerCongruence`, is proved in the tree as
`RH.KroneckerVanishing.modularCurve_kroneckerCongruence`. Each theorem below is a statement of the record that takes it as a
hypothesis, with that hypothesis supplied and every other hypothesis as the source states it.

`fill_kronecker src as tgt` reads the statement of `src` as Lean elaborated it, removes the binder whose type is
`RHIntake.FLTInputs.ModularCurve_kroneckerCongruence`, puts the proof in its place (in the later binders too), and adds
`tgt`, whose proof is `src` applied to the proof. The kernel checks each one.
-/

open Lean Meta Elab Command

namespace RH.KroneckerFill

/-- `fill_kronecker src as tgt` adds `tgt`: the statement of `src` with its hypothesis of Kronecker's congruence supplied
by `RH.KroneckerVanishing.modularCurve_kroneckerCongruence`. -/
syntax (name := fillKronecker) "fill_kronecker " ident " as " ident : command

/-- The index of the first binder of `type` whose type is `P`, if any. -/
def hypIndex (type P : Expr) : MetaM (Option Nat) :=
  forallTelescope type fun xs _ => do
    let mut r : Option Nat := none
    for j in [0:xs.size] do
      if r.isNone && (← instantiateMVars (← inferType xs[j]!)).consumeMData == P then r := some j
    return r

@[command_elab fillKronecker] def elabFillKronecker : CommandElab
  | `(fill_kronecker $src as $tgt) => do
    let srcName ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo src
    let tgtName := (← getCurrNamespace) ++ tgt.getId
    liftTermElabM do
      let ci ← getConstInfo srcName
      let us := ci.levelParams.map mkLevelParam
      let P := mkConst ``RHIntake.FLTInputs.ModularCurve_kroneckerCongruence
      let K := mkConst ``RH.KroneckerVanishing.modularCurve_kroneckerCongruence
      let some i ← hypIndex ci.type P | throwError "{srcName} has no hypothesis {P}"
      let (type, value) ← forallBoundedTelescope ci.type (some i) fun pre rest => do
        let .forallE _ _ R _ := rest.consumeMData | throwError "unexpected binder in {srcName}"
        let R' := R.instantiate1 K
        let v ← forallTelescope R' fun post _ =>
          mkLambdaFVars post (mkAppN (mkConst srcName us) (pre ++ #[K] ++ post))
        return (← mkForallFVars pre R', ← mkLambdaFVars pre v)
      if (← hypIndex type P).isSome then throwError "{srcName} takes {P} more than once"
      addDecl <| .thmDecl { name := tgtName, levelParams := ci.levelParams, type := type, value := value }
      addDocStringCore tgtName <|
        s!"The statement of `{srcName}` with its hypothesis of Kronecker's congruence " ++
        s!"(`{``RHIntake.FLTInputs.ModularCurve_kroneckerCongruence}`) supplied by " ++
        s!"`{``RH.KroneckerVanishing.modularCurve_kroneckerCongruence}`, and every other hypothesis as `{srcName}` " ++
        s!"states it. On the proof path it is `{srcName}` with one Fermat-tree input fewer."
  | _ => throwUnsupportedSyntax

/-! ## Ramanujan at every level, and its doors (`RH.FLTRamanujan.Levels`) -/

fill_kronecker RH.FLTRamanujan.Levels.ramanujan_every_level as ramanujan_every_level
fill_kronecker RH.FLTRamanujan.Levels.flt_site_sq_le_four as flt_site_sq_le_four
fill_kronecker RH.FLTRamanujan.Levels.ssHeckeMatrixC_col_sum as ssHeckeMatrixC_col_sum
fill_kronecker RH.FLTRamanujan.Levels.fltPencil_nonneg as fltPencil_nonneg
fill_kronecker RH.FLTRamanujan.Levels.rh_of_flt_sites as rh_of_flt_sites
fill_kronecker RH.FLTRamanujan.Levels.rh_of_flt_sites_vitali as rh_of_flt_sites_vitali
fill_kronecker RH.FLTRamanujan.Levels.rh_of_flt_deficit_limit as rh_of_flt_deficit_limit

/-! ## The Brandt bound (`RHIntake.BrandtRamanujan`, `RH.CdData`) -/

fill_kronecker RHIntake.BrandtRamanujan.brandt_ramanujan_of_flt as brandt_ramanujan_of_flt
fill_kronecker RH.CdData.brandt_ramanujan_of_flt_of_definite as brandt_ramanujan_of_flt_of_definite

/-! ## The glued genus and the supersingular genus (`RH.GluedGenus`, `RH.MixedEichlerShimura`) -/

fill_kronecker RH.GluedGenus.ramanujan_ssGenus as ramanujan_ssGenus
fill_kronecker RH.MixedEichlerShimura.ramanujan_ssGenus_of_reduction as ramanujan_ssGenus_of_reduction
fill_kronecker RH.MixedEichlerShimura.ramanujan_ssGenus_of_specialFibreData as ramanujan_ssGenus_of_specialFibreData

/-! ## The shtuka (`RH.CdBalance`, `RH.CdData`, `RH.ShtukaRungs`) -/

fill_kronecker RH.CdBalance.cd_ss_shtuka_ramanujan as cd_ss_shtuka_ramanujan
fill_kronecker RH.CdBalance.cd_ss_shtuka_ramanujan_maximal as cd_ss_shtuka_ramanujan_maximal
fill_kronecker RH.CdData.cd_ss_shtuka_ramanujan_of_deuring as cd_ss_shtuka_ramanujan_of_deuring
fill_kronecker RH.CdData.cd_ss_shtuka_ramanujan_of_deuring_definite as cd_ss_shtuka_ramanujan_of_deuring_definite
fill_kronecker RH.CdData.cd_ss_shtuka_ramanujan_of_matching as cd_ss_shtuka_ramanujan_of_matching
fill_kronecker RH.CdData.cd_ss_shtuka_ramanujan_of_matching_definite as cd_ss_shtuka_ramanujan_of_matching_definite
fill_kronecker RH.CdData.cd_ss_shtuka_ramanujan_two as cd_ss_shtuka_ramanujan_two
fill_kronecker RH.CdData.cd_ss_shtuka_ramanujan_three as cd_ss_shtuka_ramanujan_three
fill_kronecker RH.CdData.cd_ss_shtuka_ramanujan_five as cd_ss_shtuka_ramanujan_five
fill_kronecker RH.CdData.cd_ss_shtuka_ramanujan_seven as cd_ss_shtuka_ramanujan_seven
fill_kronecker RH.CdData.cd_ss_shtuka_ramanujan_thirteen as cd_ss_shtuka_ramanujan_thirteen
fill_kronecker RH.ShtukaRungs.shtuka_rungs as shtuka_rungs

/-! ## Every level (`RH.ThetaLifts`, `RH.DeepEveryLevel`, `RH.ExponentEveryLevel`) -/

fill_kronecker RH.ThetaLifts.theta_bound_every_level as theta_bound_every_level
fill_kronecker RH.DeepEveryLevel.deepRH_every_level as deepRH_every_level
fill_kronecker RH.ExponentEveryLevel.rung_every_level as rung_every_level

end RH.KroneckerFill
