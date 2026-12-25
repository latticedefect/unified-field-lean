import Lean
import Vendor.FLT.Theorems.Thm_ModularCurve_kroneckerCongruence_of_prime
import Theorems.Thm_RH_GluedGenus_frob_eq_heckeAt_brandtGenus
import Theorems.Thm_RH_Thesis_Ricci_CMFrob_frobOnPlacesGeomLevel_eq_of_classSetHeckeMatrix_ne_zero
import Theorems.Thm_RH_Thesis_Ricci_CMFrob_frobOnPlacesGeomLevel_fixed_Lam0
import Theorems.Thm_RH_Thesis_Ricci_CMFrob_frobOnPlacesGeomLevel_fixed_Lam1
import Vendor.Whole.Dec14.AbsoluteShtuka.AbsoluteShtuka
import Vendor.Whole.Dec14.CdBalance.CdGlobal
import Vendor.Whole.Dec14.CdBalance.CdSSGenus
import Vendor.Whole.Dec14.MixedEichlerShimura.JZeroJoin
import Vendor.Whole.Dec14.MixedEichlerShimura.KroneckerRoots
import Vendor.Whole.Dec14.MixedEichlerShimura.MixedEichlerShimura
import Vendor.Whole.Dec14.MixedEichlerShimura.PlaceCongruenceOne
import Vendor.Whole.Dec14.OggShtuka.OggAtkinLehner
import Vendor.Whole.Dec14.OggShtuka.OggFrobCD
import Vendor.Whole.Dec14.OggShtuka.OggFrobInvolution
import Vendor.Whole.Dec14.OggShtuka.OggRings
import Vendor.Whole.Dec15.CdData.CdInstances
import Vendor.Whole.Dec15.CdData.ClassFiniteDoors
import Vendor.Whole.Dec15.CdData.FamilyDoors
import Vendor.Whole.Dec15.CdData.HeBridge
import Vendor.Whole.Dec15.CdData.OlderDoors
import Vendor.Whole.Dec23.FltInputs.Applied
import Vendor.Whole.Dec24.HeckeMatchLevelOne.OggPlaces
import Vendor.Whole.Dec24.OggTheorem.OggJoins

/-!
# Kronecker's congruence supplied wherever a theorem takes it at a level

Tom, 2026-12-25: "what else are you missing". The scan of 2026-12-24 looked at named statements with no argument, so it did
not see `ModularCurve.KroneckerCongruence p data`: Kronecker's congruence `Φ_p ≡ (X^p − Y)(X − Y^p) mod p` for the modular
polynomial `data` of a prime level `p`. The Fermat tree proves it for every prime and every `data`
(`ModularCurve.kroneckerCongruence_of_prime`), and 50 theorems of the record still took it as a hypothesis `hKr`.

`fill_congruence src as tgt` reads the statement of `src` as Lean elaborated it, removes each binder whose type is
`KroneckerCongruence ℓ data`, puts the Fermat tree's proof in its place, in the later binders too (Frobenius on the places,
`FlipTrivial`, takes the congruence as an argument), and adds `RH.KroneckerSupplied.tgt`, whose proof is `src` applied to that
proof. The kernel checks each one. It is `RH.RootFill`'s command with the proof found from the binder's own level and polynomial.
Where `RH.FltInputs` already gives a statement with its Fermat inputs supplied, that form is the source, so nothing of the
Fermat tree is left assumed in it.

These are the record's statements with one input fewer, not new mathematics.
-/

set_option autoImplicit false

open Lean Meta Elab Command Term

namespace RH.KroneckerSupplied

/-- `fill_congruence src as tgt`: the statement of `src` with every hypothesis `ModularCurve.KroneckerCongruence ℓ data` supplied by
the Fermat tree's theorem. -/
syntax (name := fillCongruence) "fill_congruence " ident " as " ident : command

/-- The index of the first binder of `type` that is Kronecker's congruence. -/
def firstCongruence (type : Expr) : MetaM (Option Nat) :=
  forallTelescope type fun xs _ => do
    for j in [0:xs.size] do
      let t := (← instantiateMVars (← inferType xs[j]!)).consumeMData
      if t.getAppFn.isConstOf ``ModularCurve.KroneckerCongruence then return some j
    return none

@[command_elab fillCongruence] def elabFillCongruence : CommandElab
  | `(fill_congruence $src as $tgt) => do
    let srcName ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo src
    let tgtName := `RH.KroneckerSupplied ++ tgt.getId
    liftTermElabM do
      let ci ← getConstInfo srcName
      let mut type := ci.type
      let mut value := Lean.mkConst srcName (ci.levelParams.map mkLevelParam)
      let mut n := 0
      for _ in [0:4] do
        let some i ← firstCongruence type | break
        let v := value
        let (t', v') ← forallBoundedTelescope type (some i) fun pre rest => do
          let .forallE _ T R _ := rest.consumeMData | throwError "unexpected binder in {srcName}"
          let pf ← elabTermEnsuringType (← `(ModularCurve.kroneckerCongruence_of_prime _ _)) (some T)
          synthesizeSyntheticMVarsNoPostponing
          let pf ← instantiateMVars pf
          if pf.hasExprMVar || pf.hasSorry then throwError "no proof of {T} found in {srcName}"
          let R' := R.instantiate1 pf
          let w ← forallTelescope R' fun post _ => mkLambdaFVars post (mkAppN v (pre ++ #[pf] ++ post))
          return (← mkForallFVars pre R', ← mkLambdaFVars pre w)
        type := t'
        value := v'
        n := n + 1
      if n == 0 then throwError "{srcName} does not take Kronecker's congruence"
      addDecl <| .thmDecl { name := tgtName, levelParams := ci.levelParams, type := type, value := value }
      addDocStringCore tgtName <|
        s!"The statement of `{srcName}` with Kronecker's congruence supplied by `ModularCurve.kroneckerCongruence_of_prime`, and " ++
        s!"every other hypothesis as `{srcName}` states it. On the proof path: the shtuka's Frobenius at its own prime with no " ++
        s!"congruence assumed."
  | _ => throwUnsupportedSyntax

local instance factPrimeFive : Fact (Nat.Prime 5) := ⟨by norm_num⟩
local instance factPrimeSeven : Fact (Nat.Prime 7) := ⟨by norm_num⟩
local instance factPrimeThirteen : Fact (Nat.Prime 13) := ⟨by norm_num⟩

fill_congruence RH.FltInputs.GluedGenus.balancedAt_ssGenus as GluedGenus.balancedAt_ssGenus
fill_congruence RH.GluedGenus.frob_eq_heckeAt_brandtGenus as GluedGenus.frob_eq_heckeAt_brandtGenus
fill_congruence RH.FltInputs.GluedGenus.ramanujan_ssGenus as GluedGenus.ramanujan_ssGenus
fill_congruence RH.Thesis.Ricci.CMFrob.frobOnPlacesGeomLevel_eq_of_classSetHeckeMatrix_ne_zero as Thesis.Ricci.CMFrob.frobOnPlacesGeomLevel_eq_of_classSetHeckeMatrix_ne_zero
fill_congruence RH.Thesis.Ricci.CMFrob.frobOnPlacesGeomLevel_fixed_Lam0 as Thesis.Ricci.CMFrob.frobOnPlacesGeomLevel_fixed_Lam0
fill_congruence RH.Thesis.Ricci.CMFrob.frobOnPlacesGeomLevel_fixed_Lam1 as Thesis.Ricci.CMFrob.frobOnPlacesGeomLevel_fixed_Lam1
fill_congruence RH.FltInputs.ShtukaRungs.shtuka_rungs as ShtukaRungs.shtuka_rungs
fill_congruence RH.AbsoluteShtuka.cd_frobenius as AbsoluteShtuka.cd_frobenius
fill_congruence RH.AbsoluteShtuka.cd_frobenius_of_cerednikDrinfeld as AbsoluteShtuka.cd_frobenius_of_cerednikDrinfeld
fill_congruence RH.CdBalance.cd_frobenius_global as CdBalance.cd_frobenius_global
fill_congruence RH.CdBalance.cd_frobenius_global_of_cerednikDrinfeld as CdBalance.cd_frobenius_global_of_cerednikDrinfeld
fill_congruence RH.CdBalance.cd_ss_shtuka as CdBalance.cd_ss_shtuka
fill_congruence RH.FltInputs.CdBalance.cd_ss_shtuka_ramanujan as CdBalance.cd_ss_shtuka_ramanujan
fill_congruence RH.FltInputs.CdBalance.cd_ss_shtuka_ramanujan_maximal as CdBalance.cd_ss_shtuka_ramanujan_maximal
fill_congruence RH.CdBalance.ssGenus_hecke_shift as CdBalance.ssGenus_hecke_shift
fill_congruence RH.CdBalance.ssGenus_pointFrobeniusAt_of_shift as CdBalance.ssGenus_pointFrobeniusAt_of_shift
fill_congruence RH.MixedEichlerShimura.ramanujan_ssGenus_of_specialFibreData as MixedEichlerShimura.ramanujan_ssGenus_of_specialFibreData
fill_congruence RH.MixedEichlerShimura.map_residue_kroneckerFibre as MixedEichlerShimura.map_residue_kroneckerFibre
fill_congruence RH.MixedEichlerShimura.roots_kroneckerFibre_residue as MixedEichlerShimura.roots_kroneckerFibre_residue
fill_congruence RH.MixedEichlerShimura.ramanujan_ssGenus_of_reduction as MixedEichlerShimura.ramanujan_ssGenus_of_reduction
fill_congruence RH.MixedEichlerShimura.placeCongruence_one as MixedEichlerShimura.placeCongruence_one
fill_congruence RH.OggShtuka.Tp_plus_flipOdd_iff as OggShtuka.Tp_plus_flipOdd_iff
fill_congruence RH.OggShtuka.atkinLehnerAut_frobeniusGeomLevel as OggShtuka.atkinLehnerAut_frobeniusGeomLevel
fill_congruence RH.OggShtuka.atkinLehnerPerm_frobOnPlaces as OggShtuka.atkinLehnerPerm_frobOnPlaces
fill_congruence RH.OggShtuka.frob_comm_atkinLehnerPerm as OggShtuka.frob_comm_atkinLehnerPerm
fill_congruence RH.OggShtuka.exists_flipOdd_iff_of_cerednikDrinfeld as OggShtuka.exists_flipOdd_iff_of_cerednikDrinfeld
fill_congruence RH.OggShtuka.frob_involution_of_cerednikDrinfeld as OggShtuka.frob_involution_of_cerednikDrinfeld
fill_congruence RH.OggShtuka.invariant_flipOdd_iff_of_cerednikDrinfeld as OggShtuka.invariant_flipOdd_iff_of_cerednikDrinfeld
fill_congruence RH.OggShtuka.frob_eq_shift_of_matrix as OggShtuka.frob_eq_shift_of_matrix
fill_congruence RH.OggShtuka.frob_involution_of_shift as OggShtuka.frob_involution_of_shift
fill_congruence RH.OggShtuka.flipTrivial_iff_rings as OggShtuka.flipTrivial_iff_rings
fill_congruence RH.FltInputs.CdData.cd_ss_shtuka_ramanujan_five as CdData.cd_ss_shtuka_ramanujan_five
fill_congruence RH.CdData.cd_ss_shtuka_ramanujan_of_deuring as CdData.cd_ss_shtuka_ramanujan_of_deuring
fill_congruence RH.FltInputs.CdData.cd_ss_shtuka_ramanujan_seven as CdData.cd_ss_shtuka_ramanujan_seven
fill_congruence RH.FltInputs.CdData.cd_ss_shtuka_ramanujan_thirteen as CdData.cd_ss_shtuka_ramanujan_thirteen
fill_congruence RH.FltInputs.CdData.cd_ss_shtuka_ramanujan_three as CdData.cd_ss_shtuka_ramanujan_three
fill_congruence RH.FltInputs.CdData.cd_ss_shtuka_ramanujan_two as CdData.cd_ss_shtuka_ramanujan_two
fill_congruence RH.CdData.cd_ss_shtuka_ramanujan_of_deuring_definite as CdData.cd_ss_shtuka_ramanujan_of_deuring_definite
fill_congruence RH.CdData.cd_ss_shtuka_ramanujan_of_matching_definite as CdData.cd_ss_shtuka_ramanujan_of_matching_definite
fill_congruence RH.CdData.frob_eq_heckeAt_brandtGenus_of_definite as CdData.frob_eq_heckeAt_brandtGenus_of_definite
fill_congruence RH.CdData.frobOnPlacesGeomLevel_fixed_Lam0_of_prime as CdData.frobOnPlacesGeomLevel_fixed_Lam0_of_prime
fill_congruence RH.CdData.frobOnPlacesGeomLevel_fixed_Lam1_of_prime as CdData.frobOnPlacesGeomLevel_fixed_Lam1_of_prime
fill_congruence RH.CdData.cd_ss_shtuka_ramanujan_of_matching as CdData.cd_ss_shtuka_ramanujan_of_matching
fill_congruence RH.CdData.frobOnPlacesGeomLevel_fixed_Lam0_vendored_of_prime as CdData.frobOnPlacesGeomLevel_fixed_Lam0_vendored_of_prime
fill_congruence RH.CdData.frobOnPlacesGeomLevel_fixed_Lam1_vendored_of_prime as CdData.frobOnPlacesGeomLevel_fixed_Lam1_vendored_of_prime
fill_congruence RH.CdData.frob_eq_heckeAt_brandtGenus_vendored_of_definite as CdData.frob_eq_heckeAt_brandtGenus_vendored_of_definite
fill_congruence RH.HeckeMatchLevelOne.flipTrivial_iff_rings_of_curves as HeckeMatchLevelOne.flipTrivial_iff_rings_of_curves
fill_congruence RH.HeckeMatchLevelOne.flipTrivial_iff_rings_of_flt as HeckeMatchLevelOne.flipTrivial_iff_rings_of_flt
fill_congruence RH.HeckeMatchLevelOne.flipTrivial_one_iff_j_frob as HeckeMatchLevelOne.flipTrivial_one_iff_j_frob
fill_congruence RH.OggTheorem.flipTrivial_iff_monster as OggTheorem.flipTrivial_iff_monster

end RH.KroneckerSupplied

#print axioms RH.KroneckerSupplied.GluedGenus.balancedAt_ssGenus
#print axioms RH.KroneckerSupplied.GluedGenus.frob_eq_heckeAt_brandtGenus
#print axioms RH.KroneckerSupplied.GluedGenus.ramanujan_ssGenus
#print axioms RH.KroneckerSupplied.Thesis.Ricci.CMFrob.frobOnPlacesGeomLevel_eq_of_classSetHeckeMatrix_ne_zero
#print axioms RH.KroneckerSupplied.Thesis.Ricci.CMFrob.frobOnPlacesGeomLevel_fixed_Lam0
#print axioms RH.KroneckerSupplied.Thesis.Ricci.CMFrob.frobOnPlacesGeomLevel_fixed_Lam1
#print axioms RH.KroneckerSupplied.ShtukaRungs.shtuka_rungs
#print axioms RH.KroneckerSupplied.AbsoluteShtuka.cd_frobenius
#print axioms RH.KroneckerSupplied.AbsoluteShtuka.cd_frobenius_of_cerednikDrinfeld
#print axioms RH.KroneckerSupplied.CdBalance.cd_frobenius_global
#print axioms RH.KroneckerSupplied.CdBalance.cd_frobenius_global_of_cerednikDrinfeld
#print axioms RH.KroneckerSupplied.CdBalance.cd_ss_shtuka
#print axioms RH.KroneckerSupplied.CdBalance.cd_ss_shtuka_ramanujan
#print axioms RH.KroneckerSupplied.CdBalance.cd_ss_shtuka_ramanujan_maximal
#print axioms RH.KroneckerSupplied.CdBalance.ssGenus_hecke_shift
#print axioms RH.KroneckerSupplied.CdBalance.ssGenus_pointFrobeniusAt_of_shift
#print axioms RH.KroneckerSupplied.MixedEichlerShimura.ramanujan_ssGenus_of_specialFibreData
#print axioms RH.KroneckerSupplied.MixedEichlerShimura.map_residue_kroneckerFibre
#print axioms RH.KroneckerSupplied.MixedEichlerShimura.roots_kroneckerFibre_residue
#print axioms RH.KroneckerSupplied.MixedEichlerShimura.ramanujan_ssGenus_of_reduction
#print axioms RH.KroneckerSupplied.MixedEichlerShimura.placeCongruence_one
#print axioms RH.KroneckerSupplied.OggShtuka.Tp_plus_flipOdd_iff
#print axioms RH.KroneckerSupplied.OggShtuka.atkinLehnerAut_frobeniusGeomLevel
#print axioms RH.KroneckerSupplied.OggShtuka.atkinLehnerPerm_frobOnPlaces
#print axioms RH.KroneckerSupplied.OggShtuka.frob_comm_atkinLehnerPerm
#print axioms RH.KroneckerSupplied.OggShtuka.exists_flipOdd_iff_of_cerednikDrinfeld
#print axioms RH.KroneckerSupplied.OggShtuka.frob_involution_of_cerednikDrinfeld
#print axioms RH.KroneckerSupplied.OggShtuka.invariant_flipOdd_iff_of_cerednikDrinfeld
#print axioms RH.KroneckerSupplied.OggShtuka.frob_eq_shift_of_matrix
#print axioms RH.KroneckerSupplied.OggShtuka.frob_involution_of_shift
#print axioms RH.KroneckerSupplied.OggShtuka.flipTrivial_iff_rings
#print axioms RH.KroneckerSupplied.CdData.cd_ss_shtuka_ramanujan_five
#print axioms RH.KroneckerSupplied.CdData.cd_ss_shtuka_ramanujan_of_deuring
#print axioms RH.KroneckerSupplied.CdData.cd_ss_shtuka_ramanujan_seven
#print axioms RH.KroneckerSupplied.CdData.cd_ss_shtuka_ramanujan_thirteen
#print axioms RH.KroneckerSupplied.CdData.cd_ss_shtuka_ramanujan_three
#print axioms RH.KroneckerSupplied.CdData.cd_ss_shtuka_ramanujan_two
#print axioms RH.KroneckerSupplied.CdData.cd_ss_shtuka_ramanujan_of_deuring_definite
#print axioms RH.KroneckerSupplied.CdData.cd_ss_shtuka_ramanujan_of_matching_definite
#print axioms RH.KroneckerSupplied.CdData.frob_eq_heckeAt_brandtGenus_of_definite
#print axioms RH.KroneckerSupplied.CdData.frobOnPlacesGeomLevel_fixed_Lam0_of_prime
#print axioms RH.KroneckerSupplied.CdData.frobOnPlacesGeomLevel_fixed_Lam1_of_prime
#print axioms RH.KroneckerSupplied.CdData.cd_ss_shtuka_ramanujan_of_matching
#print axioms RH.KroneckerSupplied.CdData.frobOnPlacesGeomLevel_fixed_Lam0_vendored_of_prime
#print axioms RH.KroneckerSupplied.CdData.frobOnPlacesGeomLevel_fixed_Lam1_vendored_of_prime
#print axioms RH.KroneckerSupplied.CdData.frob_eq_heckeAt_brandtGenus_vendored_of_definite
#print axioms RH.KroneckerSupplied.HeckeMatchLevelOne.flipTrivial_iff_rings_of_curves
#print axioms RH.KroneckerSupplied.HeckeMatchLevelOne.flipTrivial_iff_rings_of_flt
#print axioms RH.KroneckerSupplied.HeckeMatchLevelOne.flipTrivial_one_iff_j_frob
#print axioms RH.KroneckerSupplied.OggTheorem.flipTrivial_iff_monster
