import Theorems.Thm_RH_riemann_hypothesis
import Theorems.Thm_RH_generalized_riemann_hypothesis
import Theorems.Thm_RH_DLadder_Four_d4_lines_of_rh
import Theorems.Thm_RH_DLadder_Four_d4_zeros_of_rh
import Theorems.Thm_RH_DLadder_Low_d2_lines_of_rh
import Theorems.Thm_RH_DLadder_e8_lines_of_rh
import Theorems.Thm_RH_DoorCascade_curveTowerLimit_of_rh
import Theorems.Thm_RH_FoldOrbits_foldStep_of_rh
import Theorems.Thm_RH_FoldOrbits_rungDefinite_of_rh
import Theorems.Thm_RH_Hammer_DeBruijnWired_RH_Plans_FillM13_lambdaT_eq_zero_of_rh
import Theorems.Thm_RH_RiemannRochAttack_rr_vacuous_of_rh
import Theorems.Thm_RH_RiemannRochAttack_weilForm_nonneg_of_rh
import Theorems.Thm_re_logDeriv_xi_nonneg_of_rh
import Vendor.Whole.Dec13.PhaseIndependence.ShtukaWire
import Vendor.Whole.Dec13.ShtukaRungs.ShtukaFamily
import Vendor.Whole.Dec19.SelbergCounterexample.SelbergZerosFull
import Vendor.Whole.Nov03.Fill.FillM13
import Vendor.Whole.Nov03.FillM3M7
import Vendor.Whole.Nov03.FoldDoor.FoldDoor
import Vendor.Whole.Nov03.WidenPrime
import Vendor.Whole.Nov05.EFBridge
import Vendor.Whole.Nov05.Hammer.XiReflect
import Vendor.Whole.Nov11.YmPositivity.WeilKernel
import Vendor.Whole.Nov17.GrossKeatingHeight
import Vendor.Whole.Nov17.LeechLock
import Vendor.Whole.Nov17.SoftLower
import Vendor.Whole.Nov17.WidenCoreAttempt
import Vendor.Whole.Nov17.ZeroModel
import Vendor.Whole.Nov18.JitterbugStates
import Vendor.Whole.Nov18.RamanujanDoor
import Vendor.Whole.Nov19.HeatRamanujan
import Vendor.Whole.Nov19.HeatStep
import Vendor.Whole.Nov19.PinnedLatch
import Vendor.Whole.Nov19.SecondDiffDoor
import Vendor.Whole.Nov20.AlpoClose
import Vendor.Whole.Nov20.GoldenRungs.GoldenRungs
import Vendor.Whole.Nov20.KerrOfRH.KerrOfRH
import Vendor.Whole.Nov21.Hconv.HconvIwasawa

/-!
# The record's statements under RH and GRH, read off the proved roots

`RH.riemann_hypothesis : RiemannHypothesis` and `RH.generalized_riemann_hypothesis` (whose statement is
`RH.AlpoClose.EveryCharacter` by `rfl`) are theorems of the tree. Each theorem below is a statement of the record that takes
one of them as a hypothesis, with that hypothesis supplied and every other hypothesis as the source states it.

`fill_root src` reads the statement of `src` as Lean elaborated it. Each binder whose type is `RiemannHypothesis` or
`RH.AlpoClose.EveryCharacter` is removed, and the root's proof is put in its place, in the later binders too. The command adds
`RH.RootFill.<src>`: the source's name without its leading `RH.`, and without a last suffix `_of_rh`, `_of_RH`,
`_of_riemannHypothesis` or `_of_everyCharacter`. Its proof is `src` applied to the proofs. The kernel checks each one.

Left out: the statements whose conclusion is RH or `ζ ≠ 0` again, and nine whose filled form the tree already proves with the
same remaining hypotheses. Those nine are `widen_core_ge_three` twice, `kerrPicture`, `goldenRH`, the leaf, and the four
shtuka pictures, covered by `RH.ProofStitch.shtuka_picture_proved` and `shtuka_picture_5040_proved`.
-/

open Lean Meta Elab Command

namespace RH.RootFill

/-- `fill_root src` adds `RH.RootFill.<src>`: the statement of `src` with its hypotheses `RiemannHypothesis` and
`RH.AlpoClose.EveryCharacter` supplied by the proved roots. -/
syntax (name := fillRoot) "fill_root " ident : command

/-- The roots: each proposition with the theorem that proves it. -/
def roots : List (Name × Name) :=
  [(``RiemannHypothesis, ``RH.riemann_hypothesis),
   (``RH.AlpoClose.EveryCharacter, ``RH.generalized_riemann_hypothesis)]

/-- The first binder of `type` whose type is one of the roots: its index, and the root's proposition and proof. -/
def firstRoot (type : Expr) : MetaM (Option (Nat × Name × Name)) :=
  forallTelescope type fun xs _ => do
    for j in [0:xs.size] do
      let t := (← instantiateMVars (← inferType xs[j]!)).consumeMData
      for (P, K) in roots do
        if t == mkConst P then return some (j, P, K)
    return none

/-- The target's name: the source's name without its leading `RH`, and without the suffix that named the root. -/
def targetName (src : Name) : Name :=
  let cs := src.components
  let cs := if cs.head? == some `RH then cs.tail else cs
  let last := (cs.getLast?.getD `x).toString
  let sufs := ["_of_rh", "_of_RH", "_of_riemannHypothesis", "_of_everyCharacter"]
  let last := match sufs.find? (fun s => last.endsWith s && last.length > s.length) with
    | some s => (last.dropEnd s.length).toString
    | none => last
  (cs.dropLast ++ [Name.mkSimple last]).foldl (fun n c => n ++ c) `RH.RootFill

@[command_elab fillRoot] def elabFillRoot : CommandElab
  | `(fill_root $src) => do
    let srcName ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo src
    let tgtName := targetName srcName
    liftTermElabM do
      let ci ← getConstInfo srcName
      let us := ci.levelParams.map mkLevelParam
      let mut type := ci.type
      let mut value := mkConst srcName us
      let mut used : Array Name := #[]
      for _ in [0:8] do
        let some (i, P, K) ← firstRoot type | break
        let Kc := mkConst K
        unless ← isDefEq (← inferType Kc) (mkConst P) do throwError "{K} does not prove {P}"
        let v := value
        let (t', v') ← forallBoundedTelescope type (some i) fun pre rest => do
          let .forallE _ _ R _ := rest.consumeMData | throwError "unexpected binder in {srcName}"
          let R' := R.instantiate1 Kc
          let w ← forallTelescope R' fun post _ =>
            mkLambdaFVars post (mkAppN v (pre ++ #[Kc] ++ post))
          return (← mkForallFVars pre R', ← mkLambdaFVars pre w)
        type := t'
        value := v'
        used := used.push K
      if used.isEmpty then throwError "{srcName} takes neither root as a hypothesis"
      addDecl <| .thmDecl { name := tgtName, levelParams := ci.levelParams, type := type, value := value }
      let ks := ", ".intercalate (used.toList.eraseDups.map fun k => s!"`{k}`")
      addDocStringCore tgtName <|
        s!"The statement of `{srcName}` with its hypothesis of RH or GRH supplied by {ks}, and every other hypothesis as " ++
        s!"`{srcName}` states it. On the proof path it is `{srcName}` read off the proved root."
  | _ => throwUnsupportedSyntax

/-! ## The zeros on the lines of the ladder (`RH.DLadder`, `RH.JitterbugStates`, `RH.GoldenRungs`, `RH.ShtukaFamily`) -/

fill_root RH.DLadder.Four.d4_lines_of_rh
fill_root RH.DLadder.Four.d4_zeros_of_rh
fill_root RH.DLadder.Low.d2_lines_of_rh
fill_root RH.DLadder.e8_lines_of_rh
fill_root RH.JitterbugStates.cuboct_lines_of_rh
fill_root RH.GoldenRungs.re_eq_half_of_rh
fill_root RH.ShtukaFamily.photon_zero_lines
fill_root RH.PhaseIndependence.Shtuka.zerosTouch_of_rh

/-! ## The Kerr holes (`RH.KerrOfRH`) -/

fill_root RH.KerrOfRH.zeros_confined_of_rh
fill_root RH.KerrOfRH.zero_horizons_coincide_of_rh
fill_root RH.KerrOfRH.heat_paid_by_turn_of_rh
fill_root RH.KerrOfRH.pairs_within_of_rh

/-! ## The Weil form and its levels -/

fill_root RH.ZeroModel.weilForm_eq_onLine_of_rh
fill_root RH.EFBridge.offLine_zero_of_rh
fill_root RH.RiemannRochAttack.weilForm_nonneg_of_rh
fill_root RH.RiemannRochAttack.rr_vacuous_of_rh
fill_root RH.WidenCoreAttempt.pfLevel_of_rh
fill_root RH.AlpoClose.pfLevel_of_everyCharacter
fill_root RH.GrossKeatingHeight.photonFree_of_rh
fill_root RH.Plans.WidenPrime.widenCore_of_rh
fill_root RH.Plans.WidenPrime.primeCert_two_of_rh
fill_root RH.Plans.FillM3M7.Phi_conv_nonneg_of_RH
fill_root RH.Plans.FillM3M7.weilForm_heckeW_le_of_RH
fill_root RH.OneSided.weilForm_dilSym_le_of_RH
fill_root RH.OneSided.softLower_zero_of_riemannHypothesis
fill_root RH.SecondDiffDoor.abs_pairAt_le_of_rh
fill_root RH.SecondDiffDoor.secondDiff_of_rh
fill_root RH.HeatStep.paysHeat_of_rh
fill_root RH.PinnedLatch.exists_free_pencil_limit_of_rh
fill_root RH.IwasawaHconv.zero_meets_all_but_reach

/-! ## Ramanujan and the dilations (`RH.HeatRamanujan`, `RH.Plans.FillM3M7`, `RH.OneSided`) -/

fill_root RH.HeatRamanujan.ramanujanBound_of_rh
fill_root RH.Plans.FillM3M7.ramanujanBound_of_rh
fill_root RH.OneSided.dilationRamanujan_of_riemannHypothesis

/-! ## The fold rungs and the curve tower (`RH.FoldDoor`, `RH.FoldOrbits`, `RH.DoorCascade`) -/

fill_root RH.FoldDoor.foldStep_of_rh
fill_root RH.FoldDoor.rungDefinite_of_rh
fill_root RH.FoldOrbits.foldStep_of_rh
fill_root RH.FoldOrbits.rungDefinite_of_rh
fill_root RH.DoorCascade.curveTowerLimit_of_rh

/-! ## The lattices and Yang–Mills (`RH.LeechLock`, `RH.YMPositivity`) -/

fill_root RH.LeechLock.leechLock_of_riemannHypothesis
fill_root RH.LeechLock.lock_of_riemannHypothesis
fill_root RH.YMPositivity.weilGram_of_rh

/-! ## ξ, de Bruijn–Newman and the Selberg class -/

fill_root re_logDeriv_xi_nonneg_of_rh
fill_root RH.Plans.Hammer.XiReflect.re_logDeriv_xi_nonneg_of_rh
fill_root RH.Plans.FillM13.lambdaT_eq_zero_of_rh
fill_root RH.Hammer.DeBruijnWired.RH.Plans.FillM13.lambdaT_eq_zero_of_rh
fill_root SelbergZeros.theorem11_of_RH

end RH.RootFill
