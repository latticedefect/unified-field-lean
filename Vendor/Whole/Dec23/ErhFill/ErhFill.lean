import Vendor.Whole.Dec12.OpenaiErh.ERHDoors
import Vendor.Whole.Dec12.OpenaiErh.ERHNodes
import Vendor.Whole.Dec12.OpenaiErh.ERHUnder
import Vendor.Whole.Dec13.AlpogeStatements.Compare
import Vendor.Whole.Dec13.PhaseIndependence.ShtukaWire
import Vendor.Whole.Dec14.ERHBridge.ERHBridge
import Vendor.Whole.Dec16.DedekindLine.DedekindLine

/-!
# The record's statements under ERH and `GainLowerBound`, read off their proofs

The tree proves the extended Riemann hypothesis in three forms:
- OpenAI's `RH.OpenAIERH.CriticalLine`, by `RH.OpenAIERH.dedekindZeta_criticalLine`;
- Alpöge's `Alpoge.ExtendedRiemannHypothesis.Statement`, by `RH.DedekindLine.alpoge_erh`;
- the bridge file's `RH.ERHBridge.ExtendedRiemannHypothesis.Statement`, by `RH.DedekindLine.erh_bridge_copy`.

It also proves OpenAI's input `GainLowerBound`, by `RH.OpenAIERH.Under.gainLowerBound`.

Each theorem below is a statement of the record that takes one of them as a hypothesis, with that hypothesis supplied and
every other hypothesis as the source states it. `fill_erh src` works as `RH.RootFill`'s `fill_root`, with these four
propositions. It adds `RH.ErhFill.<src>`: the source's name without its leading `RH.`, and without a last suffix
`_of_criticalLine`, `_of_alpoge` or `_of_gain`.

Left out:
- The statements whose conclusion is RH or one of these propositions again.
- Those whose filled form the tree already proves:
  - `half_of_alpoge` and `half_of_gain`: `RH.ProofStitch.innerHorizon`;
  - `zerosTouch_of_alpoge` and `zerosTouch_of_gain`: `RH.RootFill.PhaseIndependence.Shtuka.zerosTouch`;
  - `kerrPicture_of_alpoge`: `RH.KerrOfRH.kerrPicture`;
  - the four shtuka pictures: `RH.ProofStitch.shtuka_picture_proved` and `shtuka_picture_5040_proved`.
- The twins that fill to the same statement as one kept here:
  - `strips_of_gain` and `zeroLines_of_gain` (the Alpöge versions are kept);
  - `fc_of_cm_cm` and `fc_of_cm_totallyReal` (`fc_of_alpoge` is kept).
-/

open Lean Meta Elab Command

namespace RH.ErhFill

/-- `fill_erh src` adds `RH.ErhFill.<src>`: the statement of `src` with its hypotheses of ERH and `GainLowerBound`
supplied by their proofs in the tree. -/
syntax (name := fillErh) "fill_erh " ident : command

/-- Each proposition with the theorem of the tree that proves it. -/
def roots : List (Name × Name) :=
  [(``RH.OpenAIERH.CriticalLine, ``RH.OpenAIERH.dedekindZeta_criticalLine),
   (``OAI.NumberTheory.ExtendedRiemannHypothesis.CriticalLine, ``RH.OpenAIERH.dedekindZeta_criticalLine),
   (``Alpoge.ExtendedRiemannHypothesis.Statement, ``RH.DedekindLine.alpoge_erh),
   (``RH.ERHBridge.ExtendedRiemannHypothesis.Statement, ``RH.DedekindLine.erh_bridge_copy),
   (``OAI.NumberTheory.ExtendedRiemannHypothesis.GainLowerBound, ``RH.OpenAIERH.Under.gainLowerBound)]

/-- The first binder of `type` whose type is one of the propositions: its index, the proposition and its proof. -/
def firstRoot (type : Expr) : MetaM (Option (Nat × Name × Name)) :=
  forallTelescope type fun xs _ => do
    for j in [0:xs.size] do
      let t := (← instantiateMVars (← inferType xs[j]!)).consumeMData
      for (P, K) in roots do
        if t == mkConst P then return some (j, P, K)
    return none

/-- The target's name: the source's name without its leading `RH`, and without the suffix that named the input. -/
def targetName (src : Name) : Name :=
  let cs := src.components
  let cs := if cs.head? == some `RH then cs.tail else cs
  let last := (cs.getLast?.getD `x).toString
  let sufs := ["_of_criticalLine", "_of_alpoge", "_of_gain"]
  let last := match sufs.find? (fun s => last.endsWith s && last.length > s.length) with
    | some s => (last.dropEnd s.length).toString
    | none => last
  (cs.dropLast ++ [Name.mkSimple last]).foldl (fun n c => n ++ c) `RH.ErhFill

@[command_elab fillErh] def elabFillErh : CommandElab
  | `(fill_erh $src) => do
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
      if used.isEmpty then throwError "{srcName} takes none of the propositions as a hypothesis"
      addDecl <| .thmDecl { name := tgtName, levelParams := ci.levelParams, type := type, value := value }
      let ks := ", ".intercalate (used.toList.eraseDups.map fun k => s!"`{k}`")
      addDocStringCore tgtName <|
        s!"The statement of `{srcName}` with its hypothesis of ERH or `GainLowerBound` supplied by {ks}, and every other " ++
        s!"hypothesis as `{srcName}` states it. On the proof path it is `{srcName}` read off the proved input."
  | _ => throwUnsupportedSyntax

/-! ## The zeros of every `ζ_K` on the line (OpenAI's form) -/

fill_erh RH.OpenAIERH.dedekindZeta_zeros_re_of_criticalLine

/-! ## Alpöge's form: no zero right of one, the zeros of `ζ(s − j)` on `j + ½`, the strips of Hecke and Artin -/

fill_erh RH.AlpogeStatements.noZeroRightOfOne_of_alpoge
fill_erh RH.PhaseIndependence.Shtuka.zeroLines_of_alpoge
fill_erh RH.PhaseIndependence.Shtuka.strips_of_alpoge

/-! ## The bridge file's form, into the comparator's ERH for every number field -/

fill_erh RH.ERHBridge.ERHBridge.fc_of_alpoge

end RH.ErhFill
