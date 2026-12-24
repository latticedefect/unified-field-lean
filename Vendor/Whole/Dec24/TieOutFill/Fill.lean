import Vendor.Whole.Dec23.RootFill.RootFill
import Theorems.Thm_RH_Hub_mathlibRH_imp_thesisRH
import Theorems.Thm_RH_zeta_ne_zero_of_half_lt_re
import Theorems.Thm_RH_Hub_leaf_iff_stability

/-!
# The roots and their first consumers, and the command that reads a statement off them

The roots: `RH.riemann_hypothesis` (Mathlib's `RiemannHypothesis`), `RH.generalized_riemann_hypothesis`
(`RH.AlpoClose.EveryCharacter`), and, read off the first, RH in the thesis's form (`thesisRH`), the leaf (`leaf`: no zero
of `ζ` right of `½`) and Weil's stability on every window (`stability`). With them, the propositions that `RH.RootFill`
proves from the roots: photon-free positivity, the two fold steps, the two Ramanujan bounds and the dilation bound.

`tie_fill src` reads the statement of `src` as Lean elaborated it and does two things.
* Each binder, of the hypotheses and of the conclusion's own implications, whose type is one of the roots' propositions,
  or is definitionally equal to one (a textual copy of a definition in another namespace, a definition read unfolded), is
  removed and the root's proof is put in its place, in the later binders too.
* If what is left concludes an equivalence `a ↔ b` and one side is a root's proposition (again up to definitional
  equality), the theorem concludes the other side, through `Iff.mp` or `Iff.mpr` and the root's proof.

The command adds `RH.TieOutFill.<src>`, the source's name without its leading `RH.` and `TieOut.`, without a last
`_vendored`, and without a last suffix that named the root; `tie_fill src as name` adds `RH.TieOutFill.<name>`. It refuses a
source that neither step changes, a source whose result is a root's proposition again or concludes one (under any
hypotheses), and an equivalence both of whose sides are roots. The kernel checks each theorem.
-/

open Lean Meta Elab Command

namespace RH.TieOutFill

/-- RH in the thesis's form, `RH.Thesis.RiemannHypothesis`, from `RH.riemann_hypothesis` through
`RH.Hub.mathlibRH_imp_thesisRH`. On the proof path: the root, for the statements that take RH in that form. -/
theorem thesisRH : RH.Thesis.RiemannHypothesis := RH.Hub.mathlibRH_imp_thesisRH RH.riemann_hypothesis

/-- The leaf `RH.Hub.Leaf`: `riemannZeta s ≠ 0` whenever `½ < Re s`. On the proof path: the root, for the statements that
take the leaf as a hypothesis or as one side of an equivalence. -/
theorem leaf : RH.Hub.Leaf := RH.zeta_ne_zero_of_half_lt_re

/-- Weil's stability hypothesis, `RH.Thesis.StabilityHypothesis`: the Weil form is nonnegative on every window of every
level `x > 1`, from the leaf through `RH.Hub.leaf_iff_stability`. On the proof path: the root read as Weil positivity, for
the statements that take it. -/
theorem stability : RH.Thesis.StabilityHypothesis := RH.Hub.leaf_iff_stability.1 leaf

/-- The roots: each proposition with the theorem that proves it. -/
def roots : List (Name × Name) :=
  [(``RiemannHypothesis, ``RH.riemann_hypothesis),
   (``RH.AlpoClose.EveryCharacter, ``RH.generalized_riemann_hypothesis),
   (``RH.Thesis.RiemannHypothesis, ``RH.TieOutFill.thesisRH),
   (``RH.Hub.Leaf, ``RH.TieOutFill.leaf),
   (``RH.Thesis.StabilityHypothesis, ``RH.TieOutFill.stability),
   (``RH.Thesis.PhotonFree.PhotonFreePositivity, ``RH.RootFill.GrossKeatingHeight.photonFree),
   (``RH.FoldOrbits.FoldStep, ``RH.RootFill.FoldOrbits.foldStep),
   (``RH.FoldDoor.FoldStep, ``RH.RootFill.FoldDoor.foldStep),
   (``RH.Companion.RamanujanBound, ``RH.RootFill.HeatRamanujan.ramanujanBound),
   (``RH.Plans.FillM3M7.RamanujanBound, ``RH.RootFill.Plans.FillM3M7.ramanujanBound),
   (``RH.OneSided.DilationRamanujan, ``RH.RootFill.OneSided.dilationRamanujan)]

/-- The root whose proposition `t` is: first by the constant, then, for a closed proposition, by definitional equality. -/
def rootOf (t : Expr) : MetaM (Option (Name × Name)) := do
  let t := (← instantiateMVars t).consumeMData
  for (P, K) in roots do
    if t == mkConst P then return some (P, K)
  if t.hasFVar || t.hasMVar || t.hasLooseBVars then return none
  unless ← isProp t do return none
  for (P, K) in roots do
    let ok ← try withTransparency .default (isDefEq t (mkConst P)) catch _ => pure false
    if ok then return some (P, K)
  return none

/-- The first binder of `type` whose type is a root's proposition: its index, and the root. -/
def firstRoot (type : Expr) : MetaM (Option (Nat × Name × Name)) :=
  forallTelescope type fun xs _ => do
    for j in [0:xs.size] do
      if let some r ← rootOf (← inferType xs[j]!) then return some (j, r)
    return none

/-- The target's name: the source's name without its leading `RH` and `TieOut`, without a last `_vendored`, and without
the suffix that named the root. -/
def targetName (src : Name) : Name :=
  let cs := src.components
  let cs := if cs.head? == some `RH then cs.tail else cs
  let cs := if cs.head? == some `TieOut then cs.tail else cs
  let last := (cs.getLast?.getD `x).toString
  let last := if last.endsWith "_vendored" && last.length > 9 then (last.dropEnd 9).toString else last
  let sufs := ["_of_rh", "_of_RH", "_of_riemannHypothesis", "_of_everyCharacter", "_of_thesisRH"]
  let last := match sufs.find? (fun s => last.endsWith s && last.length > s.length) with
    | some s => (last.dropEnd s.length).toString
    | none => last
  (cs.dropLast ++ [Name.mkSimple last]).foldl (fun n c => n ++ c) `RH.TieOutFill

/-- `tie_fill src` adds `RH.TieOutFill.<src>` and `tie_fill src as name` adds `RH.TieOutFill.<name>`: the statement of
`src` with its hypotheses that are roots supplied by the roots' proofs, and, when it concludes an equivalence with a root
on one side, its other side. -/
syntax (name := tieFill) "tie_fill " ident (" as " ident)? : command

@[command_elab tieFill] def elabTieFill : CommandElab
  | `(tie_fill $src $[as $tgt?]?) => do
    let srcName ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo src
    let tgtName := match tgt? with
      | some t => `RH.TieOutFill ++ t.getId
      | none => targetName srcName
    liftTermElabM do
      let ci ← getConstInfo srcName
      let us := ci.levelParams.map mkLevelParam
      let mut type := ci.type
      let mut value := mkConst srcName us
      let mut used : Array Name := #[]
      for _ in [0:12] do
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
      -- the equivalence step
      let v := value
      let (t', v', side) ← forallTelescope type fun xs body => do
        let some (a, b) := body.consumeMData.iff? | return (type, value, none)
        let ra ← rootOf a
        let rb ← rootOf b
        match ra, rb with
        | some _, some _ => throwError "{srcName}: both sides of its equivalence are roots"
        | some (P, K), none =>
          let h := mkAppN v xs
          return (← mkForallFVars xs b, ← mkLambdaFVars xs (mkApp4 (mkConst ``Iff.mp) a b h (mkConst K)), some (P, K))
        | none, some (P, K) =>
          let h := mkAppN v xs
          return (← mkForallFVars xs a, ← mkLambdaFVars xs (mkApp4 (mkConst ``Iff.mpr) a b h (mkConst K)), some (P, K))
        | none, none => return (type, value, none)
      type := t'
      value := v'
      if let some (_, K) := side then used := used.push K
      if used.isEmpty then throwError "{srcName} takes no root as a hypothesis and is no equivalence with a root"
      if let some (P, K) ← rootOf type then
        throwError "{srcName}: what is left is the root's proposition {P} again, proved by {K}"
      if let some (P, _) ← forallTelescope type fun _ body => rootOf body then
        throwError "{srcName}: what is left concludes the root's proposition {P} again"
      addDecl <| .thmDecl { name := tgtName, levelParams := ci.levelParams, type := type, value := value }
      let ks := ", ".intercalate (used.toList.eraseDups.map fun k => s!"`{k}`")
      let doc := match side with
        | some (P, _) =>
          s!"The side of the equivalence `{srcName}` other than `{P}`, with every root it takes supplied by {ks}, and " ++
          s!"every other hypothesis as `{srcName}` states it. On the proof path it is `{srcName}` read off the proved root."
        | none =>
          s!"The statement of `{srcName}` with its hypotheses that are roots supplied by {ks}, and every other " ++
          s!"hypothesis as `{srcName}` states it. On the proof path it is `{srcName}` read off the proved root."
      addDocStringCore tgtName doc
  | _ => throwUnsupportedSyntax

end RH.TieOutFill
