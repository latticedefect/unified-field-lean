/-
Copyright (c) 2022 Kim Morrison. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison, Kyle Miller
-/
module

public import Mathlib.Tactic.Convert

/-!
# PORT: `convert` and `convert_to` as at project-05's pin (the same pin as project-zeros')

A copy of `Ports/AlpogeZeros/AlpogeZeros/Backport/Convert.lean` (the project-zeros port's), with its one definition under
`AlpogeP05.Backport`: the AlpogeP05 port imports no module of the AlpogeZeros port but its `PortShim`. The text below is
that file's.

At leanprover-community/mathlib4 @ d13f23b723b8 (project-zeros' pin), `Mathlib/Tactic/Convert.lean`'s
`Convert.CheapConfig` (used by `convert`), and `Convert.ExpensiveConfig` (used by `convert!`), which extends it, set
`preTransparency := .instances`: an instance equality is closed at the pre-step. Our pin's `Convert.CheapConfig` leaves
`Congr!.Config`'s `preTransparency := .reducible`, so our `convert` leaves goals such as `Real.instLE =
Real.instPreorder.toLE` that theirs closes. Everything else in the two files' `convert` is the same.

These are our pin's `elab_rules` for `convert` and `convert_to` (`Mathlib/Tactic/Convert.lean`), with the
configuration's `preTransparency` set to `.instances` after it is elaborated. They are tried before ours, in the
modules that import this one.
-/

public meta section

open Lean Meta Elab Tactic

namespace AlpogeP05.Backport

/-- Our `Convert.elabConfig`, with their pin's `preTransparency := .instances`. -/
def convertConfig (expensive : Bool) (stx : Syntax) : TacticM Congr!.Config := do
  let config ← Convert.elabConfig expensive stx
  pure { config with preTransparency := .instances }

end AlpogeP05.Backport

elab_rules : tactic
| `(tactic| convert $[!%$expensive]? $cfg $[←%$sym]? $term $[using $n]? $[with $ps?*]?) =>
  withMainContext do
    let config ← AlpogeP05.Backport.convertConfig expensive.isSome cfg
    let patterns := (ps?.getD #[]).toList
    let expectedType ← mkFreshExprMVar (mkSort (← getLevel (← getMainTarget)))
    let (e, gs) ← Mathlib.Tactic.elabTermForConvert term expectedType
    liftMetaTactic fun g ↦
      return (← g.convert e sym.isSome (n.map (·.getNat)) config patterns) ++ gs

elab_rules : tactic
| `(tactic| convert_to $[!%$expensive]? $cfg $[←%$sym]? $newType $[using $n]?
    $[with $ps?*]? $[$loc?:location]?) => do
  let n : ℕ := n |>.map (·.getNat) |>.getD 1
  let config ← AlpogeP05.Backport.convertConfig expensive.isSome cfg
  let patterns := (ps?.getD #[]).toList
  withLocation (expandOptLocation (mkOptionalNode loc?))
    (atLocal := fun fvarId ↦ do
      let (e, gs) ← Mathlib.Tactic.elabTermForConvert newType (← inferType (← fvarId.getType))
      liftMetaTactic fun g ↦ do
        let (g', gs') ← g.convertLocalDecl fvarId e sym.isSome n config patterns
        return (gs' ++ (g' :: gs)))
    (atTarget := do
      let expectedType ← mkFreshExprMVar (mkSort (← getLevel (← getMainTarget)))
      let (e, gs) ← Mathlib.Tactic.elabTermForConvert (← `((id ?_ : $newType))) expectedType
      liftMetaTactic fun g ↦
        return (← g.convert e sym.isSome n config patterns) ++ gs)
    (failed := fun _ ↦ throwError "convert_to failed")

end
