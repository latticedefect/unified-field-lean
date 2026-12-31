import Lean

/-!
# `supply`: a theorem of the tree with its proved hypotheses put in

Tom, 2026-12-30: "we have a lot of lean but a lot of stuff not connected", "even if they are dishcarged", "we have like 2-3
things of math that are the same thing". The scan of `dag/routes.jsonl` against `dag/graph.jsonl` found theorems that take, as a
hypothesis, a statement that another folder proves with no hypothesis, and no theorem anywhere combining the two. This file is
the tool that ties each such theorem to the proofs of its inputs.

`supply src using p₁ … pₙ as tgt` reads the statement of `src` as Lean elaborated it. For each binder whose type is the
statement of one of the `pᵢ` (closed, up to reducible unfolding), it removes the binder, puts `pᵢ` in its place in the later
binders and in the conclusion, and adds `tgt`, proved by `src` applied to the `pᵢ`. Every other hypothesis stays as `src`
states it. The kernel checks each one. It generalises `RH.KroneckerFill`'s `fill_kronecker` and `RH.KroneckerSupplied`'s
`fill_congruence`, which do this for one fixed input.

`same_statement A B as n` adds `n : (type of A) = (type of B)`, proved by `rfl`: the two theorems are one statement, not two
true statements made equal by `propext`.
-/

open Lean Meta Elab Command Term

namespace RH.TreeStitch

/-- `supply src using p₁ … pₙ as tgt`: the statement of `src` with every hypothesis that is the statement of a `pᵢ` supplied by
`pᵢ`. -/
syntax (name := supplyCmd) "supply " ident " using " (ppSpace ident)+ " as " ident : command

/-- The first binder of `type`, and the proof among `pfs` (a constant, possibly universe-polymorphic), whose statement is that
binder's type; the proof is returned with its universes instantiated. -/
def firstSupplied (type : Expr) (pfs : Array Name) : MetaM (Option (Nat × Expr)) :=
  forallTelescope type fun xs _ => do
    for j in [0:xs.size] do
      let t := (← instantiateMVars (← inferType xs[j]!)).consumeMData
      if t.hasFVar || t.hasExprMVar then continue
      for pn in pfs do
        let pci ← getConstInfo pn
        let r ← withNewMCtxDepth do
          let us ← pci.levelParams.mapM fun _ => mkFreshLevelMVar
          let T := (pci.instantiateTypeLevelParams us).consumeMData
          if ← withReducible (isDefEq T t) then
            let us ← us.mapM instantiateLevelMVars
            if us.any (·.hasMVar) then return none
            return some (Lean.mkConst pn us)
          return none
        if let some v := r then return some (j, v)
    return none

@[command_elab supplyCmd] def elabSupply : CommandElab
  | `(supply $src using $pfs* as $tgt) => do
    let srcName ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo src
    let tgtName := (← getCurrNamespace) ++ tgt.getId
    liftTermElabM do
      let ci ← getConstInfo srcName
      let mut proofs : Array Name := #[]
      for p in pfs do
        proofs := proofs.push (← realizeGlobalConstNoOverloadWithInfo p)
      let mut type := ci.type
      let mut value := Lean.mkConst srcName (ci.levelParams.map mkLevelParam)
      let mut used : Array Name := #[]
      for _ in [0:64] do
        let some (i, pf) ← firstSupplied type proofs | break
        let v := value
        let (t', v') ← forallBoundedTelescope type (some i) fun pre rest => do
          let .forallE _ _ R _ := rest.consumeMData | throwError "unexpected binder in {srcName}"
          let R' := R.instantiate1 pf
          let w ← forallTelescope R' fun post _ => mkLambdaFVars post (mkAppN v (pre ++ #[pf] ++ post))
          return (← mkForallFVars pre R', ← mkLambdaFVars pre w)
        type := t'
        value := v'
        used := used.push pf.constName!
      if used.isEmpty then throwError "{srcName} takes none of the statements supplied"
      addDecl <| .thmDecl { name := tgtName, levelParams := ci.levelParams, type := type, value := value }
      let lst := ", ".intercalate (used.toList.eraseDups.map fun n => s!"`{n}`")
      addDocStringCore tgtName <|
        s!"The statement of `{srcName}` with {used.size} hypothesis(es) supplied by {lst}, and every other hypothesis as " ++
        s!"`{srcName}` states it. Joins `{srcName}` to the proofs of its inputs (`RH.TreeStitch`, 2026-12-30)."
  | _ => throwUnsupportedSyntax

/-- `same_statement A B as n`: `n : type_of A = type_of B`, by `rfl`. -/
syntax (name := sameCmd) "same_statement " ident ppSpace ident " as " ident : command

@[command_elab sameCmd] def elabSame : CommandElab
  | `(same_statement $a $b as $n) => do
    let an ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo a
    let bn ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo b
    let nm := (← getCurrNamespace) ++ n.getId
    liftTermElabM do
      let ca ← getConstInfo an
      let cb ← getConstInfo bn
      unless ca.levelParams.isEmpty && cb.levelParams.isEmpty do throwError "universe parameters"
      unless ← isDefEq ca.type cb.type do throwError "{an} and {bn} are not the same statement"
      let ty ← mkEq ca.type cb.type
      let pf ← mkEqRefl ca.type
      addDecl <| .thmDecl { name := nm, levelParams := [], type := ty, value := pf }
      addDocStringCore nm <|
        s!"`{an}` and `{bn}` are one statement: their types are equal by `rfl` (`RH.TreeStitch`, 2026-12-30)."
  | _ => throwUnsupportedSyntax

end RH.TreeStitch
