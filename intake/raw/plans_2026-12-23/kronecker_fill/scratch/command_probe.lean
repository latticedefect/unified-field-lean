import Lean
open Lean Meta Elab Command

/-! Quick test of the fill command on a toy statement (a dependent later binder, an instance binder, a trailing `∀`). -/

def PP : Prop := ∀ n : Nat, n = n
theorem pp : PP := fun _ => rfl
theorem srcT {n : Nat} [Inhabited (Fin (n+1))] (h0 : 0 < n) (hK : PP) (h1 : n < 5) (hdep : hK = hK) :
    ∀ m, m < n → m < 6 := by
  intro m hm; omega

syntax (docComment)? "fill_test " ident " as " ident : command

elab_rules : command
  | `($[$doc?]? fill_test $src as $tgt) => do
    let srcName ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo src
    let tgtName := (← getCurrNamespace) ++ tgt.getId
    liftTermElabM do
      let ci ← getConstInfo srcName
      let us := ci.levelParams.map mkLevelParam
      let P := mkConst ``PP
      let K := mkConst ``pp
      let idx ← forallTelescope ci.type fun xs _ => do
        let mut r : Option Nat := none
        for j in [0:xs.size] do
          if r.isNone && (← instantiateMVars (← inferType xs[j]!)).consumeMData == P then r := some j
        return r
      let some i := idx | throwError "{srcName} has no hypothesis {P}"
      let (type, value) ← forallBoundedTelescope ci.type (some i) fun pre rest => do
        let .forallE _ _ R _ := rest.consumeMData | throwError "unexpected binder in {srcName}"
        let R' := R.instantiate1 K
        let v ← forallTelescope R' fun post _ =>
          mkLambdaFVars post (mkAppN (mkConst srcName us) (pre ++ #[K] ++ post))
        return (← mkForallFVars pre R', ← mkLambdaFVars pre v)
      addDecl <| .thmDecl { name := tgtName, levelParams := ci.levelParams, type := type, value := value }
      let base := s!"`{srcName}` with its hypothesis of Kronecker's congruence supplied by `{``pp}`."
      let extra := match doc? with | some d => " " ++ d.getDocString | none => ""
      addDocStringCore tgtName (base ++ extra)

namespace Foo
/-- Extra words. -/
fill_test srcT as tgtT
end Foo

#check @Foo.tgtT
#print axioms Foo.tgtT
#eval show CommandElabM Unit from do
  let d ← findDocString? (← getEnv) `Foo.tgtT
  logInfo m!"{d}"
example : ∀ m, m < 3 → m < 6 := @Foo.tgtT 3 ⟨0⟩ (by decide) (by decide) rfl
