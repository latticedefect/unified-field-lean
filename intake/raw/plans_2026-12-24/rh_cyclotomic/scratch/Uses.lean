import Vendor.Whole.Dec24.CyclotomicStitch.CyclotomicZeta
import Vendor.Whole.Dec24.CyclotomicStitch.ArtinDirichlet

/-! Quick test: which outside theorems each route's proof term reaches (constant closure). -/

open Lean

/-- Whether the constant closure of `start` contains `target`. -/
def reaches (env : Environment) (target start : Name) : Bool := Id.run do
  let mut todo : Array Name := #[start]
  let mut seen : NameSet := {}
  while h : todo.size > 0 do
    let n := todo.back
    todo := todo.pop
    if n == target then return true
    if seen.contains n then continue
    seen := seen.insert n
    match env.find? n with
    | some ci => for m in ci.getUsedConstantsAsSet.toList do todo := todo.push m
    | none => pure ()
  return false

#eval show CoreM Unit from do
  let env ← getEnv
  let targets := [`OAI.NumberTheory.ExtendedRiemannHypothesis.dedekindZeta_criticalLine,
    `OAI.NumberTheory.Transcendence.Artin.Dedekind.euler, `New.grh,
    `OAI.NumberTheory.ExtendedRiemannHypothesis.heckeCriticalStrip_of_criticalLine,
    `OAI.NumberTheory.ExtendedRiemannHypothesis.artinCriticalStrip_of_criticalLine]
  for s in [`RH.CyclotomicStitch.fc_cyclotomic_grhCompact,
      `RH.CyclotomicStitch.dirichletCriticalLine_dedekind_openai,
      `RH.CyclotomicStitch.Artin.dirichletCriticalLine_artin] do
    for t in targets do
      IO.println s!"{s} uses {t}: {reaches env t s}"
