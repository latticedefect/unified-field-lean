/-
scripts/envdump.lean: a template that writes every imported constant outside Mathlib, Lean, Std, Batteries, Init, Aesop,
Qq, ProofWidgets, Plausible and ImportGraph, as `name <TAB> module`, to OUTFILE. Fill MODULE and OUTFILE (e.g. with sed into
.lake/envdump/) and run with `lake env lean` under scripts/memguard.sh. Used 2026-12-29 to find the root-level names that
the AxiomWeil port and grh-compact both define, which stop one environment from loading both.
-/
import MODULE
open Lean

def skipModule (m : String) : Bool :=
  ["Mathlib.", "Lean.", "Std.", "Batteries.", "Init.", "Aesop.", "Qq.", "ProofWidgets.", "Plausible.", "ImportGraph."].any
    (fun s => m.startsWith s) || m == "Mathlib" || m == "Init" || m == "Lean" || m == "Std"

#eval show CoreM Unit from do
  let env ← getEnv
  let h ← IO.FS.Handle.mk "OUTFILE" .write
  for (n, _) in env.constants.map₁.toList do
    if let some idx := env.getModuleIdxFor? n then
      let ms := (env.header.moduleNames[idx.toNat]!).toString
      if !skipModule ms then
        h.putStrLn s!"{n}\t{ms}"
