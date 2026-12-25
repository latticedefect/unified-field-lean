module
-- PORT: Alpöge–Anonymous–Claude project-05, anonymised edition (Sutherland's release, `Arithmetic_part{6,7}of14`):
-- `src/Q/M10576.lean`, readable `Q/WittVectorsAndTensors/TensorValuationMetrics/CondPort.lean`.
-- Apache-2.0; Lean proofs attributed to Levent Alpöge, an anonymous collaborator and Claude. Written by
-- intake/raw/plans_2026-12-25/alpoge_p05_port/tools/stage.py; the lines marked `-- PORT:` are the only changes.
public import AlpogeP05.Q.M04138  -- PORT: their `Q.M04138`
public import AlpogeP05.Q.M01956  -- PORT: their `Q.M01956`
public import Mathlib.GroupTheory.Perm.ViaEmbedding

@[expose] public section

namespace AlpogeP05  -- PORT: every name of this file is under `AlpogeP05` (the release codes are Ports/AlpogeZeros's too)

namespace w933934
open Finset w552359
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
open Classical
noncomputable section

def w313531 {X X' H : Type} (ε : X' × H ≃ X) (pm : H → Equiv.Perm X') (fl : Equiv.Perm H) : Equiv.Perm X :=
  (ε.symm.trans ((Equiv.prodCongrLeft pm).trans ((Equiv.refl _).prodCongr fl))).trans ε
@[simp] lemma w213217 {X X' H : Type} (ε : X' × H ≃ X) (pm fl o u) :
    w313531 ε pm fl (ε (o, u)) = ε (pm u o, fl u) := by simp [w313531]

def w000517 {D H : Type} (port : D × Bool ↪ H) (p : (D × Bool) × H) (b : Bool) : H := cond b (port p.1) p.2

end
end w933934

end AlpogeP05  -- PORT: see the namespace line
