module
-- PORT: Alpöge–Anonymous–Claude project-05, anonymised edition (Sutherland's release, `Arithmetic_part{6,7}of14`):
-- `src/Q/M96863.lean`, readable `Q/WittVectorsAndTensors/TensorValuationMetrics/Val.lean`.
-- Apache-2.0; Lean proofs attributed to Levent Alpöge, an anonymous collaborator and Claude. Written by
-- intake/raw/plans_2026-12-25/alpoge_p05_port/tools/stage.py; the lines marked `-- PORT:` are the only changes.
public import Mathlib.Computability.TuringMachine.Computable
public import Mathlib.Data.Finset.Card
public import Mathlib.Algebra.Ring.Parity
public import Mathlib.Data.Nat.Log
public import Mathlib.Data.List.Sort
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import AlpogeP05.Q.M17382  -- PORT: their `Q.M17382`
public import AlpogeP05.Q.M58372  -- PORT: their `Q.M58372`
public import AlpogeP05.Q.M64183  -- PORT: their `Q.M64183`
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import AlpogeP05.Q.M82482  -- PORT: their `Q.M82482`

@[expose] public section

namespace AlpogeP05  -- PORT: every name of this file is under `AlpogeP05` (the release codes are Ports/AlpogeZeros's too)
set_option linter.unusedSectionVars false
namespace w983227
class Val where
  K : Type
  [w674330 : Field K]
  [w399631 : Fintype K]
attribute [instance] Val.w674330 Val.w399631
open Finset w552359 Classical
open W (F)
open Comp (w843220 w733006 w410035 w513146)
variable [Val]

variable {ι κ : Type} {s s' : ℕ} {Φ Ψ : (ι → F) → 𝕂}

end w983227

end AlpogeP05  -- PORT: see the namespace line
