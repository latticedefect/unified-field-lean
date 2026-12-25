module
-- PORT: Alpöge–Anonymous–Claude project-05, anonymised edition (Sutherland's release, `Arithmetic_part{6,7}of14`):
-- `src/Q/M67946.lean`, readable `Q/WittVectorsAndTensors/TensorValuationMetrics/ValueEqZero.lean`.
-- Apache-2.0; Lean proofs attributed to Levent Alpöge, an anonymous collaborator and Claude. Written by
-- intake/raw/plans_2026-12-25/alpoge_p05_port/tools/stage.py; the lines marked `-- PORT:` are the only changes.
public import AlpogeP05.Q.M38184  -- PORT: their `Q.M38184`
public import AlpogeP05.Q.M15940  -- PORT: their `Q.M15940`
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.LinearAlgebra.Vandermonde
public import Mathlib.Analysis.MeanInequalities

@[expose] public section

namespace AlpogeP05  -- PORT: every name of this file is under `AlpogeP05` (the release codes are Ports/AlpogeZeros's too)

namespace w552359
open Finset
set_option linter.unusedSectionVars false

variable {K V X Y ι : Type} [Field K] [Fintype V] [DecidableEq V] [Fintype X] [Fintype Y]
  [Fintype ι] [Inhabited V] {φ : w662671 K V → ℝ} {u v w : V}

lemma w689352 {p : Prop} (h : ¬ p) : (v777704 p : K) = 0 := by simp [h]

variable [DecidableEq ι]

end w552359

end AlpogeP05  -- PORT: see the namespace line
