module
-- PORT: Alpöge–Anonymous–Claude project-05, anonymised edition (Sutherland's release, `Arithmetic_part{6,7}of14`):
-- `src/P/M60385.lean`, readable `P/Framework/PointHyperplaneModels/CellDecompositions/OnePointZMod.lean`.
-- Apache-2.0; Lean proofs attributed to Levent Alpöge, an anonymous collaborator and Claude. Written by
-- intake/raw/plans_2026-12-25/alpoge_p05_port/tools/stage.py; the lines marked `-- PORT:` are the only changes.

public import AlpogeP05.P.M09897  -- PORT: their `P.M09897`
public import AlpogeP05.P.M47331  -- PORT: their `P.M47331`

@[expose] public section

namespace AlpogeP05  -- PORT: every name of this file is under `AlpogeP05` (the release codes are Ports/AlpogeZeros's too)

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace w357961.w080701
open w903466 v767560
open w904492
variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K]
variable {M : w322504.{0} K} {a : w696799 (w921064 p) M}
open v287062
def w101917 (v : v954643 p) : OnePoint (ZMod p) → v954643 p
  | OnePoint.infty => w166090 w383107 v
  | (s : ZMod p) => e p 0 + s • w166090 w383107 v
open Classical in
def w351248 (z : OnePoint (ZMod p) → M.F) : w250134 p M :=
  v090231 p (Finset.univ.map (v343061 p)) fun v => z (Function.invFun (v343061 p) v)
def v287062.w883963 (X : v287062 a) (j : ℕ) (θ : ℝ) (ϱ : ℕ) (v : v954643 p) : M.F :=
  (w351248 fun s => X.F (w101917 v s)).w467236 j (0 : K) (w231339 p X.w224517 j θ ϱ)

end w357961.w080701

end  -- PORT: closes a section their file leaves open, before `end AlpogeP05`

end AlpogeP05  -- PORT: see the namespace line
