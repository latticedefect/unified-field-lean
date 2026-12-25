module
-- PORT: Alpöge–Anonymous–Claude project-05, anonymised edition (Sutherland's release, `Arithmetic_part{6,7}of14`):
-- `src/P/M38207.lean`, readable `P/GaussianGeometryEstimates/Ultralimits/InfFin.lean`.
-- Apache-2.0; Lean proofs attributed to Levent Alpöge, an anonymous collaborator and Claude. Written by
-- intake/raw/plans_2026-12-25/alpoge_p05_port/tools/stage.py; the lines marked `-- PORT:` are the only changes.

public import AlpogeP05.P.M96674  -- PORT: their `P.M96674`
public import AlpogeP05.P.M68204  -- PORT: their `P.M68204`

@[expose] public section

namespace AlpogeP05  -- PORT: every name of this file is under `AlpogeP05` (the release codes are Ports/AlpogeZeros's too)

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators
noncomputable section

namespace w357961.w075803

open w903466
namespace v232698
variable {R : w913560} (S : v232698 R)
def v485645 : v921748 → S.w537143
  | .fin u => (S.w321175 u).choose
  | .inf u => (S.w170206 u).choose
def v749107 (u : ℕ → ℕ) : S.w703009 → (S.v485645 (.fin u)).B := (S.w321175 u).choose_spec.choose
theorem w797018 {u} (h : (v921748.fin u).v364617 R) : w534041 u (S.v485645 (.fin u)) (S.v749107 u) :=
  ((S.w321175 u).choose_spec.choose_spec h).2
theorem w894015 {u} (h : (v921748.inf u).v364617 R) : w681553 u (S.v485645 (.inf u)) := ((S.w170206 u).choose_spec h).2
theorem w727006 : ∀ {𝔭 : v921748}, 𝔭.v364617 R → (S.v485645 𝔭).v602443
  | .fin u, h => ((S.w321175 u).choose_spec.choose_spec h).1
  | .inf u, h => ((S.w170206 u).choose_spec h).1
def u₀ (R : w913560) (i : ℕ) : ℕ := ⌈Real.exp (R.J i)⌉₊
def w992900 (a c : ℕ → ℕ) (y z : S.X) : ℝ := (S.v485645 (.inf (u₀ R))).w427330 y
  ((S.v485645 (.inf (u₀ R))).ν ((R.v115716 fun i => Real.log (c i / a i)).toNNReal • z))
end v232698

end w357961.w075803

end  -- PORT: closes a section their file leaves open, before `end AlpogeP05`

end AlpogeP05  -- PORT: see the namespace line
