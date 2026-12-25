module
-- PORT: Alpöge–Anonymous–Claude project-05, anonymised edition (Sutherland's release, `Arithmetic_part{6,7}of14`):
-- `src/P/M67495.lean`, readable `P/GaussianGeometryMethod/UltralimitSequences/MultiplicityBound.lean`.
-- Apache-2.0; Lean proofs attributed to Levent Alpöge, an anonymous collaborator and Claude. Written by
-- intake/raw/plans_2026-12-25/alpoge_p05_port/tools/stage.py; the lines marked `-- PORT:` are the only changes.

public import AlpogeP05.P.M75410  -- PORT: their `P.M75410`
public import AlpogeP05.P.M36651  -- PORT: their `P.M36651`

@[expose] public section

namespace AlpogeP05  -- PORT: every name of this file is under `AlpogeP05` (the release codes are Ports/AlpogeZeros's too)

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators

namespace w357961.w075803.w547866
open w913560
variable {R : w913560} {a b c : ℕ → ℕ}

variable {r : ℕ} {𝔭 𝔮 : v921748} {u v w : ℕ → ℕ}

theorem w831814 (w233979 : 𝔭.v364617 R) : ∀ᶠ i in (R.U : Filter ℕ), (𝔭.v490912 i : ℝ) ≤ 𝔭.u i := by
  filter_upwards [w233979.1] with i hu
  cases 𝔭 with
  | fin u => simp [v921748.v490912, v921748.u]
  | inf u => simpa [v921748.v490912] using one_le_two.trans hu

variable (W : w370565 R a b c)

end w357961.w075803.w547866

end AlpogeP05  -- PORT: see the namespace line
