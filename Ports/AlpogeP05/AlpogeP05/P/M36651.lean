module
-- PORT: Alpöge–Anonymous–Claude project-05, anonymised edition (Sutherland's release, `Arithmetic_part{6,7}of14`):
-- `src/P/M36651.lean`, readable `P/GaussianGeometryMethod/UltralimitSequences/TendstoGtLog.lean`.
-- Apache-2.0; Lean proofs attributed to Levent Alpöge, an anonymous collaborator and Claude. Written by
-- intake/raw/plans_2026-12-25/alpoge_p05_port/tools/stage.py; the lines marked `-- PORT:` are the only changes.

public import AlpogeP05.P.M40987  -- PORT: their `P.M40987`
public import AlpogeP05.P.M68977  -- PORT: their `P.M68977`
public import AlpogeP05.P.M32970  -- PORT: their `P.M32970`

@[expose] public section

namespace AlpogeP05  -- PORT: every name of this file is under `AlpogeP05` (the release codes are Ports/AlpogeZeros's too)

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators

namespace w357961.w075803.w547866
open w913560
variable {R : w913560}

theorem w625559 : Tendsto (fun i => Real.log (R.J i) / R.J i) (R.U : Filter ℕ) (𝓝 0) :=
  Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp w508728

theorem w862845 (s k : ℝ) :
    Tendsto (fun i => (s * R.J i + k * Real.log (R.J i)) / R.J i) (R.U : Filter ℕ) (𝓝 s) := by
  have h := (w625559 (R := R).const_mul k).const_add s
  rw [mul_zero, add_zero] at h
  refine h.congr' ?_
  filter_upwards [w016296.w171240] with i w513829
  field_simp

variable {A B : w453644} {x y : ℕ → ℝ}

end w357961.w075803.w547866

end AlpogeP05  -- PORT: see the namespace line
