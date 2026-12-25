module
-- PORT: Alpöge–Anonymous–Claude project-05, anonymised edition (Sutherland's release, `Arithmetic_part{6,7}of14`):
-- `src/P/M01621.lean`, readable `P/LocalDegreesAtPrimes/PrimeWeightedDegrees/AtTop.lean`.
-- Apache-2.0; Lean proofs attributed to Levent Alpöge, an anonymous collaborator and Claude. Written by
-- intake/raw/plans_2026-12-25/alpoge_p05_port/tools/stage.py; the lines marked `-- PORT:` are the only changes.

public import AlpogeP05.P.M54562  -- PORT: their `P.M54562`
import AlpogeP05.P.M63701  -- PORT: their `P.M63701`

@[expose] public section

namespace AlpogeP05  -- PORT: every name of this file is under `AlpogeP05` (the release codes are Ports/AlpogeZeros's too)

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace w357961
open w903466 v767560
namespace v622112
variable {A : v746865} (d : v622112 A)

theorem w835270 : ∀ᶠ C in atTop, d.w666657 C := by
  obtain ⟨C₀, h₀, w868153⟩ := ((eventually_ge_atTop 0).and d.w606018).exists
  filter_upwards [eventually_ge_atTop (16 * C₀ + 416)] with C hC k E p hp
  exact ⟨v746865.w696187 E.tov999155 E.fin (w272062.v141600 ℚ hp), w272062.w694178 d E h₀ w868153 hC hp⟩

end v622112
end w357961

end  -- PORT: closes a section their file leaves open, before `end AlpogeP05`

end AlpogeP05  -- PORT: see the namespace line
