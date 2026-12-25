module
-- PORT: Alpöge–Anonymous–Claude project-05, anonymised edition (Sutherland's release, `Arithmetic_part{6,7}of14`):
-- `src/P/M62650.lean`, readable `P/LocalDegreesAtPrimes/PrimeWeightedDegrees/AtTop4.lean`.
-- Apache-2.0; Lean proofs attributed to Levent Alpöge, an anonymous collaborator and Claude. Written by
-- intake/raw/plans_2026-12-25/alpoge_p05_port/tools/stage.py; the lines marked `-- PORT:` are the only changes.

public import AlpogeP05.P.M54562  -- PORT: their `P.M54562`
import AlpogeP05.P.M72865  -- PORT: their `P.M72865`
import AlpogeP05.P.M88585  -- PORT: their `P.M88585`

@[expose] public section

namespace AlpogeP05  -- PORT: every name of this file is under `AlpogeP05` (the release codes are Ports/AlpogeZeros's too)

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace w357961
open w903466 v767560
namespace v622112
variable {A : v746865} (d : v622112 A)

theorem w935337 : ∀ᶠ C in atTop, d.w002778 C := by
  obtain ⟨C₀, hC₀⟩ := d.w606018.exists
  filter_upwards [eventually_ge_atTop (C₀ + 96)] with C hC k E h₀
  exact ⟨w645948.w099884 E, w645948.w398764 E, w645948.w752800 d E hC₀ hC h₀,
    fun u ℓ z' R' hu hoff fin hz => w645948.w123694 d E ℓ h₀ hu hoff fin hz⟩

end v622112
end w357961

end  -- PORT: closes a section their file leaves open, before `end AlpogeP05`

end AlpogeP05  -- PORT: see the namespace line
