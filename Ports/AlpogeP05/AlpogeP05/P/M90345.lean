module
-- PORT: Alpöge–Anonymous–Claude project-05, anonymised edition (Sutherland's release, `Arithmetic_part{6,7}of14`):
-- `src/P/M90345.lean`, readable `P/LocalDegreesAtPrimes/PrimeWeightedDegrees/ExistsAtTopFilterUpwards.lean`.
-- Apache-2.0; Lean proofs attributed to Levent Alpöge, an anonymous collaborator and Claude. Written by
-- intake/raw/plans_2026-12-25/alpoge_p05_port/tools/stage.py; the lines marked `-- PORT:` are the only changes.

public import AlpogeP05.P.M69642  -- PORT: their `P.M69642`
public import AlpogeP05.P.M45441  -- PORT: their `P.M45441`
public import AlpogeP05.P.M54562  -- PORT: their `P.M54562`
public import AlpogeP05.P.M28359  -- PORT: their `P.M28359`
public import AlpogeP05.P.M03955  -- PORT: their `P.M03955`
import AlpogeP05.P.M41166  -- PORT: their `P.M41166`
import AlpogeP05.P.M01621  -- PORT: their `P.M01621`
import AlpogeP05.P.M51952  -- PORT: their `P.M51952`
import AlpogeP05.P.M62650  -- PORT: their `P.M62650`
import AlpogeP05.P.M02258  -- PORT: their `P.M02258`

@[expose] public section

namespace AlpogeP05  -- PORT: every name of this file is under `AlpogeP05` (the release codes are Ports/AlpogeZeros's too)

open Filter
namespace w357961.v622112
variable {A : v746865} (d : v622112 A)

theorem w988221 : ∃ C, d.w339979 C := by
  have h : ∀ᶠ C in atTop, d.w339979 C := by
    filter_upwards [eventually_ge_atTop 0, d.w878571, d.w631431, d.w510894, d.w280056, d.w638768, d.w493448, d.w835270,
      d.w935337, d.w102617] with C h₀ h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ h₉
    exact ⟨h₀, h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉⟩
  exact h.exists

end w357961.v622112

end AlpogeP05  -- PORT: see the namespace line
