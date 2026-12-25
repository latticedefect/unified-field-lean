module
-- PORT: Alpöge–Anonymous–Claude project-05, anonymised edition (Sutherland's release, `Arithmetic_part{6,7}of14`):
-- `src/P/M21893.lean`, readable `P/Framework/DyadicCycleBound/EqualityGadgets/ValElim.lean`.
-- Apache-2.0; Lean proofs attributed to Levent Alpöge, an anonymous collaborator and Claude. Written by
-- intake/raw/plans_2026-12-25/alpoge_p05_port/tools/stage.py; the lines marked `-- PORT:` are the only changes.

public import AlpogeP05.P.M61814  -- PORT: their `P.M61814`
import AlpogeP05.P.M91622  -- PORT: their `P.M91622`
import AlpogeP05.P.M50888  -- PORT: their `P.M50888`

@[expose] public section

namespace AlpogeP05  -- PORT: every name of this file is under `AlpogeP05` (the release codes are Ports/AlpogeZeros's too)

namespace w357961.v810778
variable [Val] {D i x x' w s : ℕ} {p : w049791}
theorem w023154 (h : w483981 D i p x' w s) (hx : x' ≤ x) (hs : w ≤ s) :
    v905648 D i p x x' w (1000 * (x + 2) ^ 2 * (s + 1)) :=
  (w617791.w578133 h).elim fun S => w617791.w918998 S hx hs
theorem w232564 (h : w483981 D i p x w s) (hs : w ≤ s) : w456176 D i p x w (1000 * (x + 2) ^ 2 * (s + 1)) :=
  (w617791.w578133 h).elim fun S => w617791.w958269 S hs

end w357961.v810778

end AlpogeP05  -- PORT: see the namespace line
