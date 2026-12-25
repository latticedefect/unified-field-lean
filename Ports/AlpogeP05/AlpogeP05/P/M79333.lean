-- PORT: Alpöge–Anonymous–Claude project-05, anonymised edition (Sutherland's release, `Arithmetic_part{6,7}of14`):
-- `src/P/M79333.lean`, readable `P/ResidueGeometry/PrimeErrorTerms/Matrix.lean`.
-- Apache-2.0; Lean proofs attributed to Levent Alpöge, an anonymous collaborator and Claude. Written by
-- intake/raw/plans_2026-12-25/alpoge_p05_port/tools/stage.py; the lines marked `-- PORT:` are the only changes.
import AlpogeP05.P.M46456  -- PORT: their `P.M46456`
import AlpogeP05.P.M61107  -- PORT: their `P.M61107`
import AlpogeP05.P.M17294  -- PORT: their `P.M17294`
import AlpogeP05.P.M37072  -- PORT: their `P.M37072`

namespace AlpogeP05  -- PORT: every name of this file is under `AlpogeP05` (the release codes are Ports/AlpogeZeros's too)

namespace w439130.G
open w357961 w357961.w560388 w357961.w075803

theorem w375316 (h : w016441) (R : w913560) : Nonempty (v818032 w095491 R) := by
  obtain ⟨m⟩ := h
  obtain ⟨A⟩ := w811547 m
  obtain ⟨d⟩ := w378748 A
  obtain ⟨C, hA⟩ := d.w988221
  obtain ⟨S, -, -, hS⟩ := w478078 d hA (θ := 1 / 2) le_rfl one_half_lt_one R
  exact ⟨⟨S, hS, hS.mono fun _ hp => hp.normal⟩⟩

end w439130.G

end AlpogeP05  -- PORT: see the namespace line
