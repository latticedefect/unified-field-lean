module
-- PORT: Alpöge–Anonymous–Claude project-05, anonymised edition (Sutherland's release, `Arithmetic_part{6,7}of14`):
-- `src/P/M89986.lean`, readable `P/ResidueGeometry/FiltrationSystems/SpanRangeIndicatorBase.lean`.
-- Apache-2.0; Lean proofs attributed to Levent Alpöge, an anonymous collaborator and Claude. Written by
-- intake/raw/plans_2026-12-25/alpoge_p05_port/tools/stage.py; the lines marked `-- PORT:` are the only changes.

public import AlpogeP05.P.M26719  -- PORT: their `P.M26719`

@[expose] public section

namespace AlpogeP05  -- PORT: every name of this file is under `AlpogeP05` (the release codes are Ports/AlpogeZeros's too)

open scoped NNReal BigOperators
noncomputable section
namespace w357961.w080701
open w903466
variable {p : ℕ} [Fact p.Prime] {W : w630197 p} {D : v873289 W} {n : ℕ} {η : ℝ} {Λ : Finset ℝ}

def w691392 (T : ∀ l : Λ, v501792 D n η l) (a : Λ × Fin n → ℝ≥0) : w583508 W n := fun E =>
  w381257 Finset.univ fun q : Λ × Fin n => a q • (T q.1).G (q.2 + 1) E
def w647302 (D : v873289 W) (n : ℕ) (η : ℝ) (Λ : Finset ℝ) : w583508 W n := w901719 D n fun _ => 1 - ∑ l ∈ Λ, w609296 η l

end w357961.w080701

end  -- PORT: closes a section their file leaves open, before `end AlpogeP05`

end AlpogeP05  -- PORT: see the namespace line
