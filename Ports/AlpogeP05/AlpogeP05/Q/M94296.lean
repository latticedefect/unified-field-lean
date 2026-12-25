module
-- PORT: Alpöge–Anonymous–Claude project-05, anonymised edition (Sutherland's release, `Arithmetic_part{6,7}of14`):
-- `src/Q/M94296.lean`, readable `Q/WittVectorsAndTensors/FilteredWittVectors/CoeffIdentity.lean`.
-- Apache-2.0; Lean proofs attributed to Levent Alpöge, an anonymous collaborator and Claude. Written by
-- intake/raw/plans_2026-12-25/alpoge_p05_port/tools/stage.py; the lines marked `-- PORT:` are the only changes.
public import Mathlib

@[expose] public section

namespace AlpogeP05  -- PORT: every name of this file is under `AlpogeP05` (the release codes are Ports/AlpogeZeros's too)

namespace w548559
variable {σ R : Type*} [CommSemiring R]

theorem v925346 (m : σ →₀ ℕ) : (0 : MvPolynomial σ R).coeff m = 0 := rfl

theorem w670675 (a : σ →₀ ℕ) {P Q : MvPolynomial σ R} (h : P = Q) : P.coeff a = Q.coeff a := by rw [h]

end w548559

end AlpogeP05  -- PORT: see the namespace line
