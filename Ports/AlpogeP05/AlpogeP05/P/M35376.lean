-- PORT: Alpöge–Anonymous–Claude project-05, anonymised edition (Sutherland's release, `Arithmetic_part{6,7}of14`):
-- `src/P/M35376.lean`, readable `P/AbcPolynomialMethod/NullSpaceVanishing/PrimeDepCondition.lean`.
-- Apache-2.0; Lean proofs attributed to Levent Alpöge, an anonymous collaborator and Claude. Written by
-- intake/raw/plans_2026-12-25/alpoge_p05_port/tools/stage.py; the lines marked `-- PORT:` are the only changes.
import AlpogeP05.P.M35199  -- PORT: their `P.M35199`

namespace AlpogeP05  -- PORT: every name of this file is under `AlpogeP05` (the release codes are Ports/AlpogeZeros's too)

open scoped NNReal BigOperators
noncomputable section
namespace w439130.w949381
open w357961 w357961.w560388.w846893 MvPolynomial
open w357961.w560388 (w689164 w850890)

def w335713 : Prop := ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (p : ℕ) [Fact p.Prime] (dep : ι → ℕ) (y y' : ι → ℤ)
    (T T' : Finset ι) (θ : ℝ), (∀ l ∈ T, y l ≡ y' l [ZMOD (p : ℤ) ^ dep l]) → T ⊆ T' →
  w084218 dep (w080701.w702044 p) (w664217 p (w080701.w702044 p) y) (w502878 T) θ ≤
    w084218 dep (w080701.w702044 p) (w664217 p (w080701.w702044 p) y') (w502878 T') θ

end w439130.w949381

end  -- PORT: closes a section their file leaves open, before `end AlpogeP05`

end AlpogeP05  -- PORT: see the namespace line
