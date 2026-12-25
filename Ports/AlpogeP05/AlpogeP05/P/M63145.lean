module
-- PORT: Alpöge–Anonymous–Claude project-05, anonymised edition (Sutherland's release, `Arithmetic_part{6,7}of14`):
-- `src/P/M63145.lean`, readable `P/Framework/PrimePowerFiltrations/StableGLAndDigitModels/SpanGtIndicatorIdentity.lean`.
-- Apache-2.0; Lean proofs attributed to Levent Alpöge, an anonymous collaborator and Claude. Written by
-- intake/raw/plans_2026-12-25/alpoge_p05_port/tools/stage.py; the lines marked `-- PORT:` are the only changes.

public import AlpogeP05.P.M18429  -- PORT: their `P.M18429`
import AlpogeP05.P.M61198  -- PORT: their `P.M61198`

@[expose] public section

namespace AlpogeP05  -- PORT: every name of this file is under `AlpogeP05` (the release codes are Ports/AlpogeZeros's too)

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace w357961.w080701
open w903466 v767560
variable {p : ℕ} [Fact p.Prime] {W : w630197 p} [W.IsDense]

theorem v873289.w997410 (D : v873289 W) (hp : 3 ≤ p) {σ : Type} [Fintype σ] [DecidableEq σ] {E : σ → w131897 → ZMod p}
    (hE : w369767 fun ω α => E α ω) (γ : σ → ℝ → ℝ≥0) (hγ : ∀ α, w485894 p (γ α)) :
    w523772 (w381257 Finset.univ fun α => D.w173384 (γ α) (E α)) := D.w275188 hγ hE hp

end w357961.w080701

end  -- PORT: closes a section their file leaves open, before `end AlpogeP05`

end AlpogeP05  -- PORT: see the namespace line
