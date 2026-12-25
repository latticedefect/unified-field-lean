module
-- PORT: Alpöge–Anonymous–Claude project-05, anonymised edition (Sutherland's release, `Arithmetic_part{6,7}of14`):
-- `src/Q/M11462.lean`, readable `Q/WittVectorsAndTensors/TensorValuationMetrics/LocPosCondition.lean`.
-- Apache-2.0; Lean proofs attributed to Levent Alpöge, an anonymous collaborator and Claude. Written by
-- intake/raw/plans_2026-12-25/alpoge_p05_port/tools/stage.py; the lines marked `-- PORT:` are the only changes.
public import AlpogeP05.Q.M84779  -- PORT: their `Q.M84779`

@[expose] public section

namespace AlpogeP05  -- PORT: every name of this file is under `AlpogeP05` (the release codes are Ports/AlpogeZeros's too)

namespace w983227
open Finset w552359 w933934 Classical
open W (F)
open Comp (w843220)
open Fintype (card)
noncomputable section
variable [Val]

def w830890 : Prop := ∀ a k, k ≤ a * a → ∃ (g : Fin (2 * 4 ^ a) → v188849 k) (m C : ℕ),
  ∀ (J : Type) [Fintype J] (loc : J → v188849 k), ∃ (pos : ℕ → J → v188849 k) (mv : ℕ → J → Option (Fin (2 * 4 ^ a))),
    pos 0 = loc ∧ (∀ i j, pos (i + 1) j = pos i j + (mv i j).elim 0 g) ∧
    4 ^ a * ∑ u, ∑ p, (∑ i : Fin m, #{j | pos i j = u ∧ mv i j = some p}) ^ 2 ≤
      1000 * ∑ u, #{j | loc j = u} ^ 2 + C ∧
    ∀ v, 2 ^ k * #{j | pos m j = v} ^ 2 ≤ 1000 * ∑ u, #{j | loc j = u} ^ 2 + C

end
end w983227

end AlpogeP05  -- PORT: see the namespace line
