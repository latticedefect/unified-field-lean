module
-- PORT: Alpöge–Anonymous–Claude project-05, anonymised edition (Sutherland's release, `Arithmetic_part{6,7}of14`):
-- `src/P/M52157.lean`, readable `P/Framework/PrimePowerFiltrations/LiftingModels/LiftingModel.lean`.
-- Apache-2.0; Lean proofs attributed to Levent Alpöge, an anonymous collaborator and Claude. Written by
-- intake/raw/plans_2026-12-25/alpoge_p05_port/tools/stage.py; the lines marked `-- PORT:` are the only changes.

public import AlpogeP05.P.M56929  -- PORT: their `P.M56929`

@[expose] public section

namespace AlpogeP05  -- PORT: every name of this file is under `AlpogeP05` (the release codes are Ports/AlpogeZeros's too)

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace w357961.w080701
open w903466 v767560
variable {p : ℕ} [Fact p.Prime] {W : w630197 p} {j : ℕ}

structure w787681 (D : v873289 W) (η l : ℝ) (G : w583508 W j) where
  T : w860538 (w596133 W j) (w071100 G)
  Z : w052702 p T.N
  w955081 : ∀ d : v954643 p, d ≠ 0 → Z.F 1 d = T.low (w332852 G (Submodule.span (ZMod p) {d}))
  w296702 : ∀ φ, w736061 p φ → Z.H 1 φ = T.w779923.w392085 (w096572 D η l G φ)

variable [W.IsDense] {D : v873289 W} {η l : ℝ} {G : w583508 W j}
namespace w787681
variable (O : w787681 D η l G)
abbrev w779923 (u : W.M.F) : O.T.N.F := O.T.w779923.w392085 u
abbrev G' (a : w617383 p j) : O.T.N.F := O.w779923 (G.up (j + 1) (w864189 a))
def w186092 (g : w234091 p j) (i : ℕ) : O.T.N.F := O.T.low fun d => w151294 G g ((Finset.range d).erase i)
end w787681

end w357961.w080701

end  -- PORT: closes a section their file leaves open, before `end AlpogeP05`

end AlpogeP05  -- PORT: see the namespace line
