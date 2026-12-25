module
-- PORT: Alpöge–Anonymous–Claude project-05, anonymised edition (Sutherland's release, `Arithmetic_part{6,7}of14`):
-- `src/P/M21783.lean`, readable `P/Framework/PrimePowerFiltrations/LiftingModels/LiftingModelLift.lean`.
-- Apache-2.0; Lean proofs attributed to Levent Alpöge, an anonymous collaborator and Claude. Written by
-- intake/raw/plans_2026-12-25/alpoge_p05_port/tools/stage.py; the lines marked `-- PORT:` are the only changes.

public import AlpogeP05.P.M88106  -- PORT: their `P.M88106`

@[expose] public section

namespace AlpogeP05  -- PORT: every name of this file is under `AlpogeP05` (the release codes are Ports/AlpogeZeros's too)

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace w357961.w080701
open w903466 v767560
variable {p : ℕ} [Fact p.Prime] {W : w630197 p} {j : ℕ} {D : v873289 W} {η l : ℝ} {G : w583508 W j}

structure w787681.Lift (O : w787681 D η l G) (ϱ : ℝ≥0) (γ : ℝ → ℝ≥0) (q : w583508 W (j + 1)) : Prop where
  w740982 : w485894 p γ
  w228972 : w762319 q
  le : Le q fun E => ϱ • w851296 W E
  w552201 : ∀ L, w369767 L → w530770 (q L) (G.up (j + 1) L) = ϱ * (j * v489123 η)
  w779923 : O.w779923 (q (w864189 (v663444 0))) = ϱ • O.G' (v663444 0) ⊞₂ O.Z.F γ (Finsupp.single 0 1)
  w305471 : ∀ L, w369767 L → w623087 (w532075 W (j + 1) L) (q L) (v201174 D η l j ϱ γ L)

end w357961.w080701

end  -- PORT: closes a section their file leaves open, before `end AlpogeP05`

end AlpogeP05  -- PORT: see the namespace line
