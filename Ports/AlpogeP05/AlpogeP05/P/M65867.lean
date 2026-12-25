module
-- PORT: Alpöge–Anonymous–Claude project-05, anonymised edition (Sutherland's release, `Arithmetic_part{6,7}of14`):
-- `src/P/M65867.lean`, readable `P/Framework/PointHyperplaneModels/ModelAxioms/MatrixBound.lean`.
-- Apache-2.0; Lean proofs attributed to Levent Alpöge, an anonymous collaborator and Claude. Written by
-- intake/raw/plans_2026-12-25/alpoge_p05_port/tools/stage.py; the lines marked `-- PORT:` are the only changes.

public import AlpogeP05.P.M19375  -- PORT: their `P.M19375`

@[expose] public section

namespace AlpogeP05  -- PORT: every name of this file is under `AlpogeP05` (the release codes are Ports/AlpogeZeros's too)

open scoped NNReal
noncomputable section
namespace w357961.w903466
variable {X : Type*} [MetricSpace X] [w903466 X] [v767560 X] {n n' m m' x y : X}

theorem w478944.w593003 (hn : n ⊞₂ n' = 0) (hm : m ⊞₂ m' = 0) (w733626 : w478944 n n' x) (ny : w478944 n n' y)
    (w382937 : w478944 m m' x) (my : w478944 m m' y) (w544947 : w478944 m m' n) : (x ⊞₂ n) ⊞₂ (y ⊞₂ m) = (x ⊞₂ y) ⊞₂ (n ⊞₂ m) := by
  rw [← w478944.v084743 hm (w478944.box hm w382937 w544947) my, w661912 (x ⊞₂ n), ← w478944.v084743 hn ny w733626, w661912 y,
    w478944.v084743 hm (w478944.box hm w382937 my) w544947]

theorem w478944.w865593 (hn : n ⊞₂ n' = 0) (w733626 : w478944 n n' x) (ny : w478944 n n' y) :
    (x ⊞₂ n) ⊞₂ (y ⊞₂ n') = x ⊞₂ y := by
  have hn' : n' ⊞₂ n = 0 := (w661912 _ _).trans hn
  rw [w478944.w593003 hn hn' w733626 ny w733626.symm ny.symm (w216329 hn).symm, hn, w360789]

theorem w478944.w867396 (hn : n ⊞₂ n' = 0) (hm : m ⊞₂ m' = 0) (w733626 : w478944 n n' x) (ny : w478944 n n' y)
    (nm : w478944 n n' m) (w382937 : w478944 m m' x) (my : w478944 m m' y) (w544947 : w478944 m m' n) :
    w530770 (x ⊞₂ n) (y ⊞₂ m) = w530770 x y + w530770 n y + (w530770 x m + w530770 n m) := by
  rw [w478944.w828581 hm my (w478944.box hm w382937 w544947), w044525 _ y, w044525 _ m, w478944.w828581 hn w733626 ny, w478944.w828581 hn w733626 nm,
    w044525 y, w044525 y, w044525 m, w044525 m]

end w357961.w903466

end  -- PORT: closes a section their file leaves open, before `end AlpogeP05`

end AlpogeP05  -- PORT: see the namespace line
