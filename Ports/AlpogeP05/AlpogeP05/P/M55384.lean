module
-- PORT: Alpöge–Anonymous–Claude project-05, anonymised edition (Sutherland's release, `Arithmetic_part{6,7}of14`):
-- `src/P/M55384.lean`, readable `P/Framework/SubmoduleSystems/LatticeSystemsAndDegrees/NonemptyArakelovDegree.lean`.
-- Apache-2.0; Lean proofs attributed to Levent Alpöge, an anonymous collaborator and Claude. Written by
-- intake/raw/plans_2026-12-25/alpoge_p05_port/tools/stage.py; the lines marked `-- PORT:` are the only changes.

public import AlpogeP05.P.M33392  -- PORT: their `P.M33392`
import AlpogeP05.P.M65603  -- PORT: their `P.M65603`
public import AlpogeZeros.PortShim  -- PORT: names of their pin missing at ours (Ports/AlpogeZeros/AlpogeZeros/PortShim.lean, imported, not copied)

@[expose] public section

namespace AlpogeP05  -- PORT: every name of this file is under `AlpogeP05` (the release codes are Ports/AlpogeZeros's too)

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace w357961
open w903466 v767560 v746865 w773256

theorem w378748 (A : v746865) : Nonempty (v622112 A) := by
  classical
  obtain ⟨f, hG, φ, hφ, w908846⟩ := w079990 A
  refine ⟨{
    deg := fun S => if h : A.v968609 S then f (v500975 S h) else 0
    summable := fun t S h => w537740 t h
    nonpos := fun S h => ?_
    w530411 := fun S S' h h' => ?_
    reindex := fun e S h => ?_
    act := fun g _ _ S h => ?_
    step := fun U hU => ?_
    w373349 := fun g S h hg => ?_
    cut := fun S h => ?_ }⟩
  · have := w908846 _ _ (.neg (v500975 S h))
    rw [map_neg, hφ] at this
    rw [dite_eq_left h]
    linarith
  · have h₁ := w908846 _ _ (.add (v500975 S h) (v500975 S' h'))
    have h₂ := w908846 _ _ (.sub (v500975 S h) (v500975 S' h'))
    simp only [map_sub, map_add, hφ] at h₁ h₂
    rw [dite_eq_left h, dite_eq_left h', dite_eq_left (w999643 h h'), w580082 h h']
    linarith
  · rw [dite_eq_left h, dite_eq_left (w807091 _ h), w787047 e h]
  · rw [dite_eq_left h, dite_eq_left (w450670 g h), ← w731743 g h, hG]
  · rw [dite_eq_left (w819018 hU), ← hφ]
    exact w908846 _ _ (.step hU)
  · have := w908846 _ _ (.w373349 hg h)
    rw [map_sub, hφ, hφ] at this
    rw [dite_eq_left h, dite_eq_left (w807091 _ h)]
    linarith
  · have := w908846 _ _ (.cut h)
    rw [map_sub, map_add, hφ, hφ, hφ] at this
    rw [dite_eq_left h, dite_eq_left (w807091 _ h), dite_eq_left (w258868 _ h)]
    linarith

end w357961

end  -- PORT: closes a section their file leaves open, before `end AlpogeP05`

end AlpogeP05  -- PORT: see the namespace line
