module
-- PORT: Alpöge–Anonymous–Claude project-05, anonymised edition (Sutherland's release, `Arithmetic_part{6,7}of14`):
-- `src/P/M48605.lean`, readable `P/Framework/GaussianModels/StepRankIntegrals/NumberFieldFinrankCondition.lean`.
-- Apache-2.0; Lean proofs attributed to Levent Alpöge, an anonymous collaborator and Claude. Written by
-- intake/raw/plans_2026-12-25/alpoge_p05_port/tools/stage.py; the lines marked `-- PORT:` are the only changes.

public import AlpogeP05.P.M01327  -- PORT: their `P.M01327`
public import AlpogeP05.P.M32461  -- PORT: their `P.M32461`

@[expose] public section

namespace AlpogeP05  -- PORT: every name of this file is under `AlpogeP05` (the release codes are Ports/AlpogeZeros's too)

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace w357961
open w903466 v767560
set_option warn.classDefReducibility false
universe u

structure v760493 (A : w058570 ℚ) {T : v556251} (b : w530795 A.M T) (K : Type) [Field K] where
  res : w058570 K
  red : ∀ {ι : Type} [Fintype ι], A.M.Sub ι →o res.M.Sub ι
  w884336 : ∀ {ι} [Fintype ι] (S : A.M.Sub ι), w322504.w553964 (M := res.M) (red S) = w322504.w553964 S
  w391139 : ∀ (x : w142571 v642603) a, x.v818032 → red ((A.F x).step a) = (res.F x).step a
  w009409 : ∀ g ι [Fintype ι] (S : A.M.Sub ι), red ((A.act.hom g).app ι S) = (res.act.hom g).app ι (red S)
  w099784 : ∀ {ι κ} [Fintype ι] [Fintype κ] (S : A.M.Sub ι) (S' : A.M.Sub κ),
    red (S.w530411 S' : A.M.Sub (ι ⊕ κ)) = (red S).w530411 (red S')
  w738573 : ∀ {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι ℤ) (S : A.M.Sub ι),
    (red S).map (w837720 _ t) ≤ red (S.map (w837720 ℚ t)) ∧
    res.M.rel (red (S.map (w837720 ℚ t))) ((red S).map (w837720 _ t)) ≤
      T.rel (b.w199037 (S.map (w837720 ℚ t))) ((b.w199037 S).map t)

end w357961

end  -- PORT: closes a section their file leaves open, before `end AlpogeP05`

end AlpogeP05  -- PORT: see the namespace line
