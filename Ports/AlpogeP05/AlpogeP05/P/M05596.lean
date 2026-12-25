module
-- PORT: Alpöge–Anonymous–Claude project-05, anonymised edition (Sutherland's release, `Arithmetic_part{6,7}of14`):
-- `src/P/M05596.lean`, readable `P/ResidueGeometry/PrimeErrorTerms/ToNNRealLeOneLine.lean`.
-- Apache-2.0; Lean proofs attributed to Levent Alpöge, an anonymous collaborator and Claude. Written by
-- intake/raw/plans_2026-12-25/alpoge_p05_port/tools/stage.py; the lines marked `-- PORT:` are the only changes.

public import AlpogeP05.P.M12603  -- PORT: their `P.M12603`
import AlpogeP05.P.M40200  -- PORT: their `P.M40200`
import AlpogeP05.P.M76112  -- PORT: their `P.M76112`

@[expose] public section

namespace AlpogeP05  -- PORT: every name of this file is under `AlpogeP05` (the release codes are Ports/AlpogeZeros's too)

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace w357961.w080701
open w903466

private def w719260 {p : ℕ} [Fact p.Prime] [NeZero p] {W : w630197 p} [W.IsDense] {D : v873289 W} {n : ℕ} {η l : ℝ}
    (T : v501792 D n η l) (h : w478944 p η l) : v298554 W n l η where
  G := T.G
  q := T.q
  f := T.f
  w006941 E _ := T.w006941 E
  w907751 := T.w907751
  w375785 j hj := T.w515524 j j le_rfl hj
  w279611 j hj E hE := by simpa using T.w200134 j hj (-1) E hE
  w145197 j hj E E' _ _ := T.w145197 j hj E E'
  w515524 := T.w862361
  w804817 j hj E hE := ⟨(T.w308441 j hj E hE).2, w502244.w446288 T (by linarith [h.w868376]) hj hE⟩
  w214300 j hj α hα := by
    simpa only [w502244.w602665 _ _ hα.1] using (T.w214300 j hj _ (Real.toNNReal_le_one.2 hα.2)).1
  w090835 j hj α hα := by
    simpa only [w502244.w602665 _ _ hα.1] using (T.w214300 j hj _ (Real.toNNReal_le_one.2 hα.2)).2.1
  w793428 _ hj _ hα _ hE := w502244.w793428 T hj h hα hE
  w146884 := T.w146884
  w213170 := T.w213170
  w215372 := T.w215372
  w628497 := T.w628497
  w079639 := T.w310133
  w647571 := T.w647571
  w371964 j hj E₁ E₂ hE := (T.w997410 j hj 1 le_rfl E₁ E₂ hE).2.2.2
  w135095 j hj _ _ _ _ hE hs := w502244.w229237.w669449 (y := w583508.mul (w452652 η l) (T.G j)) (T.w865438 j hj) hE hs
  w968432 _ hj _ hr _ _ hE := w502244.w968432 T hj hE h.w868376 hr
  w196907 j hj ρ hρ E hE := ⟨(T.w838158 j hj ρ hρ).1.w252960 E hE, (T.w838158 j hj ρ hρ).2 E hE⟩
  w557169 j hj ϱ w041845 E E' hE := by
    have line : v642264 E E' p = fun ω => E ω + p * E' ω := funext fun ω => by rw [v642264, Int.cast_natCast]
    exact line ▸ T.w250142 j hj _ ϱ (Real.toNNReal_le_iff_le_coe.2 w041845) E E' hE
  w903478 _ hj _ _ s _ _ _ hk hc hα hα₁ hE := w502244.w903478 T hj hE hk hc h hα hα₁ s
  w924127 _ hj _ _ s _ _ hk hc hE := w502244.w924127 T hj hE hk hc s

end w357961.w080701

end  -- PORT: closes a section their file leaves open, before `end AlpogeP05`

end AlpogeP05  -- PORT: see the namespace line
