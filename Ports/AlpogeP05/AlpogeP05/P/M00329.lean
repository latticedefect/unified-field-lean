module
-- PORT: Alpöge–Anonymous–Claude project-05, anonymised edition (Sutherland's release, `Arithmetic_part{6,7}of14`):
-- `src/P/M00329.lean`, readable `P/Framework/TensorValuations/DyadicCycleApproximation/OrderDualIntegral.lean`.
-- Apache-2.0; Lean proofs attributed to Levent Alpöge, an anonymous collaborator and Claude. Written by
-- intake/raw/plans_2026-12-25/alpoge_p05_port/tools/stage.py; the lines marked `-- PORT:` are the only changes.

public import AlpogeP05.P.M72789  -- PORT: their `P.M72789`
public import AlpogeP05.P.M00506  -- PORT: their `P.M00506`
import AlpogeP05.P.M83509  -- PORT: their `P.M83509`

@[expose] public section

namespace AlpogeP05  -- PORT: every name of this file is under `AlpogeP05` (the release codes are Ports/AlpogeZeros's too)

open Finset Filter Topology

namespace w357961

variable {V V' : Type} {X Y Z : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)] [∀ v, Fintype (Y v)]
  [∀ v, Fintype (Z v)]
variable {O : w724855} [Nonempty V]

theorem w451035.w482530 {ι : Type} [Fintype ι] [DecidableEq ι] {W : ι → V → Type} [∀ i v, Fintype (W i v)]
    {S : ι → (∀ v, X v) → ℚ} {T : ∀ i, (∀ v, W i v) → ℚ} (hT : ∀ i, Integral (T i) ∧ T i ≠ 0)
    (h : ∀ i, w451035 O (S i) (T i)) : w451035 O (∑ i, S i) (w264436 T) :=
  OrderDual.w624244 hT h

theorem v412880.v974137.le' {P : Type} {F : v412880 P} (hF : F.v974137 O) {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ}
    (hT : Integral T) (h0 : T ≠ 0) (h : w451035 O S T) (y : V → P) : F.val (w156992 S y) ≤ F.val (w156992 T y) := by
  rcases eq_or_ne S 0 with rfl | hS0
  · rw [F.zero]
    exact F.v479103 _
  obtain ⟨q, hq, hS⟩ := w078311 S
  have hq' : (q : ℚ) ≠ 0 := by positivity
  rw [← F.smul hq' S y]
  exact hF.le hT h0 (h.v391426 q) hS (smul_ne_zero hq' hS0) y

theorem w451035.w720757 {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} (hT : Integral T) (h0 : T ≠ 0)
    (h : ∀ F : v412880 V, F.v974137 O → F.val (w156992 S id) ≤ F.val (w156992 T id)) : w451035 O S T := by
  inhabit V
  exact OrderDual.w475622 hT h0 h

end w357961

end AlpogeP05  -- PORT: see the namespace line
