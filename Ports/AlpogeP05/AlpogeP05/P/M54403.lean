module
-- PORT: Alpöge–Anonymous–Claude project-05, anonymised edition (Sutherland's release, `Arithmetic_part{6,7}of14`):
-- `src/P/M54403.lean`, readable `P/Framework/GaussianModelRealization/PlanarTensorFamilies/PolynomialBound.lean`.
-- Apache-2.0; Lean proofs attributed to Levent Alpöge, an anonymous collaborator and Claude. Written by
-- intake/raw/plans_2026-12-25/alpoge_p05_port/tools/stage.py; the lines marked `-- PORT:` are the only changes.

public import AlpogeP05.P.M33708  -- PORT: their `P.M33708`
import AlpogeP05.P.M14080  -- PORT: their `P.M14080`
import AlpogeP05.P.M61303  -- PORT: their `P.M61303`
import AlpogeP05.P.M21882  -- PORT: their `P.M21882`

@[expose] public section

namespace AlpogeP05  -- PORT: every name of this file is under `AlpogeP05` (the release codes are Ports/AlpogeZeros's too)

open Finset
noncomputable section
namespace w357961.v174784.w647763
variable {V X : Type} [Fintype V] [DecidableEq V] [Fintype X]

private theorem w586556 (F : Flat) {Y : Type} [Fintype Y] (S : (Option V → Y) → ℚ) (y : V → v297605) :
    Continuous fun q => F.val (w156992 S (w935739 q y)) :=
  continuousOn_univ.1 ((w150191 F S y).continuousOn isOpen_univ)

private theorem v178992 (o b : v297605) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (ht : 0 < t) :
    AffineMap.lineMap o b s ∈ segment ℝ o (AffineMap.lineMap o b t) := by
  rw [segment_eq_image_lineMap]
  refine ⟨s / t, ⟨by positivity, (div_le_one ht).2 hst⟩, ?_⟩
  rw [AffineMap.lineMap_lineMap_right]
  congr 1
  field_simp

theorem w300182 (F : Flat) {G I : Type} [Group G] [Fintype I] [DecidableEq I] [Nonempty I] [MulAction G I]
    [MulAction.IsPretransitive G I] {T : (V → X) → ℚ} (h0 : T ≠ 0) {u : V} {c : X → I} (hG : w492574 G T u c)
    (y : V → v297605) (b : v297605) :
    F.val (w156992 T y) + (F.g (w935739 b y) - F.g y) * Real.log (Fintype.card I) ≤
      F.val (w156992 (w128327 T u c) (w935739 b y)) := by
  let pt : ℝ → v297605 := AffineMap.lineMap (y u) b
  have w167635 : Continuous pt := AffineMap.lineMap_continuous
  have total := w432564 (𝔲 := fun t => F.val (w156992 (w128327 T u c) (w935739 (pt t) y)))
    (h := fun t => F.g (w935739 (pt t) y) * Real.log (Fintype.card I)) ((w586556 F _ y).comp w167635)
    ((((w586556 F _ y).comp w167635).div_const _).mul_const _) fun η r hη hr h1 => by
      rw [← sub_mul]
      refine v791119 F hG h0 (v178992 _ _ (by linarith) (by linarith) (by linarith))
        (v178992 _ _ (by linarith) (by linarith) (by linarith)) ?_
      simp only [pt, AffineMap.lineMap_apply_module]
      module
  have start : F.g (w935739 (y u) y) = F.g y := F.w147027 <| by
    ext q
    simpa [Option.exists] using fun h => ⟨u, h⟩
  have w803705 := w132382 T u c F.tov412880 y
  simp only [pt, AffineMap.lineMap_apply_zero, AffineMap.lineMap_apply_one, start] at total
  rw [sub_mul]
  linarith

end w357961.v174784.w647763

end  -- PORT: closes a section their file leaves open, before `end AlpogeP05`

end AlpogeP05  -- PORT: see the namespace line
