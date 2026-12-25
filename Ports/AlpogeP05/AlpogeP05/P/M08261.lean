module
-- PORT: Alpöge–Anonymous–Claude project-05, anonymised edition (Sutherland's release, `Arithmetic_part{6,7}of14`):
-- `src/P/M08261.lean`, readable `P/MetricUltralimits/CAT0Ultralimits/SeparationQuotientMetricSpace.lean`.
-- Apache-2.0; Lean proofs attributed to Levent Alpöge, an anonymous collaborator and Claude. Written by
-- intake/raw/plans_2026-12-25/alpoge_p05_port/tools/stage.py; the lines marked `-- PORT:` are the only changes.

public import AlpogeP05.P.M95557  -- PORT: their `P.M95557`
public import AlpogeP05.P.M08252  -- PORT: their `P.M08252`

@[expose] public section

namespace AlpogeP05  -- PORT: every name of this file is under `AlpogeP05` (the release codes are Ports/AlpogeZeros's too)

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace w357961
universe u

structure w857404 {I : Type*} (𝒰 : Ultrafilter I) (X : I → Type*) [∀ i, MetricSpace (X i)]
    (o : ∀ i, X i) (s : I → ℝ) where
  val : ∀ i, X i
  bdd : ∃ C, ∀ᶠ i in (𝒰 : Filter I), |s i| * dist (val i) (o i) ≤ C
namespace w857404
variable {I : Type*} {𝒰 : Ultrafilter I} {X : I → Type*} [∀ i, MetricSpace (X i)] {o : ∀ i, X i} {s : I → ℝ}
def w634617 (x y : w857404 𝒰 X o s) : ℝ := w973788 𝒰 fun i => |s i| * dist (x.val i) (y.val i)
private theorem w206548 (x y : w857404 𝒰 X o s) :
    Tendsto (fun i => |s i| * dist (x.val i) (y.val i)) 𝒰 (𝓝 (w634617 x y)) := by
  obtain ⟨C, hC⟩ := x.bdd
  obtain ⟨D, hD⟩ := y.bdd
  refine w329950 𝒰 (C := C + D) ((hC.and hD).mono fun i hi => ?_)
  rw [abs_of_nonneg (by positivity)]
  calc |s i| * dist (x.val i) (y.val i) ≤ |s i| * (dist (x.val i) (o i) + dist (y.val i) (o i)) := by
        gcongr; exact dist_triangle_right _ _ _
    _ ≤ C + D := by rw [mul_add]; exact add_le_add hi.1 hi.2
theorem w213705 (x : w857404 𝒰 X o s) : w634617 x x = 0 := by simp [w634617]
theorem w764113 (x y : w857404 𝒰 X o s) : w634617 x y = w634617 y x := by simp only [w634617, dist_comm]
theorem w292915 (x y z : w857404 𝒰 X o s) : w634617 x z ≤ w634617 x y + w634617 y z := by
  refine le_of_tendsto_of_tendsto' (w206548 x z) ((w206548 x y).add (w206548 y z)) fun i => ?_
  rw [← mul_add]
  gcongr
  exact dist_triangle _ _ _
end w857404
instance {I : Type*} (𝒰 : Ultrafilter I) (X : I → Type*) [∀ i, MetricSpace (X i)]
    (o : ∀ i, X i) (s : I → ℝ) : PseudoMetricSpace (w857404 𝒰 X o s) where
  dist x y := w973788 𝒰 fun i => |s i| * dist (x.val i) (y.val i)
  dist_self := w857404.w213705
  dist_comm := w857404.w764113
  dist_triangle := w857404.w292915
abbrev w758492 {I : Type*} (𝒰 : Ultrafilter I) (X : I → Type*) [∀ i, MetricSpace (X i)]
    (o : ∀ i, X i) (s : I → ℝ) := SeparationQuotient (w857404 𝒰 X o s)
namespace w758492
variable {I : Type*} {𝒰 : Ultrafilter I} {X Y : I → Type*} [∀ i, MetricSpace (X i)] [∀ i, MetricSpace (Y i)]
  {o : ∀ i, X i} {o' : ∀ i, Y i} {s : I → ℝ}
abbrev mk (x : w857404 𝒰 X o s) : w758492 𝒰 X o s := SeparationQuotient.mk x
theorem v577448 (x y : w857404 𝒰 X o s) :
    dist (mk x) (mk y) = w973788 𝒰 fun i => |s i| * dist (x.val i) (y.val i) := SeparationQuotient.dist_mk x y
end w758492

end w357961

end  -- PORT: closes a section their file leaves open, before `end AlpogeP05`

end AlpogeP05  -- PORT: see the namespace line
