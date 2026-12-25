module
-- PORT: Alpöge–Anonymous–Claude project-05, anonymised edition (Sutherland's release, `Arithmetic_part{6,7}of14`):
-- `src/P/M87442.lean`, readable `P/MetricUltralimits/CAT0Ultralimits/MkCongr2.lean`.
-- Apache-2.0; Lean proofs attributed to Levent Alpöge, an anonymous collaborator and Claude. Written by
-- intake/raw/plans_2026-12-25/alpoge_p05_port/tools/stage.py; the lines marked `-- PORT:` are the only changes.

public import AlpogeP05.P.M08261  -- PORT: their `P.M08261`
public import AlpogeP05.P.M64211  -- PORT: their `P.M64211`
import AlpogeP05.P.M96839  -- PORT: their `P.M96839`

@[expose] public section

namespace AlpogeP05  -- PORT: every name of this file is under `AlpogeP05` (the release codes are Ports/AlpogeZeros's too)

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace w357961
universe u

instance {I : Type*} (𝒰 : Ultrafilter I) (X : I → Type*) [∀ i, MetricSpace (X i)] [∀ i, v767560 (X i)]
    (o : ∀ i, X i) (s : I → ℝ) : v767560 (w758492 𝒰 X o s) := w606336.w557393
namespace w758492
variable {I : Type*} {𝒰 : Ultrafilter I} {X Y : I → Type*} [∀ i, MetricSpace (X i)] [∀ i, MetricSpace (Y i)]
  {o : ∀ i, X i} {o' : ∀ i, Y i} {s : I → ℝ}
theorem w364122 (f : ∀ i, X i → Y i) (K : ℝ≥0) (hf : ∀ i, LipschitzWith K (f i))
    (ho : ∃ C, ∀ᶠ i in (𝒰 : Filter I), |s i| * dist (f i (o i)) (o' i) ≤ C) :
    ∃ F : w758492 𝒰 X o s → w758492 𝒰 Y o' s, LipschitzWith K F ∧
      ∀ (x : w857404 𝒰 X o s) (y : w857404 𝒰 Y o' s), (∀ i, y.val i = f i (x.val i)) → F (mk x) = mk y := by
  obtain ⟨F, hF, -, w062960⟩ := w606336.w593112 (s := s) (s' := s) f K (.of_forall fun i a b => by
    rw [mul_left_comm]; exact mul_le_mul_of_nonneg_left ((hf i).dist_le_mul a b) (abs_nonneg _)) ho
  exact ⟨F, hF, fun x y hy => w062960 x y (.of_forall hy)⟩
theorem w428362 [∀ i, v767560 (X i)] (x y z : w857404 𝒰 X o s) {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1)
    (h : ∀ i, z.val i = v767560.w281695 (x.val i) (y.val i) t) : v767560.w281695 (mk x) (mk y) t = mk z :=
  (w606336.w465178 ht (w606336.w055564 x y z ht h)).symm
theorem v011895 : Function.Surjective (mk : w857404 𝒰 X o s → w758492 𝒰 X o s) :=
  SeparationQuotient.surjective_mk
theorem w844922 (x y : w857404 𝒰 X o s) :
    Tendsto (fun i => |s i| * dist (x.val i) (y.val i)) 𝒰 (𝓝 (dist (mk x) (mk y))) := w606336.w844922 x y
theorem v116813 {x y : w857404 𝒰 X o s} :
    mk x = mk y ↔ Tendsto (fun i => |s i| * dist (x.val i) (y.val i)) 𝒰 (𝓝 0) := w606336.v116813
theorem v767143 {x y : w857404 𝒰 X o s} (h : ∀ᶠ i in (𝒰 : Filter I), x.val i = y.val i) : mk x = mk y :=
  w606336.v767143 h
theorem w593112 {s' : I → ℝ} (f : ∀ i, X i → Y i) (K : ℝ≥0)
    (hf : ∀ᶠ i in (𝒰 : Filter I), ∀ a b, |s' i| * dist (f i a) (f i b) ≤ K * (|s i| * dist a b))
    (ho : ∃ C, ∀ᶠ i in (𝒰 : Filter I), |s' i| * dist (f i (o i)) (o' i) ≤ C) :
    ∃ F : w758492 𝒰 X o s → w758492 𝒰 Y o' s', LipschitzWith K F ∧
      (∀ x : w857404 𝒰 X o s, ∃ y : w857404 𝒰 Y o' s', ∀ i, y.val i = f i (x.val i)) ∧
      ∀ (x : w857404 𝒰 X o s) (y : w857404 𝒰 Y o' s'), (∀ᶠ i in (𝒰 : Filter I), y.val i = f i (x.val i)) →
        F (mk x) = mk y := w606336.w593112 f K hf ho
theorem w838677 [∀ i, v767560 (X i)] (x y : w857404 𝒰 X o s) {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1) :
    ∃ z : w857404 𝒰 X o s, ∀ i, z.val i = v767560.w281695 (x.val i) (y.val i) t := w606336.w838677 x y ht
end w758492

end w357961

end  -- PORT: closes a section their file leaves open, before `end AlpogeP05`

end AlpogeP05  -- PORT: see the namespace line
