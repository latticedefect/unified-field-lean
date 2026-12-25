module
-- PORT: Alpöge–Anonymous–Claude project-05, anonymised edition (Sutherland's release, `Arithmetic_part{6,7}of14`):
-- `src/P/M30984.lean`, readable `P/ResidueGeometry/GroupActionModules/RhsHl.lean`.
-- Apache-2.0; Lean proofs attributed to Levent Alpöge, an anonymous collaborator and Claude. Written by
-- intake/raw/plans_2026-12-25/alpoge_p05_port/tools/stage.py; the lines marked `-- PORT:` are the only changes.

public import AlpogeP05.P.M28054  -- PORT: their `P.M28054`
import AlpogeP05.P.M68072  -- PORT: their `P.M68072`

@[expose] public section

namespace AlpogeP05  -- PORT: every name of this file is under `AlpogeP05` (the release codes are Ports/AlpogeZeros's too)

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace w357961.w560388
open w903466 w357961.w080701
variable {p m : ℕ} [Fact p.Prime] {Ω : w322504.{0} (w702044 p)} {κ : ℝ} (X : w248723 m Ω κ) {ι : Type}

namespace w248723
def w942977 (D : ℕ) (𝔴 : List (w617383 p m × w702044 p)) : w033884 (Ω.Sub Unit) := (𝔴.map fun l => X.w868153 0 l.1 D l.2).prod
def w857491 (D : ℕ) (𝔴 : List (w617383 p m × w702044 p)) : Ω.F := X.w942977 D 𝔴 • X.ζ (v657442 (v663444 0))
-- PORT: their `_root_.w357961.` is the top-level framework namespace, here `AlpogeP05.w357961`
abbrev _root_.AlpogeP05.w357961.w560388.w351584 (p m : ℕ) [Fact p.Prime] (ι : Type) := List (w617383 p m × (ι → w702044 p))
-- PORT: their `_root_.w357961.` is the top-level framework namespace, here `AlpogeP05.w357961`
def _root_.AlpogeP05.w357961.w560388.w351584.at (𝔴 : w351584 p m ι) (i : ι) : List (w617383 p m × w702044 p) := 𝔴.map fun l => (l.1, l.2 i)
def w341874 (𝔴 : w351584 p m ι) (D : ℕ) (i : ι) : w033884 (Ω.Sub Unit) := X.w942977 D (𝔴.at i)
def v662648 (𝔴 : w351584 p m ι) (D : ℕ) (i : ι) : Ω.F := X.w857491 D (𝔴.at i)
theorem w765991 (𝔴 w974467 : w351584 p m ι) (D : ℕ) (i : ι) : X.w341874 (𝔴 ++ w974467) D i = X.w341874 𝔴 D i * X.w341874 w974467 D i := by
  simp [w341874, w942977, w351584.at]
theorem w580030 (𝔴 w974467 : w351584 p m ι) (D : ℕ) (i : ι) : X.v662648 (𝔴 ++ w974467) D i = X.w341874 𝔴 D i • X.v662648 w974467 D i := by
  rw [v662648, v662648, w857491, w857491, ← mul_smul, ← w341874, ← w341874, w765991]
theorem w636421 (D : ℕ) (i : ι) : X.v662648 ([] : w351584 p m ι) D i = X.ζ (v657442 (v663444 0)) := one_smul _ _

-- PORT: their `_root_.w357961.` is the top-level framework namespace, here `AlpogeP05.w357961`
def _root_.AlpogeP05.w357961.w560388.w571409 (p m : ℕ) [Fact p.Prime] (𝔞 : List (ℕ × (ι → w702044 p))) : w351584 p m ι := 𝔞.map fun l => (v663444 l.1, l.2)
section
variable {𝔞 w367181 : List (ℕ × (ι → w702044 p))} (nd : (𝔞.map Prod.fst).Nodup) (h0 : ∀ l ∈ 𝔞, l.1 ≠ 0)
include nd h0
open Classical in
theorem w267370 : w249114 p (X.v662648 (w571409 p m 𝔞)) fun D i =>
    w287216 (𝔞.map fun l => if h : l.2 i = 0 then 1 else (X.w110838 l.1).tor p D (Units.mk0 _ h)).prod •
      X.ζ (v657442 (v663444 0 + (𝔞.map fun l => if l.2 i = 0 then 0 else v663444 l.1).sum)) := by
  change w249114 p _ (w662677.rhs X 𝔞)
  induction 𝔞 with
  | nil => exact w249114.v712382 fun D i => by simp [w571409, w636421, w662677.rhs, w662677.w560527, w662677.v821038]
  | cons l 𝔞 ih =>
    rw [List.map_cons, List.nodup_cons] at nd
    have ih := (ih nd.2 fun l' hl' => h0 l' (List.mem_cons_of_mem _ hl')).smul fun D i => X.w868153 0 (v663444 l.1) D (l.2 i)
    have ha : ∀ l' ∈ 𝔞, l'.1 ≠ l.1 := fun l' hl' e => nd.1 (List.mem_map.2 ⟨l', hl', e⟩)
    refine (w249114.v712382 fun D i => ?_).trans (ih.trans (w662677.w072827 X h0 ha))
    simp [v662648, w857491, w942977, w571409, w351584.at, mul_smul]
theorem w078177 (h : 𝔞.Perm w367181) : w249114 p (X.v662648 (w571409 p m 𝔞)) (X.v662648 (w571409 p m w367181)) :=
  (X.w267370 nd h0).trans ((w249114.v712382 (w662677.w198927 X h)).trans
    (X.w267370 ((h.map _).nodup_iff.1 nd) fun l hl => h0 l (h.mem_iff.2 hl)).symm)
theorem w853969 : w509634 (X.w110838 0) p (X.v662648 (w571409 p m 𝔞)) := (w662677.w471705 X h0).w051283 (X.w267370 nd h0).symm
end
end w248723

end w357961.w560388

end  -- PORT: closes a section their file leaves open, before `end AlpogeP05`

end AlpogeP05  -- PORT: see the namespace line
