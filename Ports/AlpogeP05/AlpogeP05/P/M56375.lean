module
-- PORT: Alpöge–Anonymous–Claude project-05, anonymised edition (Sutherland's release, `Arithmetic_part{6,7}of14`):
-- `src/P/M56375.lean`, readable `P/Framework/PrimePowerFiltrations/GoodRuleTowers/UnivLeAdd.lean`.
-- Apache-2.0; Lean proofs attributed to Levent Alpöge, an anonymous collaborator and Claude. Written by
-- intake/raw/plans_2026-12-25/alpoge_p05_port/tools/stage.py; the lines marked `-- PORT:` are the only changes.

public import AlpogeP05.P.M25147  -- PORT: their `P.M25147`
import AlpogeP05.P.M64333  -- PORT: their `P.M64333`
import AlpogeP05.P.M86611  -- PORT: their `P.M86611`

@[expose] public section

namespace AlpogeP05  -- PORT: every name of this file is under `AlpogeP05` (the release codes are Ports/AlpogeZeros's too)

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace w357961
universe u

namespace w560912
variable {L : Type*} [w694147 L]
open w903466
theorem w469112.w957648 {J : Type} [Countable J] {x x' : J → w560912 L} (h : w469112 x x') :
    ∃ C : w420018 (J → ℝ) L, (∀ j a, C.cell {p | a ≤ p j} = (x j).step a ∧ C.cell {p | a ≤ -p j} = (x' j).step a) ∧
      ∀ S, (∀ j, w911999 (x j) (x' j) S) → C.w911999 S := w748590.w957648 h
theorem w469112.w481693 {J : Type} [Fintype J] {x x' : J → w560912 L} (h : w469112 x x') :
    ∃ (ν : Measure (J → ℝ)) (_ : IsFiniteMeasure ν) (w499190 : Lp ℝ 2 ν → w560912 L), Isometry w499190 ∧
      (∀ f g, w499190 (f + g) = w499190 f ⊞₂ w499190 g) ∧ (∀ (c : ℝ≥0) f, w499190 ((c : ℝ) • f) = c • w499190 f) ∧
      (∀ j, ∃ f : Lp ℝ 2 ν, (f =ᵐ[ν] fun p => p j) ∧ w499190 f = x j ∧ w499190 (-f) = x' j) ∧
      (∀ f, (w499190 f).v008408 = ν.map f) ∧
      ∀ S, (∀ j, w911999 (x j) (x' j) S) → ∀ f, w911999 (w499190 f) (w499190 (-f)) S := by
  obtain ⟨C, coord, w990904⟩ := h.w957648
  exact ⟨C.ν, C.fin, C.w499190, C.w374301, C.w246466, C.w308769,
    fun j => w960171.w918359 C (measurable_pi_apply j) (coord j), C.w964579,
    fun S hS => (C.w023243 S).1 (w990904 S hS)⟩
theorem w638511 {J : Type} {x x' : J → w560912 L} (C : w420018 (J → ℝ) L)
    (h : ∀ j a, C.cell {p | a ≤ p j} = (x j).step a ∧ C.cell {p | a ≤ -p j} = (x' j).step a) (j : J) :
    ∃ f : Lp ℝ 2 C.ν, (f =ᵐ[C.ν] fun p => p j) ∧ C.w499190 f = x j ∧ C.w499190 (-f) = x' j :=
  w960171.w918359 C (measurable_pi_apply j) (h j)
end w560912

end w357961

end  -- PORT: closes a section their file leaves open, before `end AlpogeP05`

end AlpogeP05  -- PORT: see the namespace line
