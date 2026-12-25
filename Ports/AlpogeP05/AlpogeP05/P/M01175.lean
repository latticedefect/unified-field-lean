module
-- PORT: Alpöge–Anonymous–Claude project-05, anonymised edition (Sutherland's release, `Arithmetic_part{6,7}of14`):
-- `src/P/M01175.lean`, readable `P/Framework/SubmoduleSystems/MeasuredSystems/RealValuedLattice.lean`.
-- Apache-2.0; Lean proofs attributed to Levent Alpöge, an anonymous collaborator and Claude. Written by
-- intake/raw/plans_2026-12-25/alpoge_p05_port/tools/stage.py; the lines marked `-- PORT:` are the only changes.

public import Mathlib

@[expose] public section

namespace AlpogeP05  -- PORT: every name of this file is under `AlpogeP05` (the release codes are Ports/AlpogeZeros's too)

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace w357961
universe u

class w919496 (L : Type*) [Lattice L] where
  val : L → ℝ
  w391512 : ∀ a b, val (a ⊔ b) + val (a ⊓ b) = val a + val b
  strict : StrictMono val
  up : ∀ a : ℕ → L, Monotone a → BddAbove (Set.range fun n => val (a n)) →
    ∃ b, (∀ n, a n ≤ b) ∧ Tendsto (fun n => val (a n)) atTop (𝓝 (val b))
  down : ∀ a : ℕ → L, Antitone a → BddBelow (Set.range fun n => val (a n)) →
    ∃ b, (∀ n, b ≤ a n) ∧ Tendsto (fun n => val (a n)) atTop (𝓝 (val b))
export w919496 (val)

namespace w919496
variable {L : Type*} [Lattice L] [w919496 L]
def rel (a b : L) : ℝ := val a - val (a ⊓ b)
def v560712 (a b : L) : ℝ := val (a ⊔ b) - val (a ⊓ b)
end w919496

class w694147 (L : Type*) extends CompleteLattice L, w919496 L where
  val_bot : val (⊥ : L) = 0
def v296260 (L : Type*) [w694147 L] : ℝ := val (⊤ : L)

class w529494 (L : Type*) [Lattice L] extends w919496 L where
  rank : ℝ
  shift : ℝ → L ≃o L
  shift_add : ∀ s t a, shift (s + t) a = shift s (shift t a)
  w439090 : ∀ s a, val (shift s a) = val a + s * rank
  base : L
  w823633 : val base = 0
  w944690 : ∀ s, 0 ≤ s → base ≤ shift s base

end w357961

end  -- PORT: closes a section their file leaves open, before `end AlpogeP05`

end AlpogeP05  -- PORT: see the namespace line
