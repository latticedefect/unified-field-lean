-- PORT: declarations of Mathlib 16edf57 `Mathlib.RingTheory.KrullDimension.Basic` that our pin (0df444a) lacks, copied with their proofs.
module

public import Mathlib.RingTheory.KrullDimension.Basic
public import WeilPortMathlib.Backport.Order.WithBot
public import WeilPortMathlib.Reducible.Data.Finset.Preimage  -- PORT: 16edf57 reducibility
public import WeilPortMathlib.Reducible.SetTheory.Ordinal.Basic  -- PORT: 16edf57 reducibility

@[expose] public section

open Order

variable {R : Type*} [CommSemiring R]

-- PORT: 16edf57 (copied)
lemma ringKrullDim_eq_bot_iff_subsingleton : ringKrullDim R = ⊥ ↔ Subsingleton R := by
  refine ⟨fun h ↦ ?_, fun h ↦ krullDim_eq_bot⟩
  contrapose! h
  exact WithBot.coe_bot_le.mp krullDim_nonneg

-- PORT: 16edf57 (copied)
lemma zero_le_ringKrullDim_iff_nontrivial : 0 ≤ ringKrullDim R ↔ Nontrivial R := by
  contrapose!
  rw [WithBot.lt_zero_iff_eq_bot, ringKrullDim_eq_bot_iff_subsingleton]
