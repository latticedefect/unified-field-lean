-- PORT: declarations of Mathlib 16edf57 `Mathlib.Order.Monotone.Defs` that our pin (0df444a) lacks, copied with their proofs.
module

public import Mathlib.Order.Monotone.Defs

@[expose] public section

variable {α : Type*}

-- PORT: 16edf57 (copied)
lemma Set.mono_coe [Preorder α] (A : Set α) :
    Monotone (fun (a : A) ↦ a.val) :=
  Subtype.mono_coe _
