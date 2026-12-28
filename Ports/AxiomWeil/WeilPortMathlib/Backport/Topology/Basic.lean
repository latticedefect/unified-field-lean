-- PORT: declarations of Mathlib 16edf57 `Mathlib.Topology.Basic` that our pin (0df444a) lacks, copied with their proofs.
module

public import Mathlib.Topology.Basic

@[expose] public section

open Set Filter

open scoped Topology

universe u

section TopologicalSpace

variable {X : Type u} [TopologicalSpace X]

-- PORT: 16edf57 (copied)
lemma Set.Finite.isClosed_sUnion {s : Set (Set X)} (hs : s.Finite) (h : ∀ t ∈ s, IsClosed t) :
    IsClosed (⋃₀ s) := by
  rw [sUnion_eq_biUnion]; exact hs.isClosed_biUnion h

end TopologicalSpace
