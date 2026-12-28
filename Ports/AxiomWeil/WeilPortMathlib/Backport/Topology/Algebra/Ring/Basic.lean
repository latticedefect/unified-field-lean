-- PORT: declarations of Mathlib 16edf57 `Mathlib.Topology.Algebra.Ring.Basic` that our pin (0df444a) lacks, copied with their proofs.
module

public import Mathlib.Topology.Algebra.Ring.Basic

@[expose] public section

variable {R : Type*}

-- PORT: 16edf57 (copied); our pin has it as `IsTopologicalRing.to_topologicalAddGroup`
theorem IsTopologicalRing.isTopologicalAddGroup [NonUnitalNonAssocRing R]
    [TopologicalSpace R] [IsTopologicalRing R] : IsTopologicalAddGroup R := ⟨⟩
