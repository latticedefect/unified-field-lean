-- PORT: declarations of Mathlib 16edf57 `Mathlib.Topology.LocallyClosed` that our pin (0df444a) lacks, copied with their proofs.
module

public import Mathlib.Topology.LocallyClosed

@[expose] public section

open Set Topology Filter

variable {X : Type*} [TopologicalSpace X] {s : Set X}

section coborder

-- PORT: 16edf57 (copied)
lemma mem_coborder_iff_imp {x : X} :
    x ∈ coborder s ↔ x ∈ closure s → x ∈ s := by
  simp [coborder]

end coborder
