-- PORT: declarations of Mathlib 16edf57 `Mathlib.Topology.Algebra.Group.Neighborhood` that our pin (0df444a) lacks, copied with their proofs.
-- PORT: that module is a 16edf57 split of `Mathlib.Topology.Algebra.Group.Basic`, where our pin has the rest of it.
-- PORT: the names on the next line are made by `to_additive` below (listed for scripts/weil_port_backports.py)
-- PORT-NAMES: Filter.HasBasis.nhds_of_zero' Filter.HasBasis.nhds_zero_neg
module

public import Mathlib.Topology.Algebra.Group.Basic

@[expose] public section

open Set Filter Function Topology Pointwise

variable {G : Type*}

section IsTopologicalGroup

variable [TopologicalSpace G] [Group G] [IsTopologicalGroup G]

-- PORT: 16edf57 (copied)
@[to_additive]
theorem Filter.HasBasis.nhds_of_one' {ι : Sort*} {p : ι → Prop} {s : ι → Set G}
    (hb : (𝓝 1).HasBasis p s) (x : G) :
    (𝓝 x).HasBasis p fun i ↦ x • (s i) := by
  rw [← map_mul_left_nhds_one x]
  exact hb.map (x * ·)

-- PORT: 16edf57 (copied)
@[to_additive]
theorem Filter.HasBasis.nhds_one_inv {ι : Sort*} {p : ι → Prop} {U : ι → Set G}
    (hU : (𝓝 1).HasBasis p U) : (𝓝 1).HasBasis p fun i ↦ (U i)⁻¹ := by
  simpa [← nhds_inv] using hU.inv

end IsTopologicalGroup
