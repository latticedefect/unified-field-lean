-- PORT: declarations of Mathlib 16edf57 `Mathlib.Topology.Algebra.Group.Pointwise` that our pin (0df444a) lacks, copied with their proofs.
-- PORT: the names on the next line are made by `to_additive` below (listed for scripts/weil_port_backports.py)
-- PORT-NAMES: closure_subset_add_right_of_mem_nhds_zero Filter.HasBasis.iInter_add_right_eq_closure
module

public import Mathlib.Topology.Algebra.Group.Pointwise
public import WeilPortMathlib.Backport.Topology.Algebra.Group.Neighborhood
public import WeilPortMathlib.Reducible.Data.Finset.Preimage  -- PORT: 16edf57 reducibility

@[expose] public section

open Set Filter TopologicalSpace Function Topology Pointwise MulOpposite

universe w

variable {G : Type w}

section IsTopologicalGroup

variable [TopologicalSpace G] [Group G] [IsTopologicalGroup G]

-- PORT: 16edf57 (copied)
@[to_additive]
theorem closure_subset_mul_right_of_mem_nhds_one {V : Set G} (U : Set G) (hV : V ∈ 𝓝 1) :
    closure U ⊆ U * V := by
  apply closure_subset_mul_right_of_mem_nhds_one_of_inv U
    (Filter.inter_mem hV (inv_mem_nhds_one _ hV))
    (fun x ⟨hx, hx'⟩ ↦ ⟨Set.mem_inv.mp hx', Set.inv_mem_inv.mpr hx⟩) |>.trans
  gcongr; simp

-- PORT: 16edf57 (copied)
/-- In a topological group, the closure of a set `s` is the intersection of `s * U` where `U`
ranges over any basis of `𝓝 1`. Note that `s * U` does _not_ constitute a basis of `𝓝ˢ s` -/
@[to_additive /-- In a topological additive group, the closure of a set `s` is the intersection of
`s + U` where `U` ranges over any basis of `𝓝 0`. Note that `s + U` does _not_ constitute a basis
of `𝓝ˢ s` -/]
theorem Filter.HasBasis.iInter_mul_right_eq_closure {ι : Type*} {s : Set G} {p : ι → Prop}
    {U : ι → Set G} (hU : (𝓝 1).HasBasis p U) : ⋂ (i) (_ : p i), s * U i = closure s := by
  ext x
  simp only [Set.mem_iInter, mem_closure_iff_nhds_basis (hU.nhds_one_inv.nhds_of_one' x)]
  refine forall₂_congr fun i hi ↦ ⟨?_, ?_⟩
  · rintro ⟨a, ha, b, hb, rfl⟩
    exact ⟨a, ha, Set.mem_smul_set.2 ⟨b⁻¹, Set.inv_mem_inv.2 hb, by simp⟩⟩
  · rintro ⟨y, hy, u, hu, rfl⟩
    exact ⟨_, hy, u⁻¹, Set.mem_inv.1 hu, by simp⟩

end IsTopologicalGroup
