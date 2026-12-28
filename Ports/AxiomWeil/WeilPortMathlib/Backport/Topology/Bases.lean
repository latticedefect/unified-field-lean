-- PORT: declarations of Mathlib 16edf57 `Mathlib.Topology.Bases` that our pin (0df444a) lacks, copied with their proofs.
module

public import Mathlib.Topology.Bases

@[expose] public section

open Set Filter Function Topology

noncomputable section

namespace TopologicalSpace

universe u

variable {α : Type u} {β : Type*} [t : TopologicalSpace α]

-- PORT: 16edf57 (copied); our pin states it as `TopologicalSpace.IsTopologicalBasis.isInducing`
protected lemma _root_.Topology.IsInducing.isTopologicalBasis [TopologicalSpace β] {f : α → β}
    (hf : IsInducing f) {T : Set (Set β)} (h : IsTopologicalBasis T) :
    IsTopologicalBasis ((preimage f) '' T) :=
  .of_hasBasis_nhds fun a ↦ by
    convert! (hf.basis_nhds (h.nhds_hasBasis (a := f a))).to_image_id with s
    aesop

end TopologicalSpace

end
