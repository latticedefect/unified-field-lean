-- PORT: declarations of Mathlib 16edf57 `Mathlib.Order.BooleanSubalgebra` that our pin (0df444a) lacks, copied with their proofs.
module

public import Mathlib.Order.BooleanSubalgebra

@[expose] public section

open Function Set

variable {α : Type*}

namespace BooleanSubalgebra
section BooleanAlgebra
variable [BooleanAlgebra α]

variable {s : Set α}

-- PORT: 16edf57 (copied)
lemma closure_eq_latticeClosure (hs1 : ⊥ ∈ s) (hs2 : compl '' s = s) :
    closure s = latticeClosure s := by
  refine subset_antisymm ?_ latticeClosure_subset_closure
  intro t ht
  induction ht using closure_bot_sup_induction with
  | mem _ hx => apply subset_latticeClosure hx
  | bot => apply subset_latticeClosure hs1
  | sup _ _ _ _ hx hy => apply isSublattice_latticeClosure.supClosed hx hy
  | compl _ _ h =>
    rw [← compl_image_latticeClosure_eq_of_compl_image_eq_self hs2]
    exact mem_image_of_mem compl h

end BooleanAlgebra
end BooleanSubalgebra
