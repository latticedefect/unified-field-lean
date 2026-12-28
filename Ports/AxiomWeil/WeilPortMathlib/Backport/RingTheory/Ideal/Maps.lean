-- PORT: declarations of Mathlib 16edf57 `Mathlib.RingTheory.Ideal.Maps` that our pin (0df444a) lacks, copied with their proofs.
module

public import Mathlib.RingTheory.Ideal.Maps
public import WeilPortMathlib.Reducible.Data.Finset.Preimage  -- PORT: 16edf57 reducibility

@[expose] public section

universe u v

open scoped Pointwise

namespace Ideal

section MapAndComap

variable {R : Type u} {S : Type v}

section Semiring

variable {F : Type*} [Semiring R] [Semiring S]
variable [FunLike F R S]
variable (f : F)
variable {I : Ideal R}
variable [RingHomClass F R S]

section Surjective

section

variable (hf : Function.Surjective f)
include hf

open Function

-- PORT: 16edf57 (copied)
theorem map_eq_image_of_surjective : map f I = ⇑f '' ↑I := by
  grind [Ideal.mem_map_iff_of_surjective f hf, SetLike.mem_coe]

end

end Surjective

end Semiring

end MapAndComap

end Ideal
