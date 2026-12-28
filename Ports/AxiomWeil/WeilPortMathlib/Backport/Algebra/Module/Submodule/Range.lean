-- PORT: declarations of Mathlib 16edf57 `Mathlib.Algebra.Module.Submodule.Range` that our pin (0df444a) lacks, copied with their proofs.
module

public import Mathlib.Algebra.Module.Submodule.Range

@[expose] public section

open Function

variable {R : Type*} {R₂ : Type*}
variable {M : Type*} {M₂ : Type*}

namespace LinearMap

section Semiring

variable [Semiring R] [Semiring R₂]
variable [AddCommMonoid M] [AddCommMonoid M₂]
variable [Module R M] [Module R₂ M₂]
variable {τ₁₂ : R →+* R₂}

section rangeRestrict

variable [RingHomSurjective τ₁₂] (f : M →ₛₗ[τ₁₂] M₂)

-- PORT: 16edf57 (copied)
theorem subtype_comp_rangeRestrict :
    f.range.subtype.comp f.rangeRestrict = f := by
  rw [rangeRestrict, subtype_comp_codRestrict]

end rangeRestrict

end Semiring

end LinearMap
