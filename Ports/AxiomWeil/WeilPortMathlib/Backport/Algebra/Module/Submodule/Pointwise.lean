-- PORT: declarations of Mathlib 16edf57 `Mathlib.Algebra.Module.Submodule.Pointwise` that our pin (0df444a) lacks, copied with their proofs.
module

public import Mathlib.Algebra.Module.Submodule.Pointwise
public import WeilPortMathlib.Reducible.Data.Finset.Preimage  -- PORT: 16edf57 reducibility

@[expose] public section

variable {α : Type*} {R : Type*} {M : Type*}

open scoped Pointwise

namespace Submodule

variable [Semiring R] [AddCommMonoid M] [Module R M]

section

variable [Monoid α] [DistribMulAction α M] [SMulCommClass α R M]

-- PORT: 16edf57 (copied)
theorem smul_eq_self_of_isUnit [SMul α R] [IsScalarTower α R M] {N : Submodule R M}
    {u : α} (hu : IsUnit u) : u • N = N := by
  refine le_antisymm (N.smul_le_self_of_tower u) ?_
  grw [← (u • N).smul_le_self_of_tower hu.unit⁻¹.val, ← mul_smul, IsUnit.val_inv_mul, one_smul]

end

end Submodule
