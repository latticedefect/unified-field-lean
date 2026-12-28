-- PORT: declarations of Mathlib 16edf57 `Mathlib.Algebra.QuadraticAlgebra.Defs` that our pin (0df444a) lacks, copied with their proofs.
module

public import Mathlib.Algebra.QuadraticAlgebra.Defs
public import WeilPortMathlib.Reducible.Data.Finset.Preimage  -- PORT: 16edf57 reducibility
public import WeilPortMathlib.Reducible.SetTheory.Ordinal.Basic  -- PORT: 16edf57 reducibility

@[expose] public section

variable {R : Type*}
namespace QuadraticAlgebra

variable {a b : R}

section Semiring
variable (a b) [Semiring R]

-- PORT: 16edf57 (copied)
@[simp]
theorem basis_apply_zero : basis a b 0 = 1 := by
  ext <;> simp [basis]

end Semiring

end QuadraticAlgebra
