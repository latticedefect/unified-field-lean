-- PORT: declarations of Mathlib 16edf57 `Mathlib.Algebra.QuadraticAlgebra.Basic` that our pin (0df444a) lacks, copied with their proofs.
module

public import Mathlib.Algebra.QuadraticAlgebra.Basic
public import WeilPortMathlib.Reducible.Data.Finset.Preimage  -- PORT: 16edf57 reducibility
public import WeilPortMathlib.Reducible.SetTheory.Ordinal.Basic  -- PORT: 16edf57 reducibility

@[expose] public section

namespace QuadraticAlgebra

variable {R : Type*} {a b : R}

section omega

section

variable [Zero R] [One R]

-- PORT: 16edf57 (copied); our pin's name is `omega_re`, which 16edf57 keeps as a deprecated alias
@[simp]
theorem re_omega : (ω : QuadraticAlgebra R a b).re = 0 :=
  rfl

-- PORT: 16edf57 (copied); our pin's name is `omega_im`, which 16edf57 keeps as a deprecated alias
@[simp]
theorem im_omega : (ω : QuadraticAlgebra R a b).im = 1 :=
  rfl

end

variable [CommSemiring R]

-- PORT: 16edf57 (copied)
@[simp]
theorem basis_apply_one : basis a b 1 = ω := by
  ext <;> simp [basis]

end omega

end QuadraticAlgebra
