-- PORT: Mathlib 16edf57 tags these lemmas of `Mathlib.LinearAlgebra.ExteriorPower.Basis` `@[simp]`; our pin (0df444a) does not. The port was written
-- against 16edf57, whose `simp` uses them.
module

public import Mathlib.LinearAlgebra.ExteriorPower.Basis

attribute [simp] exteriorPower.finrank_eq
