-- PORT: Mathlib 16edf57 tags these lemmas of `Mathlib.NumberTheory.Padics.PadicNumbers` `@[simp]`; our pin (0df444a) does not. The port was written
-- against 16edf57, whose `simp` uses them.
module

public import Mathlib.NumberTheory.Padics.PadicNumbers

attribute [simp] Rat.padicValuation_cast
