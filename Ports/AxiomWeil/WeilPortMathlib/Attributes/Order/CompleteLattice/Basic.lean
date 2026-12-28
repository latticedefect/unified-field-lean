-- PORT: Mathlib 16edf57 tags these lemmas of `Mathlib.Order.CompleteLattice.Basic` `@[simp]`; our pin (0df444a) does not. The port was written
-- against 16edf57, whose `simp` uses them.
module

public import Mathlib.Order.CompleteLattice.Basic

attribute [simp] iSup_of_empty' iInf_of_isEmpty
