-- PORT: Mathlib 16edf57 tags these lemmas of `Mathlib.SetTheory.Ordinal.Basic` `@[simp]`; our pin (0df444a) does not. The port was written
-- against 16edf57, whose `simp` uses them.
module

public import Mathlib.SetTheory.Ordinal.Basic

attribute [simp] Cardinal.mk_Iio_lt
