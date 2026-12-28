-- PORT: Mathlib 16edf57 tags these lemmas of `Mathlib.Analysis.Complex.Circle` `@[simp]`; our pin (0df444a) does not. The port was written
-- against 16edf57, whose `simp` uses them.
module

public import Mathlib.Analysis.Complex.Circle

attribute [simp] Circle.norm_coe
