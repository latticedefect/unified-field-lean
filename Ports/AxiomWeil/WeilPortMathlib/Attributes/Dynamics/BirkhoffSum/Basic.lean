-- PORT: Mathlib 16edf57 tags these lemmas of `Mathlib.Dynamics.BirkhoffSum.Basic` `@[simp]`; our pin (0df444a) does not. The port was written
-- against 16edf57, whose `simp` uses them.
module

public import Mathlib.Dynamics.BirkhoffSum.Basic

attribute [simp] birkhoffSum_zero birkhoffSum_one
