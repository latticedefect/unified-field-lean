-- PORT: Mathlib 16edf57 tags these lemmas of `Mathlib.Data.List.TFAE` `@[simp]`; our pin (0df444a) does not. The port was written
-- against 16edf57, whose `simp` uses them.
module

public import Mathlib.Data.List.TFAE

attribute [simp] List.tfae_cons_of_mem
