-- PORT: Mathlib 16edf57 tags these lemmas of `Mathlib.Data.Set.Image` `@[simp]`; our pin (0df444a) does not. The port was written
-- against 16edf57, whose `simp` uses them.
module

public import Mathlib.Data.Set.Image

attribute [simp] Set.image_insert_eq
