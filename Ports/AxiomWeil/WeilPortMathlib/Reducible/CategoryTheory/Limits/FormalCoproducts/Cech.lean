-- PORT: Mathlib 16edf57 makes these definitions of `Mathlib.CategoryTheory.Limits.FormalCoproducts.Cech` reducible (at implicit or instance
-- transparency, or as `abbrev`); our pin (0df444a) leaves them semireducible. The port was written against 16edf57.
module

public import Mathlib.CategoryTheory.Limits.FormalCoproducts.Cech

set_option allowUnsafeReducibility true

attribute [implicit_reducible] CategoryTheory.Limits.FormalCoproduct.cech
