-- PORT: Mathlib 16edf57 makes these definitions of `Mathlib.CategoryTheory.Bicategory.Functor.Pseudofunctor` reducible (at implicit or instance
-- transparency, or as `abbrev`); our pin (0df444a) leaves them semireducible. The port was written against 16edf57.
module

public import Mathlib.CategoryTheory.Bicategory.Functor.Pseudofunctor

set_option allowUnsafeReducibility true

attribute [implicit_reducible] CategoryTheory.Pseudofunctor.toLax CategoryTheory.Pseudofunctor.toOplax
