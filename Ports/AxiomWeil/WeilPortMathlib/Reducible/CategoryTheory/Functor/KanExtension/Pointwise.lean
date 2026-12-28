-- PORT: Mathlib 16edf57 makes these definitions of `Mathlib.CategoryTheory.Functor.KanExtension.Pointwise` reducible (at implicit or instance
-- transparency, or as `abbrev`); our pin (0df444a) leaves them semireducible. The port was written against 16edf57.
module

public import Mathlib.CategoryTheory.Functor.KanExtension.Pointwise

set_option allowUnsafeReducibility true

attribute [implicit_reducible] CategoryTheory.Functor.LeftExtension.coconeAt CategoryTheory.Functor.LeftExtension.coconeAtFunctor CategoryTheory.Functor.RightExtension.coneAt CategoryTheory.Functor.RightExtension.coneAtFunctor
