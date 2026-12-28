-- PORT: Mathlib 16edf57 makes these definitions of `Mathlib.CategoryTheory.ComposableArrows.Two` reducible (at implicit or instance
-- transparency, or as `abbrev`); our pin (0df444a) leaves them semireducible. The port was written against 16edf57.
module

public import Mathlib.CategoryTheory.ComposableArrows.Two

set_option allowUnsafeReducibility true

attribute [reducible] CategoryTheory.ComposableArrows.twoδ₁Toδ₀ CategoryTheory.ComposableArrows.twoδ₂Toδ₁
