-- PORT: Mathlib 16edf57 makes these definitions of `Mathlib.CategoryTheory.ComposableArrows.Basic` reducible (at implicit or instance
-- transparency, or as `abbrev`); our pin (0df444a) leaves them semireducible. The port was written against 16edf57.
module

public import Mathlib.CategoryTheory.ComposableArrows.Basic

set_option allowUnsafeReducibility true

attribute [implicit_reducible] CategoryTheory.ComposableArrows.Mk₁.map CategoryTheory.ComposableArrows.Mk₁.obj CategoryTheory.ComposableArrows.Precomp.map CategoryTheory.ComposableArrows.Precomp.obj CategoryTheory.ComposableArrows.arrowEquiv CategoryTheory.ComposableArrows.homMk CategoryTheory.ComposableArrows.homMkSucc CategoryTheory.ComposableArrows.homMk₀ CategoryTheory.ComposableArrows.homMk₁ CategoryTheory.ComposableArrows.isoMk CategoryTheory.ComposableArrows.isoMk₀ CategoryTheory.ComposableArrows.isoMk₁ CategoryTheory.ComposableArrows.mk₁ CategoryTheory.ComposableArrows.precomp CategoryTheory.ComposableArrows.δ₀Functor CategoryTheory.Functor.mapComposableArrows CategoryTheory.Functor.mapComposableArrowsObjMk₁Iso CategoryTheory.Functor.mapComposableArrowsObjMk₂Iso
