-- PORT: Mathlib 16edf57 makes these definitions of `Mathlib.CategoryTheory.Triangulated.SpectralObject` reducible (at implicit or instance
-- transparency, or as `abbrev`); our pin (0df444a) leaves them semireducible. The port was written against 16edf57.
module

public import Mathlib.CategoryTheory.Triangulated.SpectralObject

set_option allowUnsafeReducibility true

attribute [implicit_reducible] CategoryTheory.Functor.mapTriangulatedSpectralObject CategoryTheory.Triangulated.SpectralObject.mapTriangulatedFunctor CategoryTheory.Triangulated.SpectralObject.triangle
