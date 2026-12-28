-- PORT: Mathlib 16edf57 makes these definitions of `Mathlib.CategoryTheory.Comma.StructuredArrow.Basic` reducible (at implicit or instance
-- transparency, or as `abbrev`); our pin (0df444a) leaves them semireducible. The port was written against 16edf57.
module

public import Mathlib.CategoryTheory.Comma.StructuredArrow.Basic

set_option allowUnsafeReducibility true

attribute [implicit_reducible] CategoryTheory.CostructuredArrow.homMk CategoryTheory.CostructuredArrow.homMk' CategoryTheory.CostructuredArrow.mkPrecomp CategoryTheory.CostructuredArrow.proj CategoryTheory.StructuredArrow.homMk' CategoryTheory.StructuredArrow.mkPostcomp CategoryTheory.StructuredArrow.proj
