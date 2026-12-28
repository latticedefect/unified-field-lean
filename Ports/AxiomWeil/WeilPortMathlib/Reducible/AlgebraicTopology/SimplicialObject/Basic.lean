-- PORT: Mathlib 16edf57 makes these definitions of `Mathlib.AlgebraicTopology.SimplicialObject.Basic` reducible (at implicit or instance
-- transparency, or as `abbrev`); our pin (0df444a) leaves them semireducible. The port was written against 16edf57.
module

public import Mathlib.AlgebraicTopology.SimplicialObject.Basic

set_option allowUnsafeReducibility true

attribute [reducible] CategoryTheory.CosimplicialObject CategoryTheory.CosimplicialObject.Truncated.whiskering CategoryTheory.CosimplicialObject.whiskering CategoryTheory.SimplicialObject.Truncated.whiskering CategoryTheory.SimplicialObject.whiskering
