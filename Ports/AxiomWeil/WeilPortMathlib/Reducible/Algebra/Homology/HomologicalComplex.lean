-- PORT: Mathlib 16edf57 makes these definitions of `Mathlib.Algebra.Homology.HomologicalComplex` reducible (at implicit or instance
-- transparency, or as `abbrev`); our pin (0df444a) leaves them semireducible. The port was written against 16edf57.
module

public import Mathlib.Algebra.Homology.HomologicalComplex

set_option allowUnsafeReducibility true

attribute [implicit_reducible] HomologicalComplex.Hom.isoOfComponents HomologicalComplex.dNatTrans HomologicalComplex.eval HomologicalComplex.forget HomologicalComplex.forgetEval
