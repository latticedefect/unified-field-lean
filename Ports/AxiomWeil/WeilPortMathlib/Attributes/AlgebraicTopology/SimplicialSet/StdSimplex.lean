-- PORT: Mathlib 16edf57 tags these lemmas of `Mathlib.AlgebraicTopology.SimplicialSet.StdSimplex` `@[simp]`; our pin (0df444a) does not. The port was written
-- against 16edf57, whose `simp` uses them.
module

public import Mathlib.AlgebraicTopology.SimplicialSet.StdSimplex

attribute [simp] SSet.yonedaEquiv_symm_app_objEquiv_symm
