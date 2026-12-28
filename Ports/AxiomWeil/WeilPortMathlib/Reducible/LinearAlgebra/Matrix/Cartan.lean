-- PORT: Mathlib 16edf57 makes these definitions of `Mathlib.LinearAlgebra.Matrix.Cartan` reducible (at implicit or instance
-- transparency, or as `abbrev`); our pin (0df444a) leaves them semireducible. The port was written against 16edf57.
module

public import Mathlib.LinearAlgebra.Matrix.Cartan

set_option allowUnsafeReducibility true

attribute [reducible] CartanMatrix.E₆ CartanMatrix.E₇ CartanMatrix.E₈
