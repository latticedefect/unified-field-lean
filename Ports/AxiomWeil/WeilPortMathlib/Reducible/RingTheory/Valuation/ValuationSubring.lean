-- PORT: Mathlib 16edf57 makes these definitions of `Mathlib.RingTheory.Valuation.ValuationSubring` reducible (at implicit or instance
-- transparency, or as `abbrev`); our pin (0df444a) leaves them semireducible. The port was written against 16edf57.
module

public import Mathlib.RingTheory.Valuation.ValuationSubring

set_option allowUnsafeReducibility true

attribute [instance_reducible] Valuation.valuationSubring
