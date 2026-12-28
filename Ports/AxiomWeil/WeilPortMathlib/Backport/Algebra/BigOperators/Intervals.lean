-- PORT: attributes of Mathlib 16edf57 `Mathlib.Algebra.BigOperators.Intervals` that our pin (0df444a) lacks.
module

public import Mathlib.Algebra.BigOperators.Intervals

@[expose] public section

-- PORT: 16edf57 tags `Finset.prod_range_reflect` with `@[to_additive]`; our pin states
-- `Finset.sum_range_reflect` separately and untagged, so link the two
attribute [to_additive existing] Finset.prod_range_reflect
