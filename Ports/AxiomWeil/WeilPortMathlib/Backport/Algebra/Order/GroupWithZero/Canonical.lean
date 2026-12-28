-- PORT: declarations of Mathlib 16edf57 `Mathlib.Algebra.Order.GroupWithZero.Canonical` that our pin (0df444a) lacks. The tree
-- already states `WithZero.exp_le_one_iff`, `WithZero.exp_lt_one_iff`, `WithZero.one_le_exp_iff`, `WithZero.one_lt_exp_iff`
-- (`@[simp]`, the statements of 16edf57's lines 528–534) in the `module` file `AlpogeP05.Backport.WithZeroExp`
-- (Ports/AlpogeP05/AlpogeP05/Backport/WithZeroExp.lean): re-exported here, never stated twice.
-- PORT-NAMES: WithZero.exp_le_one_iff WithZero.exp_lt_one_iff WithZero.one_le_exp_iff WithZero.one_lt_exp_iff
module

public import Mathlib.Algebra.Order.GroupWithZero.Canonical
public import AlpogeP05.Backport.WithZeroExp
