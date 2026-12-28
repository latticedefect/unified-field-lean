-- PORT: declarations of Mathlib 16edf57 `Mathlib.RingTheory.Invariant.Basic` that our pin (0df444a) lacks. The tree already
-- states them, with the same statements and proofs, in the `module` file `AlpogeZeros.Backport.InvariantBasic`
-- (Ports/AlpogeZeros/AlpogeZeros/Backport/InvariantBasic.lean): re-exported here, never stated twice.
-- PORT-NAMES: Ideal.stabilizer_quotient Ideal.inertia_quotient Ideal.map_stabilizer_of_surjective Ideal.map_inertia_of_surjective
module

public import Mathlib.RingTheory.Invariant.Basic
public import AlpogeZeros.Backport.InvariantBasic
public import WeilPortMathlib.Reducible.Data.Finset.Preimage  -- PORT: 16edf57 reducibility
public import WeilPortMathlib.Reducible.SetTheory.Ordinal.Basic  -- PORT: 16edf57 reducibility
