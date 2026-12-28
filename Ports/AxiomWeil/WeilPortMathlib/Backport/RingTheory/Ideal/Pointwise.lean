-- PORT: declarations of Mathlib 16edf57 `Mathlib.RingTheory.Ideal.Pointwise` that our pin (0df444a) lacks. The tree already
-- states `Ideal.inertia_smul`, with the same statement and proof, in the `module` file `AlpogeZeros.Backport.IdealPointwise`
-- (Ports/AlpogeZeros/AlpogeZeros/Backport/IdealPointwise.lean): re-exported here, never stated twice.
-- PORT-NAMES: Ideal.inertia_smul
module

public import Mathlib.RingTheory.Ideal.Pointwise
public import AlpogeZeros.Backport.IdealPointwise
public import WeilPortMathlib.Reducible.Data.Finset.Preimage  -- PORT: 16edf57 reducibility
