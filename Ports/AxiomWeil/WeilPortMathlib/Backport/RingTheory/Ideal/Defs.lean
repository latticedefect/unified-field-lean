-- PORT: declarations of Mathlib 16edf57 `Mathlib.RingTheory.Ideal.Defs` that our pin (0df444a) lacks. The tree already states
-- `Ideal.mem_inertia`, with the same statement (our `AddSubgroup.mem_inertia`, `Ideal.inertia` being an `abbrev` of it), in
-- the `module` file `AlpogeZeros.PortShim` (Ports/AlpogeZeros/AlpogeZeros/PortShim.lean): re-exported here, never stated twice.
-- PORT-NAMES: Ideal.mem_inertia
module

public import Mathlib.RingTheory.Ideal.Defs
public import AlpogeZeros.PortShim
