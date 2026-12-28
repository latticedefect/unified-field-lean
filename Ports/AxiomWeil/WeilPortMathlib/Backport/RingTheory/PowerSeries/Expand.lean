-- PORT: declarations of Mathlib 16edf57 `Mathlib.RingTheory.PowerSeries.Expand` that our pin (0df444a) lacks, copied with their proofs.
module

public import Mathlib.RingTheory.PowerSeries.Expand
public import WeilPortMathlib.Reducible.Data.Finset.Preimage  -- PORT: 16edf57 reducibility
public import WeilPortMathlib.Reducible.SetTheory.Ordinal.Basic  -- PORT: 16edf57 reducibility

@[expose] public section

namespace PowerSeries

variable {R : Type*} [CommRing R] (p : ℕ) (hp : p ≠ 0)

section ExpChar

variable [ExpChar R p]

-- PORT: 16edf57 (copied)
theorem map_frobenius_expand {f : R⟦X⟧} :
    (f.expand p hp).map (frobenius R p) = f ^ p := by
  rw [expand, map, MvPowerSeries.map_frobenius_expand _ hp]

end ExpChar

end PowerSeries
