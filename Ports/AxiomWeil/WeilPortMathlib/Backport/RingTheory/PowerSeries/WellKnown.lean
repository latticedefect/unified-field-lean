-- PORT: declarations of Mathlib 16edf57 `Mathlib.RingTheory.PowerSeries.WellKnown` that our pin (0df444a) lacks, copied with their proofs.
module

public import Mathlib.RingTheory.PowerSeries.WellKnown

@[expose] public section

namespace PowerSeries

section invOneSubPow

variable (S : Type*) [CommRing S]

-- PORT: 16edf57 (copied)
/--
`(1 - X + X ^ 2 - ...) * (1 + X) = 1`.

This is the image of `PowerSeries.mk_one_mul_one_sub_eq_one` under `PowerSeries.rescale (-1)`.
-/
theorem mk_neg_one_pow_mul_one_add_eq_one : (mk fun n ↦ (-1 : S) ^ n) * (1 + X) = 1 := by
  have := congrArg (rescale (-1 : S)) (mk_one_mul_one_sub_eq_one S)
  simpa [rescale_mk, rescale_neg_one_X, sub_neg_eq_add] using this

end invOneSubPow

end PowerSeries
