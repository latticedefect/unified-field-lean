-- PORT: instances Mathlib 16edf57 has in `Mathlib.Algebra.MonoidAlgebra.Cardinal` and our pin (0df444a) lacks
-- (`Infinite`, `Countable`, `Small` for `R[M]` and, by `to_additive`, for `R[M]` additive); copied with their proofs.
module

public import Mathlib.Algebra.MonoidAlgebra.Cardinal

@[expose] public section

open Cardinal Fintype

universe u v
variable (R M : Type u) (M' : Type v) [Semiring R]

namespace MonoidAlgebra

-- PORT: 16edf57 (copied)
@[to_additive]
instance [Infinite R] [Nonempty M'] : Infinite R[M'] :=
  ‹Nonempty M'›.elim fun m => .of_injective (single m) single_right_injective

@[to_additive]
instance [Nontrivial R] [Infinite M'] : Infinite R[M'] :=
  (exists_ne 0).elim fun r hr => .of_injective (single · r) (single_left_injective hr)

@[to_additive]
instance [Countable R] [Countable M'] : Countable R[M'] := by
  nontriviality R
  rw [← mk_le_aleph0_iff]
  cases fintypeOrInfinite M'
  · rw [cardinalMk_eq_lift_of_fintype, ← power_natCast]
    apply power_le_aleph0 <;> simp
  · rw [cardinalMk_eq_max_lift_of_infinite]
    simp

universe w in
@[to_additive]
instance [Small.{w} R] [Small.{w} M'] : Small.{w} R[M'] := by
  nontriviality R
  rw [small_iff_lift_mk_lt_univ]
  cases fintypeOrInfinite M'
  · rw [cardinalMk_eq_lift_of_fintype, ← power_natCast, lift_power,
      lift_lift, ← mk_uLift, ← lift_natCast.{u, v}, ← mk_fintype M',
      lift_lift, ← mk_uLift, power_def, ← lift_id'.{w + 1} (mk _),
      ← small_iff_lift_mk_lt_univ]
    infer_instance
  · rw [cardinalMk_eq_max_lift_of_infinite, lift_max, max_lt_iff]
    constructor
    · rwa [lift_lift, ← lift_lift.{w + 1}, ← lift_univ.{w, max (w + 1) u, v},
        lift_lt, ← small_iff_lift_mk_lt_univ]
    · rwa [lift_lift, ← lift_lift.{w + 1}, ← lift_univ.{w, max (w + 1) v, u},
        lift_lt, ← small_iff_lift_mk_lt_univ]


end MonoidAlgebra
