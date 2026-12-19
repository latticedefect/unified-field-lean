import Mathlib
example (R : Type*) [CommRing R] [IsDomain R] (h2 : ringChar R ≠ 2) : orderOf (-1 : Rˣ) = 2 := by
  rw [← orderOf_units, Units.val_neg, Units.val_one, orderOf_neg_one, ite_eq_right h2]
