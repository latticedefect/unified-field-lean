import Mathlib.Data.Complex.Basic

/-! Quick test: is the instance goal that `convert` leaves closed by `rfl` at our pin? -/

example : Complex.instAddCommMonoid = Complex.addCommGroup.toAddCommMonoid := rfl
example : Complex.instAddCommMonoid = Complex.addCommGroup.toAddCommMonoid := by with_reducible_and_instances rfl
