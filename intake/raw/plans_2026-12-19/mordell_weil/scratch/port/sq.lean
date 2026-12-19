import Mathlib.Algebra.Group.Pi.Units
import Mathlib.GroupTheory.QuotientGroup.Basic
import Vendor.Whole.Dec19.MordellWeil.MathlibUnits

@[to_additive]
abbrev Units.ModPow (α : Type*) [CommMonoid α] (n : ℕ) :=
  αˣ ⧸ (powMonoidHom n : αˣ →* αˣ).range

namespace Units.ModPow
variable {α β : Type*} [CommMonoid α] [CommMonoid β] {n : ℕ}
open QuotientGroup

@[to_additive]
lemma mk_eq_one_iff {u : αˣ} : (u : ModPow α n) = 1 ↔ ∃ w : αˣ, u = w ^ n := by
  simp [eq_comm (a := u)]

@[to_additive]
lemma mk_eq_one_iff_exists_val_eq_pow {u : αˣ} : (u : ModPow α n) = 1 ↔ ∃ x : α, u = x ^ n :=
  mk_eq_one_iff.trans exists_unit_eq_pow_iff

set_option pp.explicit true in
lemma test {u : αˣ} : (u : ModPow α 2) = 1 ↔ IsSquare (u : α) := by
  simp_rw [mk_eq_one_iff_exists_val_eq_pow, isSquare_iff_exists_sq]
set_option pp.explicit true in
#check @test

@[to_additive]
lemma t2 {u : αˣ} : (u : ModPow α 2) = 1 ↔ IsSquare (u : α) := by
  rw [mk_eq_one_iff_exists_val_eq_pow, isSquare_iff_exists_sq]
@[to_additive]
lemma t3 {u : αˣ} : (u : ModPow α 2) = 1 ↔ IsSquare (u : α) :=
  mk_eq_one_iff_exists_val_eq_pow.trans (isSquare_iff_exists_sq _).symm
end Units.ModPow
