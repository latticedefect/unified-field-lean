import Vendor.Whole.Dec24.PlaneJoins.NeighbourLines

/-!
# `E8` has `e8Neighbours p` Kneser neighbours at every prime, `2` included

`RH.PlaneJoins.card_nbSet_odd` (as in its `e8_nbSet_card`) is the count at odd primes. At `2` the count needs a totally singular subspace of `E8/2E8` of
half the rank (`RH.PlaneJoins.card_nbSet_lagrangian`): `lagE`, four rows, with `lagF` dual to it.
-/

set_option autoImplicit false

namespace RH.WittEight

open Matrix RH.PlaneJoins

/-- A totally singular 4-space of `E8/2E8`, one basis vector per row. -/
def lagE : Matrix (Fin 4) (Fin 8) (ZMod 2) :=
  !![0, 0, 0, 0, 0, 1, 0, 1;
    0, 0, 0, 1, 0, 0, 0, 1;
    0, 0, 1, 0, 0, 0, 1, 0;
    0, 1, 0, 0, 0, 0, 1, 0]

/-- Vectors dual to it. -/
def lagF : Matrix (Fin 8) (Fin 4) (ZMod 2) :=
  !![0, 0, 1, 1; 0, 0, 0, 0; 0, 0, 0, 0; 0, 0, 0, 0; 1, 0, 0, 0; 0, 0, 0, 0; 1, 1, 0, 0; 0, 0, 0, 1]

theorem lagE_singular : ∀ a : Fin 4 → ZMod 2,
    qf (e8Gram.U.map (Int.cast : ℤ → ZMod 2)) (lagEᵀ *ᵥ a) = 0 := by
  unfold qf
  decide +kernel

theorem lagE_dual : lagE * e8Gram.G.map (Int.cast : ℤ → ZMod 2) * lagF = 1 := by decide +kernel

/-- **`E8` has `e8Neighbours p` neighbours at every prime.** -/
theorem e8_nbSet (p : ℕ) [Fact p.Prime] : Nat.card (NbSet e8Gram p) = RH.GluedGenus.e8Neighbours p := by
  rw [RH.HurwitzShtuka.e8Neighbours_eq]
  by_cases hp2 : p = 2
  · subst hp2
    exact card_nbSet_lagrangian e8Gram 2 det_e8Gram 3 rfl lagE_singular lagE_dual
  · exact card_nbSet_odd e8Gram p det_e8Gram hp2 3 ⟨2, rfl⟩ rfl

end RH.WittEight

#print axioms RH.WittEight.lagE_singular
#print axioms RH.WittEight.lagE_dual
#print axioms RH.WittEight.e8_nbSet
