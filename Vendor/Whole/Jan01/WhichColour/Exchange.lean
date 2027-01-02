import Vendor.Whole.Jan01.FourColours.Frame
import Vendor.Whole.Jan01.Leptons.Fields

/-!
# `E₈` cannot say which `SU(3)` is the colour; the electric charge can

**In plain words.** `RH.FourColours` finds four hexagonal lattices in `E₈`: family, colour, left and right. Is the one called colour special in `E₈`? It is not. There is a symmetry of `E₈` that exchanges it with the families.

* **`exchange`**: the places 0, 1, 2 exchanged with the places 5, 6, 7. It is a symmetry of `E₈` (`exchange_lat`, `exchange_ip`, `exchange_root`), it is its own inverse (`exchange_twice`), it carries the family `SU(3)` to the colour `SU(3)` and back and leaves the left one as it is (`exchange_frame`). On the digits: **`exchange_digits`**, family and colour change places, left stays, right changes its sign.
* **`other_charge`**: so `E₈` has a second electric charge as good as the first, and that one is fractional exactly for what has a family.
* **`charge_tells`**: a symmetry that keeps the electric charge, up to its sign, keeps the quarks apart from everything else: what has colour goes to what has colour. **`no_exchange`**: so no symmetry that keeps the charge exchanges the two.

**What it teaches.** Which of the two threes is the colour and which is the three families is not in `E₈`. It is fixed once the charge is: the colour is the three that the fractions count.

**Triviality check.** The exchange is a permutation of the coordinates, and `charge_tells` is `fractional_iff` read twice. The content is that the two together settle which lattice may be called the colour.
-/

set_option autoImplicit false

noncomputable section

namespace RH.WhichColour

open Finset RH.GluedGenus RH.ThesisCh8 RH.FourColours
open RH.FamilyCoupling (V8 ip Lat root_iff)

/-- The places 0, 1, 2 exchanged with 5, 6, 7. -/
def places : Equiv.Perm (Fin 8) where
  toFun := ![5, 6, 7, 3, 4, 0, 1, 2]
  invFun := ![5, 6, 7, 3, 4, 0, 1, 2]
  left_inv := by decide
  right_inv := by decide

/-- **The exchange of family and colour.** -/
def exchange (y : V8) : V8 := fun i => y (places i)

theorem exchange_apply (y : V8) : exchange y = ![y 5, y 6, y 7, y 3, y 4, y 0, y 1, y 2] := by
  funext i; fin_cases i <;> rfl

theorem exchange_twice (y : V8) : exchange (exchange y) = y := by
  funext i; exact congrArg y (places.left_inv i)

/-- It takes `E₈` onto `E₈`. -/
theorem exchange_lat (y : V8) : Lat (exchange y) ↔ Lat y := by
  have h : ∀ {z : V8}, Lat z → Lat (exchange z) := fun {z} hz => by
    have s : ∑ i, exchange z i = ∑ i, z i := Equiv.sum_comp places z
    refine ⟨fun i => ?_, by rw [s]; exact hz.2⟩
    exact (hz.1 (places i)).trans (hz.1 (places 0)).symm
  exact ⟨fun k => by rw [← exchange_twice y]; exact h k, h⟩

/-- It keeps every product. -/
theorem exchange_ip (x y : V8) : ip (exchange x) (exchange y) = ip x y := Equiv.sum_comp places fun i => x i * y i

theorem exchange_root (y : V8) : exchange y ∈ e8RootsDbl ↔ y ∈ e8RootsDbl := by rw [root_iff, root_iff, exchange_lat, exchange_ip]

/-- **The family `SU(3)` goes to the colour `SU(3)` and back; the left one stays.** -/
theorem exchange_frame (a : Fin 2) : exchange (placeRoot 0 a) = placeRoot 1 a ∧ exchange (placeRoot 1 a) = placeRoot 0 a ∧ exchange (placeRoot 2 a) = placeRoot 2 a := by
  obtain ⟨⟨f0, f1⟩, ⟨c0, c1⟩, ⟨l0, l1⟩, -⟩ := placeRoot_eq
  fin_cases a
  · refine ⟨?_, ?_, ?_⟩
    · show exchange (placeRoot 0 0) = placeRoot 1 0; rw [f0, c0, exchange_apply]; decide
    · show exchange (placeRoot 1 0) = placeRoot 0 0; rw [f0, c0, exchange_apply]; decide
    · show exchange (placeRoot 2 0) = placeRoot 2 0; rw [l0, exchange_apply]; decide
  · refine ⟨?_, ?_, ?_⟩
    · show exchange (placeRoot 0 1) = placeRoot 1 1; rw [f1, c1, exchange_apply]; decide
    · show exchange (placeRoot 1 1) = placeRoot 0 1; rw [f1, c1, exchange_apply]; decide
    · show exchange (placeRoot 2 1) = placeRoot 2 1; rw [l1, exchange_apply]; decide

/-- **On the digits**: family and colour change places, left stays, right changes its sign. -/
theorem exchange_digits (y : V8) : digit 0 (exchange y) = digit 1 y ∧ digit 1 (exchange y) = digit 0 y ∧ digit 2 (exchange y) = digit 2 y ∧ digit 3 (exchange y) = -digit 3 y := by
  have e := digit_eq (exchange y)
  have f := digit_eq y
  have t : (3 : ZMod 3) = 0 := by decide
  rw [exchange_apply] at e
  simp only [Matrix.cons_val] at e
  rw [exchange_apply]
  refine ⟨e.1.trans f.2.1.symm, e.2.1.trans f.1.symm, ?_, ?_⟩
  · rw [e.2.2.1, f.2.2.1]; ring
  · rw [e.2.2.2, f.2.2.2]; linear_combination ((y 0 : ZMod 3) + y 1 + y 2 + y 5 + y 6 + y 7) * t

/-- **The second charge**: the electric charge carried over by the exchange is fractional exactly for what has a family. -/
theorem other_charge {y : V8} (hy : Lat y) : (¬ ∃ m : ℤ, charge (exchange y) = m) ↔ digit 0 y ≠ 0 := by
  rw [fractional_iff ((exchange_lat y).2 hy), (exchange_digits y).2.1]

/-- **The charge tells which is the colour**: what keeps the electric charge up to its sign takes the coloured to the coloured and the rest to the rest. -/
theorem charge_tells {S : V8 → V8} (hS : ∀ x, Lat x → Lat (S x)) (hc : ∀ x, Lat x → charge (S x) = charge x ∨ charge (S x) = -charge x) {x : V8} (hx : Lat x) :
    digit 1 (S x) ≠ 0 ↔ digit 1 x ≠ 0 := by
  rw [← fractional_iff (hS x hx), ← fractional_iff hx, not_iff_not]
  rcases hc x hx with h | h <;> rw [h]
  constructor
  · rintro ⟨m, hm⟩; exact ⟨-m, by push_cast; linarith⟩
  · rintro ⟨m, hm⟩; exact ⟨-m, by push_cast; linarith⟩

/-- **So nothing that keeps the charge exchanges colour and family**: the electron has a family and no colour. -/
theorem no_exchange : ¬ ∃ S : V8 → V8, (∀ x, Lat x → Lat (S x)) ∧ (∀ x, Lat x → charge (S x) = charge x ∨ charge (S x) = -charge x) ∧ ∀ x, Lat x → (digit 1 (S x) ≠ 0 ↔ digit 0 x ≠ 0) := by
  rintro ⟨S, hS, hc, h⟩
  have l : Lat (RH.Leptons.leps 0) := (RH.Leptons.leps_matter 0).1.lat
  have d0 : digit 0 (RH.Leptons.leps 0) ≠ 0 := by rw [(digit_eq _).1]; decide
  have d1 : ¬ digit 1 (RH.Leptons.leps 0) ≠ 0 := by rw [(digit_eq _).2.1]; decide
  exact d1 ((charge_tells hS hc l).1 ((h _ l).2 d0))

end RH.WhichColour

end
