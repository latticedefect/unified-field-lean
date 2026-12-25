import Vendor.Whole.Dec24.NiemeierClasses.NiemeierReal
import Vendor.Whole.Dec24.PlaneJoins.Rank24Steps

/-!
# Niemeier's theorem, both halves

Tom, 2026-12-25 (the Niemeier job, item 4). The 24 lattices `classLat i` are even unimodular (`classLat_goodLatN`; the Leech
lattice by the tree's `RH.PlaneJoins.leechQ_dual`), and their isometry classes are all the isometry classes:

* **`niemeier`** over `ℚ`: `A` is even unimodular exactly when it is isometric to one of the 24, and then to exactly one.
* **`niemeierR`** over `ℝ`: the same for lattices of `ℝ²⁴`, for `RH.GlobalShtuka.IsEvenUnimodular` (`EvenUni`).
-/

set_option autoImplicit false

noncomputable section

namespace RH.NiemeierClasses

open Matrix RH.D16Rung RH.PlaneJoins RH.ThetaEveryRank RH.AbsoluteShtuka

/-- **Each of the 24 lattices is even unimodular.** -/
theorem classLat_goodLatN (i : Fin 24) : GoodLatN (classLat i) := by
  by_cases hi : i = 23
  · subst hi
    show GoodLatN leechQ
    refine ⟨fun x hx y hy => ?_, fun x hx => ?_, fun x hx => ?_⟩
    · obtain ⟨z, hz⟩ := leechQ_even.1 x hx y hy
      rw [halfDot_apply] at hz
      exact ⟨z, by linarith⟩
    · obtain ⟨z, hz⟩ := leechQ_even.2 x hx
      rw [halfDot_apply] at hz
      exact ⟨z, by linarith⟩
    · refine leechQ_dual x fun y hy => ?_
      obtain ⟨z, hz⟩ := hx y hy
      exact ⟨z, by rw [halfDot_apply, dotProduct_comm, hz]; ring⟩
  · exact classLat_good i hi

/-- An isometric image of an even unimodular lattice is even unimodular. -/
theorem goodLatN_of_isIsom {A B : AddSubgroup V24} (hB : GoodLatN B) (h : IsIsom A B) : GoodLatN A := by
  obtain ⟨f, hf, rfl⟩ := h
  refine ⟨fun x hx y hy => ?_, fun x hx => ?_, fun x hx => ?_⟩
  · rw [← hf]; exact hB.integral _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
  · rw [← hf]; exact hB.even _ ⟨x, hx, rfl⟩
  · obtain ⟨y, hy, hyx⟩ := hB.dual (f x) (by
      rintro _ ⟨y, hy, rfl⟩
      obtain ⟨z, hz⟩ := hx y hy
      exact ⟨z, (hf x y).trans hz⟩)
    have h0 : (y - x) ⬝ᵥ (y - x) = 0 := by
      have h1 : f y = f x := hyx
      rw [← hf, map_sub, h1, sub_self, zero_dotProduct]
    rwa [← sub_eq_zero.1 (dotProduct_self_eq_zero.1 h0)]

/-- **Niemeier's theorem over `ℚ`.** -/
theorem niemeier (A : AddSubgroup V24) : GoodLatN A ↔ ∃! i : Fin 24, IsIsom A (classLat i) :=
  ⟨niemeier_existsUnique, fun ⟨i, hi, _⟩ => goodLatN_of_isIsom (classLat_goodLatN i) hi⟩

/-- **Niemeier's theorem over `ℝ`.** -/
theorem niemeierR (L : AddSubgroup (Fin 24 → ℝ)) :
    EvenUni L ↔ ∃! i : Fin 24, IsometricR L (realOf (classLat i)) := by
  refine ⟨niemeierR_existsUnique, fun ⟨i, hi, _⟩ => ?_⟩
  obtain ⟨g, hg, hL⟩ := hi.symm
  rw [hL]
  exact evenUni_map (evenUni_realOf (ratEvenUni_of_good (classLat_goodLatN i))) g hg

end RH.NiemeierClasses

#print axioms RH.NiemeierClasses.classLat_goodLatN
#print axioms RH.NiemeierClasses.goodLatN_of_isIsom
#print axioms RH.NiemeierClasses.niemeier
#print axioms RH.NiemeierClasses.niemeierR
