import Vendor.Whole.Dec24.NiemeierClasses.GlueFrame
import Vendor.Whole.Dec24.NiemeierClasses.GlueCodes
import Vendor.Whole.Dec24.NiemeierClasses.GlueCodes17
import Vendor.Whole.Dec24.NiemeierClasses.GlueCodes20
import Vendor.Whole.Dec24.NiemeierClasses.GlueCodes21
import Vendor.Whole.Dec24.NiemeierClasses.AllRootClasses
import Vendor.Whole.Dec24.NiemeierClasses.NiemeierE8
import Vendor.Whole.Dec24.NiemeierClasses.NiemeierA1
import Vendor.Whole.Dec24.NiemeierClasses.NiemeierLeech

/-!
# Niemeier's theorem: the 24 even unimodular lattices of rank 24

Tom, 2026-12-25 (the Niemeier job, item 4, step 3). Every even unimodular lattice of `ℚ²⁴` (form `½ x · y`) is isometric to
exactly one of the 24 lattices `classLat i` of the table.

* `unique_i` for the 21 classes `i = 0, 1, 3, …, 21`: two even unimodular lattices of class `i` are isometric, by
  `isIsom_of_uniq` (`GlueFrame.lean`) and the uniqueness of the glue code `uniq i` (`GlueCodes*.lean`).
* `niemeier_class2` (`E₈³`), `niemeier_class22` (`A₁²⁴`, the binary Golay code), `niemeier_class23` (the Leech lattice): by name.
* **`niemeier_of_rootClass`**, **`niemeier_exists`**, **`niemeier_existsUnique`**.
-/

set_option autoImplicit false

namespace RH.NiemeierClasses

open Matrix RH.Rank24Ladder RH.D16Rung RH.PlaneJoins Glue Glue.GT
open RH.PlaneJoins (rL)

variable {A B : AddSubgroup V24}

/-- **`D₂₄`**: two even unimodular lattices of class 0 are isometric. -/
theorem unique0 (hA : GoodLatN A) (hB : GoodLatN B) (a : rootClass A 0) (b : rootClass B 0) : IsIsom A B :=
  isIsom_of_uniq (cs := cs0) (L := 4) (by simp [cs0, compD24]) (by decide) (by decide)
    uniq0 hA hB a b (by decide)

/-- **`D₁₆E₈`**: two even unimodular lattices of class 1 are isometric. -/
theorem unique1 (hA : GoodLatN A) (hB : GoodLatN B) (a : rootClass A 1) (b : rootClass B 1) : IsIsom A B :=
  isIsom_of_uniq (cs := cs1) (L := 4) (by simp [cs1, compD16, compE8]) (by decide) (by decide)
    uniq1 hA hB a b (by decide)

/-- **`A₂₄`**: two even unimodular lattices of class 3 are isometric. -/
theorem unique3 (hA : GoodLatN A) (hB : GoodLatN B) (a : rootClass A 3) (b : rootClass B 3) : IsIsom A B :=
  isIsom_of_uniq (cs := cs3) (L := 25) (by simp [cs3, compA24]) (by decide) (by decide)
    uniq3 hA hB a b (by decide)

/-- **`D₁₂²`**: two even unimodular lattices of class 4 are isometric. -/
theorem unique4 (hA : GoodLatN A) (hB : GoodLatN B) (a : rootClass A 4) (b : rootClass B 4) : IsIsom A B :=
  isIsom_of_uniq (cs := cs4) (L := 4) (by simp [cs4, compD12]) (by decide) (by decide)
    uniq4 hA hB a b (by decide)

/-- **`A₁₇E₇`**: two even unimodular lattices of class 5 are isometric. -/
theorem unique5 (hA : GoodLatN A) (hB : GoodLatN B) (a : rootClass A 5) (b : rootClass B 5) : IsIsom A B :=
  isIsom_of_uniq (cs := cs5) (L := 18) (by simp [cs5, compA17, compE7]) (by decide) (by decide)
    uniq5 hA hB a b (by decide)

/-- **`D₁₀E₇²`**: two even unimodular lattices of class 6 are isometric. -/
theorem unique6 (hA : GoodLatN A) (hB : GoodLatN B) (a : rootClass A 6) (b : rootClass B 6) : IsIsom A B :=
  isIsom_of_uniq (cs := cs6) (L := 4) (by simp [cs6, compD10, compE7]) (by decide) (by decide)
    uniq6 hA hB a b (by decide)

/-- **`A₁₅D₉`**: two even unimodular lattices of class 7 are isometric. -/
theorem unique7 (hA : GoodLatN A) (hB : GoodLatN B) (a : rootClass A 7) (b : rootClass B 7) : IsIsom A B :=
  isIsom_of_uniq (cs := cs7) (L := 16) (by simp [cs7, compA15, compD9]) (by decide) (by decide)
    uniq7 hA hB a b (by decide)

/-- **`D₈³`**: two even unimodular lattices of class 8 are isometric. -/
theorem unique8 (hA : GoodLatN A) (hB : GoodLatN B) (a : rootClass A 8) (b : rootClass B 8) : IsIsom A B :=
  isIsom_of_uniq (cs := cs8) (L := 4) (by simp [cs8, compD8]) (by decide) (by decide)
    uniq8 hA hB a b (by decide)

/-- **`A₁₂²`**: two even unimodular lattices of class 9 are isometric. -/
theorem unique9 (hA : GoodLatN A) (hB : GoodLatN B) (a : rootClass A 9) (b : rootClass B 9) : IsIsom A B :=
  isIsom_of_uniq (cs := cs9) (L := 13) (by simp [cs9, compA12]) (by decide) (by decide)
    uniq9 hA hB a b (by decide)

/-- **`A₁₁D₇E₆`**: two even unimodular lattices of class 10 are isometric. -/
theorem unique10 (hA : GoodLatN A) (hB : GoodLatN B) (a : rootClass A 10) (b : rootClass B 10) : IsIsom A B :=
  isIsom_of_uniq (cs := cs10) (L := 12) (by simp [cs10, compA11, compD7, compE6]) (by decide) (by decide)
    uniq10 hA hB a b (by decide)

/-- **`E₆⁴`**: two even unimodular lattices of class 11 are isometric. -/
theorem unique11 (hA : GoodLatN A) (hB : GoodLatN B) (a : rootClass A 11) (b : rootClass B 11) : IsIsom A B :=
  isIsom_of_uniq (cs := cs11) (L := 3) (by simp [cs11, compE6]) (by decide) (by decide)
    uniq11 hA hB a b (by decide)

/-- **`A₉²D₆`**: two even unimodular lattices of class 12 are isometric. -/
theorem unique12 (hA : GoodLatN A) (hB : GoodLatN B) (a : rootClass A 12) (b : rootClass B 12) : IsIsom A B :=
  isIsom_of_uniq (cs := cs12) (L := 20) (by simp [cs12, compA9, compD6]) (by decide) (by decide)
    uniq12 hA hB a b (by decide)

/-- **`D₆⁴`**: two even unimodular lattices of class 13 are isometric. -/
theorem unique13 (hA : GoodLatN A) (hB : GoodLatN B) (a : rootClass A 13) (b : rootClass B 13) : IsIsom A B :=
  isIsom_of_uniq (cs := cs13) (L := 4) (by simp [cs13, compD6]) (by decide) (by decide)
    uniq13 hA hB a b (by decide)

/-- **`A₈³`**: two even unimodular lattices of class 14 are isometric. -/
theorem unique14 (hA : GoodLatN A) (hB : GoodLatN B) (a : rootClass A 14) (b : rootClass B 14) : IsIsom A B :=
  isIsom_of_uniq (cs := cs14) (L := 9) (by simp [cs14, compA8]) (by decide) (by decide)
    uniq14 hA hB a b (by decide)

/-- **`A₇²D₅²`**: two even unimodular lattices of class 15 are isometric. -/
theorem unique15 (hA : GoodLatN A) (hB : GoodLatN B) (a : rootClass A 15) (b : rootClass B 15) : IsIsom A B :=
  isIsom_of_uniq (cs := cs15) (L := 8) (by simp [cs15, compA7, compD5]) (by decide) (by decide)
    uniq15 hA hB a b (by decide)

/-- **`A₆⁴`**: two even unimodular lattices of class 16 are isometric. -/
theorem unique16 (hA : GoodLatN A) (hB : GoodLatN B) (a : rootClass A 16) (b : rootClass B 16) : IsIsom A B :=
  isIsom_of_uniq (cs := cs16) (L := 7) (by simp [cs16, compA6]) (by decide) (by decide)
    uniq16 hA hB a b (by decide)

/-- **`A₅⁴D₄`**: two even unimodular lattices of class 17 are isometric. -/
theorem unique17 (hA : GoodLatN A) (hB : GoodLatN B) (a : rootClass A 17) (b : rootClass B 17) : IsIsom A B :=
  isIsom_of_uniq (cs := cs17) (L := 12) (by simp [cs17, compA5, compD4]) (by decide) (by decide)
    uniq17 hA hB a b (by decide)

/-- **`D₄⁶`**: two even unimodular lattices of class 18 are isometric. -/
theorem unique18 (hA : GoodLatN A) (hB : GoodLatN B) (a : rootClass A 18) (b : rootClass B 18) : IsIsom A B :=
  isIsom_of_uniq (cs := cs18) (L := 4) (by simp [cs18, compD4]) (by decide) (by decide)
    uniq18 hA hB a b (by decide)

/-- **`A₄⁶`**: two even unimodular lattices of class 19 are isometric. -/
theorem unique19 (hA : GoodLatN A) (hB : GoodLatN B) (a : rootClass A 19) (b : rootClass B 19) : IsIsom A B :=
  isIsom_of_uniq (cs := cs19) (L := 5) (by simp [cs19, compA4]) (by decide) (by decide)
    uniq19 hA hB a b (by decide)

/-- **`A₃⁸`**: two even unimodular lattices of class 20 are isometric. -/
theorem unique20 (hA : GoodLatN A) (hB : GoodLatN B) (a : rootClass A 20) (b : rootClass B 20) : IsIsom A B :=
  isIsom_of_uniq (cs := cs20) (L := 4) (by simp [cs20, compA3]) (by decide) (by decide)
    uniq20 hA hB a b (by decide)

/-- **`A₂¹²`**: two even unimodular lattices of class 21 are isometric. -/
theorem unique21 (hA : GoodLatN A) (hB : GoodLatN B) (a : rootClass A 21) (b : rootClass B 21) : IsIsom A B :=
  isIsom_of_uniq (cs := cs21) (L := 3) (by simp [cs21, compA2]) (by decide) (by decide)
    uniq21 hA hB a b (by decide)

/-- The lattices of the 23 classes with roots are even unimodular. -/
theorem classLat_good : ∀ i : Fin 24, i ≠ 23 → GoodLatN (classLat i) := by
  intro i hi
  fin_cases i
  · exact goodLatN_latA (typeII_codeG 0)
  · exact goodLatN_latA (typeII_codeG 1)
  · exact goodLatN_latA (typeII_codeG 2)
  · exact latA24_good
  · exact goodLatN_latA (typeII_codeG 3)
  · exact latA17E7_good
  · exact goodLatN_latA (typeII_codeG 4)
  · exact latA15D9_good
  · exact goodLatN_latA (typeII_codeG 5)
  · exact latA12A12_good
  · exact latA11D7E6_good
  · exact latE6E6E6E6_good
  · exact latA9A9D6_good
  · exact goodLatN_latA (typeII_codeG 6)
  · exact latA8_3_good
  · exact oddNbr_goodLat 4
  · exact latA6_4_good
  · exact latA5_4D4_good
  · exact goodLatN_latA (typeII_codeG 7)
  · exact latA4_6_good
  · exact oddNbr_goodLat 6
  · exact latA2_12_good
  · exact goodLatN_latA typeII_golay
  · exact absurd rfl hi

/-- **Niemeier's theorem, class by class.** -/
theorem niemeier_of_rootClass (hA : GoodLatN A) {i : Fin 24} (h : rootClass A i) : IsIsom A (classLat i) := by
  have hi := h.1
  have hB := classLat_good i hi
  have hb := classLat_rootClass i hi
  fin_cases i
  · exact unique0 hA hB h hb
  · exact unique1 hA hB h hb
  · exact niemeier_class2 hA h
  · exact unique3 hA hB h hb
  · exact unique4 hA hB h hb
  · exact unique5 hA hB h hb
  · exact unique6 hA hB h hb
  · exact unique7 hA hB h hb
  · exact unique8 hA hB h hb
  · exact unique9 hA hB h hb
  · exact unique10 hA hB h hb
  · exact unique11 hA hB h hb
  · exact unique12 hA hB h hb
  · exact unique13 hA hB h hb
  · exact unique14 hA hB h hb
  · exact unique15 hA hB h hb
  · exact unique16 hA hB h hb
  · exact unique17 hA hB h hb
  · exact unique18 hA hB h hb
  · exact unique19 hA hB h hb
  · exact unique20 hA hB h hb
  · exact unique21 hA hB h hb
  · exact niemeier_class22 hA h
  · exact absurd rfl hi

/-- **Niemeier's theorem**: every even unimodular lattice of `ℚ²⁴` is isometric to one of the 24 lattices of the table. -/
theorem niemeier_exists (hA : GoodLatN A) : ∃ i : Fin 24, IsIsom A (classLat i) := by
  by_cases h0 : rL A 1 = 0
  · exact ⟨23, niemeier_class23 hA h0⟩
  · obtain ⟨i, hi, -⟩ := exists_rootClass hA h0
    exact ⟨i, niemeier_of_rootClass hA hi⟩

/-- The class is unique: an isometric lattice has the same number of roots and of components. -/
theorem niemeier_unique {i j : Fin 24} (hi : IsIsom A (classLat i)) (hj : IsIsom A (classLat j)) : i = j := by
  have ei := invariants_isIsom hi
  have ej := invariants_isIsom hj
  have hr : rL (classLat i) 1 = rL (classLat j) 1 := ei.1.trans ej.1.symm
  by_cases h1 : i = 23
  · by_contra hij
    have hj' : j ≠ 23 := fun h => hij (h1.trans h.symm)
    have := coxeter_pos j hj'
    rw [(all_classes_rootSystem i).2.2.2.2.2 h1, (all_classes_rootSystem j).2.2.1] at hr
    omega
  · by_cases h2 : j = 23
    · have := coxeter_pos i h1
      rw [(all_classes_rootSystem j).2.2.2.2.2 h2, (all_classes_rootSystem i).2.2.1] at hr
      omega
    · exact rootClass_unique ((rootClass_isIsom hi i).2 (classLat_rootClass i h1))
        ((rootClass_isIsom hj j).2 (classLat_rootClass j h2))

/-- **Niemeier's theorem**: exactly one of the 24. -/
theorem niemeier_existsUnique (hA : GoodLatN A) : ∃! i : Fin 24, IsIsom A (classLat i) := by
  obtain ⟨i, hi⟩ := niemeier_exists hA
  exact ⟨i, hi, fun j hj => niemeier_unique hj hi⟩

end RH.NiemeierClasses

#print axioms RH.NiemeierClasses.unique0
#print axioms RH.NiemeierClasses.unique1
#print axioms RH.NiemeierClasses.unique3
#print axioms RH.NiemeierClasses.unique4
#print axioms RH.NiemeierClasses.unique5
#print axioms RH.NiemeierClasses.unique6
#print axioms RH.NiemeierClasses.unique7
#print axioms RH.NiemeierClasses.unique8
#print axioms RH.NiemeierClasses.unique9
#print axioms RH.NiemeierClasses.unique10
#print axioms RH.NiemeierClasses.unique11
#print axioms RH.NiemeierClasses.unique12
#print axioms RH.NiemeierClasses.unique13
#print axioms RH.NiemeierClasses.unique14
#print axioms RH.NiemeierClasses.unique15
#print axioms RH.NiemeierClasses.unique16
#print axioms RH.NiemeierClasses.unique17
#print axioms RH.NiemeierClasses.unique18
#print axioms RH.NiemeierClasses.unique19
#print axioms RH.NiemeierClasses.unique20
#print axioms RH.NiemeierClasses.unique21
#print axioms RH.NiemeierClasses.classLat_good
#print axioms RH.NiemeierClasses.niemeier_of_rootClass
#print axioms RH.NiemeierClasses.niemeier_exists
#print axioms RH.NiemeierClasses.niemeier_unique
#print axioms RH.NiemeierClasses.niemeier_existsUnique
