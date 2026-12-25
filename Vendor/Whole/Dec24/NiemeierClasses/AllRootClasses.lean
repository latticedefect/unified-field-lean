import Mathlib
import Vendor.Whole.Dec24.NiemeierClasses.AllClasses
import Vendor.Whole.Dec24.NiemeierClasses.RootSys0
import Vendor.Whole.Dec24.NiemeierClasses.RootSys1
import Vendor.Whole.Dec24.NiemeierClasses.RootSys2
import Vendor.Whole.Dec24.NiemeierClasses.RootSys3
import Vendor.Whole.Dec24.NiemeierClasses.RootSys4
import Vendor.Whole.Dec24.NiemeierClasses.RootSys5
import Vendor.Whole.Dec24.NiemeierClasses.RootSys6
import Vendor.Whole.Dec24.NiemeierClasses.RootSys7
import Vendor.Whole.Dec24.NiemeierClasses.RootSys8
import Vendor.Whole.Dec24.NiemeierClasses.RootSys9
import Vendor.Whole.Dec24.NiemeierClasses.RootSys10
import Vendor.Whole.Dec24.NiemeierClasses.RootSys11
import Vendor.Whole.Dec24.NiemeierClasses.RootSys12
import Vendor.Whole.Dec24.NiemeierClasses.RootSys13
import Vendor.Whole.Dec24.NiemeierClasses.RootSys14
import Vendor.Whole.Dec24.NiemeierClasses.RootSys15
import Vendor.Whole.Dec24.NiemeierClasses.RootSys16
import Vendor.Whole.Dec24.NiemeierClasses.RootSys17
import Vendor.Whole.Dec24.NiemeierClasses.RootSys18
import Vendor.Whole.Dec24.NiemeierClasses.RootSys19
import Vendor.Whole.Dec24.NiemeierClasses.RootSys20
import Vendor.Whole.Dec24.NiemeierClasses.RootSys21
import Vendor.Whole.Dec24.NiemeierClasses.RootSys22

/-!
# The 24 lattices of the table, with their root systems, pairwise non-isometric

Tom, 2026-12-24 (the Niemeier job, item 4, step 2). `classLat i` is the lattice built for class `i`: the eight code lattices
(`ten_classes`), `N(A₁²⁴) = latA golayLeech`, the Leech lattice `leechQ`, the 2-neighbours `oddNbr 4`, `oddNbr 6`
(`OddClasses.lean`) and the twelve 2-neighbours of `Class*.lean`. For classes 5, 12, 17 these are the neighbours
`latA17E7`, `latA9A9D6`, `latA5_4D4`, not the code lattices that `same_count_classes` used.

* **`all_classes_rootSystem`**: every `classLat i` is integral and even with the table's theta series below `q¹²`; for
  `i ≠ 23` it has `rootClass i` (its roots are those of the root system the table names: `RootSys{i}.lean`), and the Leech
  lattice has no roots.
* **`classLat_not_isIsom`**: for `i ≠ j`, `classLat i` and `classLat j` are not isometric (`not_isIsom_of_rootClass`; the
  Leech lattice by its number of roots). In particular the lattices of classes 1 and 2, 5 and 6, 10 and 11, 12 and 13, 17
  and 18, which have equal numbers of roots, are told apart by their number of classes of roots.
-/

set_option autoImplicit false

namespace RH.NiemeierClasses

open RH.PlaneJoins RH.D16Rung RH.AbsoluteShtuka RH.Rank24Ladder

/-- The lattice built for each class of the table. -/
noncomputable def classLat : Fin 24 → AddSubgroup V24 :=
  ![latA (codeG 0), latA (codeG 1), latA (codeG 2), latA24, latA (codeG 3), latA17E7, latA (codeG 4), latA15D9,
    latA (codeG 5), latA12A12, latA11D7E6, latE6E6E6E6, latA9A9D6, latA (codeG 6), latA8_3, oddNbr 4, latA6_4, latA5_4D4,
    latA (codeG 7), latA4_6, oddNbr 6, latA2_12, latA RH.LeechLattice.golayLeech, leechQ]

theorem classLat_rootClass : ∀ i : Fin 24, i ≠ 23 → rootClass (classLat i) i := by
  intro i hi
  fin_cases i
  · exact C0.rootClassC
  · exact C1.rootClassC
  · exact C2.rootClassC
  · exact C3.rootClassC
  · exact C4.rootClassC
  · exact C5.rootClassC
  · exact C6.rootClassC
  · exact C7.rootClassC
  · exact C8.rootClassC
  · exact C9.rootClassC
  · exact C10.rootClassC
  · exact C11.rootClassC
  · exact C12.rootClassC
  · exact C13.rootClassC
  · exact C14.rootClassC
  · exact C15.rootClassC
  · exact C16.rootClassC
  · exact C17.rootClassC
  · exact C18.rootClassC
  · exact C19.rootClassC
  · exact C20.rootClassC
  · exact C21.rootClassC
  · exact C22.rootClassC
  · exact absurd rfl hi

theorem leech_rL : rL leechQ 1 = 0 := by
  rw [← theta24_leechQ (m := 1) (by norm_num), (theta24_first 23).2]
  decide

theorem classLat_even : ∀ i : Fin 24, IsIntegral (halfDot 24) (classLat i) ∧ IsEven (halfDot 24) (classLat i) ∧
    rL (classLat i) 1 = 24 * (niemeier.get i).coxeter ∧
    ∀ m < 12, RH.ShtukaThree.theta24 i m = rL (classLat i) m := by
  intro i
  by_cases hi : i = 23
  · subst hi
    exact ⟨leechQ_even.1, leechQ_even.2, by rw [show classLat 23 = leechQ from rfl, leech_rL]; decide,
      fun m hm => theta24_leechQ hm⟩
  · have h := classLat_rootClass i hi
    have hg : GoodLatN (classLat i) := by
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
    exact matches_of_roots hg i h.2.1

/-- **All 24 classes of the table on lattices, with their root systems.** -/
theorem all_classes_rootSystem (i : Fin 24) :
    IsIntegral (halfDot 24) (classLat i) ∧ IsEven (halfDot 24) (classLat i) ∧
      rL (classLat i) 1 = 24 * (niemeier.get i).coxeter ∧
      (∀ m < 12, RH.ShtukaThree.theta24 i m = rL (classLat i) m) ∧
      (i ≠ 23 → rootClass (classLat i) i) ∧ (i = 23 → rL (classLat i) 1 = 0) :=
  ⟨(classLat_even i).1, (classLat_even i).2.1, (classLat_even i).2.2.1, (classLat_even i).2.2.2,
    classLat_rootClass i, fun h => by subst h; exact leech_rL⟩

theorem coxeter_pos : ∀ i : Fin 24, i ≠ 23 → 0 < (niemeier.get i).coxeter := by decide

/-- **The 24 lattices are pairwise non-isometric.** -/
theorem classLat_not_isIsom {i j : Fin 24} (hij : i ≠ j) : ¬ IsIsom (classLat i) (classLat j) := by
  intro h
  by_cases hi : i = 23
  · subst hi
    have hj : j ≠ 23 := fun h' => hij h'.symm
    have h1 := (invariants_isIsom h).1
    rw [(classLat_even j).2.2.1, show classLat 23 = leechQ from rfl, leech_rL] at h1
    have := coxeter_pos j hj
    omega
  by_cases hj : j = 23
  · subst hj
    have h1 := (invariants_isIsom h).1
    rw [(classLat_even i).2.2.1, show classLat 23 = leechQ from rfl, leech_rL] at h1
    have := coxeter_pos i hi
    omega
  exact not_isIsom_of_rootClass (classLat_rootClass i hi) (classLat_rootClass j hj) hij h

end RH.NiemeierClasses

#print axioms RH.NiemeierClasses.classLat_rootClass
#print axioms RH.NiemeierClasses.leech_rL
#print axioms RH.NiemeierClasses.classLat_even
#print axioms RH.NiemeierClasses.all_classes_rootSystem
#print axioms RH.NiemeierClasses.classLat_not_isIsom
