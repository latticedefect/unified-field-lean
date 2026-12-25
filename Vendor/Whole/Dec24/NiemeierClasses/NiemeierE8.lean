import Mathlib
import Vendor.Whole.Dec24.NiemeierClasses.DiagramRelab
import Vendor.Whole.Dec24.NiemeierClasses.RootSys2
import Vendor.Whole.Dec24.WittEight.Frame

/-!
# Niemeier's theorem for the class `E₈³`

Tom, 2026-12-24 (the Niemeier job, item 4, step 3). The root lattice `E₈³` is unimodular, so an even unimodular lattice
of class 2 is the `ℤ`-span of its simple roots. By `relab_class` such a lattice has simple roots with the Gram matrix
`2 C`, `C` the Cartan matrix of `diagOf [E8, E8, E8]`; so has the code lattice `latA (codeG 2)` (`RootSys2.lean`); and
`C · M = 1` (`C2.invC`). So by `RH.WittEight.isom_of_frames` (used by name, at `n = 24`) the two lattices are isometric.

* **`niemeier_class2`**: every even unimodular lattice of `ℚ²⁴` with `rootClass 2` is isometric to `latA (codeG 2)`.
-/

set_option autoImplicit false

namespace RH.NiemeierClasses

open Matrix RH.WittRoots RH.WittRoots.Diagram RH.Rank24Ladder RH.Rank24Ladder.RootComp RH.D16Rung RH.PlaneJoins
open RH.PlaneJoins (rL)

variable {A : AddSubgroup V24}

theorem relab_class_of {i : Fin 24} (hA : GoodLatN A) (hi : rootClass A i) {cs : List RootComp}
    (hcs : (niemeier.get i).comps = cs) :
    ∃ (S : SimpleSystem24 A) (e : Fin (rkL cs) ≃ Fin S.n), Relab S.D (diagOf cs) e := by
  subst hcs
  exact relab_class hA hi

/-- **Niemeier's theorem for `E₈³`.** -/
theorem niemeier_class2 (hA : GoodLatN A) (h : rootClass A 2) : IsIsom A (latA (codeG 2)) := by
  obtain ⟨S, e, he⟩ := relab_class_of hA h C2.comps_eq
  have hC : (diagOf C2.csC).cartan * matOf C2.mC = 1 := by rw [C2.invC, one_smul]
  have hα : ∀ i j, S.α (e i) ⬝ᵥ S.α (e j) = 2 * ((diagOf C2.csC).cartan i j : ℚ) := fun i j => by
    rw [S.gram, he.cartan]
  have hB := goodLatN_latA (typeII_codeG 2)
  obtain ⟨g, hg, hmap⟩ := RH.WittEight.isom_of_frames (K := ℚ) (n := rkL C2.csC) hC hA.integral hB.integral
    (fun i => (S.mem (e i)).1) C2.certC.mem hα C2.certC.gram
  exact ⟨g.toLinearMap, hg, hmap.symm⟩

end RH.NiemeierClasses

#print axioms RH.NiemeierClasses.relab_class_of
#print axioms RH.NiemeierClasses.niemeier_class2
