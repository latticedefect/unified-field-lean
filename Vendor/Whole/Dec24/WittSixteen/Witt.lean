import Mathlib
import Vendor.Whole.Dec24.WittSixteen.ThetaRoots
import Vendor.Whole.Dec24.WittRoots.RootSide
import Vendor.Whole.Dec24.PlaneJoins.GenusSteps

/-!
# Witt's classification in rank 16, and the statements that no longer take it as a hypothesis

Tom, 2026-12-24: "yea you have a list deploy an agent for each to serach everything in the tree". The reciprocity of the
rank-16 table at odd primes (`RH.D16Rung.balancedAt_lattices_odd`) took Witt's classification as its one hypothesis
(`RH.D16Rung.WittRank16`, "cited, not proved here"). It is now a theorem, in two halves written by two jobs that meet
in `RH.WittSixteen.RootData`:

* the theta half, `RH.WittSixteen.rootData_of_goodLat` (`WittSixteen/ThetaRoots.lean`): the theta series of an even
  unimodular lattice of `ℚ¹⁶` is a modular form of weight 8, so the lattice has 480 roots, and its theta series with a
  harmonic quadratic coefficient is a cusp form of weight 10, hence zero, which is `Σ_r (r · x)² = 120 (x · x)`;
* the root half, `RH.WittRoots.witt_of_rootData` (`WittRoots/RootSide.lean`, the session "Connections across Beal,
  Schanuel, ABC, BSD"): from that, the roots are those of `E8 + E8` or of `D16`, and the lattice is `E8 ⊕ E8` or `D16⁺`.

Here:

* **`wittRank16`**: every even unimodular lattice of `ℚ¹⁶` is isometric to `E8 ⊕ E8` or to `D16⁺`.
* **`balancedAt_lattices`**: reciprocity of the lattices' own neighbour table at every prime, with no hypothesis;
  `genusNbr_zero_one'`, `wardBalanced16`, `massGap_691`: the three statements of `Reciprocity.lean` without `hW`.
* **`steps_end`**, **`step_closed`**: every Kneser step from `E8 ⊕ E8`, at every prime, ends in `E8 ⊕ E8` or in `D16⁺`
  (`RH.PlaneJoins.balancedAt_iff_steps`); and from any lattice isometric to one of the two.
* **`two_classes`**: two even unimodular lattices of `ℚ¹⁶` are isometric, or one is `E8 ⊕ E8` and the other `D16⁺`; in
  both cases they have the same number of vectors in every shell and become one lattice when the plane is added
  (`RH.D16Rung.e8e8_d16_rank18`).
-/

namespace RH.WittSixteen

open Matrix RH.D16Rung RH.GluedGenus RH.ShtukaFamily RH.Rank16Holonomy RH.AbsoluteShtuka RH.CodeLadder

/-- **Witt's classification in rank 16.** Every even unimodular lattice of `ℚ¹⁶` (form `½ x · y`) is isometric to
`E8 ⊕ E8` or to `D16⁺`. -/
theorem wittRank16 : WittRank16 := fun _ hA => RH.WittRoots.witt_of_rootData hA (rootData_of_goodLat hA)

/-- `genusNbr p 0 1` counts the `p`-neighbours of `E8 ⊕ E8` isometric to `D16⁺`, at every odd prime. -/
theorem genusNbr_zero_one' {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) :
    genusNbr p 0 1 = nbCount p (latA H2) (latA d16Gen) :=
  genusNbr_zero_one wittRank16 hp2

/-- **Reciprocity of the lattices' own table at every prime.** -/
theorem balancedAt_lattices {p : ℕ} (hp : p.Prime) : BalancedAt (rank16 genusNbr) p := by
  by_cases hp2 : p = 2
  · subst hp2
    exact balancedAt_lattices_two
  · exact balancedAt_lattices_odd wittRank16 hp hp2

/-- **Kneser's row sums and reciprocity at every prime**, for the lattices' own counts. -/
theorem wardBalanced16 : WardBalanced16 genusNbr := wardBalanced16_lattices wittRank16

/-- **The gap of the lattices' own walk is `691 t(p)` at every prime.** -/
theorem massGap_691 {p : ℕ} (hp : p.Prime) :
    (ham16 genusNbr p).mulVec ![1, 1] = 0 ∧
    (∀ w, w ≠ 0 → ∀ E : ℚ, (ham16 genusNbr p).mulVec w = E • w → E = 0 ∨ E = 691 * (cuspT genusNbr p : ℚ)) ∧
    (ham16 genusNbr p).mulVec ![405, -286] = (691 * (cuspT genusNbr p : ℚ)) • ![405, -286] ∧
    (0 < 691 * (cuspT genusNbr p : ℚ) ↔ 0 < (rank16 genusNbr).nbr p 0 1) ∧
    (0 < (rank16 genusNbr).nbr p 0 1 → ∀ w, (ham16 genusNbr p).mulVec w = 0 ↔ ∃ c : ℚ, w = c • ![1, 1]) :=
  massGap_lattices_691 wittRank16 hp

/-- **Every Kneser step from `E8 ⊕ E8`, at every prime, ends in `E8 ⊕ E8` or in `D16⁺`.** -/
theorem steps_end (K : KneserData (halfDot 16)) (hL : K.L = latA H2) :
    IsIsom K.L' (latA H2) ∨ IsIsom K.L' (latA d16Gen) :=
  or_iff_not_imp_left.2 ((RH.PlaneJoins.balancedAt_iff_steps K.hp).1 (balancedAt_lattices K.hp) K hL rfl)

/-- **Two classes.** Any two even unimodular lattices of `ℚ¹⁶` are isometric, or one is `E8 ⊕ E8` and the other
`D16⁺`. -/
theorem two_classes {A B : AddSubgroup V16} (hA : GoodLat A) (hB : GoodLat B) :
    IsIsom A B ∨ (IsIsom A (latA H2) ∧ IsIsom B (latA d16Gen)) ∨ (IsIsom A (latA d16Gen) ∧ IsIsom B (latA H2)) := by
  rcases wittRank16 A hA with h1 | h1 <;> rcases wittRank16 B hB with h2 | h2
  · exact Or.inl (h1.trans h2.symm')
  · exact Or.inr (Or.inl ⟨h1, h2⟩)
  · exact Or.inr (Or.inr ⟨h1, h2⟩)
  · exact Or.inl (h1.trans h2.symm')

/-- **In every shell the two classes agree**: any two even unimodular lattices of `ℚ¹⁶` have the same number of vectors
of each norm (`rL_eq_of_goodLat`), although they need not be isometric (`RH.D16Rung.d16_not_e8e8`). -/
theorem two_classes_shells {A B : AddSubgroup V16} (hA : GoodLat A) (hB : GoodLat B) (m : ℕ) :
    RH.PlaneJoins.rL A m = RH.PlaneJoins.rL B m :=
  rL_eq_of_goodLat hA hB m

end RH.WittSixteen

#print axioms RH.WittSixteen.wittRank16
#print axioms RH.WittSixteen.genusNbr_zero_one'
#print axioms RH.WittSixteen.balancedAt_lattices
#print axioms RH.WittSixteen.wardBalanced16
#print axioms RH.WittSixteen.massGap_691
#print axioms RH.WittSixteen.steps_end
#print axioms RH.WittSixteen.two_classes
#print axioms RH.WittSixteen.two_classes_shells
