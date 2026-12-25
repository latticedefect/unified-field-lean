import Mathlib
import Vendor.Whole.Dec24.NiemeierClasses.LeechRow
import Vendor.Whole.Dec24.NiemeierClasses.ReverseCount

/-!
# The Leech–`N(A₁²⁴)` reciprocity as a statement about lattices

Tom, 2026-12-25 (the Niemeier job). `RH.Rank24Ladder.leech_a1_reciprocity` is the identity
`8292375 |Aut N(A₁²⁴)| = 4096 |Co₀|` between the entries of the table, with the automorphism orders cited. Both entries
are now counts of lattices: `8292375` neighbours of `Λ` isometric to `N(A₁²⁴)` (`leech_row_golay`) and `4096` neighbours of
`N(A₁²⁴)` isometric to `Λ` (`isoNbrs_ncard`), so the identity is Kneser's reciprocity `N(Λ, A) |Aut A| = N(A, Λ) |Aut Λ|`
with both `N` counted.
-/

set_option autoImplicit false

namespace RH.NiemeierClasses

open RH.PlaneJoins RH.Rank24Ladder

/-- **Reciprocity with both counts from the lattices.** -/
theorem reciprocity_lattices :
    (nu '' ↑F4).ncard * a1Class.aut = isoNbrs.ncard * leechClass.aut ∧
      (∀ A ∈ nu '' ↑F4, RH.D16Rung.IsIsom A (RH.D16Rung.latA RH.LeechLattice.golayLeech)) ∧
      (∀ A ∈ isoNbrs, RH.D16Rung.IsIsom A leechQ) := by
  obtain ⟨-, -, h4, -, h5⟩ := leech_row_golay
  refine ⟨?_, h5, fun A hA => hA.2⟩
  rw [h4, isoNbrs_ncard.1, RH.ShtukaThree.leech_row 22]
  simpa using leech_a1_reciprocity

end RH.NiemeierClasses

#print axioms RH.NiemeierClasses.reciprocity_lattices
