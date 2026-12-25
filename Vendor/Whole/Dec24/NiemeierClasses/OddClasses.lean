import Mathlib
import Vendor.Whole.Dec24.NiemeierClasses.OddCheck4Norm
import Vendor.Whole.Dec24.NiemeierClasses.OddCheck4Nodup
import Vendor.Whole.Dec24.NiemeierClasses.OddCheck4Count
import Vendor.Whole.Dec24.NiemeierClasses.OddCheck6Norm
import Vendor.Whole.Dec24.NiemeierClasses.OddCheck6Nodup
import Vendor.Whole.Dec24.NiemeierClasses.OddCheck6Count

/-!
# Classes 15 (`A₇²D₅²`) and 20 (`A₃⁸`) of the table on lattices

The 2-neighbours `oddNbr 4` of `D₁₀E₇²` and `oddNbr 6` of `D₆⁴` along `(−3, 1, …, 1)` (`OddSteps.lean`), with the three
kernel checks of each code in their own files (`OddCheck4Norm`, `OddCheck4Nodup`, `OddCheck4Count` and the same for 6),
each small enough to compile on its own.
-/

set_option autoImplicit false

namespace RH.NiemeierClasses

open RH.PlaneJoins RH.AbsoluteShtuka

theorem codeW_norm_of {c : Fin 8} (h : ∀ m ∈ codeW c, ∀ s ∈ List.range 16, ldot (signVec m s) (signVec m s) = 4) :
    ∀ m ∈ codeW c, ∀ s ∈ List.range 16, signVec m s ⬝ᵥ signVec m s = 4 := fun m hm s hs => by
  rw [dot_eq_ldot]; exact h m hm s hs

theorem count_of {c : Fin 8} {N : ℕ}
    (h : ((rootList (codeW c)).filter fun y => decide ((4 : ℤ) ∣ ldot y vOdd)).length = N) :
    ((rootList (codeW c)).filter fun y => decide ((4 : ℤ) ∣ y ⬝ᵥ vOdd)).length = N := by
  simp only [dot_eq_ldot]; exact h

/-- **`r(1)` of `oddNbr 4` is `192`.** -/
theorem oddNbr_roots_4 : rL (oddNbr 4) 1 = 192 := by
  rw [oddNbr_roots 4 (codeW_norm_of codeW_norm_4) (List.Nodup.of_map _ codeRoots_key_nodup_4),
    count_of oddNbr_count_ldot_4]

/-- **`r(1)` of `oddNbr 6` is `96`.** -/
theorem oddNbr_roots_6 : rL (oddNbr 6) 1 = 96 := by
  rw [oddNbr_roots 6 (codeW_norm_of codeW_norm_6) (List.Nodup.of_map _ codeRoots_key_nodup_6),
    count_of oddNbr_count_ldot_6]

/-- **Class 15, `A₇² D₅²`**: `192 = 24 · 8` roots, the neighbour of `D₁₀E₇²` (`codeG 4`). -/
theorem class_A7A7D5D5 :
    ∃ L : AddSubgroup (Fin 24 → ℚ), IsIntegral (halfDot 24) L ∧ IsEven (halfDot 24) L ∧
      rL L 1 = 24 * (RH.Rank24Ladder.niemeier.get (15 : Fin 24)).coxeter ∧
      ∀ m < 12, RH.ShtukaThree.theta24 15 m = rL L m :=
  ⟨oddNbr 4, matches_of_roots (oddNbr_goodLat 4) 15 (by rw [oddNbr_roots_4]; decide)⟩

/-- **Class 20, `A₃⁸`**: `96 = 24 · 4` roots, the neighbour of `D₆⁴` (`codeG 6`). -/
theorem class_A3_8 :
    ∃ L : AddSubgroup (Fin 24 → ℚ), IsIntegral (halfDot 24) L ∧ IsEven (halfDot 24) L ∧
      rL L 1 = 24 * (RH.Rank24Ladder.niemeier.get (20 : Fin 24)).coxeter ∧
      ∀ m < 12, RH.ShtukaThree.theta24 20 m = rL L m :=
  ⟨oddNbr 6, matches_of_roots (oddNbr_goodLat 6) 20 (by rw [oddNbr_roots_6]; decide)⟩

end RH.NiemeierClasses

#print axioms RH.NiemeierClasses.oddNbr_roots_4
#print axioms RH.NiemeierClasses.oddNbr_roots_6
#print axioms RH.NiemeierClasses.class_A7A7D5D5
#print axioms RH.NiemeierClasses.class_A3_8
