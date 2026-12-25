import Mathlib
import Vendor.Whole.Dec24.D16Rung.Rank18
import OpenaiYm.YM.Mink.Boost

/-!
# The boost of a neighbour step is the Lorentz shift of OpenAI's Yang–Mills

Tom, 2026-12-24: "then connect this to ther rest of lean please secach deeply in all parts of the tree e.g. vendor".
Found by a sweep of the whole tree (one Opus agent, briefed with the tree's hits; its statement was compiled outside the
tree and is checked here in the build).

* **`boostU_shift`**: for a ray `e` of `YM.Mink` (`Ports/OpenaiYm/OpenaiYm/YM/Mink/Boost.lean`) and a point `x` with time
  `a + b` and coordinate `a − b` along the ray, the shift `e.shift (−log c)` has time and along-coordinate those of
  `RH.D16Rung.boostU c (·, a, b)`. So the boost of a step at `p` is the Lorentz boost of rapidity `−log p` of the
  Minkowski space in which the Yang–Mills submission is stated.

Not here: the same for `lorentzBoost` on the tree's own `Spacetime` (`.lake/ym_gap/YMGap/Boost.lean`), which is the same
`2 × 2` block with the opposite sign of rapidity on a different type.
-/

open RH.D16Rung Real
namespace RH.PlaneJoins
/-- boostU c on the light-cone coordinates is OpenAI's `Ray.shift` at rapidity `-log c` -/
theorem boostU_shift {V : Type*} [AddCommGroup V] [Module ℚ V] {c : ℚ} (hc : 0 < c) (e : YM.Mink.Ray) (x : YM.E4)
    (X : V × ℚ × ℚ) (h1 : YM.time x = ((X.2.1 + X.2.2 : ℚ) : ℝ)) (h2 : e.along x = ((X.2.1 - X.2.2 : ℚ) : ℝ)) :
    YM.time (e.shift (-log c) x) = (((boostU c X).2.1 + (boostU c X).2.2 : ℚ) : ℝ) ∧
      e.along (e.shift (-log c) x) = (((boostU c X).2.1 - (boostU c X).2.2 : ℚ) : ℝ) := by
  have hc' : (0:ℝ) < c := by exact_mod_cast hc
  obtain ⟨l1, l2⟩ := boostU_lorentz hc.ne' X
  rw [e.newClock, e.newProjection, cosh_neg, sinh_neg, cosh_log hc', sinh_log hc', h1, h2]
  constructor
  · rw [l1]; push_cast; ring
  · rw [l2]; push_cast; ring
end RH.PlaneJoins
#print axioms RH.PlaneJoins.boostU_shift
