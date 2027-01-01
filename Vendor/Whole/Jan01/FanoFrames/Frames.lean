import Vendor.Whole.Dec31.ThesisCh8.FanoAut
import Vendor.Whole.Dec30.ThesisCh8.Octonion

/-!
# The two 168s are one: the Fano plane's automorphisms are the octonions' non-associating triples

new-physics `fresh_start` 56:23, 207, 443 ("the same 168"); the second reading, item 10. The tree had the two counts and, in
`Fano.lean`'s words, "a count, not a map": `RH.ThesisCh8.Sept.aut168` (168 line-preserving orderings of the seven points) and
`RH.ThesisCh8.assoc_counts` (168 ordered triples of distinct imaginary octonion units that do not associate).

* **`assoc_iff_line`**: three distinct imaginary units associate exactly when they lie on a line of the Fano plane.
* **`frames`**: an automorphism `σ` is fixed by where it sends the frame `(0, 1, 3)` (two points of a line and one off it), and
  `σ ↦ (σ 0, σ 1, σ 3)` is a bijection from the 168 automorphisms onto the 168 non-associating triples.

**What it teaches.** `|PSL(2, 7)| = 7 · 6 · 4`: a first unit, a second, and a third off their line; the octonions' failure to
associate is exactly that the third unit is off the line of the first two.
-/

set_option autoImplicit false

namespace RH.FanoFrames

open RH.ThesisCh8 RH.ThesisCh8.Sept RH.Connect.Octavians

/-- The ordered non-associating triples of distinct imaginary units. -/
def nonAssoc : Finset (Fin 7 × Fin 7 × Fin 7) :=
  Finset.univ.filter fun t => t.1 ≠ t.2.1 ∧ t.1 ≠ t.2.2 ∧ t.2.1 ≠ t.2.2 ∧ Assoc t.1 t.2.1 t.2.2 = false

/-- Where an ordering sends the frame `(0, 1, 3)`. -/
def frame (σ : List (Fin 7)) : Fin 7 × Fin 7 × Fin 7 := (σ.getD 0 0, σ.getD 1 0, σ.getD 3 0)

set_option maxRecDepth 100000 in
/-- **Associative exactly on a line.** -/
theorem assoc_iff_line : ∀ i j k : Fin 7, i ≠ j → i ≠ k → j ≠ k →
    (Assoc i j k = true ↔ ∃ l ∈ fanoLines, i ∈ l ∧ j ∈ l ∧ k ∈ l) := by
  decide +kernel

set_option maxRecDepth 100000 in
/-- **The frame map is a bijection from the automorphisms onto the non-associating triples.** -/
theorem frames : (autL.map frame).Nodup ∧ (autL.map frame).toFinset = nonAssoc := by
  decide +kernel

/-- So both are 168, by one map. -/
theorem one_168 : autL.length = 168 ∧ nonAssoc.card = 168 := ⟨aut168.1, assoc_counts.2⟩

end RH.FanoFrames
