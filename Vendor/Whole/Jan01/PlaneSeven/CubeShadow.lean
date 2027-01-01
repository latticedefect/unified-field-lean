import Vendor.Whole.Jan01.PlaneSeven.Seven
import Vendor.Whole.Dec28.CellDefect.Glue

/-!
# Seven and fourteen: the shadows of the 3-cube and the 4-cube along their diagonals

Tom, 2027-01-01: "7 on a 2d 14 on a 4d?", "see what we have".

Look at the cube with corners `{0, 1}ⁿ` along its long diagonal. The two ends of the diagonal fall on one point, and the other `2ⁿ − 2` corners round it. A corner is a word of `n` letters, and the
others are the words that are not one letter `n` times.

* **`n = 3`** (`plane_shadow`): the six other corners are the six units of `ℤ[ω]`, the neighbours of a cell of the seven-colouring. `1 + 6 = 7`.
* **`n = 4`** (`space_shadow`): fourteen, the tree's `RH.CellDefect.fourteen`: four words with one letter on, six with two, four with three. `1 + 14 = 15`.
* **`each_colour_once`**: give the letter `i` the number `2ⁱ` and add, modulo `2ⁿ − 1`. Then the other corners carry every other colour once: seven colours for `n = 3`, fifteen for `n = 4`.
  For `n = 3` it is the seven-colouring (`colour_shadow`), and the three letters are the corner `{1, 2, 4}` (`letters_are_corner`).

So the 7 is a cell with its neighbours in the plane, the shadow of a cube of three dimensions; and the 14 is the neighbours alone, in space, the shadow of a cube of four. With the cell itself it is 15.

**Triviality.** Counts of words of three and four letters, by `decide`. That a number below `2ⁿ` is one sum of powers of two is why it holds for every `n`; only 3 and 4 are here.

**Not here.** That fifteen colours suffice for space at distance one: known in the literature for this lattice, not proved here. The other fourteens of the tree are not these: `1 + 4 + 9` on the
three-sphere (`RH.SphereWaves.fourteen_is`), and the fourteen symmetries of the octonions, which act on seven units (`RH.WhichColour`).
-/

set_option autoImplicit false

namespace RH.PlaneSeven

open RH.JitterbugStates.Hex

/-- The corners of the `n`-cube that are not on the long diagonal: words that are not one letter `n` times. -/
def others3 : Finset (Fin 3 → Bool) := Finset.univ.filter fun w => ¬ ∀ k, w k = w 0
def others4 : Finset (Fin 4 → Bool) := Finset.univ.filter fun w => ¬ ∀ k, w k = w 0

/-- The number of a word: the letter `i` counts `2ⁱ`. -/
def num3 (w : Fin 3 → Bool) : ZMod 7 := ∑ i, if w i then 2 ^ (i : ℕ) else 0
def num4 (w : Fin 4 → Bool) : ZMod 15 := ∑ i, if w i then 2 ^ (i : ℕ) else 0

/-- The shadow of a corner of the 3-cube: the three edges go to `1, ω, ω²`, which add up to zero. -/
def shadow (w : Fin 3 → Bool) : EZ := (if w 0 then ⟨1, 0⟩ else 0) + (if w 1 then ⟨0, 1⟩ else 0) + (if w 2 then ⟨-1, -1⟩ else 0)

/-- **The six other corners of the 3-cube are the six neighbours of a cell**, and the two ends of the diagonal are the cell. -/
theorem plane_shadow : others3.image shadow = U6 ∧ others3.card = 6 ∧ Set.InjOn shadow (others3 : Set (Fin 3 → Bool)) ∧
    shadow (fun _ => false) = 0 ∧ shadow (fun _ => true) = 0 := by
  refine ⟨by decide, by decide, ?_, by decide, by decide⟩
  have h : ∀ x ∈ others3, ∀ y ∈ others3, shadow x = shadow y → x = y := by decide
  exact fun x hx y hy => h x hx y hy

/-- The seven-colouring is the number of the word. -/
theorem colour_shadow : ∀ w, colour (shadow w) = num3 w := by decide

/-- The three letters of the plane are the three colours at a corner. -/
theorem letters_are_corner : Finset.univ.image (fun i : Fin 3 => (2 : ZMod 7) ^ (i : ℕ)) = squares 0 := by decide

/-- **The fourteen other corners of the 4-cube**: four, six and four. -/
theorem space_shadow : others4.card = 14 ∧ (others4.filter fun w => (Finset.univ.filter fun k => w k = true).card = 1).card = 4 ∧
    (others4.filter fun w => (Finset.univ.filter fun k => w k = true).card = 2).card = 6 ∧ (others4.filter fun w => (Finset.univ.filter fun k => w k = true).card = 3).card = 4 :=
  ⟨RH.CellDefect.fourteen.1, by decide, by decide, by decide⟩

/-- **Each other colour once**: seven colours in the plane, `1 + 6`, and fifteen in space, `1 + 14`. -/
theorem each_colour_once : (others3.image num3 = Finset.univ.erase 0 ∧ others3.card + 1 = 7) ∧ (others4.image num4 = Finset.univ.erase 0 ∧ others4.card + 1 = 15) ∧
    num3 (fun _ => true) = 0 ∧ num4 (fun _ => true) = 0 := by decide

end RH.PlaneSeven
