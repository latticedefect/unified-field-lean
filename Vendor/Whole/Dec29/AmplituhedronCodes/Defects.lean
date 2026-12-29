import Vendor.Whole.Dec29.AmplituhedronCodes.Glue
import Vendor.Whole.Dec28.CellDefect.Shared

/-!
# The defects on amplituhedron cells whose ways are bound by the E₈ code, the Golay code, or the Golay code glued

Tom, 2026-12-29: "you should be also able to link it to the defects on the amplitudedron".

The tree's defect (`Vendor/Whole/Dec28/CellDefect/`): a cell of the positive Grassmannian `Gr(2, 4)` exchanges in two ways, near and far, the two
terms of its Plücker relation, with weights `x` and `1 − x` (`RH.CellDefect.place_mem`, `side`, `way`); four copies of the exchange agree with chance
`agree`, and the gluons' defect is that they do not (`four_words`, `disagree_cell`). When cells share what they exchange, their ways are bound by a
linear rule over `ℤ/2`, a binary code `W`, and **`RH.CellDefect.code_lose`** bounds the agreement by one factor `exp (−(7/2)(m (1 − m))ᵏ)` for each
codeword `v j` of weight `k`, the `v j` disjoint: each is a move that can be made by itself.

Here the rules are the codes of the tiling and the gluing (`FlipTiling.lean`, `Glue.lean`):

* **`e8_cells_lose`**: 8 cells bound by the tree's `E₈` code `hamGen` (the parity extension of the Hamming code that tiles 8 signs): two disjoint words
  of weight 4 (`e8Moves`), so four copies agree with chance at most `exp (−7 (m (1 − m))⁴)`.
* **`golay_cells_lose`**: 24 cells bound by the tree's Golay code (the extension of the code that tiles 24 signs): three disjoint octads, a trio
  (`golayMoves`), so at most `exp (−(21/2)(m (1 − m))⁸)`.
* **`glued_cells_lose`**: 22 cells bound by the Golay code glued at its last two coordinates (`golay_glue`): two octads of the trio avoid the legs and
  survive the gluing, so at most `exp (−7 (m (1 − m))⁸)`.

**What it says.** The codes that tile the amplituhedron's sign space, used as the rule for which ways the cells exchange, leave independent moves, and
each move adds its defect: the copies come to disagree. Gluing two cells removes the move through the legs and keeps the others.

**What is not here.** That the ways of physical cells are bound by these codes: the codes are the rule supposed, as `faceCode` is in
`shared_in_four_dims`. The bounds use only the disjoint moves and are not sharp.

**Triviality check.** These are `code_lose` applied three times. What is found here is the disjoint codewords, checked by the kernel: two in `E₈`, a
trio in Golay, and two of the trio that miss the legs.
-/

set_option autoImplicit false

noncomputable section

namespace RH.AmplituhedronCodes

open Real Set Finset RH.CellDefect RH.OpenAIERH.Tensor RH.CodeLadder

/-! ## 1. The moves -/

/-- Two disjoint words of weight 4 of the `E₈` code: the halves `x₃ = 1` and `x₃ = 0` of the cube. -/
def e8Moves : Fin 2 → Fin 8 → ZMod 2 := ![![0, 0, 0, 0, 1, 1, 1, 1], ![1, 1, 1, 1, 0, 0, 0, 0]]

/-- The indicator of a set of coordinates. -/
def ind {N : ℕ} (S : List ℕ) : Fin N → ZMod 2 := fun i => if (i : ℕ) ∈ S then 1 else 0

/-- A trio of the Golay code: three disjoint octads. -/
def golayMoves : Fin 3 → Fin 24 → ZMod 2 :=
  ![ind [0, 1, 2, 3, 4, 7, 10, 12], ind [5, 6, 8, 9, 14, 18, 19, 20], ind [11, 13, 15, 16, 17, 21, 22, 23]]

/-- The two octads of the trio that miss the legs `22`, `23`, with the legs deleted. -/
def gluedMoves : Fin 2 → Fin 22 → ZMod 2 := ![ind [0, 1, 2, 3, 4, 7, 10, 12], ind [5, 6, 8, 9, 14, 18, 19, 20]]

theorem e8Moves_mem (j : Fin 2) : e8Moves j ∈ rowCode hamGen := by
  fin_cases j
  · exact ⟨![0, 0, 0, 1], by decide +kernel⟩
  · exact ⟨![1, 0, 0, 1], by decide +kernel⟩

theorem golayMoves_mem (j : Fin 3) : golayMoves j ∈ rowCode golayGen := by
  fin_cases j
  · exact ⟨![1, 1, 1, 1, 1, 0, 0, 1, 0, 0, 1, 0], by decide +kernel⟩
  · exact ⟨![0, 0, 0, 0, 0, 1, 1, 0, 1, 1, 0, 0], by decide +kernel⟩
  · exact ⟨![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1], by decide +kernel⟩

/-- The two octads that miss the legs are words of the glued code. -/
theorem gluedMoves_mem (j : Fin 2) : gluedMoves j ∈ glue (n := 22) (rowCode golayGen) := by
  fin_cases j
  · refine ⟨golayMoves 0, ⟨golayMoves_mem 0, LinearMap.mem_ker.2 (by decide +kernel)⟩, ?_⟩
    funext i
    revert i
    decide +kernel
  · refine ⟨golayMoves 1, ⟨golayMoves_mem 1, LinearMap.mem_ker.2 (by decide +kernel)⟩, ?_⟩
    funext i
    revert i
    decide +kernel

/-! ## 2. The defects -/

/-- **Eight cells bound by the `E₈` code**: four copies agree with chance at most `exp (−7 (m (1 − m))⁴)`. -/
theorem e8_cells_lose [Fintype (rowCode hamGen)] {m : ℝ} (hm : 0 < m) {x : Fin 8 → ℝ} (hx : ∀ f, x f ∈ Icc m (1 - m)) :
    agree (fun w : rowCode hamGen => word x w) ≤ exp (-(7 * (m * (1 - m)) ^ 4)) := by
  have h := code_lose (rowCode hamGen) e8Moves_mem (by decide +kernel) (k := 4) (by decide +kernel) (by norm_num) hm hx
  refine h.trans (le_of_eq ?_)
  congr 1
  simp only [Fintype.card_fin]
  push_cast
  ring

/-- **Twenty-four cells bound by the Golay code**: at most `exp (−(21/2)(m (1 − m))⁸)`. -/
theorem golay_cells_lose [Fintype (rowCode golayGen)] {m : ℝ} (hm : 0 < m) {x : Fin 24 → ℝ} (hx : ∀ f, x f ∈ Icc m (1 - m)) :
    agree (fun w : rowCode golayGen => word x w) ≤ exp (-(21 / 2 * (m * (1 - m)) ^ 8)) := by
  have h := code_lose (rowCode golayGen) golayMoves_mem (by decide +kernel) (k := 8) (by decide +kernel) (by norm_num) hm hx
  refine h.trans (le_of_eq ?_)
  congr 1
  simp only [Fintype.card_fin]
  push_cast
  ring

/-- **Twenty-two cells bound by the glued Golay code**: at most `exp (−7 (m (1 − m))⁸)`. -/
theorem glued_cells_lose [Fintype (glue (n := 22) (rowCode golayGen))] {m : ℝ} (hm : 0 < m) {x : Fin 22 → ℝ}
    (hx : ∀ f, x f ∈ Icc m (1 - m)) :
    agree (fun w : glue (n := 22) (rowCode golayGen) => word x w) ≤ exp (-(7 * (m * (1 - m)) ^ 8)) := by
  have h := code_lose (glue (n := 22) (rowCode golayGen)) gluedMoves_mem (by decide +kernel) (k := 8) (by decide +kernel)
    (by norm_num) hm hx
  refine h.trans (le_of_eq ?_)
  congr 1
  simp only [Fintype.card_fin]
  push_cast
  ring

end RH.AmplituhedronCodes

end
