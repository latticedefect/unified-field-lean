import Vendor.Whole.Dec29.AmplituhedronCodes.FlipTiling

/-!
# The smaller tilings: 4 brackets by the repetition code, 16 brackets by the Hamming code `[15, 11, 3]`

Tom, 2026-12-29: "don't we have smaller gram?", "binary codes can you show".

`FlipTiling.lean` tiles the flip words of 8 brackets by the Hamming code and of 24 by the Golay code (`perfect_of_card`). The binary perfect codes
with distance 3 are the Hamming codes of length `2^r − 1`, so the same tiling holds at `2^r` brackets for every `r`; with Golay they are all the
nontrivial perfect binary codes (Tietäväinen and van Lint, cited, not proved here). Here the two neighbours of the case already proved:

* **`rep3_perfect`**, **`four_signs`**: at 4 brackets the flip words have length 3, and the repetition code `{000, 111}` tiles them,
  `2 · (1 + 3) = 2³`. Every word of 4 signs is within one flip of a constant word or of the alternating word `+ − + −`, and of exactly one.
  For the cell of `Gr(2, 4)` (`RH.CellDefect`) the 4 letters are the ways of four copies: the constant words are the copies that agree, the 14 others
  are the defect (`RH.CellDefect.fourteen`), and the tiling splits those 14 into the 6 within one change of agreeing and the 8 within one change of
  alternating (`four_split`).
* **`ham15_perfect`**, **`sixteen_signs`**: at 16 brackets the Hamming code `[15, 11, 3]` tiles the `2¹⁵` flip words, `2048 · 16 = 2¹⁵`; its distance
  is checked on all 2048 words by the tree's mask counting (`forall_wt_of_masks`). `ones_ham15`: the all-ones word is a codeword, so the parity of
  arXiv:1704.05069 §11 maps this tiling to itself too.

**What it says.** The amplituhedron's sign space is tiled by the cells with at most one flip at every power of two brackets, 4, 8, 16, …, and by the
cells with at most three flips at 24; at 4 brackets the tiling is the cell's own defect: agreement and alternation, each with its one-change ball.

**Triviality check.** `rep3_perfect` is a check over 8 words; the content is that the same `perfect_of_card` covers every case. For `[15, 11]` the
distance is a kernel count over 2048 masks.
-/

set_option autoImplicit false

noncomputable section

namespace RH.AmplituhedronCodes

open Matrix Finset RH.OpenAIERH.Tensor RH.CodeLadder

/-! ## 1. Four brackets -/

/-- The repetition code of length 3. -/
def rep3Gen : Matrix (Fin 1) (Fin 3) (ZMod 2) := !![1, 1, 1]

def rep3R : Matrix (Fin 3) (Fin 1) (ZMod 2) := !![1; 0; 0]

theorem rep3_R : rep3Gen * rep3R = 1 := by decide

theorem rep3_card : Nat.card (rowCode rep3Gen) = 2 := by
  rw [Module.natCard_eq_pow_finrank (K := ZMod 2), finrank_rowCode rep3Gen rep3R rep3_R, Nat.card_zmod]
  norm_num

theorem rep3_dist : ∀ c ∈ rowCode rep3Gen, c ≠ 0 → 2 * 1 + 1 ≤ wt c := by
  rintro c ⟨v, rfl⟩ hc
  revert v
  decide +kernel

/-- **The repetition code is perfect**: every word of length 3 is within one of `000` or `111`, and of exactly one. -/
theorem rep3_perfect (w : Fin 3 → ZMod 2) : ∃! c, c ∈ rowCode rep3Gen ∧ wt (w + c) ≤ 1 :=
  perfect_of_card _ rep3_dist (by rw [rep3_card]; decide) w

/-- **Four signs**: within one flip of a constant word or of the alternating word, uniquely. -/
theorem four_signs (s : Fin 4 → ZMod 2) : ∃! c, c ∈ rowCode rep3Gen ∧ wt (flip s + c) ≤ 1 := rep3_perfect (flip s)

/-- **The defect split**: of the 14 words of four ways that are not constant, 6 are within one change of a constant word and 8 within one change
of the alternating word. -/
theorem four_split :
    (univ.filter fun s : Fin 4 → ZMod 2 => wt (flip s) ≠ 0 ∧ wt (flip s) ≤ 1).card = 6 ∧
    (univ.filter fun s : Fin 4 → ZMod 2 => wt (flip s + fun _ => 1) ≤ 1).card = 8 ∧
    (univ.filter fun s : Fin 4 → ZMod 2 => wt (flip s) ≠ 0).card = 14 := by
  decide +kernel

/-! ## 2. Sixteen brackets -/

/-- The Hamming code `[15, 11, 3]` in systematic form `(1₁₁ | P)`, the rows of `P` the eleven words of length 4 and weight at least 2. -/
def ham15Mask : Fin 11 → ℕ := ![24577, 20482, 12292, 18440, 10256, 6176, 28736, 26752, 22784, 14848, 31744]

def ham15Gen : Matrix (Fin 11) (Fin 15) (ZMod 2) := maskGen 15 ham15Mask

def ham15R : Matrix (Fin 15) (Fin 11) (ZMod 2) := Matrix.of fun j i => if (j : ℕ) = i then 1 else 0

theorem ham15_R : ham15Gen * ham15R = 1 := by decide +kernel

theorem ham15_card : Nat.card (rowCode ham15Gen) = 2048 := by
  rw [Module.natCard_eq_pow_finrank (K := ZMod 2), finrank_rowCode ham15Gen ham15R ham15_R, Nat.card_zmod]
  norm_num

/-- Every word of the code has weight 0 or at least 3: checked on all 2048 masks. -/
theorem ham15_support : ∀ c ∈ range (2 ^ 11), (fun d => d = 0 ∨ 3 ≤ d) (popCount 15 (spanMask 11 ham15Mask c)) :=
  forall_of_count _ (by decide +kernel)

theorem ham15_dist : ∀ c ∈ rowCode ham15Gen, c ≠ 0 → 2 * 1 + 1 ≤ wt c := by
  rintro c ⟨v, rfl⟩ hc
  have h := forall_wt_of_masks 15 ham15Mask (fun d => d = 0 ∨ 3 ≤ d) ham15_support v
  rw [Matrix.vecMulLinear_apply] at hc ⊢
  rcases h with h | h
  · exact absurd (eq_zero_of_wt _ h) hc
  · exact h

/-- **The Hamming code `[15, 11, 3]` is perfect**: `2048 · 16 = 2¹⁵`. -/
theorem ham15_perfect (w : Fin 15 → ZMod 2) : ∃! c, c ∈ rowCode ham15Gen ∧ wt (w + c) ≤ 1 :=
  perfect_of_card _ ham15_dist (by rw [ham15_card]; decide) w

/-- **Sixteen signs**: every word of 16 signs is, in its flips, a Hamming word plus at most one flip, uniquely. -/
theorem sixteen_signs (s : Fin 16 → ZMod 2) : ∃! c, c ∈ rowCode ham15Gen ∧ wt (flip s + c) ≤ 1 := ham15_perfect (flip s)

theorem ones_ham15 : (fun _ => 1 : Fin 15 → ZMod 2) ∈ rowCode ham15Gen := ⟨fun _ => 1, by decide +kernel⟩

end RH.AmplituhedronCodes

end
