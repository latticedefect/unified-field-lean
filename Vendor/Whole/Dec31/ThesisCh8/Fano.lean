import Mathlib
import Vendor.Whole.Dec31.ComputableEq.ComputableEq
import Vendor.Whole.Dec30.ThesisCh8.Octonion

/-!
# Thesis chapter 8 (September text), §8.5.2–8.5.3b: the Fano plane, `GL(3, 2)` and the Hamming code

Work list: `dag/plans/2026-12-31_thesis_ch8_lean_todo.md`.

**Used by name.** `RH.Connect.Octavians.fanoLines` (the seven lines of the tree's octonion multiplication),
`RH.ThesisCh8.fano_three_four`, `assoc_counts` (`Dec30/ThesisCh8/Octonion`), Mathlib's `Matrix.card_GL_field`.

**What is proved here.**
* **`card_GL32`** (#116): `|GL(3, 𝔽₂)| = (8 − 1)(8 − 2)(8 − 4) = 168`, from Mathlib's count; `168 = 2³·3·7` and its prime
  factors are `{2, 3, 7}` (`primes_168`). With `assoc_counts` (168 non-associative ordered triples of distinct units), the
  two 168's of §8.5.3 are both theorems; the chapter's identification of one with the other is a count, not a map.
* **The tree's Fano plane is `PG(2, 2)`** (`fano_is_pg22`): with point `i` read as the binary number `i + 1`, the seven
  lines of `fanoLines` are exactly the triples `{a, b, a ⊕ b}`.
* **The colour/matter incidence** (#111): every point other than the time point `e₇` lies on exactly one line through `e₇`
  and two lines missing it (`colour_matter_incidence`); 7 lines × 3 points = 21 incidences.
* **The Hamming code** (#118–#120). `code` is the kernel of the `3 × 7` matrix whose column `j` is the binary expansion of
  `j + 1`: 16 words, minimum weight 3, seven words of weight 3, the all-ones word (`hamming`). **The supports of the
  weight-3 words are exactly the tree's Fano lines** (`hamming_lines`), and **every codeword is a sum of lines**
  (`lines_span`).

**Corrections to the chapter.** The `7 × 7` incidence matrix of the Fano plane is not the parity-check matrix of the
`(7, 4)` Hamming code: its rows (the lines) **span** the code, so it is a generator matrix of rank 4 (`lines_span`, with 16
words); the parity-check matrix is the `3 × 7` matrix of nonzero vectors of `𝔽₂³`. In a parity check the bits are the
seven *points*; the three parity positions are points `1, 2, 4` (indices `0, 1, 3`), not the three *lines* through `e₇`, so
"3 parity bits = 3 colour lines" pairs objects of different kinds (*identification, speculative*). The weight-3 codewords,
the "minimum-weight correction", are the seven lines themselves.

**What it teaches.** The Fano plane of the octonions is the projective plane over `𝔽₂`, its automorphism group is
`GL(3, 2)` of order 168, and its lines are the minimum-weight words of the Hamming code: one finite geometry with three
names. The time point `e₇` is `111 = 7` in binary, the one point all of whose coordinates are on.

**Triviality check.** Finite checks on `2⁷` words and 7 lines; `card_GL32` is Mathlib's theorem at `q = 2, n = 3`.
-/

set_option autoImplicit false

namespace RH.ThesisCh8.Sept

open Finset RH.Connect.Octavians

/-- **`|GL(3, 𝔽₂)| = 168`.** -/
theorem card_GL32 : Nat.card (GL (Fin 3) (ZMod 2)) = 168 := by
  rw [Matrix.card_GL_field]; simp [Fin.prod_univ_three]

theorem primes_168 : (168 : ℕ) = 2 ^ 3 * 3 * 7 ∧ Nat.primeFactors 168 = {2, 3, 7} := by
  refine ⟨by norm_num, ?_⟩
  rw [show (168 : ℕ) = 2 ^ 3 * (3 * 7) by norm_num, Nat.primeFactors_mul (by norm_num) (by norm_num),
    Nat.primeFactors_mul (by norm_num) (by norm_num), Nat.primeFactors_prime_pow (by norm_num) Nat.prime_two,
    Nat.Prime.primeFactors (by norm_num), Nat.Prime.primeFactors (by norm_num)]
  decide

/-- **The tree's Fano plane is `PG(2, 2)`**: on each line the labels `i + 1` xor to zero. -/
theorem fano_is_pg22 : ∀ l ∈ fanoLines, l.length = 3 ∧
    Nat.xor (Nat.xor ((l.getD 0 0).val + 1) ((l.getD 1 0).val + 1)) ((l.getD 2 0).val + 1) = 0 := by
  decide

/-- **Colour and matter lines**: every point other than `e₇` (index 6) is on one line through `e₇` and on two missing it. -/
theorem colour_matter_incidence : ∀ p : Fin 7, p ≠ 6 →
    (fanoLines.filter fun l => decide (p ∈ l ∧ (6 : Fin 7) ∈ l)).length = 1 ∧
    (fanoLines.filter fun l => decide (p ∈ l ∧ (6 : Fin 7) ∉ l)).length = 2 := by
  decide

theorem incidences : (fanoLines.map List.length).sum = 21 := by decide

/-- Column `j` of the parity-check matrix: the binary expansion of `j + 1`. -/
def par (r : Fin 3) (j : Fin 7) : Fin 2 := if ((j.val + 1) / 2 ^ r.val) % 2 = 1 then 1 else 0

/-- The Hamming `(7, 4)` code. -/
def code : Finset (Fin 7 → Fin 2) := Finset.univ.filter fun v => ∀ r : Fin 3, ∑ j, par r j * v j = 0

def wt (v : Fin 7 → Fin 2) : ℕ := (Finset.univ.filter fun j => v j ≠ 0).card
def supp (v : Fin 7 → Fin 2) : Finset (Fin 7) := Finset.univ.filter fun j => v j ≠ 0

/-- The weight-3 words. -/
def lineWords : Finset (Fin 7 → Fin 2) := code.filter fun v => wt v = 3

/-- **The Hamming code**: 16 words, minimum weight 3, seven of weight 3, the all-ones word. -/
theorem hamming : code.card = 16 ∧ (∀ v ∈ code, v ≠ 0 → 3 ≤ wt v) ∧ lineWords.card = 7 ∧ (fun _ => 1) ∈ code := by
  decide +kernel

/-- **The weight-3 words are the tree's Fano lines.** -/
theorem hamming_lines : lineWords.image supp = (fanoLines.map fun l => l.toFinset).toFinset := by
  decide +kernel

/-- **The lines span the code**: every codeword is a sum of lines (the incidence matrix is a generator matrix). -/
theorem lines_span : ∀ v ∈ code, ∃ s ⊆ lineWords, v = ∑ l ∈ s, l := by
  decide +kernel

end RH.ThesisCh8.Sept
