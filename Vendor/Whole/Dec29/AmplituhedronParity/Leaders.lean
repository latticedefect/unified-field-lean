import Vendor.Whole.Dec29.AmplituhedronCodes.SmallCodes

/-!
# The physical tilings: at `m = 4` the amplituhedron reads the coset leaders of the repetition, Hamming and Golay codes

Arkani-Hamed, Thomas and Trnka, arXiv:1704.05069, (5.13): on the `m = 4` amplituhedron the sequence `⟨Y Z₀ Z₁ Z₂ Z_j⟩`, `j = 3, …, n − 1`, has
exactly `k` sign flips. It has `n − 3` brackets, so its flip word has length `n − 4`. The perfect codes of `FlipTiling.lean` and `SmallCodes.lean`
have lengths 3, 7, 15 and 23, so the physical tilings sit at `n = 7, 11, 19, 27`. At `m = 2` the sequence `⟨Y Z₀ Z_j⟩` has `n − 1` brackets, and the
lengths 3 and 15 sit at `n = 5` and `n = 17` (`n = 9` and `n = 25` are `amplituhedron_leader_nine`, `amplituhedron_leader_twentyfive`).

**What is proved.**
* `leader_of_perfect`: in a perfect code of radius `t` the only codeword within `t` of a word of weight at most `t` is `0`.
* `amplituhedron_leader_four_seven` (repetition code, `k ≤ 1`), `amplituhedron_leader_four_eleven` (Hamming `[7, 4, 3]`, `k ≤ 1`),
  `amplituhedron_leader_four_nineteen` (Hamming `[15, 11, 3]`, `k ≤ 1`), `amplituhedron_leader_four_twentyseven` (Golay `[23, 12, 7]`, `k ≤ 3`): for every
  point `Y = C · Z` of the tree's `m = 4` amplituhedron with that many particles, where no bracket of the sequence is zero, the codeword nearest to the
  point's flip word is `0`.
* `amplituhedron_leader_two_five`, `amplituhedron_leader_two_seventeen`: the same at `m = 2` with the repetition code and the Hamming code `[15, 11, 3]`.

**What it says.** The physical amplituhedron with `k ≤ t` sits inside the Hamming ball of radius `t` about the all-plus flip word, and at these
`n` the code's translates of that ball tile all `2^{n−4}` sign patterns of the sequence, one ball per codeword: the amplituhedron's points are the
coset leaders of the zero coset.

**Used by name.** `amplituhedron_word_four`, `amplituhedron_word_two` (the flip word has weight exactly `k`, from `flips_four`, `flips_two`),
`rep3_perfect`, `ham7_perfect`, `ham15_perfect`, `golay23_perfect`.

**Not here.** That every word of weight `k` is read by some point (the converse of `flips_four`, open in the paper, p. 40).

**Triviality check.** Each theorem is the uniqueness half of the code's perfection applied at the point's flip word; nothing is the same expression
twice. The hypotheses are met: `RH.ArkaniHamedJoin.hypotheses_met` and `posData_moment` give points of the amplituhedron, and the hypothesis
`hw` holds at `c = 0` because the flip word has weight `k ≤ t`; so the conclusion is not vacuous. The content is in the perfection of the codes
(their distances and sizes) and in `flips_four`.
-/

set_option autoImplicit false

noncomputable section

namespace RH.AmplituhedronParity

open Matrix Finset RH.OpenAIERH.Tensor RH.CodeLadder RH.AmplituhedronCodes RH.PositiveGeometry RH.ArkaniHamedJoin

/-- **The zero coset's leaders**: in a perfect code of radius `t`, a word of weight at most `t` has `0` as its only codeword within `t`. -/
theorem leader_of_perfect {N t : ℕ} {C : Submodule (ZMod 2) (Fin N → ZMod 2)}
    (hperf : ∀ w : Fin N → ZMod 2, ∃! c, c ∈ C ∧ wt (w + c) ≤ t) {w : Fin N → ZMod 2} (hw0 : wt w ≤ t)
    {c : Fin N → ZMod 2} (hc : c ∈ C) (hwc : wt (w + c) ≤ t) : c = 0 := by
  obtain ⟨c₀, -, huniq⟩ := hperf w
  rw [huniq c ⟨hc, hwc⟩, huniq 0 ⟨C.zero_mem, by rwa [add_zero]⟩]

/-! ## `m = 4` -/

/-- **Seven particles at `m = 4`**: four brackets `⟨Y 0 1 2 j⟩`, flip words of length 3, the repetition code; for `k ≤ 1` the only codeword
within one flip of the point's flip word is `0`. -/
theorem amplituhedron_leader_four_seven {k : ℕ} (hk1 : k ≤ 1) {Z : Matrix (Fin (3 + 4)) (Fin (k + 4)) ℝ} (hZ : PosData Z)
    {C : Matrix (Fin k) (Fin (3 + 4)) ℝ} (hC : TNN C) (hr : FullRank C)
    (hnz : ∀ j ≤ 3, bracketFour (C * Z) (rowN Z 0) (rowN Z 1) (rowN Z 2) (rowN Z (j + 3)) ≠ 0) {c : Fin 3 → ZMod 2}
    (hc : c ∈ rowCode rep3Gen)
    (hw : wt (flip (sgnW (fun j => bracketFour (C * Z) (rowN Z 0) (rowN Z 1) (rowN Z 2) (rowN Z (j + 3))) 3) + c) ≤ 1) :
    c = 0 :=
  leader_of_perfect rep3_perfect (by rw [amplituhedron_word_four (by omega) hZ hC hr hnz]; exact hk1) hc hw

/-- **Eleven particles at `m = 4`**: eight brackets, flip words of length 7, the Hamming code; for `k ≤ 1` the codeword is `0`. -/
theorem amplituhedron_leader_four_eleven {k : ℕ} (hk1 : k ≤ 1) {Z : Matrix (Fin (7 + 4)) (Fin (k + 4)) ℝ} (hZ : PosData Z)
    {C : Matrix (Fin k) (Fin (7 + 4)) ℝ} (hC : TNN C) (hr : FullRank C)
    (hnz : ∀ j ≤ 7, bracketFour (C * Z) (rowN Z 0) (rowN Z 1) (rowN Z 2) (rowN Z (j + 3)) ≠ 0) {c : Fin 7 → ZMod 2}
    (hc : c ∈ rowCode ham7Gen)
    (hw : wt (flip (sgnW (fun j => bracketFour (C * Z) (rowN Z 0) (rowN Z 1) (rowN Z 2) (rowN Z (j + 3))) 7) + c) ≤ 1) :
    c = 0 :=
  leader_of_perfect ham7_perfect (by rw [amplituhedron_word_four (by omega) hZ hC hr hnz]; exact hk1) hc hw

/-- **Nineteen particles at `m = 4`**: sixteen brackets, flip words of length 15, the Hamming code `[15, 11, 3]`; for `k ≤ 1` the codeword
is `0`. -/
theorem amplituhedron_leader_four_nineteen {k : ℕ} (hk1 : k ≤ 1) {Z : Matrix (Fin (15 + 4)) (Fin (k + 4)) ℝ} (hZ : PosData Z)
    {C : Matrix (Fin k) (Fin (15 + 4)) ℝ} (hC : TNN C) (hr : FullRank C)
    (hnz : ∀ j ≤ 15, bracketFour (C * Z) (rowN Z 0) (rowN Z 1) (rowN Z 2) (rowN Z (j + 3)) ≠ 0) {c : Fin 15 → ZMod 2}
    (hc : c ∈ rowCode ham15Gen)
    (hw : wt (flip (sgnW (fun j => bracketFour (C * Z) (rowN Z 0) (rowN Z 1) (rowN Z 2) (rowN Z (j + 3))) 15) + c) ≤ 1) :
    c = 0 :=
  leader_of_perfect ham15_perfect (by rw [amplituhedron_word_four (by omega) hZ hC hr hnz]; exact hk1) hc hw

/-- **Twenty-seven particles at `m = 4`**: twenty-four brackets, flip words of length 23, the Golay code; for `k ≤ 3` the only Golay word
within three flips of the point's flip word is `0`. -/
theorem amplituhedron_leader_four_twentyseven {k : ℕ} (hk3 : k ≤ 3) {Z : Matrix (Fin (23 + 4)) (Fin (k + 4)) ℝ} (hZ : PosData Z)
    {C : Matrix (Fin k) (Fin (23 + 4)) ℝ} (hC : TNN C) (hr : FullRank C)
    (hnz : ∀ j ≤ 23, bracketFour (C * Z) (rowN Z 0) (rowN Z 1) (rowN Z 2) (rowN Z (j + 3)) ≠ 0) {c : Fin 23 → ZMod 2}
    (hc : c ∈ rowCode golay23Gen)
    (hw : wt (flip (sgnW (fun j => bracketFour (C * Z) (rowN Z 0) (rowN Z 1) (rowN Z 2) (rowN Z (j + 3))) 23) + c) ≤ 3) :
    c = 0 :=
  leader_of_perfect golay23_perfect (by rw [amplituhedron_word_four (by omega) hZ hC hr hnz]; exact hk3) hc hw

/-! ## `m = 2` -/

/-- **Five particles at `m = 2`**: four brackets `⟨Y 0 j⟩`, the repetition code; for `k ≤ 1` the codeword is `0`. -/
theorem amplituhedron_leader_two_five {k : ℕ} (hk1 : k ≤ 1) {Z : Matrix (Fin (3 + 2)) (Fin (k + 2)) ℝ} (hZ : PosData Z)
    {C : Matrix (Fin k) (Fin (3 + 2)) ℝ} (hC : TNN C) (hr : FullRank C)
    (hnz : ∀ j ≤ 3, bracketTwo (C * Z) (Z 0) (rowN Z (j + 1)) ≠ 0) {c : Fin 3 → ZMod 2} (hc : c ∈ rowCode rep3Gen)
    (hw : wt (flip (sgnW (fun j => bracketTwo (C * Z) (Z 0) (rowN Z (j + 1))) 3) + c) ≤ 1) : c = 0 :=
  leader_of_perfect rep3_perfect (by rw [amplituhedron_word_two (by omega) hZ hC hr hnz]; exact hk1) hc hw

/-- **Seventeen particles at `m = 2`**: sixteen brackets, the Hamming code `[15, 11, 3]`; for `k ≤ 1` the codeword is `0`. -/
theorem amplituhedron_leader_two_seventeen {k : ℕ} (hk1 : k ≤ 1) {Z : Matrix (Fin (15 + 2)) (Fin (k + 2)) ℝ} (hZ : PosData Z)
    {C : Matrix (Fin k) (Fin (15 + 2)) ℝ} (hC : TNN C) (hr : FullRank C)
    (hnz : ∀ j ≤ 15, bracketTwo (C * Z) (Z 0) (rowN Z (j + 1)) ≠ 0) {c : Fin 15 → ZMod 2} (hc : c ∈ rowCode ham15Gen)
    (hw : wt (flip (sgnW (fun j => bracketTwo (C * Z) (Z 0) (rowN Z (j + 1))) 15) + c) ≤ 1) : c = 0 :=
  leader_of_perfect ham15_perfect (by rw [amplituhedron_word_two (by omega) hZ hC hr hnz]; exact hk1) hc hw

end RH.AmplituhedronParity

end
