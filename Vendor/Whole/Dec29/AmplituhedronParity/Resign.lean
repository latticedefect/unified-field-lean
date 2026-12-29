import Vendor.Whole.Dec29.AmplituhedronCodes.FlipTiling

/-!
# The first parity on the brackets: `Z_a ↦ (−1)^a Z_a` turns `k` flips into `n − m − k`

Arkani-Hamed, Thomas and Trnka, arXiv:1704.05069, §11, p. 33: "Suppose we simply change `Z_a → (−1)^a Z_a` … if two consecutive signs agree
before this transformation, they will disagree afterwards, and vice-versa. So this changes the number of sign flips from `k → (n − m − k)`."
`FlipTiling.parity_flips` has this on words: re-signing by the alternating word adds the all-ones word to the flip word. Here it is on the
brackets of the tree's amplituhedron, with the sign of each bracket computed from the determinant.

**What is proved.**
* `resign Z`: the external data with the row `a` multiplied by `(−1)^a`. `rowN_resign`: `rowN (resign Z) j = (−1)^j • rowN Z j`.
* `bracketFour_smul`: the bracket is multilinear in its four vectors, `⟨Y (a z) (b z') (c w) (d w')⟩ = abcd ⟨Y z z' w w'⟩`
  (`Matrix.det_mul_column`); `bracketTwo_smul` likewise at `m = 2`.
* `bracketFour_resign`: `⟨Y Ẑ₀ Ẑ₁ Ẑ₂ Ẑ_{j+3}⟩ = (−1)^j ⟨Y Z₀ Z₁ Z₂ Z_{j+3}⟩`, since `0 + 1 + 2 + (j + 3) = j + 6`; `bracketTwo_resign`:
  `⟨Y Ẑ₀ Ẑ_{j+1}⟩ = −(−1)^j ⟨Y Z₀ Z_{j+1}⟩`.
* `sgnW_alt`: the signs of `(−1)^j a_j` are the signs of `a_j` plus the alternating word; `nflips_mul_const`: a nonzero constant factor does
  not change the number of flips.
* **`resign_flips_four`**: on the tree's `m = 4` amplituhedron, `Y = C · Z` held fixed, the sequence `⟨Y Ẑ₀ Ẑ₁ Ẑ₂ Ẑ_j⟩`, `j = 3, …, n − 1`,
  of the re-signed data has exactly `n − 4 − k` flips, wherever no bracket is zero. **`resign_flips_two`**: at `m = 2`, `n − 2 − k`.

**What it says.** The sector `k` and the sector `n − m − k` are exchanged by the alternating re-signing of the external data, bracket by
bracket; it is the paper's first `Z₂`, which "knows nothing about the `W_a`" (the second is `DualTwistor.lean`).

**Not here.** That `Ẑ` is again positive data or that `Y` lies in an amplituhedron of `Ẑ`: it does not in general (the minors of `Ẑ` alternate in
sign). The statement is about the sequence, as in the paper.

**Triviality check.** `bracketFour_resign` is multilinearity; the content of `resign_flips_four` is `flips_four` (exactly `k` flips), through
`amplituhedron_word_four`, and `parity_flips`. The conclusion `K − k` differs from the hypothesis' `k` unless `K = 2k`, so it is not the same
statement twice; it is not vacuous, the hypotheses being those of `flips_four`.
-/

set_option autoImplicit false

noncomputable section

namespace RH.AmplituhedronParity

open Matrix Finset RH.OpenAIERH.Tensor RH.CodeLadder RH.AmplituhedronCodes RH.PositiveGeometry RH.ArkaniHamedJoin

variable {k n : ℕ}

/-- **The re-signed data**: row `a` multiplied by `(−1)^a`. -/
def resign {d : ℕ} (Z : Matrix (Fin n) (Fin d) ℝ) : Matrix (Fin n) (Fin d) ℝ := Matrix.of fun a i => (-1) ^ (a : ℕ) * Z a i

theorem rowN_resign {d : ℕ} (Z : Matrix (Fin n) (Fin d) ℝ) (j : ℕ) : rowN (resign Z) j = (-1 : ℝ) ^ j • rowN Z j := by
  unfold rowN
  split_ifs with h
  · funext i
    simp [resign]
  · simp

/-- **The bracket is multilinear in its four vectors.** -/
theorem bracketFour_smul (Y : Matrix (Fin k) (Fin (k + 4)) ℝ) (a b c d : ℝ) (z z' w w' : Fin (k + 4) → ℝ) :
    bracketFour Y (a • z) (b • z') (c • w) (d • w') = a * b * c * d * bracketFour Y z z' w w' := by
  let D : Fin (k + 1 + 1 + 1 + 1) → ℝ :=
    Fin.snoc (α := fun _ => ℝ) (Fin.snoc (α := fun _ => ℝ) (Fin.snoc (α := fun _ => ℝ)
      (Fin.snoc (α := fun _ => ℝ) (fun _ => 1) a) b) c) d
  have e : addRow (addRow (addRow (addRow Y (a • z)) (b • z')) (c • w)) (d • w') =
      Matrix.of fun i j => D i * addRow (addRow (addRow (addRow Y z) z') w) w' i j := by
    ext i j
    refine Fin.lastCases ?_ (fun i => ?_) i
    · simp [D]
    refine Fin.lastCases ?_ (fun i => ?_) i
    · simp [D]
    refine Fin.lastCases ?_ (fun i => ?_) i
    · simp [D]
    refine Fin.lastCases ?_ (fun i => ?_) i
    · simp [D]
    · simp [D]
  unfold bracketFour
  rw [e, Matrix.det_mul_column]
  simp [D, Fin.prod_univ_castSucc]

/-- **The same at `m = 2`.** -/
theorem bracketTwo_smul (Y : Matrix (Fin k) (Fin (k + 2)) ℝ) (a b : ℝ) (z z' : Fin (k + 2) → ℝ) :
    bracketTwo Y (a • z) (b • z') = a * b * bracketTwo Y z z' := by
  let D : Fin (k + 1 + 1) → ℝ := Fin.snoc (α := fun _ => ℝ) (Fin.snoc (α := fun _ => ℝ) (fun _ => 1) a) b
  have e : addRow (addRow Y (a • z)) (b • z') = Matrix.of fun i j => D i * addRow (addRow Y z) z' i j := by
    ext i j
    refine Fin.lastCases ?_ (fun i => ?_) i
    · simp [D]
    refine Fin.lastCases ?_ (fun i => ?_) i
    · simp [D]
    · simp [D]
  unfold bracketTwo
  rw [e, Matrix.det_mul_column]
  simp [D, Fin.prod_univ_castSucc]

/-- **The sign of each bracket under re-signing, `m = 4`**: `(−1)^(0 + 1 + 2 + (j + 3)) = (−1)^j`. -/
theorem bracketFour_resign (Y : Matrix (Fin k) (Fin (k + 4)) ℝ) (Z : Matrix (Fin n) (Fin (k + 4)) ℝ) (j : ℕ) :
    bracketFour Y (rowN (resign Z) 0) (rowN (resign Z) 1) (rowN (resign Z) 2) (rowN (resign Z) (j + 3)) =
      (-1) ^ j * bracketFour Y (rowN Z 0) (rowN Z 1) (rowN Z 2) (rowN Z (j + 3)) := by
  rw [rowN_resign, rowN_resign, rowN_resign, rowN_resign, bracketFour_smul]
  ring

/-- **The sign of each bracket under re-signing, `m = 2`**: `(−1)^(0 + (j + 1)) = −(−1)^j`. -/
theorem bracketTwo_resign (Y : Matrix (Fin k) (Fin (k + 2)) ℝ) (Z : Matrix (Fin n) (Fin (k + 2)) ℝ) (j : ℕ) :
    bracketTwo Y (rowN (resign Z) 0) (rowN (resign Z) (j + 1)) = -((-1) ^ j * bracketTwo Y (rowN Z 0) (rowN Z (j + 1))) := by
  rw [rowN_resign, rowN_resign, bracketTwo_smul]
  ring

/-- **The signs of `(−1)^j a_j`** are the signs of `a_j` plus the alternating word. -/
theorem sgnW_alt (a : ℕ → ℝ) (K : ℕ) (h : ∀ j ≤ K, a j ≠ 0) : sgnW (fun j => (-1) ^ j * a j) K = sgnW a K + alt K := by
  funext j
  have hj : a j ≠ 0 := h j (Nat.lt_succ_iff.1 j.2)
  simp only [sgnW, alt, Pi.add_apply]
  rcases Nat.even_or_odd (j : ℕ) with he | ho
  · simp only [he.neg_one_pow, one_mul, (ZMod.natCast_eq_zero_iff_even).2 he, add_zero]
  · simp only [ho.neg_one_pow, neg_one_mul, (ZMod.natCast_eq_one_iff_odd).2 ho]
    rcases hj.lt_or_gt with hn | hp
    · rw [if_neg (by linarith), if_pos hn]
      decide
    · rw [if_pos (by linarith), if_neg (not_lt.2 hp.le)]
      decide

/-- **A nonzero constant factor does not change the number of flips.** -/
theorem nflips_mul_const (a : ℕ → ℝ) (K : ℕ) {c : ℝ} (hc : c ≠ 0) : nflips (fun j => c * a j) K = nflips a K := by
  unfold nflips
  refine congrArg Finset.card (Finset.filter_congr fun i _ => ?_)
  have hc2 : 0 < c * c := mul_self_pos.2 hc
  rw [show c * a i * (c * a (i + 1)) = (c * c) * (a i * a (i + 1)) by ring]
  constructor
  · intro h
    by_contra h'
    exact absurd h (not_lt.2 (mul_nonneg hc2.le (not_lt.1 h')))
  · exact fun h => mul_neg_of_pos_of_neg hc2 h

/-- **Re-signing a sequence by `(−1)^j` turns `k` flips into `K − k`.** -/
theorem nflips_alt (a : ℕ → ℝ) (K : ℕ) (h : ∀ j ≤ K, a j ≠ 0) :
    nflips (fun j => (-1) ^ j * a j) K = K - nflips a K := by
  have h' : ∀ j ≤ K, (fun j => (-1 : ℝ) ^ j * a j) j ≠ 0 := fun j hj => mul_ne_zero (pow_ne_zero _ (by norm_num)) (h j hj)
  rw [nflips_eq_wt _ _ h', sgnW_alt a K h, parity_flips, ← nflips_eq_wt _ _ h]

/-- **The first parity at `m = 4`** (arXiv:1704.05069, §11): at a point `Y = C · Z` of the tree's amplituhedron, the sequence
`⟨Y Ẑ₀ Ẑ₁ Ẑ₂ Ẑ_j⟩` of the re-signed data `Ẑ_a = (−1)^a Z_a` has exactly `K − k = n − 4 − k` sign flips, wherever no bracket is zero. -/
theorem resign_flips_four {K : ℕ} (hk : k ≤ K) {Z : Matrix (Fin (K + 4)) (Fin (k + 4)) ℝ} (hZ : PosData Z)
    {C : Matrix (Fin k) (Fin (K + 4)) ℝ} (hC : TNN C) (hr : FullRank C)
    (hnz : ∀ j ≤ K, bracketFour (C * Z) (rowN Z 0) (rowN Z 1) (rowN Z 2) (rowN Z (j + 3)) ≠ 0) :
    nflips (fun j => bracketFour (C * Z) (rowN (resign Z) 0) (rowN (resign Z) 1) (rowN (resign Z) 2) (rowN (resign Z) (j + 3))) K =
      K - k := by
  simp only [bracketFour_resign]
  rw [nflips_alt _ K hnz, flips_four hk hZ hC hr hnz]

/-- **The first parity at `m = 2`**: the sequence `⟨Y Ẑ₀ Ẑ_j⟩` has exactly `K − k = n − 2 − k` flips. -/
theorem resign_flips_two {K : ℕ} (hk : k ≤ K) {Z : Matrix (Fin (K + 2)) (Fin (k + 2)) ℝ} (hZ : PosData Z)
    {C : Matrix (Fin k) (Fin (K + 2)) ℝ} (hC : TNN C) (hr : FullRank C)
    (hnz : ∀ j ≤ K, bracketTwo (C * Z) (Z 0) (rowN Z (j + 1)) ≠ 0) :
    nflips (fun j => bracketTwo (C * Z) (rowN (resign Z) 0) (rowN (resign Z) (j + 1))) K = K - k := by
  have h0 : rowN Z 0 = Z 0 := rowN_val Z 0 rfl
  simp only [bracketTwo_resign, h0]
  have e : (fun j => -((-1 : ℝ) ^ j * bracketTwo (C * Z) (Z 0) (rowN Z (j + 1)))) =
      fun j => (-1 : ℝ) * ((-1) ^ j * bracketTwo (C * Z) (Z 0) (rowN Z (j + 1))) := by
    funext j
    ring
  rw [e, nflips_mul_const _ K (by norm_num), nflips_alt _ K hnz, flips_two hk hZ hC hr hnz]

end RH.AmplituhedronParity

end
