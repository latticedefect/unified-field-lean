import Vendor.Whole.Dec29.AmplituhedronParity.DualTwistor

/-!
# The dual twistors of a point of the tree's amplituhedron, and the statement (11.2) that is left

Arkani-Hamed, Thomas and Trnka, arXiv:1704.05069, §11, p. 33: "if the `Z`'s are in the amplituhedron, i.e. that `⟨i i+1 j j+1⟩ > 0` and the sequence
`{⟨1234⟩, ⋯, ⟨123n⟩}` has `k` sign flips, then the `W`'s are also in the amplituhedron with the same value of `k`!" Their `Z`'s here are the external
data seen through `Y`: four-vectors whose brackets are `⟨Y Z_a Z_b Z_c Z_d⟩`.

**What is proved.**
* `proj B`, **`bracketFour_eq_br4`**: the twistors seen through `Y`. If `B` is an invertible `(k + 4) × (k + 4)` matrix whose first `k` rows are the rows
  of `Y`, and `proj B a` is the last four coordinates of `a` in the basis of the rows of `B`, then `⟨Y a b c d⟩ = det B · ⟨π a π b π c π d⟩`
  for all `a, b, c, d`: the bracket through `Y` is the bracket of four-vectors.
* **`exists_frame`**: at every point `Y = C · Z` of the tree's amplituhedron such a `B` exists with `det B > 0`: the tree's `exists_extension` extends
  `C` to a totally nonnegative `D` of full rank and `B = D · Z` (`det_mul_pos`).
* **`amplituhedron_W_pos`** (the first half of the paper's claim, from (11.1)): at a point with `C` in the interior of the positive Grassmannian, the
  dual twistors `W_a` of the projected data satisfy `⟨W_i W_{i+1} W_j W_{j+1}⟩ > 0` at every interior `1 ≤ i`, `i + 1 < j`, `j + 1 ≤ n − 2`; from
  `twistW_bracket` and the tree's `bracket_four_pos`.
* **`amplituhedron_W_flips`** (the reduction to (11.2), the paper's "short computation"): the first sequence of the `W`, `⟨W_{n−1} W₀ W₁ W_j⟩`,
  `j = 2, …, n − 2`, has exactly as many flips as the sequence `⟨Y Z₀ Z_{j−1} Z_j Z_{j+1}⟩`, for `n ≥ 5` and with the two brackets of the
  constant `⟨Y Z_{n−2} Z_{n−1} Z₀ Z₁⟩ ⟨Y Z_{n−1} Z₀ Z₁ Z₂⟩` not zero (the first is positive in the interior, `bracket_four_pos`; the second is,
  up to sign, the last term of the sequence of `flips_four`).
* **`ConsecutiveFlips`**, the statement (11.2) on the tree's amplituhedron: at every point `Y = C · Z`, the sequence `⟨Y Z₀ Z_{j+1} Z_{j+2} Z_{j+3}⟩`,
  `j = 0, …, n − 4`, has exactly `k` flips, wherever no term is zero. **`amplituhedron_W_flips_k`**: under it, the `W` have exactly `k` flips, the
  paper's claim. `consecutiveFlips_zero`: its case `k = 0`.

**What is open, and which step.** `ConsecutiveFlips` for `k ≥ 1`. The paper proves it by the rows (11.3): row `r` is `⟨1 (j−2 j−1 j)⟩` for `j ≤ r + 3` and
`⟨1 r+1 r+2 j⟩` after, and consecutive rows are compared "exactly as" in the `m = 2` argument (5.7)-(5.10). That comparison needs the Plücker coefficient
of the two rows to have one sign along the row; here it is `⟨1 r+1 r+2 r+3⟩ ⟨1 r+2 j j+1⟩` (paper's labels), and `⟨1 r+2 j j+1⟩` is not of the
form `⟨a a+1 b b+1⟩`. `TwoRows.lean` proves the `m = 2` comparison and shows, at an explicit point of the tree's amplituhedron (`k = 1`, `n = 8`), that
this coefficient changes sign along the row (`row_coefficient_changes_sign`). So the paper's step does not close as written; (11.2) is kept as the
named statement.

**Triviality check.** `bracketFour_eq_br4` has `det B` on one side only and is an identity of polynomials in `a, b, c, d` once `B` is fixed; it is
not true by construction (it uses that the first `k` rows of `B` are those of `Y`). `amplituhedron_W_pos` has hypotheses met at every point with
`C` in the interior (`posData_moment`, `posMinors_momentRows`). `ConsecutiveFlips` is an assumption of `amplituhedron_W_flips_k` only, and is not
used anywhere else.
-/

set_option autoImplicit false

noncomputable section

namespace RH.AmplituhedronParity

open Matrix RH.PositiveGeometry RH.GrassmannJoin RH.ArkaniHamedJoin

variable {k : ℕ}

/-! ## 1. The twistors seen through `Y` -/

/-- The last four coordinates of `a` in the basis of the rows of `B`. -/
def proj (B : Matrix (Fin (k + 4)) (Fin (k + 4)) ℝ) (a : Fin (k + 4) → ℝ) : Fin 4 → ℝ := fun l => (a ᵥ* B⁻¹) (Fin.natAdd k l)

theorem fin_add_four (r : Fin (k + 4)) : (∃ i : Fin k, r = Fin.castAdd 4 i) ∨ r = Fin.natAdd k 0 ∨ r = Fin.natAdd k 1 ∨
    r = Fin.natAdd k 2 ∨ r = Fin.natAdd k 3 := by
  by_cases h : (r : ℕ) < k
  · exact Or.inl ⟨⟨r, h⟩, Fin.ext rfl⟩
  · have := r.2
    right
    rcases (show (r : ℕ) = k ∨ (r : ℕ) = k + 1 ∨ (r : ℕ) = k + 2 ∨ (r : ℕ) = k + 3 by omega) with h | h | h | h
    · exact Or.inl (Fin.ext (by simp [h]))
    · exact Or.inr (Or.inl (Fin.ext (by simp [h])))
    · exact Or.inr (Or.inr (Or.inl (Fin.ext (by simp [h]))))
    · exact Or.inr (Or.inr (Or.inr (Fin.ext (by simp [h]))))

/-- The four added rows are the last four rows. -/
theorem addRow4_eq_append (Y : Matrix (Fin k) (Fin (k + 4)) ℝ) (a b c d : Fin (k + 4) → ℝ) :
    addRow (addRow (addRow (addRow Y a) b) c) d = Matrix.of (Fin.append (fun i => Y i) ![a, b, c, d]) := by
  ext r j
  rcases fin_add_four r with ⟨i, rfl⟩ | rfl | rfl | rfl | rfl
  · have e : (Fin.castAdd 4 i : Fin (k + 1 + 1 + 1 + 1)) = i.castSucc.castSucc.castSucc.castSucc := Fin.ext rfl
    rw [Matrix.of_apply, Fin.append_left, e]
    simp only [addRow_castSucc]
  · have e : (Fin.natAdd k (0 : Fin 4) : Fin (k + 1 + 1 + 1 + 1)) = (Fin.last k).castSucc.castSucc.castSucc := Fin.ext rfl
    rw [Matrix.of_apply, Fin.append_right, e]
    simp only [addRow_castSucc, addRow_last]
    rfl
  · have e : (Fin.natAdd k (1 : Fin 4) : Fin (k + 1 + 1 + 1 + 1)) = (Fin.last (k + 1)).castSucc.castSucc := Fin.ext rfl
    rw [Matrix.of_apply, Fin.append_right, e]
    simp only [addRow_castSucc, addRow_last]
    rfl
  · have e : (Fin.natAdd k (2 : Fin 4) : Fin (k + 1 + 1 + 1 + 1)) = (Fin.last (k + 2)).castSucc := Fin.ext rfl
    rw [Matrix.of_apply, Fin.append_right, e]
    simp only [addRow_castSucc, addRow_last]
    rfl
  · have e : (Fin.natAdd k (3 : Fin 4) : Fin (k + 1 + 1 + 1 + 1)) = Fin.last (k + 3) := Fin.ext rfl
    rw [Matrix.of_apply, Fin.append_right, e]
    simp only [addRow_last]
    rfl

/-- Rows of `Y` written in the basis of the rows of `B` are unit rows. -/
theorem append_mul (Y : Matrix (Fin k) (Fin (k + 4)) ℝ) (B : Matrix (Fin (k + 4)) (Fin (k + 4)) ℝ) (hB : B.det ≠ 0)
    (hY : ∀ i, B (Fin.castAdd 4 i) = Y i) (v : Fin 4 → Fin (k + 4) → ℝ) :
    Matrix.of (Fin.append (fun i => Y i) v) =
      Matrix.of (Fin.append (fun i : Fin k => (Pi.single (Fin.castAdd 4 i) 1 : Fin (k + 4) → ℝ)) fun l => v l ᵥ* B⁻¹) * B := by
  have hinv : B⁻¹ * B = 1 := Matrix.nonsing_inv_mul B (isUnit_iff_ne_zero.2 hB)
  ext r j
  rw [Matrix.mul_apply]
  refine Fin.addCases (fun i => ?_) (fun l => ?_) r
  · simp [Fin.append_left, Pi.single_apply, hY]
  · have h := congrFun (show (v l ᵥ* B⁻¹) ᵥ* B = v l by rw [Matrix.vecMul_vecMul, hinv, Matrix.vecMul_one]) j
    rw [Matrix.of_apply, Fin.append_right, ← h]
    simp [Matrix.vecMul, dotProduct, Fin.append_right]

/-- A matrix whose first `k` rows are unit rows has the determinant of its last `4 × 4` block. -/
theorem det_append_units (X : Fin 4 → Fin (k + 4) → ℝ) :
    (Matrix.of (Fin.append (fun i : Fin k => (Pi.single (Fin.castAdd 4 i) 1 : Fin (k + 4) → ℝ)) X)).det =
      br4 (fun l => X 0 (Fin.natAdd k l)) (fun l => X 1 (Fin.natAdd k l)) (fun l => X 2 (Fin.natAdd k l))
        (fun l => X 3 (Fin.natAdd k l)) := by
  rw [← Matrix.det_submatrix_equiv_self finSumFinEquiv]
  have e : (Matrix.of (Fin.append (fun i : Fin k => (Pi.single (Fin.castAdd 4 i) 1 : Fin (k + 4) → ℝ)) X)).submatrix
      finSumFinEquiv finSumFinEquiv = Matrix.fromBlocks 1 0 (Matrix.of fun l j => X l (Fin.castAdd 4 j))
        (Matrix.of fun l l' => X l (Fin.natAdd k l')) := by
    ext (i | l) (j | l')
    · simp [Matrix.fromBlocks, Pi.single_apply, Matrix.one_apply, eq_comm]
    · simp [Matrix.fromBlocks, Pi.single_apply]
      intro h
      have := congrArg Fin.val h
      simp at this
      omega
    · simp [Matrix.fromBlocks]
    · simp [Matrix.fromBlocks]
  rw [e, Matrix.det_fromBlocks_zero₁₂, Matrix.det_one, one_mul]
  unfold br4
  congr 1
  ext l l'
  fin_cases l <;> rfl

/-- **The bracket through `Y` is a bracket of four-vectors**: `⟨Y a b c d⟩ = det B · ⟨π a π b π c π d⟩`, for `B` invertible with the rows of `Y`
first. -/
theorem bracketFour_eq_br4 (Y : Matrix (Fin k) (Fin (k + 4)) ℝ) (B : Matrix (Fin (k + 4)) (Fin (k + 4)) ℝ) (hB : B.det ≠ 0)
    (hY : ∀ i, B (Fin.castAdd 4 i) = Y i) (a b c d : Fin (k + 4) → ℝ) :
    bracketFour Y a b c d = B.det * br4 (proj B a) (proj B b) (proj B c) (proj B d) := by
  unfold bracketFour
  rw [addRow4_eq_append, append_mul Y B hB hY, Matrix.det_mul, det_append_units, mul_comm]
  rfl

/-- **A frame at every point of the amplituhedron**: `B = D · Z`, with `D` the tree's totally nonnegative extension of `C`. -/
theorem exists_frame {K : ℕ} (hk : k ≤ K) {Z : Matrix (Fin (K + 4)) (Fin (k + 4)) ℝ} (hZ : PosData Z)
    {C : Matrix (Fin k) (Fin (K + 4)) ℝ} (hC : TNN C) (hr : FullRank C) :
    ∃ B : Matrix (Fin (k + 4)) (Fin (k + 4)) ℝ, 0 < B.det ∧ ∀ i, B (Fin.castAdd 4 i) = (C * Z) i := by
  obtain ⟨D, h1, h2, h3⟩ := exists_extension hC hr 4 (by omega)
  refine ⟨D * Z, det_mul_pos h1 h2 hZ, fun i => ?_⟩
  funext j
  simp [Matrix.mul_apply, h3]

/-! ## 2. The dual twistors of a point -/

/-- The bracket of projected data, as a bracket through `Y`. -/
theorem br4_proj (Y : Matrix (Fin k) (Fin (k + 4)) ℝ) {B : Matrix (Fin (k + 4)) (Fin (k + 4)) ℝ} (hB : 0 < B.det)
    (hY : ∀ i, B (Fin.castAdd 4 i) = Y i) (a b c d : Fin (k + 4) → ℝ) :
    br4 (proj B a) (proj B b) (proj B c) (proj B d) = (B.det)⁻¹ * bracketFour Y a b c d := by
  rw [bracketFour_eq_br4 Y B hB.ne' hY, ← mul_assoc, inv_mul_cancel₀ hB.ne', one_mul]

/-- **(11.1) on the tree's amplituhedron**: with `C` in the interior, the dual twistors `W_a` of the projected data have
`⟨W_i W_{i+1} W_j W_{j+1}⟩ > 0` at every interior `1 ≤ i`, `i + 1 < j`, `j + 1 ≤ n − 2`. -/
theorem amplituhedron_W_pos {K : ℕ} (hk : k ≤ K) {Z : Matrix (Fin (K + 4)) (Fin (k + 4)) ℝ} (hZ : PosData Z)
    {C : Matrix (Fin k) (Fin (K + 4)) ℝ} (hC : PosMinors C) {B : Matrix (Fin (k + 4)) (Fin (k + 4)) ℝ} (hB : 0 < B.det)
    (hY : ∀ i, B (Fin.castAdd 4 i) = (C * Z) i) {i j : ℕ} (hi : 1 ≤ i) (hij : i + 1 < j) (hj : j + 2 ≤ K + 3) :
    0 < br4 (twistW (fun a => proj B (rowN Z a)) (K + 4) i) (twistW (fun a => proj B (rowN Z a)) (K + 4) (i + 1))
      (twistW (fun a => proj B (rowN Z a)) (K + 4) j) (twistW (fun a => proj B (rowN Z a)) (K + 4) (j + 1)) := by
  rw [twistW_bracket _ hi hij (by omega), br4_proj _ hB hY, br4_proj _ hB hY, br4_proj _ hB hY]
  have hinv : 0 < (B.det)⁻¹ := inv_pos.2 hB
  have pos : ∀ p, p + 3 ≤ K + 3 → ∀ q, p + 1 < q → q + 1 ≤ K + 3 →
      0 < bracketFour (C * Z) (rowN Z p) (rowN Z (p + 1)) (rowN Z q) (rowN Z (q + 1)) := by
    intro p hp q hpq hq
    rw [rowN_val Z ⟨p, by omega⟩ rfl, rowN_val Z ⟨p + 1, by omega⟩ rfl, rowN_val Z ⟨q, by omega⟩ rfl,
      rowN_val Z ⟨q + 1, by omega⟩ rfl]
    exact bracket_four_pos hC hZ (by omega) rfl rfl (by simpa using hpq)
  have h1 := pos (i - 1) (by omega) (i + 1) (by omega) (by omega)
  have h2 := pos (j - 1) (by omega) (j + 1) (by omega) (by omega)
  have h3 := pos i (by omega) j hij (by omega)
  rw [show i - 1 + 1 = i by omega] at h1
  rw [show j - 1 + 1 = j by omega] at h2
  rw [show i + 1 + 1 = i + 2 by omega] at h1
  rw [show j + 1 + 1 = j + 2 by omega] at h2
  positivity

/-- **The reduction of the paper's claim to (11.2) on the tree**, `n = K + 4 ≥ 5`: the first sequence of the dual twistors, `⟨W_{n−1} W₀ W₁ W_{i+2}⟩`, has as many sign
flips as `⟨Y Z₀ Z_{i+1} Z_{i+2} Z_{i+3}⟩`, `i = 0, …, n − 4`, when `⟨Y Z_{n−2} Z_{n−1} Z₀ Z₁⟩` and `⟨Y Z_{n−1} Z₀ Z₁ Z₂⟩` are not zero. -/
theorem amplituhedron_W_flips {K : ℕ} (hK : 1 ≤ K) {Z : Matrix (Fin (K + 4)) (Fin (k + 4)) ℝ} {C : Matrix (Fin k) (Fin (K + 4)) ℝ}
    {B : Matrix (Fin (k + 4)) (Fin (k + 4)) ℝ} (hB : 0 < B.det) (hY : ∀ i, B (Fin.castAdd 4 i) = (C * Z) i)
    (h1 : bracketFour (C * Z) (rowN Z (K + 2)) (rowN Z (K + 3)) (rowN Z 0) (rowN Z 1) ≠ 0)
    (h2 : bracketFour (C * Z) (rowN Z (K + 3)) (rowN Z 0) (rowN Z 1) (rowN Z 2) ≠ 0) :
    nflips (fun i => br4 (twistW (fun a => proj B (rowN Z a)) (K + 4) (K + 3)) (twistW (fun a => proj B (rowN Z a)) (K + 4) 0)
        (twistW (fun a => proj B (rowN Z a)) (K + 4) 1) (twistW (fun a => proj B (rowN Z a)) (K + 4) (i + 2))) K =
      nflips (fun i => bracketFour (C * Z) (rowN Z 0) (rowN Z (i + 1)) (rowN Z (i + 2)) (rowN Z (i + 3))) K := by
  have hinv : (B.det)⁻¹ ≠ 0 := inv_ne_zero hB.ne'
  have hκ : br4 (proj B (rowN Z (K + 4 - 2))) (proj B (rowN Z (K + 4 - 1))) (proj B (rowN Z 0)) (proj B (rowN Z 1)) *
      br4 (proj B (rowN Z (K + 4 - 1))) (proj B (rowN Z 0)) (proj B (rowN Z 1)) (proj B (rowN Z 2)) ≠ 0 := by
    rw [br4_proj _ hB hY, br4_proj _ hB hY, show K + 4 - 2 = K + 2 by omega, show K + 4 - 1 = K + 3 by omega]
    exact mul_ne_zero (mul_ne_zero hinv h1) (mul_ne_zero hinv h2)
  have h := twistW_flips (fun a => proj B (rowN Z a)) (n := K + 4) (by omega) hκ
  rw [show K + 4 - 1 = K + 3 by omega, show K + 4 - 4 = K by omega] at h
  rw [h, nflips_congr (b := fun i => (B.det)⁻¹ *
      bracketFour (C * Z) (rowN Z 0) (rowN Z (i + 1)) (rowN Z (i + 2)) (rowN Z (i + 3))) fun i _ => br4_proj _ hB hY _ _ _ _]
  exact nflips_mul_const _ K hinv

/-! ## 3. The statement (11.2) -/

/-- **(11.2) on the tree's amplituhedron**: at every point `Y = C · Z`, the sequence `⟨Y Z₀ Z_{j+1} Z_{j+2} Z_{j+3}⟩`, `j = 0, …, n − 4`, has exactly
`k` sign flips wherever no term is zero (arXiv:1704.05069, (11.2): `{⟨1(234)⟩, ⟨1(345)⟩, ⋯, ⟨1(n−2 n−1 n)⟩}` has `k` sign flips). Stated, not
proved: see the module docstring for the step of the paper's (11.3) that does not close. -/
def ConsecutiveFlips : Prop :=
  ∀ (k K : ℕ) (Z : Matrix (Fin (K + 4)) (Fin (k + 4)) ℝ) (C : Matrix (Fin k) (Fin (K + 4)) ℝ), k ≤ K → PosData Z → TNN C → FullRank C →
    (∀ j ≤ K, bracketFour (C * Z) (rowN Z 0) (rowN Z (j + 1)) (rowN Z (j + 2)) (rowN Z (j + 3)) ≠ 0) →
    nflips (fun j => bracketFour (C * Z) (rowN Z 0) (rowN Z (j + 1)) (rowN Z (j + 2)) (rowN Z (j + 3))) K = k

/-- **The paper's claim, from (11.2)**: at every point of the tree's amplituhedron, the first sequence of the dual twistors of the projected data has
exactly `k` sign flips. -/
theorem amplituhedron_W_flips_k (H : ConsecutiveFlips) {K : ℕ} (hK : 1 ≤ K) (hk : k ≤ K) {Z : Matrix (Fin (K + 4)) (Fin (k + 4)) ℝ} (hZ : PosData Z)
    {C : Matrix (Fin k) (Fin (K + 4)) ℝ} (hC : TNN C) (hr : FullRank C) {B : Matrix (Fin (k + 4)) (Fin (k + 4)) ℝ} (hB : 0 < B.det)
    (hY : ∀ i, B (Fin.castAdd 4 i) = (C * Z) i)
    (h1 : bracketFour (C * Z) (rowN Z (K + 2)) (rowN Z (K + 3)) (rowN Z 0) (rowN Z 1) ≠ 0)
    (h2 : bracketFour (C * Z) (rowN Z (K + 3)) (rowN Z 0) (rowN Z 1) (rowN Z 2) ≠ 0)
    (hnz : ∀ j ≤ K, bracketFour (C * Z) (rowN Z 0) (rowN Z (j + 1)) (rowN Z (j + 2)) (rowN Z (j + 3)) ≠ 0) :
    nflips (fun i => br4 (twistW (fun a => proj B (rowN Z a)) (K + 4) (K + 3)) (twistW (fun a => proj B (rowN Z a)) (K + 4) 0)
        (twistW (fun a => proj B (rowN Z a)) (K + 4) 1) (twistW (fun a => proj B (rowN Z a)) (K + 4) (i + 2))) K = k := by
  rw [amplituhedron_W_flips hK hB hY h1 h2]
  exact H k K Z C hk hZ hC hr hnz

/-- A sequence positive up to `K` has no flips. -/
theorem nflips_of_pos {a : ℕ → ℝ} {K : ℕ} (h : ∀ j ≤ K, 0 < a j) : nflips a K = 0 := by
  unfold nflips
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro i hi
  have hi' := Finset.mem_range.1 hi
  exact not_lt.2 (mul_pos (h i (by omega)) (h (i + 1) (by omega))).le

/-- **(11.2) at `k = 0`**: with no `Y` every bracket of positive data is positive, so there are no flips. -/
theorem consecutiveFlips_zero {K : ℕ} (Z : Matrix (Fin (K + 4)) (Fin (0 + 4)) ℝ) (C : Matrix (Fin 0) (Fin (K + 4)) ℝ) (hZ : PosData Z) :
    nflips (fun j => bracketFour (C * Z) (rowN Z 0) (rowN Z (j + 1)) (rowN Z (j + 2)) (rowN Z (j + 3))) K = 0 := by
  refine nflips_of_pos fun j hj => ?_
  rw [bracketFour_zero, rowN_val Z ⟨0, by omega⟩ rfl, rowN_val Z ⟨j + 1, by omega⟩ rfl, rowN_val Z ⟨j + 2, by omega⟩ rfl,
    rowN_val Z ⟨j + 3, by omega⟩ rfl]
  have hg : StrictMono ![(⟨0, by omega⟩ : Fin (K + 4)), ⟨j + 1, by omega⟩, ⟨j + 2, by omega⟩, ⟨j + 3, by omega⟩] := by
    intro x y hxy
    fin_cases x <;> fin_cases y <;> simp [Fin.lt_def] at hxy ⊢
  have h := hZ _ hg
  have e : Matrix.of ![Z ⟨0, by omega⟩, Z ⟨j + 1, by omega⟩, Z ⟨j + 2, by omega⟩, Z ⟨j + 3, by omega⟩] =
      Z.submatrix ![(⟨0, by omega⟩ : Fin (K + 4)), ⟨j + 1, by omega⟩, ⟨j + 2, by omega⟩, ⟨j + 3, by omega⟩] id := by
    ext x y
    fin_cases x <;> rfl
  unfold br4
  rw [e]
  exact h

end RH.AmplituhedronParity

end
