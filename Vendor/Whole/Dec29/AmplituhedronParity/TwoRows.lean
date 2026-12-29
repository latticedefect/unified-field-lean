import Vendor.Whole.Dec29.AmplituhedronParity.ParityW

/-!
# The shifted rows of §5, and the step of (11.3) that does not close

Arkani-Hamed, Thomas and Trnka, arXiv:1704.05069, (5.7)-(5.10), p. 14: two sequences drawn one above the other, `⟨1i⟩` over `⟨2i⟩`. By Plücker,
`⟨1i⟩⟨2 i+1⟩ − ⟨1 i+1⟩⟨2i⟩ = ⟨i i+1⟩⟨12⟩ > 0`, so of the 16 sign patterns of a `2 × 2` block the 4 with `⟨1i⟩⟨2 i+1⟩ < 0 < ⟨1 i+1⟩⟨2i⟩` cannot occur:
"the first row can only flip when it has the same parity as the second, while the second can flip only when it has the opposite parity to the first",
so the numbers of flips agree up to the ends. §11, (11.3), p. 34, uses "exactly the same" argument to compare the rows `⟨1 r+1 r+2 j⟩` and `⟨1 r+2 r+3 j⟩`.

**What is proved.**
* `block_step`: the `2 × 2` block. For nonzero `a, b, c, d` with `ad − bc ≥ 0`: `[ab < 0] + [bd > 0] = [cd < 0] + [ac > 0]`.
* **`two_rows`**, the paper's (5.7)-(5.10) for any two real sequences: if every block has `x_j y_{j+1} − x_{j+1} y_j ≥ 0` and no term is zero, then
  `flips x + [x_K y_K > 0] = flips y + [x_0 y_0 > 0]`: the top row has one more flip exactly when the rows start alike and end opposite, one fewer
  exactly when they start opposite and end alike. `two_rows_eq`: equal flips when the ends agree.
* **`shifted_rows_two`**: on the tree's `m = 2` amplituhedron the rows `⟨Y Z₀ Z_j⟩` and `⟨Y Z₁ Z_j⟩`, `j = 2, …, n − 1`, satisfy `two_rows`: the
  coefficient is `⟨Y Z₀ Z₁⟩⟨Y Z_j Z_{j+1}⟩ ≥ 0`, by the tree's `bracketTwo_plucker` and `bracket_two_nonneg`.
* `row_plucker`, `rows_plucker`: the coefficient of (11.3)'s comparison. For the rows `x_j = ⟨p q r j⟩`, `y_j = ⟨p r s j⟩` (paper: `p = 1`, `q, r, s =
  r+1, r+2, r+3`), `x_j y_{j'} − x_{j'} y_j = ⟨p q r s⟩ ⟨p r j j'⟩`, over any commutative ring and through `Y` on the tree's amplituhedron.
* **`row_coefficient_changes_sign`**: at an explicit point of the tree's amplituhedron (`k = 1`, eight particles on the moment curve in `ℝ⁵`,
  `Y = Z₁ + Z₆`) the factor `⟨Y Z₀ Z₂ Z_j Z_{j+1}⟩` of that coefficient (rows `r = 1, 2` of (11.3)) is `8640` at `j = 4` and `−14400` at `j = 5`.

**What it says.** The `m = 2` argument of §5 is a theorem (`two_rows`), and on the tree it applies to the rows of §5 because the coefficient there is
a product of two boundary brackets. In (11.3) the coefficient is `⟨1 r+1 r+2 r+3⟩ ⟨1 r+2 j j+1⟩`, and the second factor is not a boundary bracket: it
changes sign along the row at a point of the amplituhedron. So the blocks of (11.3) are not restricted as the paper says, and the step "the number of
sign flips of the `i`'th and `(i + 1)`'st rows must be the same" is not proved by that argument. The statement (11.2) is kept as
`ParityW.ConsecutiveFlips`.

**Triviality check.** `two_rows` has a hypothesis on every block and a conclusion on whole rows; it is not the same expression twice. Its hypotheses
are met on the tree (`shifted_rows_two`). `row_coefficient_changes_sign` is a computation of two `5 × 5` determinants at one point; it is the fact
that matters for the paper's step, not a property of all points.
-/

set_option autoImplicit false

noncomputable section

namespace RH.AmplituhedronParity

open Matrix RH.PositiveGeometry RH.GrassmannJoin RH.ArkaniHamedJoin

variable {k : ℕ}

/-! ## 1. The two rows -/

/-- **The `2 × 2` block** (5.9)-(5.10): with `a = x_j`, `b = x_{j+1}`, `c = y_j`, `d = y_{j+1}` and `ad − bc ≥ 0`, a flip of the top row alone happens
exactly when the rows go from alike to opposite, a flip of the bottom row alone exactly when they go from opposite to alike. -/
theorem block_step (a b c d : ℝ) (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (hd : d ≠ 0) (h : 0 ≤ a * d - b * c) :
    (if a * b < 0 then 1 else 0 : ℕ) + (if 0 < b * d then 1 else 0) = (if c * d < 0 then 1 else 0) + (if 0 < a * c then 1 else 0) := by
  rcases ha.lt_or_gt with ha | ha <;> rcases hb.lt_or_gt with hb | hb <;> rcases hc.lt_or_gt with hc | hc <;>
    rcases hd.lt_or_gt with hd | hd <;>
    first
    | (simp [mul_neg_iff, mul_pos_iff, ha, hb, hc, hd, not_lt.2 ha.le, not_lt.2 hb.le, not_lt.2 hc.le, not_lt.2 hd.le]; done)
    | (exfalso; nlinarith)

/-- **The shifted rows** (arXiv:1704.05069, (5.7)-(5.10)): two sequences with no zero term and `x_j y_{j+1} − x_{j+1} y_j ≥ 0` at every block have
`flips x + [x_K y_K > 0] = flips y + [x_0 y_0 > 0]`. -/
theorem two_rows (x y : ℕ → ℝ) : ∀ K : ℕ, (∀ j ≤ K, x j ≠ 0) → (∀ j ≤ K, y j ≠ 0) →
    (∀ j < K, 0 ≤ x j * y (j + 1) - x (j + 1) * y j) →
    nflips x K + (if 0 < x K * y K then 1 else 0) = nflips y K + (if 0 < x 0 * y 0 then 1 else 0)
  | 0, _, _, _ => by simp [nflips_zero]
  | K + 1, hx, hy, hP => by
    have ih := two_rows x y K (fun j hj => hx j (by omega)) (fun j hj => hy j (by omega)) (fun j hj => hP j (by omega))
    have hs := block_step (x K) (x (K + 1)) (y K) (y (K + 1)) (hx K (by omega)) (hx (K + 1) le_rfl) (hy K (by omega))
      (hy (K + 1) le_rfl) (hP K (by omega))
    rw [nflips_succ, nflips_succ]
    omega

/-- **Equal flips** when the two rows agree in sign at both ends, or disagree at both. -/
theorem two_rows_eq (x y : ℕ → ℝ) (K : ℕ) (hx : ∀ j ≤ K, x j ≠ 0) (hy : ∀ j ≤ K, y j ≠ 0)
    (hP : ∀ j < K, 0 ≤ x j * y (j + 1) - x (j + 1) * y j) (hends : 0 < x 0 * y 0 ↔ 0 < x K * y K) : nflips x K = nflips y K := by
  have h := two_rows x y K hx hy hP
  by_cases h0 : 0 < x 0 * y 0
  · rw [if_pos h0, if_pos (hends.1 h0)] at h
    omega
  · rw [if_neg h0, if_neg (fun h' => h0 (hends.2 h'))] at h
    omega

/-- **The rows of §5 on the tree's `m = 2` amplituhedron**: `⟨Y Z₀ Z_j⟩` over `⟨Y Z₁ Z_j⟩`, `j = 2, …, n − 1`. The block coefficient is
`⟨Y Z₀ Z₁⟩ ⟨Y Z_j Z_{j+1}⟩ ≥ 0`, so `two_rows` applies. -/
theorem shifted_rows_two {K : ℕ} {Z : Matrix (Fin (K + 3)) (Fin (k + 2)) ℝ} (hZ : PosData Z) {C : Matrix (Fin k) (Fin (K + 3)) ℝ}
    (hC : TNN C) (h01 : bracketTwo (C * Z) (rowN Z 0) (rowN Z 1) ≠ 0)
    (hx : ∀ j ≤ K, bracketTwo (C * Z) (rowN Z 0) (rowN Z (j + 2)) ≠ 0)
    (hy : ∀ j ≤ K, bracketTwo (C * Z) (rowN Z 1) (rowN Z (j + 2)) ≠ 0) :
    nflips (fun j => bracketTwo (C * Z) (rowN Z 0) (rowN Z (j + 2))) K +
        (if 0 < bracketTwo (C * Z) (rowN Z 0) (rowN Z (K + 2)) * bracketTwo (C * Z) (rowN Z 1) (rowN Z (K + 2)) then 1 else 0) =
      nflips (fun j => bracketTwo (C * Z) (rowN Z 1) (rowN Z (j + 2))) K +
        (if 0 < bracketTwo (C * Z) (rowN Z 0) (rowN Z 2) * bracketTwo (C * Z) (rowN Z 1) (rowN Z 2) then 1 else 0) := by
  refine two_rows _ _ K hx hy fun j hj => ?_
  have hp := bracketTwo_plucker (C * Z) h01 (rowN Z (j + 2)) (rowN Z (j + 3))
  rw [bracketTwo_swap (C * Z) (rowN Z (j + 2)) (rowN Z 1), bracketTwo_swap (C * Z) (rowN Z (j + 3)) (rowN Z 1)] at hp
  have h1 : 0 ≤ bracketTwo (C * Z) (rowN Z 0) (rowN Z 1) := by
    rw [rowN_val Z ⟨0, by omega⟩ rfl, rowN_val Z ⟨1, by omega⟩ rfl]
    exact bracket_two_nonneg hC hZ rfl
  have h2 : 0 ≤ bracketTwo (C * Z) (rowN Z (j + 2)) (rowN Z (j + 3)) := by
    rw [rowN_val Z ⟨j + 2, by omega⟩ rfl, rowN_val Z ⟨j + 3, by omega⟩ rfl]
    exact bracket_two_nonneg hC hZ rfl
  have h3 := mul_nonneg h1 h2
  show 0 ≤ bracketTwo (C * Z) (rowN Z 0) (rowN Z (j + 2)) * bracketTwo (C * Z) (rowN Z 1) (rowN Z (j + 1 + 2)) -
    bracketTwo (C * Z) (rowN Z 0) (rowN Z (j + 1 + 2)) * bracketTwo (C * Z) (rowN Z 1) (rowN Z (j + 2))
  rw [show j + 1 + 2 = j + 3 by omega]
  linarith

/-! ## 2. The coefficient of (11.3) -/

/-- **The coefficient of the rows of (11.3)**, over any commutative ring: for `x_j = ⟨p q r u⟩`, `y_j = ⟨p r s u⟩` and the next place `v`,
`x_j y_{j'} − x_{j'} y_j = ⟨p q r s⟩ ⟨p r u v⟩`. -/
theorem row_plucker {R : Type*} [CommRing R] (p q r s u v : Fin 4 → R) :
    br4 p q r u * br4 p r s v - br4 p q r v * br4 p r s u = br4 p q r s * br4 p r u v := by
  rw [br4_expand, br4_expand, br4_expand, br4_expand, br4_expand, br4_expand]
  ring

/-- **The same through `Y`**, at every point of the tree's amplituhedron: `⟨Y p q r u⟩⟨Y p r s v⟩ − ⟨Y p q r v⟩⟨Y p r s u⟩ = ⟨Y p q r s⟩⟨Y p r u v⟩`. -/
theorem rows_plucker {K : ℕ} (hk : k ≤ K) {Z : Matrix (Fin (K + 4)) (Fin (k + 4)) ℝ} (hZ : PosData Z)
    {C : Matrix (Fin k) (Fin (K + 4)) ℝ} (hC : TNN C) (hr : FullRank C) (p q r s u v : Fin (k + 4) → ℝ) :
    bracketFour (C * Z) p q r u * bracketFour (C * Z) p r s v - bracketFour (C * Z) p q r v * bracketFour (C * Z) p r s u =
      bracketFour (C * Z) p q r s * bracketFour (C * Z) p r u v := by
  obtain ⟨B, hB, hY⟩ := exists_frame hk hZ hC hr
  simp only [bracketFour_eq_br4 (C * Z) B hB.ne' hY]
  linear_combination (B.det * B.det) * row_plucker (proj B p) (proj B q) (proj B r) (proj B s) (proj B u) (proj B v)

/-- The data of the explicit point: the moment curve, eight particles in `ℝ⁵`. -/
def exZ8 : Matrix (Fin (4 + 4)) (Fin (1 + 4)) ℝ := momentCurve (4 + 4) (1 + 4)

/-- The point `Y = Z₁ + Z₆`, `k = 1`. -/
def exC8 : Matrix (Fin 1) (Fin (4 + 4)) ℝ := !![0, 1, 0, 0, 0, 0, 1, 0]

theorem exC8_tnn : TNN exC8 := by
  intro g _
  unfold minor
  rw [Matrix.det_fin_one]
  simp only [submatrix_apply, id_eq]
  generalize g 0 = a
  fin_cases a <;> simp [exC8]

theorem exC8_fullRank : FullRank exC8 :=
  ⟨fun _ => 1, Subsingleton.strictMono _, by unfold minor; rw [Matrix.det_fin_one]; simp [exC8]⟩

theorem exY8 : exC8 * exZ8 = !![2, 7, 37, 217, 1297] := by
  ext i j
  fin_cases i
  fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_succ, exC8, exZ8, momentCurve] <;> norm_num

theorem rowN_exZ8 (j : ℕ) (hj : j < 4 + 4) : rowN exZ8 j = ![1, (j : ℝ), (j : ℝ) ^ 2, (j : ℝ) ^ 3, (j : ℝ) ^ 4] := by
  rw [rowN_val exZ8 ⟨j, hj⟩ rfl]
  funext I
  fin_cases I <;> simp [exZ8, momentCurve]

/-- One row `Y`: the bracket is a `5 × 5` determinant. -/
theorem bracketFour_one (Y : Matrix (Fin 1) (Fin (1 + 4)) ℝ) (a b c d : Fin (1 + 4) → ℝ) :
    bracketFour Y a b c d = (Matrix.of ![Y 0, a, b, c, d]).det := by
  unfold bracketFour
  congr 1
  ext i j
  fin_cases i <;> rfl

/-- **The coefficient of (11.3) changes sign along a row** at a point of the tree's amplituhedron: eight particles on the moment curve, `k = 1`,
`Y = Z₁ + Z₆`. Comparing the rows `r = 1, 2` of (11.3) (here `⟨Y 0 1 2 j⟩` and `⟨Y 0 2 3 j⟩`) the coefficient is `⟨Y 0 1 2 3⟩ ⟨Y 0 2 j j+1⟩`
(`rows_plucker`), and `⟨Y 0 2 4 5⟩ = 8640 > 0` while `⟨Y 0 2 5 6⟩ = −14400 < 0`. -/
theorem row_coefficient_changes_sign :
    PosData exZ8 ∧ TNN exC8 ∧ FullRank exC8 ∧
      bracketFour (exC8 * exZ8) (rowN exZ8 0) (rowN exZ8 2) (rowN exZ8 4) (rowN exZ8 5) = 8640 ∧
      bracketFour (exC8 * exZ8) (rowN exZ8 0) (rowN exZ8 2) (rowN exZ8 5) (rowN exZ8 6) = -14400 := by
  refine ⟨posData_moment _ _, exC8_tnn, exC8_fullRank, ?_, ?_⟩
  · rw [bracketFour_one, exY8, rowN_exZ8 0 (by norm_num), rowN_exZ8 2 (by norm_num), rowN_exZ8 4 (by norm_num),
      rowN_exZ8 5 (by norm_num)]
    simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ, Fin.succAbove]
    norm_num
  · rw [bracketFour_one, exY8, rowN_exZ8 0 (by norm_num), rowN_exZ8 2 (by norm_num), rowN_exZ8 5 (by norm_num),
      rowN_exZ8 6 (by norm_num)]
    simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ, Fin.succAbove]
    norm_num

end RH.AmplituhedronParity

end
