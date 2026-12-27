import Vendor.Whole.Dec27.SyntheticRR.BlockCanonical

/-!
# The `m = 4` canonical form on the blocks (2026-12-27)

Tom, 2026-12-27: "do the m = 4 canonical form on the blocks too then commit and push".

At `k = 1`, `m = 4` the amplituhedron of `n` points is the cyclic polytope `C(n, 4)` in `ℙ⁴`. On a block the points are the
moment curve `Z_j = (1, t_j, t_j², t_j³, t_j⁴)` through the ordinates of a piece, and `Y = Σ_j w_j Z_j` is the window's moment
vector. The tree had no `m = 4` canonical form (`RH.PositiveGeometry`, "Not here"); it is defined here as the BCFW sum
`Σ_{i, j} [0, i, i+1, j, j+1]` of simplex forms `⟨abcde⟩⁴/(⟨Y abcd⟩⟨Y bcde⟩⟨Y cdea⟩⟨Y deab⟩⟨Y eabc⟩)` (`canonical4`).

* **Brackets on the curve.** `⟨Z_a Z_b Z_c Z_d Z_e⟩` is the Vandermonde `V₅` (`br5_mz4`); the bracket is linear in its first row
  (`br5_sum`), so at the moment vector `⟨Y Z_a Z_b Z_c Z_d⟩ = Σ_l w_l V₅(t_l, t_a, t_b, t_c, t_d) = V₄(t_a, …, t_d) Σ_l w_l ∏ (t_x − t_l)`
  (`br5_moment`, `V5_factor`): a facet bracket is the moment of the quartic vanishing at its four zeros.
* **Every facet of the cyclic polytope is positive on a block** (Gale's evenness). For `{i, i+1, j, j+1}` the quartic
  `(t − t_i)(t − t_{i+1})(t − t_j)(t − t_{j+1})` is `≥ 0` at every zero, no zero lying inside either pair (`facet_pos`); for the facets
  through the closing pair `{N, 0}` the same holds with the orientation of the cyclic order (`wrap_facet_pos`). With five or more
  zeros and positive weights every facet bracket is `> 0`: **the window's moment point lies strictly inside the cyclic polytope of
  its zeros** (`block_facet_pos`, `block_wrap_facet_pos`). These are the `m = 4` analogues of `BlockCanonical.edge_pos` and
  `close_pos`; the facets are the physical poles of the `m = 4` canonical form (that its spurious poles cancel is not proved here).
* **Five zeros.** The canonical form is `1/(w₀ w₁ w₂ w₃ w₄ V₅(t₀, …, t₄))` at the moment point (`canonical4_five`), positive
  (`block_canonical4_five_pos`).

**Not proved here: positivity for six or more zeros.** The BCFW terms take both signs at moment points, so positivity needs a
triangulation of the dual polytope, as `BlockCanonical.fan_eq_dual` was for `m = 2`. Computed (Sage, not Lean): the sum over the
pulling triangulation of the dual from the facet `{0, 1, 2, 3}` equals the BCFW sum at `n = 6, 7` (`6`, `17`, `34` simplices at
`n = 6, 7, 8`), every term positive at an interior point.
-/

open RH.Thesis RH.FieldWeilLevels.Formula RH.FieldWeilLevels.ExplicitFormulaWindows
open OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.SAC
open RH.SyntheticRR.BlockAmplituhedron

namespace RH.SyntheticRR.BlockCanonicalFour

attribute [-instance] Classical.decEq Classical.propDecidable

/-! ## Brackets in `ℝ⁵` -/

/-- The point `(1, t, t², t³, t⁴)` of the rational normal curve of degree `4`. -/
def mz4 (t : ℝ) : Fin 5 → ℝ := ![1, t, t ^ 2, t ^ 3, t ^ 4]

/-- The bracket `⟨u v w x y⟩` of five vectors of `ℝ⁵`. -/
noncomputable def br5 (u v w x y : Fin 5 → ℝ) : ℝ := (Matrix.of ![u, v, w, x, y]).det

/-- The Vandermonde of four nodes. -/
def V4 (a b c d : ℝ) : ℝ := (b - a) * (c - a) * (d - a) * (c - b) * (d - b) * (d - c)

/-- The Vandermonde of five nodes. -/
def V5 (a b c d e : ℝ) : ℝ := V4 a b c d * (e - a) * (e - b) * (e - c) * (e - d)

theorem br5_mz4 (a b c d e : ℝ) : br5 (mz4 a) (mz4 b) (mz4 c) (mz4 d) (mz4 e) = V5 a b c d e := by
  have h : Matrix.of ![mz4 a, mz4 b, mz4 c, mz4 d, mz4 e] = Matrix.vandermonde ![a, b, c, d, e] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [mz4, Matrix.vandermonde_apply]
  unfold br5
  rw [h, Matrix.det_vandermonde]
  simp [Fin.prod_univ_succ, Fin.prod_Ioi_zero, Fin.prod_Ioi_succ, V5, V4]
  ring

/-- `V₅(t, a, b, c, d) = V₄(a, b, c, d) (a − t)(b − t)(c − t)(d − t)`. -/
theorem V5_factor (t a b c d : ℝ) : V5 t a b c d = V4 a b c d * ((a - t) * (b - t) * (c - t) * (d - t)) := by
  unfold V5 V4; ring

theorem V4_pos {a b c d : ℝ} (hab : a < b) (hbc : b < c) (hcd : c < d) : 0 < V4 a b c d := by
  unfold V4
  have := sub_pos.2 hab; have := sub_pos.2 hbc; have := sub_pos.2 hcd
  have : 0 < c - a := by linarith
  have : 0 < d - a := by linarith
  have : 0 < d - b := by linarith
  positivity

theorem V5_pos {a b c d e : ℝ} (hab : a < b) (hbc : b < c) (hcd : c < d) (hde : d < e) : 0 < V5 a b c d e := by
  unfold V5
  have h4 := V4_pos hab hbc hcd
  have : 0 < e - a := by linarith
  have : 0 < e - b := by linarith
  have : 0 < e - c := by linarith
  have : 0 < e - d := by linarith
  positivity

/-- **The bracket is linear in its first row.** -/
theorem br5_sum (s : Finset ℕ) (w : ℕ → ℝ) (u : ℕ → Fin 5 → ℝ) (v x y z : Fin 5 → ℝ) :
    br5 (∑ l ∈ s, w l • u l) v x y z = ∑ l ∈ s, w l * br5 (u l) v x y z := by
  have hupd : ∀ r : Fin 5 → ℝ, Matrix.of ![r, v, x, y, z] = (Matrix.of ![0, v, x, y, z]).updateRow 0 r := by
    intro r; ext i j; fin_cases i <;> rfl
  unfold br5
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty, Finset.sum_empty]
    exact Matrix.det_eq_zero_of_row_eq_zero 0 fun j => by simp
  | insert l s hl ih =>
    rw [Finset.sum_insert hl, Finset.sum_insert hl, hupd, Matrix.det_updateRow_add, Matrix.det_updateRow_smul,
      ← hupd, ← hupd, ih]

/-! ## The moment point of a piece -/

/-- The moment vector `Σ_l w_l Z_l` over `0, …, N`. -/
noncomputable def momentVec4 (t w : ℕ → ℝ) (N : ℕ) : Fin 5 → ℝ := ∑ l ∈ Finset.range (N + 1), w l • mz4 (t l)

/-- **A facet bracket at the moment point is the moment of the quartic vanishing at its four nodes.** -/
theorem br5_moment (t w : ℕ → ℝ) (N : ℕ) (a b c d : ℝ) :
    br5 (momentVec4 t w N) (mz4 a) (mz4 b) (mz4 c) (mz4 d) =
      V4 a b c d * ∑ l ∈ Finset.range (N + 1), w l * ((a - t l) * (b - t l) * (c - t l) * (d - t l)) := by
  unfold momentVec4
  rw [br5_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [br5_mz4, V5_factor]
  ring

/-- Increasing nodes on `0, …, N`. -/
def Increasing (t : ℕ → ℝ) (N : ℕ) : Prop := ∀ i j, i < j → j ≤ N → t i < t j

/-- **Gale's evenness on a block**: for `i + 1 < j`, `j + 1 ≤ N`, the quartic `(t − t_i)(t − t_{i+1})(t − t_j)(t − t_{j+1})` is
`≥ 0` at every node, and the facet bracket `⟨Y Z_i Z_{i+1} Z_j Z_{j+1}⟩` is `> 0` once some node off the four has positive weight. -/
theorem facet_pos {t w : ℕ → ℝ} {N : ℕ} (ht : Increasing t N) (hw : ∀ l, l ≤ N → 0 ≤ w l) {i j : ℕ}
    (hij : i + 1 < j) (hj : j + 1 ≤ N) {l₀ : ℕ} (hl₀ : l₀ ≤ N) (hl₀i : l₀ ≠ i ∧ l₀ ≠ i + 1 ∧ l₀ ≠ j ∧ l₀ ≠ j + 1)
    (hw₀ : 0 < w l₀) :
    0 < br5 (momentVec4 t w N) (mz4 (t i)) (mz4 (t (i + 1))) (mz4 (t j)) (mz4 (t (j + 1))) := by
  rw [br5_moment]
  have hV := V4_pos (ht i (i + 1) (by omega) (by omega)) (ht (i + 1) j hij (by omega)) (ht j (j + 1) (by omega) hj)
  refine mul_pos hV ?_
  have hq : ∀ l, l ≤ N → l ≠ i ∧ l ≠ i + 1 ∧ l ≠ j ∧ l ≠ j + 1 →
      0 < (t i - t l) * (t (i + 1) - t l) * (t j - t l) * (t (j + 1) - t l) := by
    intro l hl hne
    rcases Nat.lt_or_ge l i with h1 | h1
    · have a1 := ht l i h1 (by omega); have a2 := ht l (i + 1) (by omega) (by omega)
      have a3 := ht l j (by omega) (by omega); have a4 := ht l (j + 1) (by omega) hj
      have := sub_pos.2 a1; have := sub_pos.2 a2; have := sub_pos.2 a3; have := sub_pos.2 a4
      positivity
    rcases Nat.lt_or_ge l j with h2 | h2
    · have h1' : i + 1 < l := by omega
      have a1 := ht i l (by omega) hl; have a2 := ht (i + 1) l h1' hl
      have a3 := ht l j h2 (by omega); have a4 := ht l (j + 1) (by omega) hj
      have e1 : 0 < t l - t i := sub_pos.2 a1
      have e2 : 0 < t l - t (i + 1) := sub_pos.2 a2
      have e3 : 0 < t j - t l := sub_pos.2 a3
      have e4 : 0 < t (j + 1) - t l := sub_pos.2 a4
      have : (t i - t l) * (t (i + 1) - t l) * (t j - t l) * (t (j + 1) - t l) =
          (t l - t i) * (t l - t (i + 1)) * (t j - t l) * (t (j + 1) - t l) := by ring
      rw [this]; positivity
    · have h2' : j + 1 < l := by omega
      have a1 := ht i l (by omega) hl; have a2 := ht (i + 1) l (by omega) hl
      have a3 := ht j l (by omega) hl; have a4 := ht (j + 1) l h2' hl
      have e1 : 0 < t l - t i := sub_pos.2 a1
      have e2 : 0 < t l - t (i + 1) := sub_pos.2 a2
      have e3 : 0 < t l - t j := sub_pos.2 a3
      have e4 : 0 < t l - t (j + 1) := sub_pos.2 a4
      have : (t i - t l) * (t (i + 1) - t l) * (t j - t l) * (t (j + 1) - t l) =
          (t l - t i) * (t l - t (i + 1)) * (t l - t j) * (t l - t (j + 1)) := by ring
      rw [this]; positivity
  have hterm : ∀ l ∈ Finset.range (N + 1), 0 ≤ w l * ((t i - t l) * (t (i + 1) - t l) * (t j - t l) * (t (j + 1) - t l)) := by
    intro l hl
    have hl' : l ≤ N := by have := Finset.mem_range.mp hl; omega
    refine mul_nonneg (hw l hl') ?_
    by_cases hne : l ≠ i ∧ l ≠ i + 1 ∧ l ≠ j ∧ l ≠ j + 1
    · exact (hq l hl' hne).le
    · have : l = i ∨ l = i + 1 ∨ l = j ∨ l = j + 1 := by tauto
      rcases this with rfl | rfl | rfl | rfl <;> simp
  exact Finset.sum_pos' hterm ⟨l₀, Finset.mem_range.mpr (by omega), mul_pos hw₀ (hq l₀ hl₀ hl₀i)⟩

/-- **The facets through the closing pair `{N, 0}`**: in the cyclic order, `⟨Y Z_j Z_{j+1} Z_N Z₀⟩ > 0` for `1 ≤ j`, `j + 2 ≤ N`. -/
theorem wrap_facet_pos {t w : ℕ → ℝ} {N : ℕ} (ht : Increasing t N) (hw : ∀ l, l ≤ N → 0 ≤ w l) {j : ℕ}
    (hj1 : 1 ≤ j) (hj : j + 2 ≤ N) {l₀ : ℕ} (hl₀ : l₀ ≤ N) (hl₀j : l₀ ≠ 0 ∧ l₀ ≠ j ∧ l₀ ≠ j + 1 ∧ l₀ ≠ N)
    (hw₀ : 0 < w l₀) :
    0 < br5 (momentVec4 t w N) (mz4 (t j)) (mz4 (t (j + 1))) (mz4 (t N)) (mz4 (t 0)) := by
  rw [br5_moment]
  have a01 := ht 0 j (by omega) (by omega)
  have ajj := ht j (j + 1) (by omega) (by omega)
  have ajN := ht (j + 1) N (by omega) le_rfl
  -- `V₄(t_j, t_{j+1}, t_N, t₀) < 0` and the quartic is `≤ 0` at every node
  have hV : V4 (t j) (t (j + 1)) (t N) (t 0) < 0 := by
    have : V4 (t j) (t (j + 1)) (t N) (t 0) =
        -((t (j + 1) - t j) * (t N - t j) * (t j - t 0) * (t N - t (j + 1)) * (t (j + 1) - t 0) * (t N - t 0)) := by
      unfold V4; ring
    rw [this, neg_lt_zero]
    have := sub_pos.2 ajj
    have : 0 < t N - t j := by linarith
    have := sub_pos.2 a01
    have := sub_pos.2 ajN
    have : 0 < t (j + 1) - t 0 := by linarith
    have : 0 < t N - t 0 := by linarith
    positivity
  have hq : ∀ l, l ≤ N → l ≠ 0 ∧ l ≠ j ∧ l ≠ j + 1 ∧ l ≠ N →
      (t j - t l) * (t (j + 1) - t l) * (t N - t l) * (t 0 - t l) < 0 := by
    intro l hl hne
    have a0 := ht 0 l (by omega) hl
    have aN := ht l N (by omega) le_rfl
    have e0 : 0 < t l - t 0 := sub_pos.2 a0
    have eN : 0 < t N - t l := sub_pos.2 aN
    rcases Nat.lt_or_ge l j with h | h
    · have a1 := ht l j h (by omega); have a2 := ht l (j + 1) (by omega) (by omega)
      have e1 := sub_pos.2 a1; have e2 := sub_pos.2 a2
      have : (t j - t l) * (t (j + 1) - t l) * (t N - t l) * (t 0 - t l) =
          -((t j - t l) * (t (j + 1) - t l) * (t N - t l) * (t l - t 0)) := by ring
      rw [this, neg_lt_zero]; positivity
    · have h' : j + 1 < l := by omega
      have a1 := ht j l (by omega) hl; have a2 := ht (j + 1) l h' hl
      have e1 := sub_pos.2 a1; have e2 := sub_pos.2 a2
      have : (t j - t l) * (t (j + 1) - t l) * (t N - t l) * (t 0 - t l) =
          -((t l - t j) * (t l - t (j + 1)) * (t N - t l) * (t l - t 0)) := by ring
      rw [this, neg_lt_zero]; positivity
  have hterm : ∀ l ∈ Finset.range (N + 1), w l * ((t j - t l) * (t (j + 1) - t l) * (t N - t l) * (t 0 - t l)) ≤ 0 := by
    intro l hl
    have hl' : l ≤ N := by have := Finset.mem_range.mp hl; omega
    refine mul_nonpos_of_nonneg_of_nonpos (hw l hl') ?_
    by_cases hne : l ≠ 0 ∧ l ≠ j ∧ l ≠ j + 1 ∧ l ≠ N
    · exact (hq l hl' hne).le
    · have : l = 0 ∨ l = j ∨ l = j + 1 ∨ l = N := by tauto
      rcases this with rfl | rfl | rfl | rfl <;> simp
  have hneg := Finset.sum_neg' hterm ⟨l₀, Finset.mem_range.mpr (by omega), mul_neg_of_pos_of_neg hw₀ (hq l₀ hl₀ hl₀j)⟩
  exact mul_pos_of_neg_of_neg hV hneg

/-! ## The canonical form -/

/-- The canonical function of the `4`-simplex `a b c d e` at `Y`. -/
noncomputable def simplex4 (Y a b c d e : Fin 5 → ℝ) : ℝ :=
  br5 a b c d e ^ 4 / (br5 Y a b c d * br5 Y b c d e * br5 Y c d e a * br5 Y d e a b * br5 Y e a b c)

/-- **The `m = 4` canonical form of the cyclic polytope** through `Z₀, …, Z_N`: the BCFW sum `Σ_{i, j} [0, i, i+1, j, j+1]`. -/
noncomputable def canonical4 (Y : Fin 5 → ℝ) (Z : ℕ → Fin 5 → ℝ) (N : ℕ) : ℝ :=
  ∑ i ∈ Finset.Ico 1 (N - 2), ∑ j ∈ Finset.Ico (i + 2) N, simplex4 Y (Z 0) (Z i) (Z (i + 1)) (Z j) (Z (j + 1))

/-- **Five zeros**: at the moment point the canonical form is `1/(w₀ w₁ w₂ w₃ w₄ V₅)`. -/
theorem canonical4_five {t w : ℕ → ℝ} (ht : Increasing t 4) (hw : ∀ l, l ≤ 4 → 0 < w l) :
    canonical4 (momentVec4 t w 4) (fun l => mz4 (t l)) 4 =
      1 / (w 0 * w 1 * w 2 * w 3 * w 4 * V5 (t 0) (t 1) (t 2) (t 3) (t 4)) := by
  have hV := V5_pos (ht 0 1 (by omega) (by omega)) (ht 1 2 (by omega) (by omega)) (ht 2 3 (by omega) (by omega))
    (ht 3 4 (by omega) le_rfl)
  have h0 := hw 0 (by omega); have h1 := hw 1 (by omega); have h2 := hw 2 (by omega)
  have h3 := hw 3 (by omega); have h4 := hw 4 (by omega)
  have bracket : ∀ a b c d : ℝ, br5 (momentVec4 t w 4) (mz4 a) (mz4 b) (mz4 c) (mz4 d) =
      V4 a b c d * ∑ l ∈ Finset.range 5, w l * ((a - t l) * (b - t l) * (c - t l) * (d - t l)) := fun a b c d =>
    br5_moment t w 4 a b c d
  unfold canonical4 simplex4
  simp only [show (4 : ℕ) - 2 = 2 from rfl, Finset.Ico_self]
  rw [show Finset.Ico 1 2 = {1} from rfl, Finset.sum_singleton, show Finset.Ico (1 + 2) 4 = {3} from rfl,
    Finset.sum_singleton]
  simp only [show (1 : ℕ) + 1 = 2 from rfl, show (3 : ℕ) + 1 = 4 from rfl]
  rw [bracket, bracket, bracket, bracket, bracket, br5_mz4]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have e1 : V4 (t 0) (t 1) (t 2) (t 3) * (w 0 * ((t 0 - t 0) * (t 1 - t 0) * (t 2 - t 0) * (t 3 - t 0)) +
      w 1 * ((t 0 - t 1) * (t 1 - t 1) * (t 2 - t 1) * (t 3 - t 1)) +
      w 2 * ((t 0 - t 2) * (t 1 - t 2) * (t 2 - t 2) * (t 3 - t 2)) +
      w 3 * ((t 0 - t 3) * (t 1 - t 3) * (t 2 - t 3) * (t 3 - t 3)) +
      w 4 * ((t 0 - t 4) * (t 1 - t 4) * (t 2 - t 4) * (t 3 - t 4))) = w 4 * V5 (t 0) (t 1) (t 2) (t 3) (t 4) := by
    unfold V5 V4; ring
  have e2 : V4 (t 1) (t 2) (t 3) (t 4) * (w 0 * ((t 1 - t 0) * (t 2 - t 0) * (t 3 - t 0) * (t 4 - t 0)) +
      w 1 * ((t 1 - t 1) * (t 2 - t 1) * (t 3 - t 1) * (t 4 - t 1)) +
      w 2 * ((t 1 - t 2) * (t 2 - t 2) * (t 3 - t 2) * (t 4 - t 2)) +
      w 3 * ((t 1 - t 3) * (t 2 - t 3) * (t 3 - t 3) * (t 4 - t 3)) +
      w 4 * ((t 1 - t 4) * (t 2 - t 4) * (t 3 - t 4) * (t 4 - t 4))) = w 0 * V5 (t 0) (t 1) (t 2) (t 3) (t 4) := by
    unfold V5 V4; ring
  have e3 : V4 (t 2) (t 3) (t 4) (t 0) * (w 0 * ((t 2 - t 0) * (t 3 - t 0) * (t 4 - t 0) * (t 0 - t 0)) +
      w 1 * ((t 2 - t 1) * (t 3 - t 1) * (t 4 - t 1) * (t 0 - t 1)) +
      w 2 * ((t 2 - t 2) * (t 3 - t 2) * (t 4 - t 2) * (t 0 - t 2)) +
      w 3 * ((t 2 - t 3) * (t 3 - t 3) * (t 4 - t 3) * (t 0 - t 3)) +
      w 4 * ((t 2 - t 4) * (t 3 - t 4) * (t 4 - t 4) * (t 0 - t 4))) = w 1 * V5 (t 0) (t 1) (t 2) (t 3) (t 4) := by
    unfold V5 V4; ring
  have e4 : V4 (t 3) (t 4) (t 0) (t 1) * (w 0 * ((t 3 - t 0) * (t 4 - t 0) * (t 0 - t 0) * (t 1 - t 0)) +
      w 1 * ((t 3 - t 1) * (t 4 - t 1) * (t 0 - t 1) * (t 1 - t 1)) +
      w 2 * ((t 3 - t 2) * (t 4 - t 2) * (t 0 - t 2) * (t 1 - t 2)) +
      w 3 * ((t 3 - t 3) * (t 4 - t 3) * (t 0 - t 3) * (t 1 - t 3)) +
      w 4 * ((t 3 - t 4) * (t 4 - t 4) * (t 0 - t 4) * (t 1 - t 4))) = w 2 * V5 (t 0) (t 1) (t 2) (t 3) (t 4) := by
    unfold V5 V4; ring
  have e5 : V4 (t 4) (t 0) (t 1) (t 2) * (w 0 * ((t 4 - t 0) * (t 0 - t 0) * (t 1 - t 0) * (t 2 - t 0)) +
      w 1 * ((t 4 - t 1) * (t 0 - t 1) * (t 1 - t 1) * (t 2 - t 1)) +
      w 2 * ((t 4 - t 2) * (t 0 - t 2) * (t 1 - t 2) * (t 2 - t 2)) +
      w 3 * ((t 4 - t 3) * (t 0 - t 3) * (t 1 - t 3) * (t 2 - t 3)) +
      w 4 * ((t 4 - t 4) * (t 0 - t 4) * (t 1 - t 4) * (t 2 - t 4))) = w 3 * V5 (t 0) (t 1) (t 2) (t 3) (t 4) := by
    unfold V5 V4; ring
  rw [e1, e2, e3, e4, e5]
  field_simp

/-! ## On the blocks -/

section Blocks

variable {K : Type} [Field K] [NumberField K] [IsGalois ℚ K]

theorem blockWeight_pos (M : ∀ ψ : Spectral.Character K, Spectral.Model ψ) (g : ℝ → ℝ) (x : artinIdx M)
    (hg : 0 < (zeroTransform g (Spectral.critical (artinOrd M x))).re) : 0 < blockWeight M g x :=
  mul_pos (by exact_mod_cast Nat.pos_of_ne_zero x.1.2) hg

/-- **Every inner facet of the cyclic polytope of a block's zeros is positive at a window's moment point.** For indices `y₀, …, y_N`
of OpenAI's Artin operator with increasing ordinates, a window with `ĝ ≠ 0` at them, and `i + 1 < j`, `j + 1 ≤ N`, `N ≥ 4`. -/
theorem block_facet_pos (M : ∀ ψ : Spectral.Character K, Spectral.Model ψ) (g : ℝ → ℝ) (y : ℕ → artinIdx M) {N : ℕ}
    (hN : 4 ≤ N) (hy : Increasing (fun l => artinOrd M (y l)) N)
    (hg : ∀ l, l ≤ N → 0 < (zeroTransform g (Spectral.critical (artinOrd M (y l)))).re) {i j : ℕ}
    (hij : i + 1 < j) (hj : j + 1 ≤ N) :
    0 < br5 (momentVec4 (fun l => artinOrd M (y l)) (fun l => blockWeight M g (y l)) N)
      (mz4 (artinOrd M (y i))) (mz4 (artinOrd M (y (i + 1)))) (mz4 (artinOrd M (y j)))
      (mz4 (artinOrd M (y (j + 1)))) := by
  have hw : ∀ l, l ≤ N → 0 < blockWeight M g (y l) := fun l hl => blockWeight_pos M g (y l) (hg l hl)
  -- a fifth node
  obtain ⟨l₀, hl₀, hne⟩ : ∃ l₀, l₀ ≤ N ∧ (l₀ ≠ i ∧ l₀ ≠ i + 1 ∧ l₀ ≠ j ∧ l₀ ≠ j + 1) := by
    rcases Nat.eq_zero_or_pos i with h0 | h0
    · by_cases hj2 : j = 2
      · exact ⟨4, hN, by omega⟩
      · exact ⟨2, by omega, by omega⟩
    · exact ⟨0, by omega, by omega⟩
  exact facet_pos hy (fun l hl => (hw l hl).le) hij hj hl₀ hne (hw l₀ hl₀)

/-- **Every facet through the closing pair is positive at a window's moment point**, `N ≥ 4`. -/
theorem block_wrap_facet_pos (M : ∀ ψ : Spectral.Character K, Spectral.Model ψ) (g : ℝ → ℝ) (y : ℕ → artinIdx M)
    {N : ℕ} (hN : 4 ≤ N) (hy : Increasing (fun l => artinOrd M (y l)) N)
    (hg : ∀ l, l ≤ N → 0 < (zeroTransform g (Spectral.critical (artinOrd M (y l)))).re) {j : ℕ}
    (hj1 : 1 ≤ j) (hj : j + 2 ≤ N) :
    0 < br5 (momentVec4 (fun l => artinOrd M (y l)) (fun l => blockWeight M g (y l)) N)
      (mz4 (artinOrd M (y j))) (mz4 (artinOrd M (y (j + 1)))) (mz4 (artinOrd M (y N)))
      (mz4 (artinOrd M (y 0))) := by
  have hw : ∀ l, l ≤ N → 0 < blockWeight M g (y l) := fun l hl => blockWeight_pos M g (y l) (hg l hl)
  obtain ⟨l₀, hl₀, hne⟩ : ∃ l₀, l₀ ≤ N ∧ (l₀ ≠ 0 ∧ l₀ ≠ j ∧ l₀ ≠ j + 1 ∧ l₀ ≠ N) := by
    by_cases hj' : j = 1
    · exact ⟨3, by omega, by omega⟩
    · exact ⟨1, by omega, by omega⟩
  exact wrap_facet_pos hy (fun l hl => (hw l hl).le) hj1 hj hl₀ hne (hw l₀ hl₀)

/-- **Five zeros of a block**: the `m = 4` canonical form at the window's moment point is `1/(∏ w · V₅) > 0`. -/
theorem block_canonical4_five_pos (M : ∀ ψ : Spectral.Character K, Spectral.Model ψ) (g : ℝ → ℝ)
    (y : ℕ → artinIdx M) (hy : Increasing (fun l => artinOrd M (y l)) 4)
    (hg : ∀ l, l ≤ 4 → 0 < (zeroTransform g (Spectral.critical (artinOrd M (y l)))).re) :
    0 < canonical4 (momentVec4 (fun l => artinOrd M (y l)) (fun l => blockWeight M g (y l)) 4)
      (fun l => mz4 (artinOrd M (y l))) 4 := by
  have hw : ∀ l, l ≤ 4 → 0 < blockWeight M g (y l) := fun l hl => blockWeight_pos M g (y l) (hg l hl)
  rw [canonical4_five hy hw]
  have hV := V5_pos (hy 0 1 (by omega) (by omega)) (hy 1 2 (by omega) (by omega)) (hy 2 3 (by omega) (by omega))
    (hy 3 4 (by omega) le_rfl)
  have := hw 0 (by omega); have := hw 1 (by omega); have := hw 2 (by omega)
  have := hw 3 (by omega); have := hw 4 (by omega)
  positivity

end Blocks

end RH.SyntheticRR.BlockCanonicalFour
