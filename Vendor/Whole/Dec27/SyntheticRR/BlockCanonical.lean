import Vendor.Whole.Dec27.SyntheticRR.BlockAmplituhedron

/-!
# The canonical form on the blocks: positive, with poles only at the edges (2026-12-27)

Tom, 2026-12-27: "do the canonical form on the blocks too".

The tree's canonical form of a polygon (`RH.PositiveGeometry.Tri.form`, `k = 1`, `m = 2`) is the sum over the triangles of
a triangulation of `⟨abc⟩²/(⟨Yab⟩⟨Ybc⟩⟨Yca⟩)`, the same for every triangulation (`Tri.form_eq`). On a block the polygon is
the moment curve `Z_j = (1, t_j, t_j²)` through the ordinates of a piece, and `Y` is the window's moment vector
`(Σ w, Σ w t, Σ w t²)` (the first row of `BlockAmplituhedron.momentRows_mul`).

* **Brackets on the conic** (`br_mz`, `br_Y_mz`): `⟨Z_a Z_b Z_c⟩ = (t_b − t_a)(t_c − t_a)(t_c − t_b)` and
  `⟨Y Z_a Z_b⟩ = (t_b − t_a) q(t_a, t_b)`, with `q(a, b) = Σ_j w_j (t_j − a)(t_j − b)` at the moment vector (`q_moment`): a
  bracket is the moment of the quadratic vanishing at two zeros.
* **The dual fan** (`fan_eq_dual`, by induction from the five-point identity `step`): the canonical function is
  `Σ_{i=1}^{N−2} ⟨Z_i Z_{i+1} Z_{i+2}⟩⟨Z₀ Z₁ Z_{i+1}⟩/(⟨Y Z₀ Z₁⟩⟨Y Z_i Z_{i+1}⟩⟨Y Z_{i+1} Z_{i+2}⟩)
   + ⟨Z₀ Z_{N−1} Z_N⟩⟨Z₀ Z₁ Z_N⟩/(⟨Y Z₀ Z₁⟩⟨Y Z_{N−1} Z_N⟩⟨Y Z_N Z₀⟩)`: the fan over the dual polygon, whose vertices are the
  edges `Z_i × Z_{i+1}`. Every pole is an edge, and on the conic every numerator is a product of Vandermondes.
  **`canonical_eq_dual`**: every triangulation of the tree's `Tri` gives this, at every `Y` off the lines `Z_a Z_b`.
* **Positive** (`dualForm_pos`): at a `Y` inside the polygon (every edge bracket `> 0`) every term is `> 0`.
* **On the blocks** (`block_canonical_pos`): for a piece of at least three zeros of any block of OpenAI's Artin operator, weighed
  by a window with `ĝ ≠ 0` at them, the edge brackets are moments of `(t − t_k)(t − t_{k+1}) ≥ 0` at the zeros and the closing
  one of `(t − t₀)(t − t_N) ≤ 0`, so they are `> 0`, and the canonical function at the window's moment point is `> 0`.
  For three zeros it is `1/(w₀ w₁ w₂ (t₁ − t₀)(t₂ − t₀)(t₂ − t₁))` (`block_triangle_form`).
-/

open RH.PositiveGeometry
open RH.Thesis RH.FieldWeilLevels.Formula RH.FieldWeilLevels.ExplicitFormulaWindows
open OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.SAC
open RH.SyntheticRR.BlockAmplituhedron

namespace RH.SyntheticRR.BlockCanonical

/-! ## Brackets on the conic -/

/-- The moment-curve point `(1, t, t²)`. -/
def mz (t : ℝ) : Fin 3 → ℝ := ![1, t, t ^ 2]

/-- `⟨Z_a Z_b Z_c⟩` on the conic. -/
def V (a b c : ℝ) : ℝ := (b - a) * (c - a) * (c - b)

/-- `q(a, b) = Y₂ − Y₁(a + b) + Y₀ a b`. -/
def q (Y : Fin 3 → ℝ) (a b : ℝ) : ℝ := Y 2 - Y 1 * (a + b) + Y 0 * a * b

/-- `⟨Y Z_a Z_b⟩` on the conic. -/
def B (Y : Fin 3 → ℝ) (a b : ℝ) : ℝ := (b - a) * q Y a b

theorem br_mz (a b c : ℝ) : br (mz a) (mz b) (mz c) = V a b c := by
  simp [br, mz, V]; ring

theorem br_Y_mz (Y : Fin 3 → ℝ) (a b : ℝ) : br Y (mz a) (mz b) = B Y a b := by
  simp [br, mz, B, q]; ring

theorem B_swap (Y : Fin 3 → ℝ) (a b : ℝ) : B Y b a = -B Y a b := by
  simp only [B, q]; ring

theorem triForm_mz (Y : Fin 3 → ℝ) (a b c : ℝ) :
    triForm Y (mz a) (mz b) (mz c) = V a b c ^ 2 / (B Y a b * B Y b c * B Y c a) := by
  unfold triForm
  rw [br_mz, br_Y_mz, br_Y_mz, br_Y_mz]

theorem V_pos {a b c : ℝ} (hab : a < b) (hbc : b < c) : 0 < V a b c := by
  unfold V
  have h1 : 0 < b - a := by linarith
  have h2 : 0 < c - a := by linarith
  have h3 : 0 < c - b := by linarith
  positivity

/-! ## The dual fan -/

/-- The five-point identity, cleared of denominators: a polynomial identity of degree `12` on the conic. -/
theorem step_poly (Y : Fin 3 → ℝ) (a b c d e : ℝ) :
    V a d e ^ 2 * (B Y a b * B Y c d) =
      V c d e * V a b d * (B Y e a * B Y a d) + V a d e * V a b e * (B Y c d * B Y a d) +
        V a c d * V a b d * (B Y d e * B Y e a) := by
  unfold V B q
  ring

/-- **The five-point identity**: adding the triangle `Z₀ Z_N Z_{N+1}` to the fan changes the dual fan by one term at each end. -/
theorem step (Y : Fin 3 → ℝ) {a b c d e : ℝ} (hab : B Y a b ≠ 0) (hcd : B Y c d ≠ 0) (hde : B Y d e ≠ 0)
    (hea : B Y e a ≠ 0) (had : B Y a d ≠ 0) :
    V a d e ^ 2 / (B Y a d * B Y d e * B Y e a) =
      V c d e * V a b d / (B Y a b * B Y c d * B Y d e) + V a d e * V a b e / (B Y a b * B Y d e * B Y e a) -
        V a c d * V a b d / (B Y a b * B Y c d * B Y d a) := by
  rw [B_swap Y a d]
  have key := step_poly Y a b c d e
  set L := B Y a b * B Y c d * B Y d e * B Y e a * B Y a d with hL
  have hL0 : L ≠ 0 := by simp only [hL]; exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero hab hcd) hde) hea) had
  have e1 : V a d e ^ 2 / (B Y a d * B Y d e * B Y e a) = V a d e ^ 2 * (B Y a b * B Y c d) / L := by
    rw [div_eq_div_iff (mul_ne_zero (mul_ne_zero had hde) hea) hL0]
    simp only [hL]
    ring
  have e2 : V c d e * V a b d / (B Y a b * B Y c d * B Y d e) + V a d e * V a b e / (B Y a b * B Y d e * B Y e a) -
      V a c d * V a b d / (B Y a b * B Y c d * -B Y a d) =
      (V c d e * V a b d * (B Y e a * B Y a d) + V a d e * V a b e * (B Y c d * B Y a d) +
        V a c d * V a b d * (B Y d e * B Y e a)) / L := by
    simp only [hL]
    field_simp
    ring
  rw [e1, e2, key]

/-- **The dual fan**: the fan over the dual polygon, whose vertices are the edges. -/
noncomputable def dualForm (Y : Fin 3 → ℝ) (t : ℕ → ℝ) (N : ℕ) : ℝ :=
  (∑ i ∈ Finset.Ico 1 (N - 1), V (t i) (t (i + 1)) (t (i + 2)) * V (t 0) (t 1) (t (i + 1)) /
      (B Y (t 0) (t 1) * B Y (t i) (t (i + 1)) * B Y (t (i + 1)) (t (i + 2)))) +
    V (t 0) (t (N - 1)) (t N) * V (t 0) (t 1) (t N) /
      (B Y (t 0) (t 1) * B Y (t (N - 1)) (t N) * B Y (t N) (t 0))

/-- **The fan from `Z₀` is the dual fan**, at every `Y` off the edges and the diagonals from `Z₀`. -/
theorem fan_eq_dual (Y : Fin 3 → ℝ) (t : ℕ → ℝ) {N : ℕ}
    (hedge : ∀ k, k < N → B Y (t k) (t (k + 1)) ≠ 0) (hdiag : ∀ k, 1 ≤ k → k ≤ N → B Y (t 0) (t k) ≠ 0) :
    ∀ n, 2 ≤ n → n ≤ N →
      ∑ j ∈ Finset.range n, triForm Y (mz (t 0)) (mz (t j)) (mz (t (j + 1))) = dualForm Y t n := by
  intro n hn hnN
  induction n, hn using Nat.le_induction with
  | base =>
    rw [Finset.sum_range_succ, Finset.sum_range_one, triForm_self, zero_add, triForm_mz]
    unfold dualForm
    simp only [show (2 : ℕ) - 1 = 1 from rfl, Finset.Ico_self, Finset.sum_empty, zero_add]
    ring
  | succ m hm ih =>
    have ih' := ih (by omega)
    rw [Finset.sum_range_succ, ih', triForm_mz]
    obtain ⟨p, rfl⟩ : ∃ p, m = p + 1 := ⟨m - 1, by omega⟩
    unfold dualForm
    simp only [show p + 1 + 1 - 1 = p + 1 from rfl, show p + 1 - 1 = p from rfl]
    rw [Finset.sum_Ico_succ_top (by omega : 1 ≤ p)]
    have hs := step Y (a := t 0) (b := t 1) (c := t p) (d := t (p + 1)) (e := t (p + 1 + 1))
      (hdiag 1 le_rfl (by omega)) (hedge p (by omega)) (hedge (p + 1) (by omega))
      (by rw [B_swap]; exact neg_ne_zero.mpr (hdiag _ (by omega) (by omega))) (hdiag _ (by omega) (by omega))
    rw [hs]
    simp only [show p + 2 = p + 1 + 1 from rfl]
    ring

/-- **Every triangulation gives the dual fan**, at every `Y` off the lines `Z_a Z_b` (the tree's `Tri.form_eq_fan`). -/
theorem canonical_eq_dual (Y : Fin 3 → ℝ) (t : ℕ → ℝ) {N : ℕ} (hN : 2 ≤ N)
    (h : ∀ a b, a < b → b ≤ N → B Y (t a) (t b) ≠ 0) (T : Tri) (hT : T.sides = N) :
    T.form Y (fun i => mz (t i)) 0 = dualForm Y t N := by
  have h' : ∀ a b, 0 ≤ a → a < b → b ≤ N → br Y (mz (t a)) (mz (t b)) ≠ 0 := fun a b _ hab hb => by
    rw [br_Y_mz]; exact h a b hab hb
  rw [Tri.form_eq_fan Y (fun i => mz (t i)) h' T 0 le_rfl (by omega), triForm_self, sub_zero, hT]
  simp only [zero_add]
  exact fan_eq_dual Y t (fun k hk => h k (k + 1) (by omega) (by omega)) (fun k hk1 hkN => h 0 k (by omega) hkN) N hN le_rfl

/-- **The canonical function is positive inside the polygon**: at increasing nodes, with every edge bracket `> 0`. -/
theorem dualForm_pos (Y : Fin 3 → ℝ) (t : ℕ → ℝ) {N : ℕ} (hN : 2 ≤ N) (ht : ∀ i j, i < j → j ≤ N → t i < t j)
    (hedge : ∀ k, k < N → 0 < B Y (t k) (t (k + 1))) (hclose : 0 < B Y (t N) (t 0)) : 0 < dualForm Y t N := by
  unfold dualForm
  have h01 := hedge 0 (by omega)
  refine add_pos_of_nonneg_of_pos (Finset.sum_nonneg fun i hi => ?_) ?_
  · obtain ⟨hi1, hi2⟩ := Finset.mem_Ico.mp hi
    have hV1 := V_pos (ht i (i + 1) (by omega) (by omega)) (ht (i + 1) (i + 2) (by omega) (by omega))
    have hV2 := V_pos (ht 0 1 (by omega) (by omega)) (ht 1 (i + 1) (by omega) (by omega))
    have hb1 := hedge i (by omega)
    have hb2 := hedge (i + 1) (by omega)
    exact (div_pos (mul_pos hV1 hV2) (mul_pos (mul_pos h01 hb1) hb2)).le
  · have hV1 := V_pos (ht 0 (N - 1) (by omega) (by omega)) (ht (N - 1) N (by omega) le_rfl)
    have hV2 := V_pos (ht 0 1 (by omega) (by omega)) (ht 1 N (by omega) le_rfl)
    have hb := hedge (N - 1) (by omega)
    rw [show N - 1 + 1 = N by omega] at hb
    exact div_pos (mul_pos hV1 hV2) (mul_pos (mul_pos h01 hb) hclose)

/-! ## On the blocks -/

/-- The moment vector `(Σ w, Σ w t, Σ w t²)` of weights `w` at nodes `t` over `0, …, N`. -/
noncomputable def momentVec (t w : ℕ → ℝ) (N : ℕ) : Fin 3 → ℝ :=
  ![∑ j ∈ Finset.range (N + 1), w j, ∑ j ∈ Finset.range (N + 1), w j * t j,
    ∑ j ∈ Finset.range (N + 1), w j * t j ^ 2]

/-- **A bracket is the moment of the quadratic vanishing at two nodes**: `q(a, b) = Σ_j w_j (t_j − a)(t_j − b)`. -/
theorem q_moment (t w : ℕ → ℝ) (N : ℕ) (a b : ℝ) :
    q (momentVec t w N) a b = ∑ j ∈ Finset.range (N + 1), w j * ((t j - a) * (t j - b)) := by
  simp only [q, momentVec, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons, Finset.sum_mul]
  rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun j _ => by ring

/-- **Every edge bracket of the moment vector of positive weights is `> 0`**, with at least three nodes. -/
theorem edge_pos {t w : ℕ → ℝ} {N : ℕ} (hN : 2 ≤ N) (ht : ∀ i j, i < j → j ≤ N → t i < t j)
    (hw : ∀ j, j ≤ N → 0 < w j) {k : ℕ} (hk : k < N) : 0 < B (momentVec t w N) (t k) (t (k + 1)) := by
  unfold B
  rw [q_moment]
  have hkk := ht k (k + 1) (by omega) (by omega)
  refine mul_pos (by linarith) ?_
  have hterm : ∀ j ∈ Finset.range (N + 1), 0 ≤ w j * ((t j - t k) * (t j - t (k + 1))) := by
    intro j hj
    have hj' := Finset.mem_range.mp hj
    refine mul_nonneg (hw j (by omega)).le ?_
    rcases lt_trichotomy j k with h | h | h
    · have h1 := ht j k h (by omega)
      have h2 := ht j (k + 1) (by omega) (by omega)
      nlinarith
    · subst h; simp
    · rcases Nat.lt_or_ge (k + 1) j with h' | h'
      · have h1 := ht k j h (by omega)
        have h2 := ht (k + 1) j h' (by omega)
        nlinarith
      · have : j = k + 1 := by omega
        subst this; simp
  -- a node off the edge
  obtain ⟨j, hj, hjk⟩ : ∃ j, j ≤ N ∧ (j < k ∨ k + 1 < j) := by
    rcases Nat.eq_zero_or_pos k with h0 | h0
    · exact ⟨2, hN, Or.inr (by omega)⟩
    · exact ⟨0, by omega, Or.inl h0⟩
  have hpos : 0 < w j * ((t j - t k) * (t j - t (k + 1))) := by
    refine mul_pos (hw j hj) ?_
    rcases hjk with h | h
    · have h1 := ht j k h (by omega)
      have h2 := ht j (k + 1) (by omega) (by omega)
      nlinarith
    · have h1 := ht k j (by omega) hj
      have h2 := ht (k + 1) j h hj
      nlinarith
  exact Finset.sum_pos' hterm ⟨j, Finset.mem_range.mpr (by omega), hpos⟩

/-- **The closing bracket `⟨Y Z_N Z₀⟩` of the moment vector of positive weights is `> 0`**: the quadratic `(t − t₀)(t − t_N)` is
`≤ 0` at every node. -/
theorem close_pos {t w : ℕ → ℝ} {N : ℕ} (hN : 2 ≤ N) (ht : ∀ i j, i < j → j ≤ N → t i < t j)
    (hw : ∀ j, j ≤ N → 0 < w j) : 0 < B (momentVec t w N) (t N) (t 0) := by
  unfold B
  rw [q_moment]
  have h0N := ht 0 N (by omega) le_rfl
  have hneg : ∑ j ∈ Finset.range (N + 1), w j * ((t j - t N) * (t j - t 0)) < 0 := by
    have hterm : ∀ j ∈ Finset.range (N + 1), w j * ((t j - t N) * (t j - t 0)) ≤ 0 := by
      intro j hj
      have hj' := Finset.mem_range.mp hj
      refine mul_nonpos_of_nonneg_of_nonpos (hw j (by omega)).le ?_
      rcases Nat.eq_zero_or_pos j with h | h
      · subst h; simp
      rcases Nat.lt_or_ge j N with h' | h'
      · have h1 := ht 0 j h (by omega)
        have h2 := ht j N h' le_rfl
        nlinarith
      · have : j = N := by omega
        subst this; simp
    have h1 := ht 0 1 (by omega) (by omega)
    have h2 := ht 1 N (by omega) le_rfl
    have hone : w 1 * ((t 1 - t N) * (t 1 - t 0)) < 0 :=
      mul_neg_of_pos_of_neg (hw 1 (by omega)) (by nlinarith)
    exact Finset.sum_neg' hterm ⟨1, Finset.mem_range.mpr (by omega), hone⟩
  nlinarith

section Blocks

variable {K : Type} [Field K] [NumberField K] [IsGalois ℚ K]

/-- **The canonical form on a block is positive.** For indices `y₀, …, y_N` (`N ≥ 2`) of OpenAI's Artin operator of `K` with
increasing ordinates `t`, and a window `g` with `Re Z_g > 0` at them (`ĝ ≠ 0`), the canonical function of the polygon
`Z_j = (1, t_j, t_j²)` at the window's moment vector is `> 0`, and every triangulation gives it at every `Y` off the lines. -/
theorem block_canonical_pos (M : ∀ ψ : Spectral.Character K, Spectral.Model ψ) (g : ℝ → ℝ) (y : ℕ → artinIdx M)
    {N : ℕ} (hN : 2 ≤ N) (hy : ∀ i j, i < j → j ≤ N → artinOrd M (y i) < artinOrd M (y j))
    (hg : ∀ j, j ≤ N → 0 < (zeroTransform g (Spectral.critical (artinOrd M (y j)))).re) :
    0 < dualForm (momentVec (fun j => artinOrd M (y j)) (fun j => blockWeight M g (y j)) N)
      (fun j => artinOrd M (y j)) N := by
  have hw : ∀ j, j ≤ N → 0 < blockWeight M g (y j) := fun j hj =>
    mul_pos (by exact_mod_cast Nat.pos_of_ne_zero (y j).1.2) (hg j hj)
  exact dualForm_pos _ _ hN hy (fun k hk => edge_pos hN hy hw hk) (close_pos hN hy hw)

/-- **Every triangulation of a block's polygon gives the positive dual fan** at the window's moment vector, off the lines. -/
theorem block_canonical_eq (M : ∀ ψ : Spectral.Character K, Spectral.Model ψ) (g : ℝ → ℝ) (y : ℕ → artinIdx M)
    {N : ℕ} (hN : 2 ≤ N)
    (h : ∀ a b, a < b → b ≤ N → B (momentVec (fun j => artinOrd M (y j)) (fun j => blockWeight M g (y j)) N)
      (artinOrd M (y a)) (artinOrd M (y b)) ≠ 0) (T : Tri) (hT : T.sides = N) :
    T.form (momentVec (fun j => artinOrd M (y j)) (fun j => blockWeight M g (y j)) N) (fun i => mz (artinOrd M (y i))) 0 =
      dualForm (momentVec (fun j => artinOrd M (y j)) (fun j => blockWeight M g (y j)) N)
        (fun j => artinOrd M (y j)) N :=
  canonical_eq_dual _ (fun j => artinOrd M (y j)) hN h T hT

end Blocks

/-- **Three zeros**: the canonical function at the moment vector is `1/(w₀ w₁ w₂ V(t₀, t₁, t₂))`. -/
theorem block_triangle_form {t w : ℕ → ℝ} (ht : ∀ i j, i < j → j ≤ 2 → t i < t j) (hw : ∀ j, j ≤ 2 → 0 < w j) :
    dualForm (momentVec t w 2) t 2 = 1 / (w 0 * w 1 * w 2 * V (t 0) (t 1) (t 2)) := by
  have h01 := ht 0 1 (by omega) (by omega)
  have h12 := ht 1 2 (by omega) (by omega)
  have hV := V_pos h01 h12
  have hw0 := hw 0 (by omega)
  have hw1 := hw 1 (by omega)
  have hw2 := hw 2 (by omega)
  have e01 : B (momentVec t w 2) (t 0) (t 1) = w 2 * V (t 0) (t 1) (t 2) := by
    unfold B V; rw [q_moment]; simp [Finset.sum_range_succ]; ring
  have e12 : B (momentVec t w 2) (t 1) (t 2) = w 0 * V (t 0) (t 1) (t 2) := by
    unfold B V; rw [q_moment]; simp [Finset.sum_range_succ]; ring
  have e20 : B (momentVec t w 2) (t 2) (t 0) = w 1 * V (t 0) (t 1) (t 2) := by
    unfold B V; rw [q_moment]; simp [Finset.sum_range_succ]; ring
  unfold dualForm
  simp only [show (2 : ℕ) - 1 = 1 from rfl, Finset.Ico_self, Finset.sum_empty, zero_add]
  rw [e01, e12, e20]
  field_simp

end RH.SyntheticRR.BlockCanonical
