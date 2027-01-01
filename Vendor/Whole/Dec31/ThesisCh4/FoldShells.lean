import Mathlib
import Vendor.Whole.Nov18.H4Fold.H4Fold
import Vendor.Whole.Dec31.ThesisCh4.RootGraph
import Vendor.Whole.Dec31.ComputableEq.ComputableEq

/-!
# Thesis chapter 4 (September text), §4.1.8b, §4.1.9: Moxness's fold splits every frame 8 + 8

Items 43 (the 8 + 8) and 46 (the fold's normalisation, the mirror kernel) of the chapter 4 list, on the tree's
`RH.Connect.H4Fold.foldMat` (Moxness's folding matrix, `Nov18/H4Fold`) and the fifteen frames of `RootGraph`.

* `R∥` = the first four rows of `foldMat φ`. Its rows are orthogonal of squared length `6 − 2φ = 5 − √5`
  (`rows_orthogonal`, from the tree's `foldMat_sq`: `foldMat² = (6 − 2t) + (2t − 2) J`), so `P = R∥ᵀR∥/(5 − √5)` is the
  orthogonal projector onto a 4-plane, of trace 4 (`P_trace`). This is Moxness's normalisation; the chapter's `(5 + √5)` is
  the Galois conjugate (`t ↦ ψ`).
* **Two shells** (`fold_norm`, `shell_values`): for an integer vector `γ`, `|R∥γ|² = A(γ) + B(γ)φ` with integers
  `A = Σ(a_r² + b_r²)`, `B = Σ(2a_rb_r + b_r²)` (`R∥γ = a + bφ` row by row), and on the 240 roots (doubled)
  `(A, B) ∈ {(16, 0), (32, −16)}` (one linear kernel pass), i.e. `γᵀPγ = 4(1 ± 1/√5)`: the shells `1 ± 1/√5` in true units.
* **The mirror kernel** (`mirror_kernel`): with `R⊥ = R∥` at `t = ψ`, `|R∥γ|²|R⊥γ|² = (A + Bφ)(A + Bψ) = 256` on every
  root (`16` in true units), since `16·16 = (32 − 16φ)(32 − 16ψ) = 256`.
* **Every frame splits 8 + 8** (`frames_split_by_fold`): `RootGraph.frame_shell_split` applied to `P`: each of the
  fifteen blocks has exactly 8 roots on each shell.
-/

set_option autoImplicit false

namespace RH.ThesisCh4.FoldShells

open Finset Matrix RH.Thesis.PackingE8 RH.ThesisCh4.RootGraph

local notation "φ" => Real.goldenRatio

/-- The physical rows `R∥` of Moxness's fold. -/
noncomputable def Rpar (r : Fin 4) (i : Fin 8) : ℝ := RH.Connect.H4Fold.foldMat φ (Fin.castAdd 4 r) i

/-- The integer parts `R∥γ = a + bφ`. -/
def ra (γ : Fin 8 → ℤ) : Fin 4 → ℤ :=
  ![2 * γ 4, -γ 1 + γ 2 + γ 5 + γ 6, γ 1 - γ 3 + γ 5 + γ 7, -γ 2 + γ 3 + γ 6 + γ 7]
def rb (γ : Fin 8 → ℤ) : Fin 4 → ℤ := ![γ 0 - γ 4, γ 1 - γ 5, γ 3 - γ 7, γ 2 - γ 6]

theorem gold_sq : φ ^ 2 = φ + 1 := Real.goldenRatio_sq

theorem Rpar_mul (γ : Fin 8 → ℤ) (r : Fin 4) : ∑ i, Rpar r i * γ i = ra γ r + rb γ r * φ := by
  have h5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  fin_cases r <;>
    simp [Rpar, RH.Connect.H4Fold.foldMat, Fin.sum_univ_eight, ra, rb, Fin.castAdd] <;>
    first | ring1 | linear_combination ((γ 4 : ℝ) / 4) * h5

/-- `A(γ)`, `B(γ)`: `|R∥γ|² = A + Bφ`. -/
def normA (γ : Fin 8 → ℤ) : ℤ := ∑ r, (ra γ r ^ 2 + rb γ r ^ 2)
def normB (γ : Fin 8 → ℤ) : ℤ := ∑ r, (2 * ra γ r * rb γ r + rb γ r ^ 2)

theorem fold_norm (γ : Fin 8 → ℤ) : ∑ r, (∑ i, Rpar r i * γ i) ^ 2 = normA γ + normB γ * φ := by
  simp only [Rpar_mul, normA, normB]
  push_cast
  rw [Finset.sum_mul, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun r _ => ?_
  linear_combination ((rb γ r : ℝ)) ^ 2 * gold_sq

/-- **On the roots, `(A, B) = (16, 0)` or `(32, −16)`** (240 evaluations). -/
theorem shell_values : ∀ γ ∈ e8RootsDbl, (normA γ = 16 ∧ normB γ = 0) ∨ (normA γ = 32 ∧ normB γ = -16) := by
  decide +kernel

theorem six_sub_pos : 0 < 6 - 2 * φ := by
  have : φ < 2 := by
    rw [Real.goldenRatio]
    have : Real.sqrt 5 < 3 := by
      rw [show (3 : ℝ) = Real.sqrt 9 by rw [show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
      exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    linarith
  linarith

/-- The projector `P = R∥ᵀR∥ / (6 − 2φ)`. -/
noncomputable def P : Matrix (Fin 8) (Fin 8) ℝ := fun i j => (∑ r, Rpar r i * Rpar r j) / (6 - 2 * φ)

/-- The rows of `R∥` are orthogonal of squared length `6 − 2φ`, from the tree's `foldMat_sq`. -/
theorem rows_orthogonal (r s : Fin 4) : ∑ i, Rpar r i * Rpar s i = if r = s then 6 - 2 * φ else 0 := by
  have h := congrFun (congrFun (RH.Connect.H4Fold.foldMat_sq φ gold_sq) (Fin.castAdd 4 r)) (Fin.castAdd 4 s)
  rw [Matrix.mul_apply] at h
  have hsym : ∀ i, RH.Connect.H4Fold.foldMat φ (Fin.castAdd 4 r) i * RH.Connect.H4Fold.foldMat φ i (Fin.castAdd 4 s) =
      Rpar r i * Rpar s i := fun i => by
    have e := congrFun (congrFun (RH.Connect.H4Fold.foldMat_transpose φ) (Fin.castAdd 4 s)) i
    rw [Matrix.transpose_apply] at e
    rw [e]; rfl
  simp only [hsym] at h
  rw [h]
  fin_cases r <;> fin_cases s <;> simp [RH.Connect.H4Fold.swapHalves, Fin.castAdd]

theorem P_trace : P.trace = 4 := by
  have h := six_sub_pos
  simp only [Matrix.trace, Matrix.diag, P]
  rw [← Finset.sum_div, Finset.sum_comm]
  simp only [rows_orthogonal, ↓reduceIte]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_div_assoc, div_self h.ne', mul_one]
  norm_num

theorem quad_P (γ : Fin 8 → ℤ) :
    (∑ i, ∑ j, P i j * γ i * γ j : ℝ) = (normA γ + normB γ * φ) / (6 - 2 * φ) := by
  rw [← fold_norm]
  have e : ∀ r, (∑ i, Rpar r i * γ i) ^ 2 = ∑ i, ∑ j, (Rpar r i * γ i) * (Rpar r j * γ j) := fun r => by
    rw [sq, Finset.sum_mul_sum]
  simp only [P, e, Finset.sum_div, Finset.sum_mul]
  calc (∑ i, ∑ j, ∑ r, Rpar r i * Rpar r j / (6 - 2 * φ) * (γ i : ℝ) * γ j)
      = ∑ i, ∑ r, ∑ j, Rpar r i * Rpar r j / (6 - 2 * φ) * (γ i : ℝ) * γ j :=
        Finset.sum_congr rfl fun i _ => Finset.sum_comm
    _ = ∑ r, ∑ i, ∑ j, Rpar r i * Rpar r j / (6 - 2 * φ) * (γ i : ℝ) * γ j := Finset.sum_comm
    _ = _ := Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

/-- **The two shells**: `γᵀPγ = 4(1 ± 1/√5)` on every root. -/
theorem shells (γ : Fin 8 → ℤ) (hγ : γ ∈ e8RootsDbl) :
    (∑ i, ∑ j, P i j * γ i * γ j : ℝ) = 4 * (1 + 1 / Real.sqrt 5) ∨
      (∑ i, ∑ j, P i j * γ i * γ j : ℝ) = 4 * (1 - 1 / Real.sqrt 5) := by
  have h6 := six_sub_pos
  have hs : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hpos : 0 < Real.sqrt 5 := Real.sqrt_pos.2 (by norm_num)
  rw [quad_P]
  rcases shell_values γ hγ with ⟨ha, hb⟩ | ⟨ha, hb⟩
  · left; rw [ha, hb, div_eq_iff h6.ne', Real.goldenRatio]; field_simp; push_cast; nlinarith
  · right; rw [ha, hb, div_eq_iff h6.ne', Real.goldenRatio]; field_simp; push_cast; nlinarith

/-- **The mirror kernel**: `|R∥γ|²|R⊥γ|² = (A + Bφ)(A + Bψ) = 256` on every root (`16` in true units). -/
theorem mirror_kernel (γ : Fin 8 → ℤ) (hγ : γ ∈ e8RootsDbl) :
    ((normA γ : ℝ) + normB γ * φ) * (normA γ + normB γ * Real.goldenConj) = 256 := by
  have h1 : φ + Real.goldenConj = 1 := Real.goldenRatio_add_goldenConj
  have h2 : φ * Real.goldenConj = -1 := Real.goldenRatio_mul_goldenConj
  rcases shell_values γ hγ with ⟨ha, hb⟩ | ⟨ha, hb⟩
  · rw [ha, hb]; norm_num
  · rw [ha, hb]; push_cast
    linear_combination (-512 : ℝ) * h1 + 256 * h2

/-- **Every frame splits 8 + 8 between Moxness's two shells.** -/
theorem frames_split_by_fold (k : Fin 15) :
    ((blk k).filter fun γ => (∑ i, ∑ j, P i j * γ i * γ j : ℝ) = 4 * (1 + 1 / Real.sqrt 5)).card = 8 :=
  frame_shell_split P P_trace (1 / Real.sqrt 5) (by positivity) shells k

/-! ## Item 46: the chapter's normalisation -/

/-- The first four rows of `foldMat t`. -/
noncomputable def Rows (t : ℝ) (r : Fin 4) (i : Fin 8) : ℝ := RH.Connect.H4Fold.foldMat t (Fin.castAdd 4 r) i

theorem rows_gram (t : ℝ) (ht : t ^ 2 = t + 1) (r s : Fin 4) :
    ∑ i, Rows t r i * Rows t s i = if r = s then 6 - 2 * t else 0 := by
  have h := congrFun (congrFun (RH.Connect.H4Fold.foldMat_sq t ht) (Fin.castAdd 4 r)) (Fin.castAdd 4 s)
  rw [Matrix.mul_apply] at h
  have hsym : ∀ i, RH.Connect.H4Fold.foldMat t (Fin.castAdd 4 r) i * RH.Connect.H4Fold.foldMat t i (Fin.castAdd 4 s) =
      Rows t r i * Rows t s i := fun i => by
    have e := congrFun (congrFun (RH.Connect.H4Fold.foldMat_transpose t) (Fin.castAdd 4 s)) i
    rw [Matrix.transpose_apply] at e
    rw [e]; rfl
  simp only [hsym] at h
  rw [h]
  fin_cases r <;> fin_cases s <;> simp [RH.Connect.H4Fold.swapHalves, Fin.castAdd]

/-- **Item 46**: with the chapter's `R∥` the rows of the conjugate fold (`t = ψ`) and `R⊥` those of Moxness's (`t = φ`):
`R∥R∥ᵀ = (5 + √5) I`, `R⊥R⊥ᵀ = (5 − √5) I` and `R∥R⊥ᵀ = 0`. -/
theorem chapter_normalisation (r s : Fin 4) :
    ∑ i, Rows Real.goldenConj r i * Rows Real.goldenConj s i = (if r = s then 5 + Real.sqrt 5 else 0) ∧
      ∑ i, Rows φ r i * Rows φ s i = (if r = s then 5 - Real.sqrt 5 else 0) ∧
      ∑ i, Rows Real.goldenConj r i * Rows φ s i = 0 := by
  have hu : Real.goldenConj ^ 2 = Real.goldenConj + 1 := Real.goldenConj_sq
  have hs : φ + Real.goldenConj = 1 := Real.goldenRatio_add_goldenConj
  refine ⟨?_, ?_, ?_⟩
  · rw [rows_gram _ hu]
    split_ifs
    · rw [Real.goldenConj]; ring
    · rfl
  · rw [rows_gram _ gold_sq]
    split_ifs
    · rw [Real.goldenRatio]; ring
    · rfl
  · have h5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
    fin_cases r <;> fin_cases s <;>
      simp [Rows, RH.Connect.H4Fold.foldMat, Fin.sum_univ_eight, Fin.castAdd] <;>
      first
        | ring1
        | linear_combination (-1 / 2 : ℝ) * h5
        | linear_combination ((Real.sqrt 5 ^ 2 + 3) / 16) * h5

end RH.ThesisCh4.FoldShells

#print axioms RH.ThesisCh4.FoldShells.rows_orthogonal
#print axioms RH.ThesisCh4.FoldShells.P_trace
#print axioms RH.ThesisCh4.FoldShells.shells
#print axioms RH.ThesisCh4.FoldShells.mirror_kernel
#print axioms RH.ThesisCh4.FoldShells.frames_split_by_fold
#print axioms RH.ThesisCh4.FoldShells.chapter_normalisation
