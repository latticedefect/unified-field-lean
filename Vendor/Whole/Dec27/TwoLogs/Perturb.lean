import Mathlib

/-!
# The two-log bound: perturbation of a determinant, and the integer floor

Blueprint `dag/plans/2026-12-27_two_logs_blueprint.md` §4. The clock matrix `M = diag(b₂^k) · (A ∘ E)` differs from the
interpolation matrix `A` by the factors `E = e^{−lsΛ/b₂}`, each within `δ` of 1.

* `prod_mul_sub_prod_le`: if `|eᵢ − 1| ≤ δ` then `|Π aᵢeᵢ − Π aᵢ| ≤ Π |aᵢ| ((1 + δ)^n − 1)`.
* `det_hadamard_sub_le`: if `|E_ij − 1| ≤ δ` and `|A_ij| ≤ cᵢ` then `|det(A ∘ E) − det A| ≤ n! Π cᵢ ((1 + δ)^n − 1)`, from the
  permutation expansion `Matrix.det_apply`.
* `one_le_norm_det_int`: an integer matrix with nonzero determinant has `|det| ≥ 1` in `ℂ`.
* `pow_one_add_sub_one_le`: `(1 + δ)^n − 1 ≤ 2nδ` when `2nδ ≤ 1`.
-/

set_option autoImplicit false

namespace RH.TwoLogs

open Finset

/-- **A product of factors near 1.** If `|eᵢ − 1| ≤ δ` then `|Π aᵢeᵢ − Π aᵢ| ≤ Π |aᵢ| ((1 + δ)^n − 1)`. -/
theorem prod_mul_sub_prod_le {ι : Type*} (s : Finset ι) (a e : ι → ℂ) {δ : ℝ} (hδ : 0 ≤ δ)
    (he : ∀ i ∈ s, ‖e i - 1‖ ≤ δ) :
    ‖∏ i ∈ s, (a i * e i) - ∏ i ∈ s, a i‖ ≤ (∏ i ∈ s, ‖a i‖) * ((1 + δ) ^ s.card - 1) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert j s hj ih =>
    rw [prod_insert hj, prod_insert hj, prod_insert hj, card_insert_of_notMem hj]
    have ih' := ih fun i hi => he i (mem_insert_of_mem hi)
    have hej := he j (mem_insert_self j s)
    set X := ∏ i ∈ s, (a i * e i)
    set Y := ∏ i ∈ s, a i
    set P := ∏ i ∈ s, ‖a i‖
    have hP : 0 ≤ P := prod_nonneg fun i _ => norm_nonneg _
    have hY : ‖Y‖ = P := by simp [Y, P, norm_prod]
    have hej1 : ‖e j‖ ≤ 1 + δ := by
      calc ‖e j‖ ≤ ‖(1 : ℂ)‖ + ‖e j - 1‖ := by
            have h := norm_add_le (1 : ℂ) (e j - 1)
            simpa using h
        _ ≤ 1 + δ := by simp; linarith
    have key : a j * e j * X - a j * Y = a j * (e j * (X - Y) + (e j - 1) * Y) := by ring
    rw [key, norm_mul]
    have hpow : 1 ≤ (1 + δ) ^ s.card := one_le_pow₀ (by linarith)
    have h1 : ‖e j * (X - Y) + (e j - 1) * Y‖ ≤ (1 + δ) * (P * ((1 + δ) ^ s.card - 1)) + δ * P := by
      calc ‖e j * (X - Y) + (e j - 1) * Y‖ ≤ ‖e j * (X - Y)‖ + ‖(e j - 1) * Y‖ := norm_add_le _ _
        _ = ‖e j‖ * ‖X - Y‖ + ‖e j - 1‖ * ‖Y‖ := by rw [norm_mul, norm_mul]
        _ ≤ (1 + δ) * (P * ((1 + δ) ^ s.card - 1)) + δ * P := by
            rw [hY]
            gcongr
    calc ‖a j‖ * ‖e j * (X - Y) + (e j - 1) * Y‖
        ≤ ‖a j‖ * ((1 + δ) * (P * ((1 + δ) ^ s.card - 1)) + δ * P) :=
          mul_le_mul_of_nonneg_left h1 (norm_nonneg _)
      _ = ‖a j‖ * P * ((1 + δ) ^ (s.card + 1) - 1) := by ring

/-- **The determinant of a matrix with factors near 1.** If `|E_ij − 1| ≤ δ` and `|A_ij| ≤ cᵢ`, then
`|det(A ∘ E) − det A| ≤ n! Π cᵢ ((1 + δ)^n − 1)`. -/
theorem det_hadamard_sub_le {n : Type*} [Fintype n] [DecidableEq n] (A E : Matrix n n ℂ) {δ : ℝ} (hδ : 0 ≤ δ)
    (hE : ∀ i j, ‖E i j - 1‖ ≤ δ) (c : n → ℝ) (hA : ∀ i j, ‖A i j‖ ≤ c i) :
    ‖(Matrix.of fun i j => A i j * E i j).det - A.det‖ ≤
      (Fintype.card n).factorial * (∏ i, c i) * ((1 + δ) ^ Fintype.card n - 1) := by
  rw [Matrix.det_apply', Matrix.det_apply', ← sum_sub_distrib]
  have hpow : 0 ≤ (1 + δ) ^ Fintype.card n - 1 := by
    have : 1 ≤ (1 + δ) ^ Fintype.card n := one_le_pow₀ (by linarith)
    linarith
  refine (norm_sum_le _ _).trans ?_
  calc ∑ σ : Equiv.Perm n, ‖((Equiv.Perm.sign σ : ℤ) : ℂ) * ∏ i, (Matrix.of fun i j => A i j * E i j) (σ i) i -
          ((Equiv.Perm.sign σ : ℤ) : ℂ) * ∏ i, A (σ i) i‖
      ≤ ∑ _σ : Equiv.Perm n, (∏ i, c i) * ((1 + δ) ^ Fintype.card n - 1) := by
        refine sum_le_sum fun σ _ => ?_
        rw [← mul_sub, norm_mul]
        have hs : ‖((Equiv.Perm.sign σ : ℤ) : ℂ)‖ = 1 := by
          rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
        rw [hs, one_mul]
        simp only [Matrix.of_apply]
        have h1 := prod_mul_sub_prod_le univ (fun i => A (σ i) i) (fun i => E (σ i) i) hδ
          (fun i _ => hE (σ i) i)
        rw [card_univ] at h1
        refine h1.trans (mul_le_mul_of_nonneg_right ?_ hpow)
        calc ∏ i, ‖A (σ i) i‖ ≤ ∏ i, c (σ i) :=
              prod_le_prod (fun i _ => norm_nonneg _) (fun i _ => hA (σ i) i)
          _ = ∏ i, c i := Equiv.prod_comp σ c
    _ = (Fintype.card n).factorial * (∏ i, c i) * ((1 + δ) ^ Fintype.card n - 1) := by
        rw [sum_const, card_univ, Fintype.card_perm, nsmul_eq_mul]
        ring

/-- **The integer floor**: an integer matrix with nonzero determinant has `|det| ≥ 1` in `ℂ`. -/
theorem one_le_norm_det_int {n : Type*} [Fintype n] [DecidableEq n] (M : Matrix n n ℤ) (h : M.det ≠ 0) :
    1 ≤ ‖(M.map (Int.cast : ℤ → ℂ)).det‖ := by
  have e : (M.map (Int.cast : ℤ → ℂ)).det = ((M.det : ℤ) : ℂ) := by
    rw [← Int.cast_det]
  rw [e, Complex.norm_intCast]
  exact_mod_cast Int.one_le_abs h

/-- `(1 + δ)^n (1 − nδ) ≤ 1` for `δ ≥ 0`. -/
theorem pow_mul_one_sub_le (n : ℕ) {δ : ℝ} (hδ : 0 ≤ δ) : (1 + δ) ^ n * (1 - n * δ) ≤ 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hp : 0 ≤ (1 + δ) ^ n := by positivity
    calc (1 + δ) ^ (n + 1) * (1 - ((n + 1 : ℕ) : ℝ) * δ) = (1 + δ) ^ n * ((1 + δ) * (1 - (n + 1) * δ)) := by
          push_cast; ring
      _ ≤ (1 + δ) ^ n * (1 - n * δ) := by
          apply mul_le_mul_of_nonneg_left _ hp
          nlinarith [sq_nonneg δ, mul_nonneg (Nat.cast_nonneg n) (sq_nonneg δ)]
      _ ≤ 1 := ih

/-- `(1 + δ)^n − 1 ≤ 2nδ` when `0 ≤ δ` and `2nδ ≤ 1`. -/
theorem pow_one_add_sub_one_le (n : ℕ) {δ : ℝ} (hδ : 0 ≤ δ) (hnδ : 2 * n * δ ≤ 1) :
    (1 + δ) ^ n - 1 ≤ 2 * n * δ := by
  have h := pow_mul_one_sub_le n hδ
  have hX1 : 1 ≤ (1 + δ) ^ n := one_le_pow₀ (by linarith)
  have hnd : 0 ≤ (n : ℝ) * δ := by positivity
  have hX2 : (1 + δ) ^ n ≤ 2 := by nlinarith
  nlinarith

/-- **A square minor with nonzero determinant.** If the rows of an `m × n` matrix over `ℂ` are linearly independent, some
`m` of its columns form a square submatrix with nonzero determinant. -/
theorem exists_cols_det_ne_zero {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m] (A : Matrix m n ℂ)
    (h : LinearIndependent ℂ (fun i => A i)) : ∃ f : m → n, Function.Injective f ∧ (A.submatrix id f).det ≠ 0 := by
  classical
  have hrow : LinearIndependent ℂ A.row := h
  -- the rank is the number of rows
  have hrank : A.rank = Fintype.card m := by
    rw [Matrix.rank_eq_finrank_span_row, finrank_span_eq_card hrow]
  -- so the columns span `m → ℂ`
  have hspan : Submodule.span ℂ (Set.range A.col) = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    rw [← Matrix.rank_eq_finrank_span_cols, hrank, Module.finrank_fintype_fun_eq_card]
  obtain ⟨b, hbsub, hbspan, hbli⟩ := exists_linearIndependent ℂ (Set.range A.col)
  rw [hspan] at hbspan
  -- `b` is a basis of `m → ℂ`
  have hbfin : b.Finite := Set.Finite.subset (Set.finite_range _) hbsub
  haveI : Fintype b := hbfin.fintype
  have hcard : Fintype.card b = Fintype.card m := by
    have h1 := finrank_span_eq_card hbli
    rw [Subtype.range_coe_subtype, Set.setOf_mem_eq, hbspan, finrank_top,
      Module.finrank_fintype_fun_eq_card] at h1
    exact h1.symm
  have e : m ≃ b := Fintype.equivOfCardEq hcard.symm
  -- choose a column index for each vector of `b`
  have hmem : ∀ v : b, ∃ j, A.col j = (v : m → ℂ) := fun v => hbsub v.2
  choose g hg using hmem
  refine ⟨fun i => g (e i), ?_, ?_⟩
  · intro i i' hii'
    have := congrArg A.col hii'
    simp only [hg] at this
    exact e.injective (Subtype.ext this)
  · have hcols : LinearIndependent ℂ (fun i => (A.submatrix id fun i => g (e i)).col i) := by
      have hc : (fun i => (A.submatrix id fun i => g (e i)).col i) = (fun v : b => (v : m → ℂ)) ∘ e := by
        funext i
        rw [Function.comp_apply, ← hg (e i)]
        ext a
        simp [Matrix.col, Matrix.transpose_apply, Matrix.submatrix_apply]
      rw [hc]
      exact hbli.comp e e.injective
    have hu := Matrix.linearIndependent_cols_iff_isUnit.1 hcols
    exact (Matrix.isUnit_iff_isUnit_det _).1 hu |>.ne_zero

end RH.TwoLogs
