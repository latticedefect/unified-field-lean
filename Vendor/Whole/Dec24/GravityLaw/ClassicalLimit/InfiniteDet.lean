import Vendor.Whole.Dec24.GravityLaw.ClassicalLimit.FiniteDet
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Analysis.PSeries

/-!
# The Fredholm determinant of an infinite matrix with summable rows

`fdet A = lim_N det (1 + A_N)`, `A_N` the upper left `N × N` corner, for `∑ᵢ∑ₖ ‖Aᵢₖ‖ < ∞` (`RowBound`).

* `tendsto_detN`: the limit exists.
* `differentiableOn_fdet`: it is holomorphic in a parameter on which the entries depend holomorphically with uniform rows.

On the proof path: `fdet` of the matrix of `∓ mayer s` is the determinant `det (1 ∓ mayer s)` of Mayer's identity.
-/

set_option autoImplicit false

noncomputable section

namespace RH.GravityLaw.ClassicalLimit

open scoped BigOperators Topology
open Filter

/-- The rows of `A` are absolutely summable, the `i`-th with sum at most `R i`, and `R` is summable. -/
structure RowBound (A : ℕ → ℕ → ℂ) (R : ℕ → ℝ) : Prop where
  row : ∀ i, Summable fun k => ‖A i k‖
  le : ∀ i, ∑' k, ‖A i k‖ ≤ R i
  sum : Summable R

/-- The `N × N` corner of `A`. -/
def corner (A : ℕ → ℕ → ℂ) (N : ℕ) : Matrix (Fin N) (Fin N) ℂ := Matrix.of fun i j => A i j

/-- `det (1 + A_N)`. -/
def detN (A : ℕ → ℕ → ℂ) (N : ℕ) : ℂ := (1 + corner A N).det

/-- **The Fredholm determinant** `det (1 + A) = lim_N det (1 + A_N)`. -/
def fdet (A : ℕ → ℕ → ℂ) : ℂ := limUnder atTop (detN A)

namespace RowBound

variable {A : ℕ → ℕ → ℂ} {R : ℕ → ℝ} (h : RowBound A R)
include h

theorem nonneg (i : ℕ) : 0 ≤ R i := (tsum_nonneg fun _ => norm_nonneg _).trans (h.le i)

theorem fin_row (i N : ℕ) : ∑ j : Fin N, ‖A i j‖ ≤ R i := by
  rw [Fin.sum_univ_eq_sum_range (fun j => ‖A i j‖) N]
  exact ((h.row i).sum_le_tsum _ fun _ _ => norm_nonneg _).trans (h.le i)

theorem entry_le (i k : ℕ) : ‖A i k‖ ≤ R i :=
  ((h.row i).le_tsum k fun _ _ => norm_nonneg _).trans (h.le i)

theorem smul (c : ℂ) : RowBound (fun i k => c * A i k) fun i => ‖c‖ * R i where
  row i := by simpa [norm_mul] using (h.row i).mul_left ‖c‖
  le i := by
    simp_rw [norm_mul]
    rw [tsum_mul_left]
    exact mul_le_mul_of_nonneg_left (h.le i) (norm_nonneg _)
  sum := h.sum.mul_left _

end RowBound

theorem detN_zero (A : ℕ → ℕ → ℂ) : detN A 0 = 1 := by simp [detN]

/-- The matrix `1 + A_{N+1}` with its last row replaced by the last row of `A_{N+1}`. -/
def lastRow (A : ℕ → ℕ → ℂ) (N : ℕ) : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ :=
  (1 + corner A (N + 1)).updateRow (Fin.last N) fun j => A N j

/-- One more row and column adds the determinant with the bare last row. -/
theorem detN_succ (A : ℕ → ℕ → ℂ) (N : ℕ) : detN A (N + 1) = detN A N + (lastRow A N).det := by
  have e : (1 + corner A (N + 1)) =
      (1 + corner A (N + 1)).updateRow (Fin.last N) (Pi.single (Fin.last N) 1 + fun j : Fin (N + 1) => A N j) := by
    ext i j
    rcases eq_or_ne i (Fin.last N) with rfl | hi
    · simp [corner, Matrix.one_apply, Pi.single_apply, eq_comm (a := Fin.last N)]
    · rw [Matrix.updateRow_ne hi]
  have h1 : ((1 + corner A (N + 1)).updateRow (Fin.last N) (Pi.single (Fin.last N) 1)).det = detN A N := by
    rw [Matrix.det_succ_row _ (Fin.last N), Finset.sum_eq_single (Fin.last N)]
    · simp only [Matrix.updateRow_self, Pi.single_eq_same, mul_one, detN]
      have hs : (-1 : ℂ) ^ (((Fin.last N : Fin (N + 1)) : ℕ) + ((Fin.last N : Fin (N + 1)) : ℕ)) = 1 := by
        rw [← two_mul, pow_mul]; simp
      rw [hs, one_mul]
      congr 1
      ext i j
      simp [corner, Matrix.one_apply, Matrix.updateRow_apply, Fin.succAbove_last, (Fin.castSucc_lt_last i).ne]
    · intro b _ hb
      simp [hb]
    · simp
  rw [detN, e, Matrix.det_updateRow_add, h1]
  rfl

theorem norm_lastRow_le {A : ℕ → ℕ → ℂ} {R : ℕ → ℝ} (h : RowBound A R) (N : ℕ) :
    ‖(lastRow A N).det‖ ≤ Real.exp (∑' i, R i) * R N := by
  refine (norm_det_le_prod_rows _).trans ?_
  rw [Fin.prod_univ_castSucc]
  have h1 : ∑ j, ‖lastRow A N (Fin.last N) j‖ ≤ R N := by
    simpa [lastRow] using h.fin_row N (N + 1)
  have h2 : ∀ i : Fin N, ∑ j, ‖lastRow A N i.castSucc j‖ ≤ Real.exp (R i) := by
    intro i
    have e : ∀ j, ‖lastRow A N i.castSucc j‖ ≤ ‖(1 : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ) i.castSucc j‖ + ‖A i j‖ := by
      intro j
      rw [lastRow, Matrix.updateRow_ne (Fin.castSucc_lt_last i).ne, Matrix.add_apply]
      exact norm_add_le _ _
    refine (Finset.sum_le_sum fun j _ => e j).trans ?_
    rw [Finset.sum_add_distrib]
    have e1 : ∑ j, ‖(1 : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ) i.castSucc j‖ = 1 := by
      rw [Finset.sum_eq_single i.castSucc]
      · simp
      · intro b _ hb; simp [hb.symm]
      · simp
    rw [e1]
    linarith [h.fin_row i (N + 1), Real.add_one_le_exp (R i)]
  have h3 : ∏ i : Fin N, ∑ j, ‖lastRow A N i.castSucc j‖ ≤ Real.exp (∑' i, R i) := by
    refine (Finset.prod_le_prod (fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _) fun i _ => h2 i).trans ?_
    rw [← Real.exp_sum, Fin.sum_univ_eq_sum_range R N]
    exact Real.exp_le_exp.2 (h.sum.sum_le_tsum _ fun i _ => h.nonneg i)
  exact mul_le_mul h3 h1 (Finset.sum_nonneg fun _ _ => norm_nonneg _) (Real.exp_nonneg _)

theorem detN_eq_sum (A : ℕ → ℕ → ℂ) (N : ℕ) : detN A N = 1 + ∑ n ∈ Finset.range N, (lastRow A n).det := by
  induction N with
  | zero => simp [detN_zero]
  | succ N ih => rw [detN_succ, ih, Finset.sum_range_succ, add_assoc]

theorem tendsto_detN_tsum {A : ℕ → ℕ → ℂ} {R : ℕ → ℝ} (h : RowBound A R) :
    Tendsto (detN A) atTop (𝓝 (1 + ∑' n, (lastRow A n).det)) := by
  have hs : Summable fun n => (lastRow A n).det :=
    Summable.of_norm_bounded (h.sum.mul_left _) (norm_lastRow_le h)
  rw [show detN A = fun N => 1 + ∑ n ∈ Finset.range N, (lastRow A n).det from funext (detN_eq_sum A)]
  exact hs.hasSum.tendsto_sum_nat.const_add 1

theorem fdet_eq_tsum {A : ℕ → ℕ → ℂ} {R : ℕ → ℝ} (h : RowBound A R) : fdet A = 1 + ∑' n, (lastRow A n).det :=
  (tendsto_detN_tsum h).limUnder_eq

/-- **The determinant exists**: `det (1 + A_N) → fdet A`. -/
theorem tendsto_detN {A : ℕ → ℕ → ℂ} {R : ℕ → ℝ} (h : RowBound A R) : Tendsto (detN A) atTop (𝓝 (fdet A)) := by
  rw [fdet_eq_tsum h]; exact tendsto_detN_tsum h

/-- **The determinant is holomorphic in a parameter**: entries holomorphic on the open `U` with one bound on the rows. -/
theorem differentiableOn_fdet {A : ℂ → ℕ → ℕ → ℂ} {R : ℕ → ℝ} {U : Set ℂ} (hU : IsOpen U)
    (h : ∀ s ∈ U, RowBound (A s) R) (hd : ∀ i k, DifferentiableOn ℂ (fun s => A s i k) U) :
    DifferentiableOn ℂ (fun s => fdet (A s)) U := by
  rcases U.eq_empty_or_nonempty with rfl | ⟨s₀, hs₀⟩
  · exact differentiableOn_empty
  have h1 : DifferentiableOn ℂ (fun s => ∑' n, (lastRow (A s) n).det) U := by
    refine Complex.differentiableOn_tsum_of_summable_norm ((h s₀ hs₀).sum.mul_left (Real.exp (∑' i, R i))) (fun n => ?_) hU
      fun n s hs => norm_lastRow_le (h s hs) n
    simp_rw [Matrix.det_apply]
    refine DifferentiableOn.fun_sum fun σ _ => ?_
    refine DifferentiableOn.const_smul ?_ _
    refine DifferentiableOn.fun_finsetProd fun i _ => ?_
    by_cases hi : σ i = Fin.last n
    · simp only [lastRow, Matrix.updateRow_apply, hi, if_true]
      exact hd _ _
    · simp only [lastRow, Matrix.updateRow_apply, hi, if_false, Matrix.add_apply, corner, Matrix.of_apply]
      exact (differentiableOn_const _).add (hd _ _)
  exact (h1.const_add 1).congr fun s hs => fdet_eq_tsum (h s hs)

end RH.GravityLaw.ClassicalLimit
