import Vendor.Whole.Dec24.GravityLaw.ClassicalLimit.InfiniteDet
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Complex.CauchyIntegral

/-!
# The Fredholm determinant is the exponential of the trace series

`mpow A n = A^{n+1}` for an infinite matrix with summable rows, `mtr A n = tr A^{n+1}`.

* `fdet_neg_smul_eq_exp`: `det (1 − z A) = exp (−∑ z^{n+1} tr(A^{n+1})/(n+1))` for `‖z‖ ∑ R < 1`.
* `fdet_neg_eq_exp`: `det (1 − A) = exp (−∑ tr(A^{n+1})/(n+1))` as soon as the trace series converges absolutely.

On the proof path: the trace series of Mayer's operator is a sum over the closed orbits of the billiard; this is the step that
turns it into the determinant.
-/

set_option autoImplicit false

noncomputable section

namespace RH.GravityLaw.ClassicalLimit

open scoped BigOperators Topology
open Filter

/-- `A^{n+1}` for an infinite matrix. -/
def mpow (A : ℕ → ℕ → ℂ) : ℕ → ℕ → ℕ → ℂ
  | 0 => A
  | n + 1 => fun i k => ∑' j, mpow A n i j * A j k

/-- `tr A^{n+1}`. -/
def mtr (A : ℕ → ℕ → ℂ) (n : ℕ) : ℂ := ∑' i, mpow A n i i

variable {A : ℕ → ℕ → ℂ} {R : ℕ → ℝ}

theorem RowBound.le_total (h : RowBound A R) (i : ℕ) : R i ≤ ∑' j, R j := h.sum.le_tsum i fun j _ => h.nonneg j

theorem RowBound.total_nonneg (h : RowBound A R) : 0 ≤ ∑' j, R j := tsum_nonneg h.nonneg

theorem RowBound.mul {B : ℕ → ℕ → ℂ} {Q : ℕ → ℝ} (hB : RowBound B Q) (h : RowBound A R) :
    RowBound (fun i k => ∑' j, B i j * A j k) fun i => Q i * ∑' j, R j := by
  have h2 : ∀ i, Summable fun p : ℕ × ℕ => ‖B i p.1‖ * ‖A p.1 p.2‖ := by
    intro i
    have h0 : 0 ≤ fun p : ℕ × ℕ => ‖B i p.1‖ * ‖A p.1 p.2‖ := fun p => mul_nonneg (norm_nonneg _) (norm_nonneg _)
    refine (summable_prod_of_nonneg h0).2 ⟨fun j => (h.row j).mul_left ‖B i j‖, ?_⟩
    have h1 : (fun j => ∑' k, ‖B i j‖ * ‖A j k‖) = fun j => ‖B i j‖ * ∑' k, ‖A j k‖ := funext fun j => tsum_mul_left
    show Summable fun j => ∑' k, ‖B i j‖ * ‖A j k‖
    rw [h1]
    refine Summable.of_nonneg_of_le (fun j => mul_nonneg (norm_nonneg _) (tsum_nonneg fun _ => norm_nonneg _))
      (fun j => mul_le_mul_of_nonneg_left ((h.le j).trans (h.le_total j)) (norm_nonneg _)) ((hB.row i).mul_right _)
  have h3 : ∀ i k, Summable fun j => ‖B i j‖ * ‖A j k‖ := fun i k =>
    ((h2 i).comp_injective (i := fun j => (j, k)) fun a b hab => (Prod.mk.inj hab).1)
  have h4 : ∀ i k, ‖∑' j, B i j * A j k‖ ≤ ∑' j, ‖B i j‖ * ‖A j k‖ := fun i k => by
    simp_rw [← norm_mul]
    exact norm_tsum_le_tsum_norm (by simpa only [norm_mul] using h3 i k)
  have h5 : ∀ i, Summable fun k => ∑' j, ‖B i j‖ * ‖A j k‖ := fun i => (h2 i).prod_symm.prod
  have h6 : ∀ i, Summable fun k => ‖∑' j, B i j * A j k‖ := fun i =>
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (h4 i) (h5 i)
  refine ⟨h6, fun i => ?_, hB.sum.mul_right _⟩
  calc ∑' k, ‖∑' j, B i j * A j k‖ ≤ ∑' k, ∑' j, ‖B i j‖ * ‖A j k‖ := (h6 i).tsum_le_tsum (h4 i) (h5 i)
    _ = ∑' j, ∑' k, ‖B i j‖ * ‖A j k‖ := Summable.tsum_comm (f := fun j k => ‖B i j‖ * ‖A j k‖) (h2 i)
    _ = ∑' j, ‖B i j‖ * ∑' k, ‖A j k‖ := by simp_rw [tsum_mul_left]
    _ ≤ ∑' j, ‖B i j‖ * ∑' j, R j := by
        have hs : Summable fun j => ‖B i j‖ * ∑' j, R j := (hB.row i).mul_right _
        exact Summable.tsum_le_tsum (fun j => mul_le_mul_of_nonneg_left ((h.le j).trans (h.le_total j)) (norm_nonneg _))
          (Summable.of_nonneg_of_le (fun j => mul_nonneg (norm_nonneg _) (tsum_nonneg fun _ => norm_nonneg _))
            (fun j => mul_le_mul_of_nonneg_left ((h.le j).trans (h.le_total j)) (norm_nonneg _)) hs) hs
    _ = (∑' j, ‖B i j‖) * ∑' j, R j := tsum_mul_right
    _ ≤ Q i * ∑' j, R j := mul_le_mul_of_nonneg_right (hB.le i) h.total_nonneg

theorem RowBound.mpow (h : RowBound A R) (n : ℕ) :
    RowBound (mpow A n) fun i => R i * (∑' j, R j) ^ n := by
  induction n with
  | zero => simpa [ClassicalLimit.mpow] using h
  | succ n ih => simpa [ClassicalLimit.mpow, pow_succ, mul_assoc] using ih.mul h

theorem RowBound.norm_mtr_le (h : RowBound A R) (n : ℕ) : ‖mtr A n‖ ≤ (∑' j, R j) ^ (n + 1) := by
  have h1 := h.mpow n
  refine (tsum_of_norm_bounded h1.sum.hasSum fun i => h1.entry_le i i).trans ?_
  rw [tsum_mul_right, pow_succ']

/-- `A` with every entry outside the `N × N` corner set to zero. -/
def trunc (A : ℕ → ℕ → ℂ) (N : ℕ) : ℕ → ℕ → ℂ := fun i k => if i < N ∧ k < N then A i k else 0

theorem RowBound.trunc (h : RowBound A R) (N : ℕ) : RowBound (trunc A N) R := by
  have h1 : ∀ i k, ‖ClassicalLimit.trunc A N i k‖ ≤ ‖A i k‖ := fun i k => by
    unfold ClassicalLimit.trunc; split_ifs <;> simp
  have h2 : ∀ i, Summable fun k => ‖ClassicalLimit.trunc A N i k‖ := fun i =>
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (h1 i) (h.row i)
  exact ⟨h2, fun i => ((h2 i).tsum_le_tsum (h1 i) (h.row i)).trans (h.le i), h.sum⟩

theorem mpow_trunc (A : ℕ → ℕ → ℂ) (N n i k : ℕ) :
    mpow (trunc A N) n i k = if h : i < N ∧ k < N then (corner A N ^ (n + 1)) ⟨i, h.1⟩ ⟨k, h.2⟩ else 0 := by
  induction n generalizing i k with
  | zero => simp only [mpow, trunc, zero_add, pow_one]; split_ifs <;> simp [corner]
  | succ n ih =>
    simp only [mpow]
    simp_rw [ih]
    by_cases h : i < N ∧ k < N
    · rw [dif_pos h, pow_succ _ (n + 1), Matrix.mul_apply, tsum_eq_sum (s := Finset.range N)]
      · rw [← Fin.sum_univ_eq_sum_range (fun j => (if h : i < N ∧ j < N then (corner A N ^ (n + 1)) ⟨i, h.1⟩ ⟨j, h.2⟩ else 0) *
          trunc A N j k) N]
        refine Finset.sum_congr rfl fun j _ => ?_
        simp [trunc, h.1, h.2, corner]
      · intro j hj
        have : ¬ j < N := by simpa using hj
        simp [this]
    · rw [dif_neg h]
      rw [show (fun j => (if h : i < N ∧ j < N then (corner A N ^ (n + 1)) ⟨i, h.1⟩ ⟨j, h.2⟩ else 0) * trunc A N j k) =
        fun _ => 0 from ?_, tsum_zero]
      funext j
      by_cases h1 : i < N
      · have : ¬ k < N := fun h2 => h ⟨h1, h2⟩
        simp [trunc, this]
      · simp [h1]

theorem mtr_trunc (A : ℕ → ℕ → ℂ) (N n : ℕ) : mtr (trunc A N) n = (corner A N ^ (n + 1)).trace := by
  rw [mtr, tsum_eq_sum (s := Finset.range N)]
  · rw [← Fin.sum_univ_eq_sum_range (fun i => mpow (trunc A N) n i i) N, Matrix.trace]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [mpow_trunc]; simp
  · intro i hi
    have : ¬ i < N := by simpa using hi
    rw [mpow_trunc]; simp [this]

theorem tendsto_mpow_trunc (h : RowBound A R) (n i k : ℕ) :
    Tendsto (fun N => mpow (trunc A N) n i k) atTop (𝓝 (mpow A n i k)) := by
  have h0 : ∀ i k, Tendsto (fun N => trunc A N i k) atTop (𝓝 (A i k)) := by
    intro i k
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_gt_atTop i, eventually_gt_atTop k] with N h1 h2
    simp [trunc, h1, h2]
  induction n generalizing i k with
  | zero => exact h0 i k
  | succ n ih =>
    simp only [mpow]
    refine tendsto_tsum_of_dominated_convergence (bound := fun j => R i * (∑' j, R j) ^ n * R j) (h.sum.mul_left _)
      (fun j => (ih i j).mul (h0 j k)) (Eventually.of_forall fun N j => ?_)
    rw [norm_mul]
    exact mul_le_mul (((h.trunc N).mpow n).entry_le i j) ((h.trunc N).entry_le j k) (norm_nonneg _)
      (((h.trunc N).mpow n).nonneg i)

theorem tendsto_mtr_trunc (h : RowBound A R) (n : ℕ) :
    Tendsto (fun N => mtr (trunc A N) n) atTop (𝓝 (mtr A n)) :=
  tendsto_tsum_of_dominated_convergence (h.mpow n).sum (fun i => tendsto_mpow_trunc h n i i)
    (Eventually.of_forall fun N i => ((h.trunc N).mpow n).entry_le i i)

section
attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra

theorem norm_corner_le (h : RowBound A R) (N : ℕ) : ‖corner A N‖ ≤ ∑' j, R j := by
  rw [Matrix.linfty_opNorm_def]
  have h0 := h.total_nonneg
  rw [← NNReal.coe_mk _ h0, NNReal.coe_le_coe]
  refine Finset.sup_le fun i _ => ?_
  rw [← NNReal.coe_le_coe]
  push_cast
  exact (h.fin_row i N).trans (h.le_total i)

/-- **`det (1 − z A) = exp (−∑ z^{n+1} tr(A^{n+1})/(n+1))` near `z = 0`.** -/
theorem fdet_neg_smul_eq_exp (h : RowBound A R) {z : ℂ} (hz : ‖z‖ * ∑' j, R j < 1) :
    fdet (fun i k => -z * A i k) = Complex.exp (-∑' n : ℕ, z ^ (n + 1) * mtr A n / (n + 1)) := by
  have h1 := tendsto_detN (h.smul (-z))
  have h2 : ∀ N, detN (fun i k => -z * A i k) N =
      Complex.exp (-∑' n : ℕ, z ^ (n + 1) * mtr (trunc A N) n / (n + 1)) := by
    intro N
    have e : 1 + corner (fun i k => -z * A i k) N = 1 - z • corner A N := by
      ext i j; simp [corner, sub_eq_add_neg]
    rw [detN, e, det_one_sub_eq_exp]
    · simp_rw [mtr_trunc]
    · exact (mul_le_mul_of_nonneg_left (norm_corner_le h N) (norm_nonneg _)).trans_lt hz
  refine tendsto_nhds_unique h1 ?_
  rw [show detN (fun i k => -z * A i k) = _ from funext h2]
  refine (Complex.continuous_exp.tendsto _).comp (Tendsto.neg ?_)
  have hg : Summable fun n : ℕ => (‖z‖ * ∑' j, R j) ^ (n + 1) :=
    (summable_nat_add_iff 1).2 (summable_geometric_of_lt_one (mul_nonneg (norm_nonneg _) h.total_nonneg) hz)
  refine tendsto_tsum_of_dominated_convergence hg
    (fun n => ((tendsto_mtr_trunc h n).const_mul _).div_const _) (Eventually.of_forall fun N n => ?_)
  rw [norm_div, norm_mul, norm_pow, mul_pow]
  have h3 : (1 : ℝ) ≤ ‖(n : ℂ) + 1‖ := by
    have : ‖(n : ℂ) + 1‖ = n + 1 := by exact_mod_cast Complex.norm_natCast (n + 1)
    rw [this]; linarith [(n.cast_nonneg : (0 : ℝ) ≤ n)]
  refine (div_le_self (by positivity) h3).trans ?_
  exact mul_le_mul_of_nonneg_left ((h.trunc N).norm_mtr_le n) (by positivity)

end

/-- **`det (1 − A) = exp (−∑ tr(A^{n+1})/(n+1))`** when the trace series converges absolutely. -/
theorem fdet_neg_eq_exp (h : RowBound A R) (hs : Summable fun n : ℕ => ‖mtr A n‖ / (n + 1)) :
    fdet (fun i k => -A i k) = Complex.exp (-∑' n : ℕ, mtr A n / (n + 1)) := by
  have hn : ∀ n : ℕ, ‖(n : ℂ) + 1‖ = n + 1 := fun n => by exact_mod_cast Complex.norm_natCast (n + 1)
  set D : ℂ → ℂ := fun z => fdet fun i k => -z * A i k with hD
  set G : ℂ → ℂ := fun z => Complex.exp (-∑' n : ℕ, z ^ (n + 1) * mtr A n / (n + 1)) with hG
  have hDd : Differentiable ℂ D := by
    intro z₀
    have h1 : DifferentiableOn ℂ D (Metric.ball z₀ 1) := by
      refine differentiableOn_fdet (R := fun i => (‖z₀‖ + 1) * R i) Metric.isOpen_ball (fun z hz => ?_) (fun i k => ?_)
      · have h2 := h.smul (-z)
        refine ⟨h2.row, fun i => (h2.le i).trans ?_, h.sum.mul_left _⟩
        refine mul_le_mul_of_nonneg_right ?_ (h.nonneg i)
        rw [mem_ball_iff_norm] at hz
        rw [norm_neg]
        linarith [norm_sub_norm_le z z₀]
      · fun_prop
    exact h1.differentiableAt (Metric.ball_mem_nhds _ one_pos)
  have hb : ∀ (n : ℕ) (z : ℂ), z ∈ Metric.closedBall (0 : ℂ) 1 →
      ‖z ^ (n + 1) * mtr A n / (n + 1)‖ ≤ ‖mtr A n‖ / (n + 1) := by
    intro n z hz
    rw [mem_closedBall_zero_iff] at hz
    rw [norm_div, norm_mul, norm_pow, hn]
    have : ‖z‖ ^ (n + 1) ≤ 1 := pow_le_one₀ (norm_nonneg _) hz
    gcongr
    exact mul_le_of_le_one_left (norm_nonneg _) this
  have hGc : ContinuousOn G (Metric.closedBall 0 1) :=
    Complex.continuous_exp.comp_continuousOn
      (continuousOn_tsum (fun n => by fun_prop) hs hb).neg
  have hGd : DifferentiableOn ℂ G (Metric.ball 0 1) := by
    refine DifferentiableOn.cexp (DifferentiableOn.neg ?_)
    exact Complex.differentiableOn_tsum_of_summable_norm hs (fun n => by fun_prop) Metric.isOpen_ball
      fun n z hz => hb n z (Metric.ball_subset_closedBall hz)
  have hev : D =ᶠ[𝓝 0] G := by
    have hc : ContinuousAt (fun z : ℂ => ‖z‖ * ∑' j, R j) 0 := by fun_prop
    filter_upwards [hc.eventually_lt continuousAt_const (by simp : ‖(0 : ℂ)‖ * ∑' j, R j < 1)] with z hz
    exact fdet_neg_smul_eq_exp h hz
  have heq : Set.EqOn D G (Metric.ball 0 1) :=
    (hDd.differentiableOn.analyticOnNhd Metric.isOpen_ball).eqOn_of_preconnected_of_eventuallyEq
      (hGd.analyticOnNhd Metric.isOpen_ball) (convex_ball (0 : ℂ) 1).isPreconnected (Metric.mem_ball_self one_pos) hev
  have hcl : Set.EqOn D G (Metric.closedBall 0 1) := by
    rw [← closure_ball (0 : ℂ) one_ne_zero]
    refine heq.of_subset_closure hDd.continuous.continuousOn ?_ subset_closure subset_rfl
    rw [closure_ball (0 : ℂ) one_ne_zero]
    exact hGc
  have := hcl (show (1 : ℂ) ∈ Metric.closedBall 0 1 by simp)
  simpa [hD, hG] using this

end RH.GravityLaw.ClassicalLimit
