import Vendor.Whole.Dec24.GravityLaw.ClassicalLimit.InfiniteDet
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Analysis.Complex.CauchyIntegral

/-!
# A null vector makes the Fredholm determinant vanish, and coefficients depend holomorphically on a parameter

* `fdet_eq_zero`: if `v ≠ 0` tends to zero and `v + A v = 0` for a matrix with summable rows, then `det (1 + A) = 0`.
* `analytic_iteratedDeriv`: the iterated derivatives in the second variable of an analytic function of two variables are
  analytic in both.

On the proof path: the first turns an eigenfunction of Mayer's operator into a zero of its determinant, the second makes the
determinant holomorphic in `s`.
-/

set_option autoImplicit false

noncomputable section

namespace RH.GravityLaw.ClassicalLimit

open scoped BigOperators Topology
open Filter

variable {A : ℕ → ℕ → ℂ} {R : ℕ → ℝ}

theorem rowBound_of_prod {A : ℕ → ℕ → ℂ} {a b : ℕ → ℝ} (ha : Summable a) (hb : Summable b)
    (h : ∀ i k, ‖A i k‖ ≤ a i * b k) : RowBound A fun i => a i * ∑' k, b k := by
  have h1 : ∀ i, HasSum (fun k => a i * b k) (a i * ∑' k, b k) := fun i => hb.hasSum.mul_left _
  have h2 : ∀ i, Summable fun k => ‖A i k‖ := fun i =>
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (h i) (h1 i).summable
  refine ⟨h2, fun i => ?_, ha.mul_right _⟩
  rw [← (h1 i).tsum_eq]
  exact (h2 i).tsum_le_tsum (h i) (h1 i).summable

/-- The cofactors of `1 + A_N` are bounded uniformly in `N`. -/
theorem norm_adjugate_le (h : RowBound A R) (N : ℕ) (j i : Fin N) :
    ‖(1 + corner A N).adjugate j i‖ ≤ Real.exp (∑' l, R l) := by
  rw [Matrix.adjugate_apply]
  refine (norm_det_le_prod_rows _).trans ?_
  have h1 : ∀ l : Fin N, ∑ k, ‖(1 + corner A N).updateRow i (Pi.single j 1) l k‖ ≤ Real.exp (R l) := by
    intro l
    by_cases hl : l = i
    · subst hl
      simp only [Matrix.updateRow_self]
      rw [Finset.sum_eq_single j]
      · simpa using h.nonneg l
      · intro b _ hb; simp [hb]
      · simp
    · simp only [Matrix.updateRow_ne hl]
      have e1 : ∑ k, ‖(1 : Matrix (Fin N) (Fin N) ℂ) l k‖ = 1 := by
        rw [Finset.sum_eq_single l]
        · simp
        · intro b _ hb; simp [hb.symm]
        · simp
      refine (Finset.sum_le_sum fun k _ => norm_add_le _ _).trans ?_
      rw [Finset.sum_add_distrib, e1]
      have := h.fin_row l N
      simp only [corner, Matrix.of_apply]
      linarith [Real.add_one_le_exp (R l)]
  refine (Finset.prod_le_prod (fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _) fun l _ => h1 l).trans ?_
  rw [← Real.exp_sum, Fin.sum_univ_eq_sum_range R N]
  exact Real.exp_le_exp.2 (h.sum.sum_le_tsum _ fun i _ => h.nonneg i)

/-- **A null vector of `1 + A` makes `det (1 + A)` vanish.** -/
theorem fdet_eq_zero (h : RowBound A R) {v : ℕ → ℂ} (hv : Tendsto v atTop (𝓝 0)) (hv0 : ∃ j, v j ≠ 0)
    (hker : ∀ i, v i + ∑' k, A i k * v k = 0) : fdet A = 0 := by
  obtain ⟨j, hj⟩ := hv0
  -- `det (1 + A_N) v_j → 0`
  have hbdd : ∃ C, ∀ k, ‖v k‖ ≤ C := by
    obtain ⟨C, hC⟩ := (Metric.isBounded_range_of_tendsto v hv).exists_norm_le
    exact ⟨C, fun k => hC _ ⟨k, rfl⟩⟩
  obtain ⟨C, hC⟩ := hbdd
  have hsum : ∀ i, Summable fun k => A i k * v k := fun i =>
    Summable.of_norm_bounded ((h.row i).mul_right C) fun k => by
      rw [norm_mul]; exact mul_le_mul_of_nonneg_left (hC k) (norm_nonneg _)
  have hkey : ∀ ε : ℝ, 0 < ε → ∀ᶠ N in atTop, ‖detN A N * v j‖ ≤ Real.exp (∑' l, R l) * ((∑' l, R l) * ε) := by
    intro ε hε
    obtain ⟨M, hM⟩ := Metric.tendsto_atTop.1 hv ε hε
    filter_upwards [eventually_gt_atTop j, eventually_ge_atTop M] with N hjN hMN
    set B : Matrix (Fin N) (Fin N) ℂ := 1 + corner A N with hB
    set u : Fin N → ℂ := fun k => v k with hu
    have hρ : ∀ i : Fin N, ‖(B.mulVec u) i‖ ≤ R i * ε := by
      intro i
      have h1 : (B.mulVec u) i = -∑' k, A i (k + N) * v (k + N) := by
        have h2 := (hsum i).sum_add_tsum_nat_add N
        have h3 := hker i
        rw [hB, Matrix.add_mulVec, Matrix.one_mulVec]
        have h4 : (corner A N).mulVec u i = ∑ k ∈ Finset.range N, A i k * v k := by
          rw [Matrix.mulVec, dotProduct, ← Fin.sum_univ_eq_sum_range (fun k => A i k * v k) N]
          rfl
        rw [Pi.add_apply, h4]
        simp only [hu]
        linear_combination h3 + h2
      rw [h1, norm_neg]
      have h5 : Summable fun k => ‖A i (k + N)‖ * ε := ((summable_nat_add_iff N).2 (h.row i)).mul_right ε
      refine (tsum_of_norm_bounded h5.hasSum fun k => ?_).trans ?_
      · rw [norm_mul]
        have := hM (k + N) (by omega)
        rw [dist_zero_right] at this
        exact mul_le_mul_of_nonneg_left this.le (norm_nonneg _)
      · rw [tsum_mul_right]
        refine mul_le_mul_of_nonneg_right ?_ hε.le
        have h6 := (h.row i).sum_add_tsum_nat_add N
        have h7 : 0 ≤ ∑ k ∈ Finset.range N, ‖A i k‖ := Finset.sum_nonneg fun _ _ => norm_nonneg _
        linarith [h.le i]
    have h2 : B.adjugate.mulVec (B.mulVec u) = B.det • u := by
      rw [Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec]
    have h3 := congrFun h2 ⟨j, hjN⟩
    have h4 : detN A N * v j = ∑ i, B.adjugate ⟨j, hjN⟩ i * (B.mulVec u) i := by
      rw [Pi.smul_apply, smul_eq_mul] at h3
      exact h3.symm
    rw [h4]
    refine (norm_sum_le _ _).trans ?_
    calc ∑ i, ‖B.adjugate ⟨j, hjN⟩ i * (B.mulVec u) i‖ ≤ ∑ i : Fin N, Real.exp (∑' l, R l) * (R i * ε) :=
          Finset.sum_le_sum fun i _ => by
            rw [norm_mul]
            exact mul_le_mul (norm_adjugate_le h N _ i) (hρ i) (norm_nonneg _) (Real.exp_nonneg _)
      _ = Real.exp (∑' l, R l) * ((∑ i : Fin N, R i) * ε) := by rw [← Finset.mul_sum, Finset.sum_mul]
      _ ≤ _ := by
          rw [Fin.sum_univ_eq_sum_range R N]
          have := h.sum.sum_le_tsum (Finset.range N) fun i _ => h.nonneg i
          gcongr
  have h0 : Tendsto (fun N => detN A N * v j) atTop (𝓝 0) := by
    rw [Metric.tendsto_nhds]
    intro η hη
    have hT : 0 ≤ ∑' l, R l := tsum_nonneg h.nonneg
    set K := Real.exp (∑' l, R l) * ((∑' l, R l) + 1) with hK
    have hK0 : 0 < K := by positivity
    filter_upwards [hkey (η / (2 * K)) (by positivity)] with N hN
    rw [dist_zero_right]
    refine hN.trans_lt ?_
    have h1 : Real.exp (∑' l, R l) * ((∑' l, R l) * (η / (2 * K))) ≤ K * (η / (2 * K)) := by
      rw [hK, mul_assoc]
      have : 0 ≤ η / (2 * K) := by positivity
      refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (by linarith) (by rw [← hK]; exact this)) (Real.exp_nonneg _)
    have h2 : K * (η / (2 * K)) = η / 2 := by field_simp
    linarith
  have h1 := tendsto_nhds_unique ((tendsto_detN h).mul_const (v j)) h0
  exact (mul_eq_zero.1 h1).resolve_right hj

/-- **Iterated partial derivatives of an analytic function of two variables are analytic.** -/
theorem analytic_iteratedDeriv {F : ℂ × ℂ → ℂ} {V : Set (ℂ × ℂ)} (hF : AnalyticOnNhd ℂ F V) (j : ℕ) :
    AnalyticOnNhd ℂ (fun p : ℂ × ℂ => iteratedDeriv j (fun t => F (p.1, t)) p.2) V := by
  induction j with
  | zero => simpa using! hF
  | succ j ih =>
    have h1 : ∀ p ∈ V, iteratedDeriv (j + 1) (fun t => F (p.1, t)) p.2 =
        fderiv ℂ (fun p : ℂ × ℂ => iteratedDeriv j (fun t => F (p.1, t)) p.2) p (0, 1) := by
      intro p hp
      rw [iteratedDeriv_succ]
      have h2 := (ih p hp).differentiableAt.hasFDerivAt
      have h3 : HasDerivAt (fun t : ℂ => (p.1, t)) ((0 : ℂ), (1 : ℂ)) p.2 :=
        (hasDerivAt_const p.2 p.1).prodMk (hasDerivAt_id p.2)
      exact (HasFDerivAt.comp_hasDerivAt p.2 (f := fun t : ℂ => (p.1, t)) h2 h3).deriv
    intro p hp
    have h4 : AnalyticAt ℂ (fun p => fderiv ℂ (fun p : ℂ × ℂ => iteratedDeriv j (fun t => F (p.1, t)) p.2) p (0, 1)) p :=
      ((ContinuousLinearMap.apply ℂ ℂ ((0 : ℂ), (1 : ℂ))).analyticAt _).comp (ih p hp).fderiv
    refine h4.congr ?_
    have h5 : ∀ᶠ q in 𝓝 p, AnalyticAt ℂ F q ∧
        AnalyticAt ℂ (fun p : ℂ × ℂ => iteratedDeriv j (fun t => F (p.1, t)) p.2) q :=
      (hF p hp).eventually_analyticAt.and (ih p hp).eventually_analyticAt
    filter_upwards [h5] with q hq
    rw [iteratedDeriv_succ]
    have h2 := hq.2.differentiableAt.hasFDerivAt
    have h3 : HasDerivAt (fun t : ℂ => (q.1, t)) ((0 : ℂ), (1 : ℂ)) q.2 :=
      (hasDerivAt_const q.2 q.1).prodMk (hasDerivAt_id q.2)
    exact (HasFDerivAt.comp_hasDerivAt q.2 (f := fun t : ℂ => (q.1, t)) h2 h3).deriv.symm

end RH.GravityLaw.ClassicalLimit
