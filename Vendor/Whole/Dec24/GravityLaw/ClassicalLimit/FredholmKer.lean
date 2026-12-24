import Vendor.Whole.Dec24.GravityLaw.ClassicalLimit.Kernel
import Vendor.Whole.Dec24.GravityLaw.ClassicalLimit.DiscSpace
import Mathlib.Analysis.Normed.Operator.Compact.FredholmAlternative

/-!
# The Fredholm alternative for the determinant

`exists_ker_of_fdet_eq_zero`: if the matrix `A` is bounded by a product `aᵢ bₖ` of summable sequences and `det (1 + A) = 0`, then
`1 + A` has a null vector in `ℓ¹`. It is the converse of `fdet_eq_zero`.

On the proof path: it shows that the regularised determinants of Mayer's operator do not vanish at `s = ½` and `s = 0`, so that
the poles of `det (1 ∓ L_s)` there are real.
-/

set_option autoImplicit false

noncomputable section

namespace RH.GravityLaw.ClassicalLimit

open scoped BigOperators Topology
open Filter

/-- An operator on `W` with summable rows is compact. -/
theorem isCompactOperator_of_rowBound {T : W →L[ℂ] W} {R : ℕ → ℝ} (h : RowBound (entry T) R) : IsCompactOperator T := by
  have hφ : ∀ i, ‖(ev i).comp T‖ ≤ R i := fun i => by
    refine ContinuousLinearMap.opNorm_le_bound _ (h.nonneg i) fun a => ?_
    have h1 := hasSum_apply T a i
    show ‖T a i‖ ≤ _
    rw [← h1.tsum_eq, norm_W, ← tsum_mul_left]
    refine tsum_of_norm_bounded ((summable_W a).mul_left (R i)).hasSum fun k => ?_
    rw [norm_mul, mul_comm]
    exact mul_le_mul_of_nonneg_right (h.entry_le i k) (norm_nonneg _)
  set F : ℕ → W →L[ℂ] W := fun i => ((ev i).comp T).smulRight (e i) with hF
  have hs : Summable F := Summable.of_norm_bounded h.sum fun i => by
    rw [hF, ContinuousLinearMap.norm_smulRight_apply, norm_e, mul_one]; exact hφ i
  have hT : HasSum F T := by
    have h1 : ∑' i, F i = T := by
      ext1 v
      have h2 := (ContinuousLinearMap.apply ℂ W v).hasSum hs.hasSum
      exact h2.unique (by simpa [hF] using hasSum_e (T v))
    rw [← h1]; exact hs.hasSum
  refine isCompactOperator_of_tendsto hT (Eventually.of_forall fun S => ?_)
  classical
  induction S using Finset.induction_on with
  | empty => simpa using (isCompactOperator_zero : IsCompactOperator (0 : W → W))
  | insert i S hi ih =>
    rw [Finset.sum_insert hi]
    have h1 : IsCompactOperator (F i) := by
      have h2 := ((isCompactOperator_id (E := ℂ)).clm_comp (ContinuousLinearMap.toSpanSingleton ℂ (e i))).comp_clm
        ((ev i).comp T)
      exact h2
    exact h1.add ih

/-- **The converse of `fdet_eq_zero`.** -/
theorem exists_ker_of_fdet_eq_zero {A : ℕ → ℕ → ℂ} {a b : ℕ → ℝ} (ha : Summable a) (hb : Summable b)
    (ha0 : ∀ i, 0 ≤ a i) (hb0 : ∀ k, 0 ≤ b k) (hA : ∀ i k, ‖A i k‖ ≤ a i * b k) (h0 : fdet A = 0) :
    ∃ v : W, v ≠ 0 ∧ ∀ i, v i + ∑' k, A i k * v k = 0 := by
  have hcol : ∀ k, Summable fun i => ‖A i k‖ := fun k =>
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun i => hA i k) (ha.mul_right _)
  set α := ∑' i, a i with hα
  have hα0 : 0 ≤ α := tsum_nonneg ha0
  have hcn : ∀ k, ‖mkW (fun i => A i k) (hcol k)‖ ≤ α * b k := fun k => by
    rw [norm_W, hα, ← tsum_mul_right]
    exact (hcol k).tsum_le_tsum (fun i => hA i k) (ha.mul_right _)
  set β := ∑' k, b k with hβ
  have hble : ∀ k, b k ≤ β := fun k => hb.le_tsum k fun _ _ => hb0 _
  have hcn' : ∀ k, ‖mkW (fun i => A i k) (hcol k)‖ ≤ α * β := fun k =>
    (hcn k).trans (mul_le_mul_of_nonneg_left (hble k) hα0)
  set T : W →L[ℂ] W := ofCol _ _ hcn' with hT
  have hTe : ∀ k, T (e k) = mkW (fun i => A i k) (hcol k) := fun k => ofCol_e _ _ hcn' k
  have hent : entry T = A := by funext i k; rw [entry, hTe]; rfl
  have hRB : RowBound A fun i => a i * ∑' k, b k := rowBound_of_prod ha hb hA
  have hcomp : IsCompactOperator T := isCompactOperator_of_rowBound (hent ▸ hRB)
  rcases hcomp.hasEigenvalue_or_mem_resolventSet (μ := -1) (by norm_num) with h | h
  · obtain ⟨v, hv⟩ := h.exists_hasEigenvector
    refine ⟨v, hv.2, fun i => ?_⟩
    have h1 : T v = (-1 : ℂ) • v := hv.apply_eq_smul
    have h2 := (hasSum_apply T v i).tsum_eq
    rw [hent, h1] at h2
    rw [tsum_congr fun k => mul_comm (A i k) (v k), h2]
    show v i + (-1 : ℂ) • v i = 0
    simp
  · exfalso
    -- the inverse of `1 + T`
    have hu : IsUnit (1 + T) := by
      have h1 := (spectrum.mem_resolventSet_iff.1 h).neg
      have e1 : -(algebraMap ℂ (W →L[ℂ] W) (-1) - T) = 1 + T := by
        rw [map_neg, map_one]; abel
      rwa [e1] at h1
    obtain ⟨u, hu⟩ := hu
    set S : W →L[ℂ] W := ↑u⁻¹ with hS
    have h1 : (1 + T) * S = 1 := by rw [← hu, hS]; exact u.mul_inv
    have h2 : S * (1 + T) = 1 := by rw [← hu, hS]; exact u.inv_mul
    set B : W →L[ℂ] W := -(S * T) with hB
    have hSB : S = 1 + B := by
      rw [hB]
      have : S + S * T = 1 := by rw [← h2]; noncomm_ring
      rw [← this]; abel
    have h3 : T + B + T * B = 0 := by
      rw [hSB] at h1
      have : (1 + T) * (1 + B) = 1 + (T + B + T * B) := by noncomm_ring
      rw [this] at h1
      simpa using h1
    set γ := ‖S‖ * α with hγ
    have hγ0 : 0 ≤ γ := by positivity
    have hBe : ∀ k, ‖B (e k)‖ ≤ γ * b k := fun k => by
      have : B (e k) = -(S (T (e k))) := rfl
      rw [this, norm_neg, hγ, mul_assoc]
      refine (S.le_opNorm _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
      rw [hTe]; exact hcn k
    have hBt : RowBound (fun k i => entry B i k) fun k => γ * b k :=
      ⟨fun k => summable_W (B (e k)), fun k => (norm_W (B (e k))).symm.le.trans (hBe k), hb.mul_left _⟩
    have hBle : ∀ i k, ‖entry B i k‖ ≤ γ * b k := fun i k => hBt.entry_le k i
    -- the product of the corners
    set C : ℕ → ℕ → ℕ → ℂ := fun N i k => A i k + entry B i k + ∑ j ∈ Finset.range N, A i j * entry B j k with hC
    have hprod : ∀ N, detN A N * detN (fun k i => entry B i k) N = detN (C N) N := fun N => by
      have e1 : detN (fun k i => entry B i k) N = (1 + corner (entry B) N).det := by
        rw [detN, ← Matrix.det_transpose]
        congr 1
        rw [Matrix.transpose_add, Matrix.transpose_one]; rfl
      rw [e1, detN, detN, ← Matrix.det_mul]
      congr 1
      have e2 : (1 + corner A N) * (1 + corner (entry B) N) = 1 + (corner A N + corner (entry B) N + corner A N * corner (entry B) N) := by
        noncomm_ring
      rw [e2]
      congr 1
      ext i k
      simp only [corner, Matrix.add_apply, Matrix.of_apply, Matrix.mul_apply, hC]
      rw [Fin.sum_univ_eq_sum_range (fun j => A i j * entry B j k) N]
    set ε : ℕ → ℝ := fun N => ∑' j, b (j + N) with hε
    have hε0 : ∀ N, 0 ≤ ε N := fun N => tsum_nonneg fun _ => hb0 _
    have hεt : Tendsto ε atTop (𝓝 0) := tendsto_sum_nat_add b
    have hCle : ∀ N i k, ‖C N i k‖ ≤ a i * (γ * ε N * b k) := fun N i k => by
      have h4 : A i k + entry B i k + ∑' j, A i j * entry B j k = 0 := by
        have := congrArg (fun X : W →L[ℂ] W => entry X i k) h3
        have e3 : entry (T + B + T * B) i k = entry T i k + entry B i k + entry (T * B) i k := rfl
        rw [e3, entry_mul, hent] at this
        exact this
      have hsm : Summable fun j => A i j * entry B j k := by
        refine Summable.of_norm_bounded ((hb.mul_left (a i)).mul_right (γ * b k)) fun j => ?_
        rw [norm_mul]
        exact mul_le_mul (hA i j) (hBle j k) (norm_nonneg _) (mul_nonneg (ha0 i) (hb0 j))
      have h5 : C N i k = -∑' j, A i (j + N) * entry B (j + N) k := by
        rw [← hsm.sum_add_tsum_nat_add N] at h4
        show A i k + entry B i k + ∑ j ∈ Finset.range N, A i j * entry B j k = _
        linear_combination h4
      rw [h5, norm_neg]
      have h6 : HasSum (fun j => a i * b (j + N) * (γ * b k)) (a i * ε N * (γ * b k)) :=
        ((((summable_nat_add_iff N).2 hb).hasSum).mul_left _).mul_right _
      refine (tsum_of_norm_bounded h6 fun j => ?_).trans (le_of_eq (by ring))
      rw [norm_mul]
      exact mul_le_mul (hA _ _) (hBle _ _) (norm_nonneg _) (mul_nonneg (ha0 i) (hb0 _))
    have hCR : ∀ N, RowBound (C N) fun i => a i * ∑' k, γ * ε N * b k := fun N =>
      rowBound_of_prod ha (hb.mul_left _) (hCle N)
    have hCs : ∀ N, ∑' i, a i * ∑' k, γ * ε N * b k = α * (γ * β) * ε N := fun N => by
      rw [tsum_mul_right, tsum_mul_left]; ring
    have hlim : Tendsto (fun N => detN (C N) N) atTop (𝓝 1) := by
      rw [tendsto_iff_norm_sub_tendsto_zero]
      have h7 : Tendsto (fun N => Real.exp (α * (γ * β) * ε N) * (α * (γ * β) * ε N)) atTop (𝓝 0) := by
        have h8 : Tendsto (fun N => α * (γ * β) * ε N) atTop (𝓝 0) := by simpa using hεt.const_mul (α * (γ * β))
        simpa using ((Real.continuous_exp.tendsto 0).comp h8).mul h8
      refine squeeze_zero (fun _ => norm_nonneg _) (fun N => ?_) h7
      rw [detN_eq_sum, add_sub_cancel_left]
      refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun n _ => norm_lastRow_le (hCR N) n).trans ?_)
      rw [← Finset.mul_sum, hCs]
      refine mul_le_mul_of_nonneg_left ?_ (Real.exp_nonneg _)
      rw [← hCs]
      exact (hCR N).sum.sum_le_tsum _ fun i _ => (hCR N).nonneg i
    have h9 := (tendsto_detN hRB).mul (tendsto_detN hBt)
    rw [h0, zero_mul] at h9
    exact zero_ne_one (tendsto_nhds_unique h9 (hlim.congr fun N => (hprod N).symm))

end RH.GravityLaw.ClassicalLimit
