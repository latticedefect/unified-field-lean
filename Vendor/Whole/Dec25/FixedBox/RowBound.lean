import Vendor.Whole.Dec25.YmChainJoins.LoopCut
import Vendor.Whole.Dec23.OneBox.BoxFlux
import Vendor.Whole.Dec23.TransferOperator.KernelChain

/-!
# Each eigenvalue of the transfer operator is at most a power of the one-plaquette integral

`linkWeight N β = ∫ exp(-β plaq g) dg`. Between two slices each spatial link of the second one lies in exactly one time
plaquette of its own, so integrating the second slice out gives one factor `linkWeight` for each spatial link:

* `row_le`: `∫ K(U, V) dV ≤ linkWeight N β ^ (3|S|)` for every slice `U`.
* `eigen_le`: so every eigenvalue is at most that (at the maximum of a continuous eigenfunction).
* **`boxZ_double_le_row`**: `Z(2n, a, b, c) ≤ (linkWeight N β ^ (3abc)) ^ n · Z(n, a, b, c)` for `n ≥ 2`, `β ≥ 0`.

Used by name: `siteKernel`, `stepKernel`, `exists_continuous_eigen`, `hasSum_eigenvalues`, `swapF`, `boxZ_time`, `siteZ_time`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 800000

namespace RH.FixedBox

open MeasureTheory StatementsV3 Filter RH.TransferOperator RH.OneBox RH.YmChainJoins

/-- The weight of one plaquette integrated over one link. -/
noncomputable def linkWeight (N : ℕ) (β : ℝ) : ℝ := ∫ g, Real.exp (-(β * plaq N g)) ∂sunHaar N

theorem linkWeight_nonneg (N : ℕ) (β : ℝ) : 0 ≤ linkWeight N β := integral_nonneg fun _ => (Real.exp_pos _).le

section row

variable {N : ℕ} {S : Type} [Fintype S] (sh : Fin 3 → S → S)

theorem integral_tAct (β : ℝ) (U : Links N S) (W : Rungs N S) :
    ∫ V, Real.exp (-(β * tAct sh U W V)) ∂linkHaar N S = linkWeight N β ^ (3 * Fintype.card S) := by
  have h1 : ∀ V : Links N S, Real.exp (-(β * tAct sh U W V)) =
      ∏ x : S, ∏ i : Fin 3, Real.exp (-(β * plaq N (W x * V x i * ((W (sh i x))⁻¹ * (U x i)⁻¹)))) := fun V => by
    simp only [← Real.exp_sum, tAct, tPlaq, Finset.mul_sum, Finset.sum_neg_distrib, mul_assoc]
  have h2 : ∀ a b : SUN N, ∫ g, Real.exp (-(β * plaq N (a * g * b))) ∂sunHaar N = linkWeight N β := fun a b => by
    rw [integral_mul_left_eq_self (μ := sunHaar N) (fun g => Real.exp (-(β * plaq N (g * b)))) a,
      integral_mul_right_eq_self (μ := sunHaar N) (fun g => Real.exp (-(β * plaq N g))) b]
    rfl
  simp only [h1]
  unfold linkHaar
  rw [integral_fintype_prod_eq_prod (𝕜 := ℝ) (fun (x : S) (y : Fin 3 → SUN N) =>
    ∏ i : Fin 3, Real.exp (-(β * plaq N (W x * y i * ((W (sh i x))⁻¹ * (U x i)⁻¹)))))]
  have h3 : ∀ x : S, ∫ y : Fin 3 → SUN N, ∏ i : Fin 3, Real.exp (-(β * plaq N (W x * y i * ((W (sh i x))⁻¹ * (U x i)⁻¹))))
      ∂(Measure.pi fun _ : Fin 3 => sunHaar N) = linkWeight N β ^ 3 := fun x => by
    rw [integral_fintype_prod_eq_prod (𝕜 := ℝ) (fun (i : Fin 3) (g : SUN N) =>
      Real.exp (-(β * plaq N (W x * g * ((W (sh i x))⁻¹ * (U x i)⁻¹)))))]
    simp only [h2]
    simp
  simp only [h3]
  rw [Finset.prod_const, Finset.card_univ, ← pow_mul]

theorem continuous_stepPair (β : ℝ) (U : Links N S) :
    Continuous fun p : Links N S × Rungs N S => Real.exp (-(β * tAct sh U p.2 p.1)) := by
  have h1 : Continuous fun p : Links N S × Rungs N S => tAct sh U p.2 p.1 := by
    unfold tAct tPlaq
    refine continuous_finsetSum _ fun x _ => continuous_finsetSum _ fun i _ => ?_
    refine (continuous_plaq N).comp ?_
    have a1 : ∀ y, Continuous fun p : Links N S × Rungs N S => p.2 y := fun y => (continuous_apply y).comp continuous_snd
    have a2 : Continuous fun p : Links N S × Rungs N S => p.1 x i :=
      (continuous_apply i).comp ((continuous_apply x).comp continuous_fst)
    exact (((a1 x).mul a2).mul (a1 (sh i x)).inv).mul continuous_const
  exact Real.continuous_exp.comp (continuous_const.mul h1).neg

theorem continuous_row (β : ℝ) (U : Links N S) : Continuous fun V : Links N S => siteKernel N sh β (U, V) := by
  have h1 : Continuous (siteKernel N sh β) := ContinuousMap.continuous _
  have h2 : Continuous fun V : Links N S => (U, V) := Continuous.prodMk_right U
  exact Continuous.comp (g := siteKernel N sh β) h1 h2

/-- **The integral of a row of the transfer kernel.** -/
theorem row_le {β : ℝ} (hβ : 0 ≤ β) (U : Links N S) :
    ∫ V, siteKernel N sh β (U, V) ∂linkHaar N S ≤ linkWeight N β ^ (3 * Fintype.card S) := by
  let F : Links N S → Rungs N S → ℝ := fun V W => Real.exp (-(β * tAct sh U W V))
  have hF : Continuous fun p : Links N S × Rungs N S => F p.1 p.2 := continuous_stepPair sh β U
  have hG : Continuous fun V => ∫ W, F V W ∂rungHaar N S := contF (rungHaar N S) hF
  have h1 : ∫ V, ∫ W, F V W ∂rungHaar N S ∂linkHaar N S = linkWeight N β ^ (3 * Fintype.card S) := by
    refine (swapF (α := linkHaar N S) (β := rungHaar N S) hF).trans ?_
    have h : ∀ W, ∫ V, F V W ∂linkHaar N S = linkWeight N β ^ (3 * Fintype.card S) := integral_tAct sh β U
    simp only [h]
    rw [integral_const, probReal_univ, one_smul]
  rw [← h1]
  have he : ∀ U : Links N S, Real.exp (-(β / 2 * sAct sh U)) ≤ 1 := fun U =>
    Real.exp_le_one_iff.2 (neg_nonpos.2 (mul_nonneg (by linarith) (sAct_nonneg sh U)))
  refine integral_mono (cint _ (continuous_row sh β U)) (cint _ hG) fun V => ?_
  have h0 := (stepKernel_pos (sh := sh) β U V).le
  have h2 : siteKernel N sh β (U, V) ≤ stepKernel sh β U V := by
    rw [siteKernel_apply]
    calc _ ≤ 1 * stepKernel sh β U V * 1 := mul_le_mul (mul_le_mul_of_nonneg_right (he U) h0) (he V)
          (Real.exp_pos _).le (by positivity)
      _ = _ := by rw [one_mul, mul_one]
  exact h2

/-- **Every eigenvalue is at most the largest row integral.** -/
theorem eigen_le {β : ℝ} (hβ : 0 ≤ β) {e : L2 (linkHaar N S)} (he1 : ‖e‖ = 1) {κ : ℝ}
    (he : kerOp (linkHaar N S) (siteKernel N sh β) e = κ • e) : κ ≤ linkWeight N β ^ (3 * Fintype.card S) := by
  have hR : 0 ≤ linkWeight N β ^ (3 * Fintype.card S) := pow_nonneg (linkWeight_nonneg N β) _
  rcases le_or_gt κ 0 with h0 | h0
  · exact h0.trans hR
  obtain ⟨f, hf, hfe⟩ := exists_continuous_eigen (linkHaar N S) (siteKernel N sh β) h0.ne' he
  obtain ⟨x, -, hx⟩ := isCompact_univ.exists_isMaxOn (Set.univ_nonempty (α := Links N S))
    (f.continuous.abs.continuousOn)
  have hmax : ∀ y, |f y| ≤ |f x| := fun y => hx (Set.mem_univ y)
  have hpos : 0 < |f x| := by
    rcases (abs_nonneg (f x)).lt_or_eq with h | h
    · exact h
    · have hz : f = 0 := ContinuousMap.ext fun y => abs_nonpos_iff.1 ((hmax y).trans h.symm.le)
      rw [hz] at hf
      have : e = 0 := by rw [← hf]; exact map_zero (ContinuousMap.toLp 2 (linkHaar N S) ℝ)
      rw [this, norm_zero] at he1
      exact absurd he1 zero_ne_one
  have hrow : Continuous fun V => siteKernel N sh β (x, V) := continuous_row sh β x
  have h1 : κ * f x = ∫ V, siteKernel N sh β (x, V) * f V ∂linkHaar N S := by
    rw [← act_apply, hfe]; rfl
  have h2 : κ * |f x| ≤ linkWeight N β ^ (3 * Fintype.card S) * |f x| := by
    calc κ * |f x| = |κ * f x| := by rw [abs_mul, abs_of_pos h0]
      _ ≤ ∫ V, |siteKernel N sh β (x, V) * f V| ∂linkHaar N S := by rw [h1]; exact abs_integral_le_integral_abs
      _ ≤ ∫ V, siteKernel N sh β (x, V) * |f x| ∂linkHaar N S := by
          refine integral_mono (cint _ (hrow.mul f.continuous).abs) (cint _ (hrow.mul continuous_const)) fun V => ?_
          show |siteKernel N sh β (x, V) * f V| ≤ siteKernel N sh β (x, V) * |f x|
          rw [abs_mul, abs_of_pos (siteKernel_pos β _)]
          exact mul_le_mul_of_nonneg_left (hmax V) (siteKernel_pos β _).le
      _ = (∫ V, siteKernel N sh β (x, V) ∂linkHaar N S) * |f x| := integral_mul_const _ _
      _ ≤ _ := mul_le_mul_of_nonneg_right (row_le sh hβ x) hpos.le
  exact le_of_mul_le_mul_right h2 hpos

end row

/-- **Doubling the period costs at least the row bound to the power of the period.** -/
theorem boxZ_double_le_row (N : ℕ) {β : ℝ} (hβ : 0 ≤ β) {n : ℕ} (hn : 2 ≤ n) (a b c : ℕ) :
    boxZ N β (2 * n) a b c ≤ (linkWeight N β ^ (3 * (a * b * c))) ^ n * boxZ N β n a b c := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have hc : Fintype.card (Fin a × Fin b × Fin c) = a * b * c := by
    simp only [Fintype.card_prod, Fintype.card_fin, mul_assoc]
  obtain ⟨ι, -, e, lam, he, hs⟩ := hasSum_eigenvalues (linkHaar N (Fin a × Fin b × Fin c))
    (K := siteKernel N (sliceSh a b c) β) (siteKernel_symm _ β)
  have hnn : ∀ i, 0 ≤ lam i := fun i => by
    have h := siteKernel_nonneg (sliceSh a b c) hβ (e i)
    rw [he, inner_smul_right, real_inner_self_eq_norm_sq, e.orthonormal.1 i] at h
    simpa using h
  have hle : ∀ i, lam i ≤ linkWeight N β ^ (3 * (a * b * c)) := fun i => by
    have h := eigen_le (sliceSh a b c) hβ (e.orthonormal.1 i) (he i)
    rwa [hc] at h
  have hZ : ∀ j, HasSum (fun i => lam i ^ (j + 2)) (boxZ N β (j + 2) a b c) := fun j => by
    rw [boxZ_time, siteZ_time]; exact hs j
  have h2 := hZ (2 * m + 2)
  rw [show 2 * m + 2 + 2 = 2 * (m + 2) by ring] at h2
  refine hasSum_le (fun i => ?_) h2 ((hZ m).mul_left _)
  rw [two_mul (m + 2), pow_add]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (hnn i) (hle i) _) (pow_nonneg (hnn i) _)

end RH.FixedBox

#print axioms RH.FixedBox.boxZ_double_le_row
