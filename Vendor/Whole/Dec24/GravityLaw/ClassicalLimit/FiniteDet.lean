import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Topology.Instances.Matrix
import Mathlib.Analysis.Normed.Ring.Units
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.Complex.Basic

/-!
# The determinant of a finite matrix is the exponential of its trace series

`det (1 − z M) = exp (−∑_{n ≥ 1} zⁿ tr(Mⁿ)/n)` for `‖z‖ ‖M‖ < 1`, and the row bound `‖det M‖ ≤ ∏ᵢ ∑ⱼ ‖Mᵢⱼ‖`.

On the proof path: these are the finite steps of the Fredholm determinant of Mayer's transfer operator; the product of its values
at `z = 1` and `z = −1` is the zeta function of the billiard's closed orbits.
-/

set_option autoImplicit false

noncomputable section

namespace RH.GravityLaw.ClassicalLimit

open scoped BigOperators Topology
open Filter

/-- **The row bound of a determinant**: `‖det M‖ ≤ ∏ᵢ ∑ⱼ ‖Mᵢⱼ‖`. -/
theorem norm_det_le_prod_rows {N : ℕ} (M : Matrix (Fin N) (Fin N) ℂ) : ‖M.det‖ ≤ ∏ i, ∑ j, ‖M i j‖ := by
  rw [← Matrix.det_transpose, Matrix.det_apply, Finset.prod_univ_sum, Fintype.piFinset_univ]
  refine (norm_sum_le _ _).trans ?_
  have h1 : ∀ σ : Equiv.Perm (Fin N), ‖Equiv.Perm.sign σ • ∏ i, M.transpose (σ i) i‖ = ∏ i, ‖M i (σ i)‖ := by
    intro σ
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h, norm_prod]
  simp_rw [h1]
  rw [← Finset.sum_image (f := fun p : Fin N → Fin N => ∏ i, ‖M i (p i)‖) (g := fun σ : Equiv.Perm (Fin N) => ⇑σ)
    (fun a _ b _ h => DFunLike.coe_injective h)]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ => Finset.prod_nonneg fun _ _ => norm_nonneg _

section
attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra

variable {N : ℕ}

/-- The derivative at `0` of `h ↦ det (1 + h M)` is `tr M`. -/
theorem hasDerivAt_det_one_add (M : Matrix (Fin N) (Fin N) ℂ) :
    HasDerivAt (fun h : ℂ => (1 + h • M).det) M.trace 0 := by
  have e : (fun h : ℂ => (1 + h • M).det) = fun h : ℂ => 1 + M.trace * h +
      Polynomial.eval h (Matrix.det (1 + (Polynomial.X : Polynomial ℂ) • M.map Polynomial.C)).divX.divX * h ^ 2 :=
    funext fun h => Matrix.det_one_add_smul h M
  rw [e]
  have h1 := ((((hasDerivAt_id (0 : ℂ)).const_mul M.trace).const_add 1).add
    (((Matrix.det (1 + (Polynomial.X : Polynomial ℂ) • M.map Polynomial.C)).divX.divX.hasDerivAt 0).mul
      ((hasDerivAt_id (0 : ℂ)).pow 2)))
  convert! h1 using 1
  simp

/-- The derivative of `z ↦ det (1 − z M)` where `1 − z M` has the right inverse `R`: `−det (1 − z M) · tr (R M)`. -/
theorem hasDerivAt_det_one_sub (M R : Matrix (Fin N) (Fin N) ℂ) (z : ℂ) (hR : (1 - z • M) * R = 1) :
    HasDerivAt (fun w : ℂ => (1 - w • M).det) (-((1 - z • M).det * (R * M).trace)) z := by
  have e : (fun w : ℂ => (1 - w • M).det) =
      fun w => (1 - z • M).det * (1 + (w - z) • (-(R * M))).det := by
    funext w
    rw [← Matrix.det_mul]
    congr 1
    rw [mul_add, mul_one, Matrix.mul_smul, Matrix.mul_neg, ← mul_assoc, hR, one_mul, sub_smul]
    simp only [smul_neg]
    abel
  rw [e]
  have h0 : HasDerivAt (fun h : ℂ => (1 + h • (-(R * M))).det) (-(R * M)).trace (z - z) := by
    rw [sub_self]; exact hasDerivAt_det_one_add _
  have h1 := (HasDerivAt.comp z (h₂ := fun h : ℂ => (1 + h • (-(R * M))).det) (h := fun w => w - z) h0 ((hasDerivAt_id z).sub_const z)).const_mul (1 - z • M).det
  convert! h1 using 1
  simp [Matrix.trace_neg]

theorem norm_trace_le_card (M : Matrix (Fin N) (Fin N) ℂ) : ‖M.trace‖ ≤ N * ‖M‖ := by
  rw [Matrix.trace]
  refine (norm_sum_le _ _).trans ?_
  have : ∀ i ∈ (Finset.univ : Finset (Fin N)), ‖M.diag i‖ ≤ ‖M‖ := by
    intro i _
    rw [Matrix.diag_apply, Matrix.linfty_opNorm_def, ← coe_nnnorm, NNReal.coe_le_coe]
    refine (Finset.single_le_sum (f := fun j => ‖M i j‖₊) (fun _ _ => bot_le) (Finset.mem_univ i)).trans ?_
    exact Finset.le_sup (f := fun i => ∑ j, ‖M i j‖₊) (Finset.mem_univ i)
  refine (Finset.sum_le_sum this).trans ?_
  simp

/-- **`det (1 − z M) = exp (−∑_{n ≥ 1} zⁿ tr(Mⁿ)/n)`** for `‖z‖ ‖M‖ < 1` in the row-sum norm. -/
theorem det_one_sub_eq_exp (M : Matrix (Fin N) (Fin N) ℂ) {z : ℂ} (hz : ‖z‖ * ‖M‖ < 1) :
    (1 - z • M).det = Complex.exp (-∑' n : ℕ, z ^ (n + 1) * (M ^ (n + 1)).trace / (n + 1)) := by
  -- a radius `ρ > ‖z‖` with `ρ ‖M‖ < 1`
  obtain ⟨ρ, hzρ, hρ⟩ : ∃ ρ : ℝ, ‖z‖ < ρ ∧ ρ * ‖M‖ < 1 := by
    have hc : ContinuousAt (fun ρ : ℝ => ρ * ‖M‖) ‖z‖ := by fun_prop
    have h1 := hc.eventually_lt continuousAt_const hz
    obtain ⟨ε, hε, h2⟩ := Metric.eventually_nhds_iff.1 h1
    exact ⟨‖z‖ + ε / 2, by linarith, h2 (by rw [Real.dist_eq, add_sub_cancel_left, abs_of_pos (by linarith)]; linarith)⟩
  have hρ0 : 0 < ρ := (norm_nonneg z).trans_lt hzρ
  set Q : ℂ → ℂ := fun w => ∑' n : ℕ, w ^ (n + 1) * (M ^ (n + 1)).trace / (n + 1) with hQ
  have hgeo : Summable fun n : ℕ => (N * ‖M‖) * (ρ * ‖M‖) ^ n :=
    (summable_geometric_of_lt_one (by positivity) hρ).mul_left _
  have hbd : ∀ (n : ℕ) (w : ℂ), w ∈ Metric.ball (0 : ℂ) ρ →
      ‖w ^ n * (M ^ (n + 1)).trace‖ ≤ (N * ‖M‖) * (ρ * ‖M‖) ^ n := by
    intro n w hw
    rw [mem_ball_zero_iff] at hw
    rw [norm_mul, norm_pow]
    calc ‖w‖ ^ n * ‖(M ^ (n + 1)).trace‖ ≤ ρ ^ n * (N * ‖M‖ ^ (n + 1)) := by
          gcongr
          exact (norm_trace_le_card _).trans (by gcongr; exact norm_pow_le' M n.succ_pos)
      _ = _ := by ring
  have hQd : ∀ w ∈ Metric.ball (0 : ℂ) ρ, HasDerivAt Q (∑' n : ℕ, w ^ n * (M ^ (n + 1)).trace) w := by
    intro w hw
    refine hasDerivAt_tsum_of_isPreconnected hgeo Metric.isOpen_ball (convex_ball (0 : ℂ) ρ).isPreconnected
      (fun n y _ => ?_) hbd (Metric.mem_ball_self hρ0) ?_ hw
    · have := (((hasDerivAt_id y).pow (n + 1)).mul_const (M ^ (n + 1)).trace).div_const ((n : ℂ) + 1)
      convert! this using 1
      have : (n : ℂ) + 1 ≠ 0 := by exact_mod_cast n.succ_ne_zero
      simp
      field_simp
    · simp
  -- the resolvent
  have hres : ∀ w ∈ Metric.ball (0 : ℂ) ρ, ∃ R : Matrix (Fin N) (Fin N) ℂ, (1 - w • M) * R = 1 ∧
      (R * M).trace = ∑' n : ℕ, w ^ n * (M ^ (n + 1)).trace := by
    intro w hw
    rw [mem_ball_zero_iff] at hw
    have hw1 : ‖w • M‖ < 1 := by
      rw [norm_smul]
      exact (mul_le_mul_of_nonneg_right hw.le (norm_nonneg _)).trans_lt hρ
    refine ⟨∑' n : ℕ, (w • M) ^ n, mul_neg_geom_series (w • M) hw1, ?_⟩
    have hs : HasSum (fun n : ℕ => (w • M) ^ n) (∑' n : ℕ, (w • M) ^ n) :=
      (summable_geometric_of_norm_lt_one hw1).hasSum
    have hs2 := hs.mul_right M
    have hcont : Continuous fun X : Matrix (Fin N) (Fin N) ℂ => X.trace := by
      exact Continuous.matrix_trace continuous_id
    have hs3 := hs2.map (Matrix.traceAddMonoidHom (Fin N) ℂ) hcont
    refine hs3.tsum_eq.symm.trans (tsum_congr fun n => ?_)
    simp [smul_pow, pow_succ, Matrix.trace_smul]
  -- the ratio is constant
  set F : ℂ → ℂ := fun w => (1 - w • M).det * Complex.exp (Q w) with hF
  have hFd : ∀ w ∈ Metric.ball (0 : ℂ) ρ, HasDerivAt F 0 w := by
    intro w hw
    obtain ⟨R, hR1, hR2⟩ := hres w hw
    have h1 := (hasDerivAt_det_one_sub M R w hR1).mul (hQd w hw).cexp
    convert! h1 using 1
    rw [hR2]
    ring
  have hconst : F z = F 0 :=
    (convex_ball (0 : ℂ) ρ).is_const_of_fderivWithin_eq_zero (𝕜 := ℂ)
      (fun w hw => (hFd w hw).differentiableAt.differentiableWithinAt)
      (fun w hw => by
        rw [fderivWithin_of_isOpen Metric.isOpen_ball hw]
        have := (hFd w hw).hasFDerivAt.fderiv
        rw [this]; ext; simp)
      (by rw [mem_ball_zero_iff]; exact hzρ) (Metric.mem_ball_self hρ0)
  have hF0 : F 0 = 1 := by simp [hF, hQ]
  rw [hF0] at hconst
  rw [Complex.exp_neg]
  exact eq_inv_of_mul_eq_one_left hconst

end

end RH.GravityLaw.ClassicalLimit
