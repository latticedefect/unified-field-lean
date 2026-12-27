import Vendor.Whole.Dec27.TwoLogs.Perturb
import Vendor.Whole.Dec27.TwoLogs.Clock
import Vendor.Whole.Dec27.TwoLogs.Interpolation

/-!
# The two-log bound: the core inequality of the clock determinant

Blueprint `dag/plans/2026-12-27_two_logs_blueprint.md` §4. For `N` rows `(κᵢ, λᵢ)` and `N` columns `(rⱼ, sⱼ)` whose integer clock
determinant is nonzero:

  `1 ≤ Π b₂^{κᵢ} · ((W/ρ)^{N(N−1)/2} N! Π ρ^{κᵢ} 2^{λᵢρ} + N! Π W^{κᵢ} 2^{λᵢW} ((1 + δ)^N − 1))`,

`δ = e^{D|Λ|/b₂} − 1`, where the points `w = r + s b₁/b₂` are at most `W ≤ ρ` and `λᵢ sⱼ ≤ D` (`clock_core`). The integer floor
is `one_le_norm_det_int`, the factorisation `clock_entry_eq`, the analytic bound `interpolation_det_le_clock`, the
perturbation `det_hadamard_sub_le`.
-/

set_option autoImplicit false

noncomputable section

namespace RH.TwoLogs

open Real Finset

/-- **The core inequality of the clock determinant.** -/
theorem clock_core {N : ℕ} (b₁ b₂ : ℕ) (hb₂ : 0 < b₂) (κ lam r s : Fin N → ℕ) {W ρ D : ℝ} (hW : 0 < W) (hWρ : W ≤ ρ)
    (hpt : ∀ j, clockPoint b₁ b₂ (r j) (s j) ≤ W) (hD0 : 0 ≤ D) (hD : ∀ i j, ((lam i * s j : ℕ) : ℝ) ≤ D)
    (hdet : (Matrix.of fun i j => clockEntry b₁ b₂ (κ i) (lam i) (r j) (s j)).det ≠ 0) :
    1 ≤ (∏ i, (b₂ : ℝ) ^ κ i) *
      ((W / ρ) ^ (N * (N - 1) / 2) * N.factorial * ∏ i, (ρ ^ κ i * 2 ^ ((lam i : ℝ) * ρ)) +
        N.factorial * (∏ i, (W ^ κ i * 2 ^ ((lam i : ℝ) * W))) *
          ((1 + (Real.exp (D * |twoLog b₁ b₂| / b₂) - 1)) ^ N - 1)) := by
  set Mint : Matrix (Fin N) (Fin N) ℤ := Matrix.of fun i j => clockEntry b₁ b₂ (κ i) (lam i) (r j) (s j)
  have h1 := one_le_norm_det_int Mint hdet
  -- the three matrices
  set ζ : Fin N → ℂ := fun j => ((clockPoint b₁ b₂ (r j) (s j) : ℝ) : ℂ)
  set A : Matrix (Fin N) (Fin N) ℂ := Matrix.of fun i j => ζ j ^ κ i * Complex.exp (lam i * Real.log 2 * ζ j)
  set E : Matrix (Fin N) (Fin N) ℂ :=
    Matrix.of fun i j => Complex.exp (-((lam i * s j : ℕ) : ℂ) * (twoLog b₁ b₂ : ℂ) / b₂)
  have hfac : Mint.map (Int.cast : ℤ → ℂ) = Matrix.of fun i j => (b₂ : ℂ) ^ κ i * (A i j * E i j) := by
    ext i j
    simp only [Mint, A, E, ζ, Matrix.map_apply, Matrix.of_apply]
    rw [clock_entry_eq b₁ b₂ (κ i) (lam i) (r j) (s j) hb₂]
    unfold clockFun
    ring
  have hdetfac : (Mint.map (Int.cast : ℤ → ℂ)).det =
      (∏ i, (b₂ : ℂ) ^ κ i) * (Matrix.of fun i j => A i j * E i j).det := by
    rw [hfac]
    exact Matrix.det_mul_column (fun i => (b₂ : ℂ) ^ κ i) (Matrix.of fun i j => A i j * E i j)
  -- the points have norm at most `W`
  have hζ : ∀ j, ‖ζ j‖ ≤ W := by
    intro j
    simp only [ζ, Complex.norm_real, Real.norm_eq_abs]
    have h0 : 0 ≤ clockPoint b₁ b₂ (r j) (s j) := by unfold clockPoint; positivity
    rw [abs_of_nonneg h0]
    exact hpt j
  -- the analytic bound
  have hA : ‖A.det‖ ≤ (W / ρ) ^ (N * (N - 1) / 2) * N.factorial * ∏ i, (ρ ^ κ i * 2 ^ ((lam i : ℝ) * ρ)) :=
    interpolation_det_le_clock κ lam ζ hW hWρ hζ
  -- the perturbation
  set δ := Real.exp (D * |twoLog b₁ b₂| / b₂) - 1
  have hδ : 0 ≤ δ := by
    have : 0 ≤ D * |twoLog b₁ b₂| / b₂ := by positivity
    simp only [δ]
    linarith [Real.add_one_le_exp (D * |twoLog b₁ b₂| / b₂)]
  have hE : ∀ i j, ‖E i j - 1‖ ≤ δ := by
    intro i j
    simp only [E, Matrix.of_apply, δ]
    refine (clock_factor_sub_one_le b₁ b₂ (lam i) (s j) hb₂).trans ?_
    have hb : (0 : ℝ) < b₂ := by exact_mod_cast hb₂
    have : ((lam i * s j : ℕ) : ℝ) * |twoLog b₁ b₂| / b₂ ≤ D * |twoLog b₁ b₂| / b₂ := by
      apply div_le_div_of_nonneg_right _ hb.le
      exact mul_le_mul_of_nonneg_right (hD i j) (abs_nonneg _)
    linarith [Real.exp_le_exp.2 this]
  have hAbound : ∀ i j, ‖A i j‖ ≤ W ^ κ i * 2 ^ ((lam i : ℝ) * W) := fun i j =>
    clock_fun_bound (κ i) (lam i) hW.le (ζ j) (hζ j)
  have hP := det_hadamard_sub_le A E hδ hE (fun i => W ^ κ i * 2 ^ ((lam i : ℝ) * W)) hAbound
  rw [Fintype.card_fin] at hP
  -- combine
  have hprod : ‖(∏ i, (b₂ : ℂ) ^ κ i)‖ = ∏ i, (b₂ : ℝ) ^ κ i := by
    rw [norm_prod]
    refine prod_congr rfl fun i _ => ?_
    rw [norm_pow, Complex.norm_natCast]
  have hprod0 : 0 ≤ ∏ i, (b₂ : ℝ) ^ κ i := prod_nonneg fun i _ => by positivity
  calc (1 : ℝ) ≤ ‖(Mint.map (Int.cast : ℤ → ℂ)).det‖ := h1
    _ = (∏ i, (b₂ : ℝ) ^ κ i) * ‖(Matrix.of fun i j => A i j * E i j).det‖ := by
        rw [hdetfac, norm_mul, hprod]
    _ ≤ (∏ i, (b₂ : ℝ) ^ κ i) * (‖A.det‖ + ‖(Matrix.of fun i j => A i j * E i j).det - A.det‖) := by
        apply mul_le_mul_of_nonneg_left _ hprod0
        have := norm_add_le A.det ((Matrix.of fun i j => A i j * E i j).det - A.det)
        rw [add_sub_cancel] at this
        exact this
    _ ≤ _ := by
        apply mul_le_mul_of_nonneg_left _ hprod0
        simp only [δ] at hP
        linarith [hA, hP]

end RH.TwoLogs
