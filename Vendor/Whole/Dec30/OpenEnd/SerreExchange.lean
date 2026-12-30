import Vendor.Whole.Dec30.OpenEnd.ShellJoins

/-!
# Serre's law averages the logarithm of every Ihara factor: `∫ −log(1 − λu + qu²) dμ_q = ((q − 1)/2) log(1 − u²)`

**Status: speculative and exploratory** as far as `α` goes (Tom, 2026-12-29). The theorems are mathematics.

Tom, 2026-12-30: "prove the integral sum exchange for Serre's law".

**What the tree had**, used by name. Join 494: the sum over all shells of a mode `λ = 2√q cos θ` is `−log(1 − λu + qu²)`
(`RH.OpenEnd.Shells.rounds_log`). Join 500: over Serre's law `μ_q` every closed round of length `k + 2` averages to `1 − q` or `0`
(`RH.OpenEnd.ShellJoins.serre_round_mean`), and those averages with the shell weights sum to `((q − 1)/2) log(1 − u²)`
(`serre_shell_mean`). Serre's law `RH.HeckeAngleLaw.plancherel` with its moments (`plancherel_moment_pow`) and its continuity
(`continuous_law`); Ihara's weights on the circle (`RH.BrandtLoops.ihPow_cos`). Mathlib's dominated convergence for series of
interval integrals (`intervalIntegral.hasSum_integral_of_dominated_convergence`).

* `term q u m θ`: round `m` at the latitude `θ`, with its shell weight `uᵐ/m` and Serre's density.
* `plancherel_nonneg`, `plancherel_cont`; `norm_term_le`: `|term| ≤ 2 (√q |u|)ᵐ μ_q(θ)`, a geometric series times a continuous
  density.
* **`exchange`**: the integral of the sum is the sum of the integrals, `Σ_m ∫ term m = ∫ (−log(1 − λu + qu²)) dμ_q`, for
  `√q |u| < 1`.
* `term_zero`, `term_one`, `term_add_two`: the integrals are `0`, `0` (the first moment of Serre's law is zero) and Serre's mean of
  round `k + 2` with its weight.
* **`shells_averaged`**: `∫₀^π −log(1 − 2√q cos θ · u + qu²) dμ_q(θ) = ((q − 1)/2) log(1 − u²)` for `q > 1`, `√q |u| < 1`.

**What it teaches.** Averaged over the latitudes with Serre's weights, the logarithm of a mode's Ihara factor is exactly the
tree's own `((q − 1)/2) log(1 − u²)`: the `(1 − u²)^{(q−1)/2}` that Ihara's determinant formula carries per vertex of a
`(q + 1)`-regular graph. So a network whose cusp modes are spread by Serre's law has, on average, the closed determinant of the
tree itself; what a particular network adds is the departure of its modes from that law. Checked in floating point at
`(q, u) = (2, 0.3), (3, 0.2), (5, −0.4), (2, 0.65)` to fifteen digits.

**Triviality check.** The exchange is dominated convergence with a geometric bound; the closed form is two moments of Serre's
law, summed. The identity is the classical Plancherel computation for the tree (the Kesten–McKay measure integrated against the
Ihara factor), here assembled from the tree's own theorems.
-/

set_option autoImplicit false

noncomputable section

namespace RH.OpenEnd.SerreExchange

open Real RH.HeckeAngleLaw RH.BoostRotation

/-- Round `m` at the latitude `θ`, with its shell weight `uᵐ/m` and Serre's density. -/
def term (q u : ℝ) (m : ℕ) (θ : ℝ) : ℝ := 2 * √q ^ m * Real.cos (m * θ) / m * u ^ m * plancherel q θ

theorem plancherel_nonneg {q : ℝ} (hq : 1 < q) (θ : ℝ) : 0 ≤ plancherel q θ := by
  have hl := letter_pos (abs_inv_lt_one hq) θ
  have hi : 0 < 1 + q⁻¹ := by have := inv_pos.2 (show (0 : ℝ) < q by linarith); linarith
  unfold plancherel law
  refine div_nonneg (mul_nonneg ?_ hi.le) hl.le
  unfold haar
  positivity

theorem plancherel_cont {q : ℝ} (hq : 1 < q) : Continuous (plancherel q) :=
  continuous_law (abs_inv_lt_one hq)

theorem term_cont {q : ℝ} (hq : 1 < q) (u : ℝ) (m : ℕ) : Continuous (term q u m) := by
  unfold term
  exact (((continuous_const.mul (Real.continuous_cos.comp (continuous_const.mul continuous_id))).div_const _).mul continuous_const).mul
    (plancherel_cont hq)

/-- `|term| ≤ 2 (√q |u|)ᵐ μ_q(θ)`. -/
theorem norm_term_le {q : ℝ} (hq : 1 < q) (u : ℝ) (m : ℕ) (θ : ℝ) :
    ‖term q u m θ‖ ≤ 2 * (√q * |u|) ^ m * plancherel q θ := by
  have hP := plancherel_nonneg hq θ
  have key : ‖term q u m θ‖ = 2 * (√q * |u|) ^ m * plancherel q θ * (|Real.cos (m * θ)| / m) := by
    rw [Real.norm_eq_abs, term, abs_mul, abs_mul, abs_div, abs_mul, abs_mul, abs_pow, abs_pow, abs_of_nonneg hP,
      abs_of_pos (two_pos : (0 : ℝ) < 2), abs_of_nonneg (Real.sqrt_nonneg q), Nat.abs_cast, mul_pow]
    ring
  have hc : |Real.cos (m * θ)| / m ≤ 1 := by
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · simp
    · exact div_le_one_of_le₀ ((abs_cos_le_one _).trans (by exact_mod_cast hm)) (by positivity)
  rw [key]
  exact mul_le_of_le_one_right (by positivity) hc

/-- **The exchange**: `Σ_m ∫ term m = ∫ −log(1 − λu + qu²) dμ_q`, for `√q |u| < 1`. -/
theorem exchange {q u : ℝ} (hq : 1 < q) (hu : |√q * u| < 1) :
    HasSum (fun m : ℕ => ∫ θ in (0 : ℝ)..π, term q u m θ)
      (∫ θ in (0 : ℝ)..π, -Real.log (1 - 2 * √q * Real.cos θ * u + q * u ^ 2) * plancherel q θ) := by
  have hq0 : 0 ≤ q := by linarith
  have hr : √q * |u| < 1 := by rwa [abs_mul, abs_of_nonneg (Real.sqrt_nonneg q)] at hu
  have hr0 : 0 ≤ √q * |u| := by positivity
  refine intervalIntegral.hasSum_integral_of_dominated_convergence (fun m θ => 2 * (√q * |u|) ^ m * plancherel q θ)
    (fun m => (term_cont hq u m).aestronglyMeasurable) (fun m => Filter.Eventually.of_forall fun θ _ => norm_term_le hq u m θ)
    (Filter.Eventually.of_forall fun θ _ => ((summable_geometric_of_lt_one hr0 hr).mul_left 2).mul_right _) ?_ ?_
  · have h : (fun θ => ∑' m : ℕ, 2 * (√q * |u|) ^ m * plancherel q θ) = fun θ => 2 * (1 - √q * |u|)⁻¹ * plancherel q θ := by
      funext θ
      rw [tsum_mul_right, tsum_mul_left, tsum_geometric_of_lt_one hr0 hr]
    rw [h]
    exact (continuous_const.mul (plancherel_cont hq)).intervalIntegrable _ _
  · refine Filter.Eventually.of_forall fun θ _ => ?_
    have h := (RH.OpenEnd.Shells.rounds_log (θ := θ) hq0 hu).mul_right (plancherel q θ)
    simp only [RH.BrandtLoops.ihPow_cos q θ hq0] at h
    exact h

theorem term_zero (q u : ℝ) : ∫ θ in (0 : ℝ)..π, term q u 0 θ = 0 := by
  simp [term]

theorem term_one {q : ℝ} (hq : 1 < q) (u : ℝ) : ∫ θ in (0 : ℝ)..π, term q u 1 θ = 0 := by
  have e : ∀ θ, term q u 1 θ = (√q * u) * (su2Char 1 θ * plancherel q θ) := by
    intro θ
    rw [term, su2Char_one]
    push_cast
    ring
  simp_rw [e]
  rw [intervalIntegral.integral_const_mul, plancherel_moment_pow hq, if_neg Nat.not_even_one, mul_zero]

theorem term_add_two {q : ℝ} (hq : 1 < q) (u : ℝ) (k : ℕ) :
    ∫ θ in (0 : ℝ)..π, term q u (k + 2) θ = RH.OpenEnd.ShellJoins.meanShell q u k := by
  have hq0 : 0 ≤ q := by linarith
  have e : ∀ θ, term q u (k + 2) θ =
      (u ^ (k + 2) / ((k : ℝ) + 2)) * (RH.BrandtLoops.ihPow q (2 * √q * Real.cos θ) (k + 2) * plancherel q θ) := by
    intro θ
    rw [term, RH.BrandtLoops.ihPow_cos q θ hq0]
    push_cast
    ring
  simp_rw [e]
  rw [intervalIntegral.integral_const_mul, RH.OpenEnd.ShellJoins.serre_round_mean hq k, RH.OpenEnd.ShellJoins.meanShell]
  ring

/-- **Serre's law averages the logarithm of every Ihara factor**:
`∫₀^π −log(1 − 2√q cos θ · u + qu²) dμ_q(θ) = ((q − 1)/2) log(1 − u²)` for `q > 1`, `√q |u| < 1`. -/
theorem shells_averaged {q u : ℝ} (hq : 1 < q) (hu : |√q * u| < 1) :
    ∫ θ in (0 : ℝ)..π, -Real.log (1 - 2 * √q * Real.cos θ * u + q * u ^ 2) * plancherel q θ =
      (q - 1) / 2 * Real.log (1 - u ^ 2) := by
  have hsq : 1 < √q := by
    rw [show (1 : ℝ) = √1 by simp]
    exact Real.sqrt_lt_sqrt (by norm_num) hq
  have hu1 : |u| < 1 := by
    rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg q)] at hu
    nlinarith [abs_nonneg u]
  have hs := RH.OpenEnd.ShellJoins.serre_shell_mean (q := q) hu1
  have hs2 : HasSum (fun n : ℕ => ∫ θ in (0 : ℝ)..π, term q u (n + 2) θ) ((q - 1) / 2 * Real.log (1 - u ^ 2)) := by
    have hf : (fun n : ℕ => ∫ θ in (0 : ℝ)..π, term q u (n + 2) θ) = RH.OpenEnd.ShellJoins.meanShell q u := by
      funext n
      exact term_add_two hq u n
    rw [hf]
    exact hs
  have hall := (hasSum_nat_add_iff (f := fun m : ℕ => ∫ θ in (0 : ℝ)..π, term q u m θ) 2).1 hs2
  rw [Finset.sum_range_succ, Finset.sum_range_one, term_zero, term_one hq, add_zero, add_zero] at hall
  exact (exchange hq hu).unique hall

end RH.OpenEnd.SerreExchange
