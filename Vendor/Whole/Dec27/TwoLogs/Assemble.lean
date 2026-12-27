import Vendor.Whole.Dec27.TwoLogs.Numbers
import Vendor.Whole.Dec27.TwoLogs.Perturb

/-!
# The two-log bound: from the core inequality to the lower bound

Blueprint `dag/plans/2026-12-27_two_logs_blueprint.md` §5. If `1 ≤ β^a (X₁ + Q'((1 + δ)^N − 1))` (the core inequality,
`RH.TwoLogs.clock_core`, with the products collected), the analytic part `X₁ = β^a (W/ρ)^T N! ρ^a 2^{bρ}` is at most `e^{−1}`
(`analytic_exponent_le`), so the perturbation carries at least `1/2`; then `δ = e^{DΛ/β} − 1 ≥ 1/(4NQ)` and
`Λ ≥ exp(−3·10⁶ L⁴)` (`perturb_exponent_le`): `twoLog_lower_of_core`.
-/

set_option autoImplicit false

noncomputable section

namespace RH.TwoLogs

open Real

/-- `e² ≤ 7.4`. -/
theorem exp_two_le : exp 2 ≤ 7.4 := by
  have h1 := Real.exp_one_lt_d9
  have h : exp 2 = exp 1 ^ 2 := by rw [← Real.exp_nat_mul]; norm_num
  rw [h]
  nlinarith [Real.exp_pos 1]

/-- `log (1 + x) ≥ x/2` for `0 ≤ x ≤ 1`. -/
theorem log_one_add_ge {x : ℝ} (hx : 0 ≤ x) (hx1 : x ≤ 1) : x / 2 ≤ log (1 + x) := by
  have h := Real.one_sub_inv_le_log_of_pos (show 0 < 1 + x by linarith)
  have h2 : x / 2 ≤ 1 - (1 + x)⁻¹ := by
    rw [show 1 - (1 + x)⁻¹ = x / (1 + x) by field_simp; ring]
    exact div_le_div_of_nonneg_left hx (by linarith) (by linarith)
  linarith

/-- `log a ≤ 15` for `0 < a ≤ 2·10⁶`, from `exp 15 ≥ 2.7^15`. -/
theorem log_le_fifteen {a : ℝ} (ha : 0 < a) (ha' : a ≤ 2000000) : log a ≤ 15 := by
  rw [Real.log_le_iff_le_exp ha]
  have he : (2.7 : ℝ) < exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
  have h15 : (2.7 : ℝ) ^ 15 ≤ exp 1 ^ 15 := pow_le_pow_left₀ (by norm_num) he.le 15
  rw [← Real.exp_nat_mul] at h15
  norm_num at h15
  linarith

set_option maxHeartbeats 2000000 in
/-- **From the core inequality to the lower bound.** -/
theorem twoLog_lower_of_core {N a b T : ℕ} {L β W ρ D Λa : ℝ}
    (hL : 41 ≤ L) (hN : (N : ℝ) = 2000 * L ^ 2) (hT : 2 * (T : ℝ) = N * (N - 1))
    (ha : (a : ℝ) ≤ L * (2000 * L) ^ 2 / 2) (hb : (b : ℝ) ≤ (2000 * L) * L ^ 2 / 2)
    (hβ : 1 ≤ β) (hlβ : log β ≤ L) (hW1 : 1 ≤ W) (hW : W ≤ 216 * L) (hρ : ρ = exp 2 * W)
    (hD0 : 0 < D) (hD : D ≤ 72 * L ^ 2) (hΛ : 0 ≤ Λa)
    (hcore : 1 ≤ β ^ a * ((W / ρ) ^ T * N.factorial * (ρ ^ a * (2 : ℝ) ^ ((b : ℝ) * ρ)) +
        N.factorial * (W ^ a * (2 : ℝ) ^ ((b : ℝ) * W)) * ((1 + (exp (D * Λa / β) - 1)) ^ N - 1))) :
    exp (-(3000000 * L ^ 4)) ≤ Λa := by
  have hL0 : 0 < L := by linarith
  have hW0 : 0 < W := by linarith
  have hρ0 : 0 < ρ := by rw [hρ]; positivity
  have hβ0 : 0 < β := by linarith
  have hNpos : (0 : ℝ) < N := by rw [hN]; positivity
  have hN1 : (1 : ℝ) ≤ N := by rw [hN]; nlinarith
  have hfac0 : (0 : ℝ) < N.factorial := by exact_mod_cast Nat.factorial_pos N
  have hl2 : log 2 ≤ 0.7 := by have := Real.log_two_lt_d9; linarith
  have hl20 : 0 ≤ log 2 := log_nonneg (by norm_num)
  -- the logarithms
  have hlogfac : log (N.factorial : ℝ) ≤ N * log N := by
    have h1 : (N.factorial : ℝ) ≤ (N : ℝ) ^ N := by exact_mod_cast Nat.factorial_le_pow N
    calc log (N.factorial : ℝ) ≤ log ((N : ℝ) ^ N) := log_le_log hfac0 h1
      _ = N * log N := by rw [log_pow]
  have hlN : log (N : ℝ) ≤ 2 * L ^ 2 + 6 := by rw [hN]; exact log_N_le hL
  have hlN0 : 0 ≤ log (N : ℝ) := log_nonneg hN1
  have hρle : ρ ≤ 1600 * L := by rw [hρ]; nlinarith [exp_two_le, exp_pos 2]
  have hρ1 : 1 ≤ ρ := by rw [hρ]; nlinarith [Real.add_one_le_exp 2]
  have hlρ : log ρ ≤ L / 41 + 11 := (log_le_log hρ0 hρle).trans (log_rho_le hL)
  have hlρ0 : 0 ≤ log ρ := log_nonneg hρ1
  have hlW : log W ≤ L / 41 + 11 := (log_le_log hW0 hW).trans (log_W_le hL)
  have hlW0 : 0 ≤ log W := log_nonneg hW1
  have hlβ0 : 0 ≤ log β := log_nonneg hβ
  -- the analytic term is at most e^{-1}
  set X₁ := β ^ a * ((W / ρ) ^ T * N.factorial * (ρ ^ a * (2 : ℝ) ^ ((b : ℝ) * ρ))) with hX₁def
  have hX₁pos : 0 < X₁ := by positivity
  have hWρ : log (W / ρ) = -2 := by
    rw [hρ, log_div hW0.ne' (by positivity), log_mul (by positivity) hW0.ne', log_exp]
    ring
  have hlogX₁ : log X₁ = a * log β + T * log (W / ρ) + log N.factorial + a * log ρ + ((b : ℝ) * ρ) * log 2 := by
    rw [hX₁def, log_mul (by positivity) (by positivity), log_mul (by positivity) (by positivity),
      log_mul (by positivity) (by positivity), log_mul (by positivity) (by positivity), log_pow, log_pow, log_pow,
      Real.log_rpow (by norm_num)]
    ring
  have hX₁ : X₁ ≤ exp (-1) := by
    rw [← exp_log hX₁pos, exp_le_exp, hlogX₁, hWρ]
    have key := analytic_exponent_le hL hlβ0 hlβ hlρ0 hlρ hρ0.le hρle hlN0 hlN
    have e1 : (a : ℝ) * log β + a * log ρ ≤ L * (2000 * L) ^ 2 / 2 * (log β + log ρ) := by
      rw [← mul_add]
      exact mul_le_mul_of_nonneg_right ha (by linarith)
    have e2 : ((b : ℝ) * ρ) * log 2 ≤ ρ * (2000 * L) * L ^ 2 / 2 * 0.7 := by
      have h1 : (b : ℝ) * ρ ≤ ((2000 * L) * L ^ 2 / 2) * ρ := mul_le_mul_of_nonneg_right hb hρ0.le
      have h2 : ((b : ℝ) * ρ) * log 2 ≤ (((2000 * L) * L ^ 2 / 2) * ρ) * 0.7 :=
        mul_le_mul h1 hl2 hl20 (by positivity)
      linarith
    have e3 : log (N.factorial : ℝ) ≤ 2000 * L ^ 2 * log N := by rw [← hN]; exact hlogfac
    have e4 : (T : ℝ) * (-2) = -((2000 * L ^ 2) * (2000 * L ^ 2 - 1)) := by
      rw [← hN]
      linarith
    linarith
  -- the perturbation term carries at least 1/2
  set δ := exp (D * Λa / β) - 1 with hδdef
  have hδ0 : 0 ≤ δ := by
    have : 0 ≤ D * Λa / β := by positivity
    rw [hδdef]
    linarith [add_one_le_exp (D * Λa / β)]
  set Q := β ^ a * N.factorial * (W ^ a * (2 : ℝ) ^ ((b : ℝ) * W)) with hQdef
  have hQ1 : 1 ≤ Q := by
    have h1 : 1 ≤ β ^ a := one_le_pow₀ hβ
    have h2 : (1 : ℝ) ≤ N.factorial := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (Nat.factorial_ne_zero N)
    have h3 : 1 ≤ W ^ a := one_le_pow₀ hW1
    have h4 : (1 : ℝ) ≤ 2 ^ ((b : ℝ) * W) := Real.one_le_rpow (by norm_num) (by positivity)
    rw [hQdef]
    have h12 : 1 ≤ β ^ a * (N.factorial : ℝ) := one_le_mul_of_one_le_of_one_le h1 h2
    have h34 : 1 ≤ W ^ a * (2 : ℝ) ^ ((b : ℝ) * W) := one_le_mul_of_one_le_of_one_le h3 h4
    exact one_le_mul_of_one_le_of_one_le h12 h34
  have hQpos : 0 < Q := by linarith
  have hsplit : β ^ a * (N.factorial * (W ^ a * (2 : ℝ) ^ ((b : ℝ) * W)) * ((1 + δ) ^ N - 1)) =
      Q * ((1 + δ) ^ N - 1) := by rw [hQdef]; ring
  have hcore' : 1 ≤ X₁ + Q * ((1 + δ) ^ N - 1) := by
    rw [← hsplit, hX₁def, ← mul_add]
    exact hcore
  have hhalf : (1 : ℝ) / 2 ≤ Q * ((1 + δ) ^ N - 1) := by
    have he : exp (-1) ≤ 1 / 2 := by
      rw [exp_neg, inv_le_comm₀ (exp_pos 1) (by norm_num)]
      linarith [Real.exp_one_gt_d9]
    linarith
  -- δ ≥ η = 1/(4NQ)
  set η := 1 / (4 * N * Q) with hηdef
  have hη0 : 0 < η := by positivity
  have hη1 : η ≤ 1 := by
    rw [hηdef, div_le_one (by positivity)]
    have h1 : 1 * 1 ≤ (N : ℝ) * Q := mul_le_mul hN1 hQ1 zero_le_one (by linarith)
    linarith
  have hδη : η ≤ δ := by
    by_cases h : 2 * (N : ℝ) * δ ≤ 1
    · have hp := pow_one_add_sub_one_le N hδ0 h
      have h2 : (1 : ℝ) / 2 ≤ Q * (2 * N * δ) := le_trans hhalf (mul_le_mul_of_nonneg_left hp hQpos.le)
      rw [hηdef, div_le_iff₀ (by positivity)]
      have e : δ * (4 * N * Q) = 2 * (Q * (2 * N * δ)) := by ring
      linarith
    · push_neg at h
      rw [hηdef, div_le_iff₀ (by positivity)]
      have e : δ * (4 * N * Q) = 2 * (Q * (2 * N * δ)) := by ring
      have h3 : 1 * 1 ≤ Q * (2 * N * δ) := mul_le_mul hQ1 h.le zero_le_one hQpos.le
      linarith
  -- DΛ/β ≥ η/2, so Λ ≥ η/(2D)
  have hlog : η / 2 ≤ D * Λa / β := by
    have h1 : 1 + η ≤ exp (D * Λa / β) := by rw [hδdef] at hδη; linarith
    have h2 : log (1 + η) ≤ D * Λa / β := by
      rw [← log_exp (D * Λa / β)]
      exact log_le_log (by linarith) h1
    linarith [log_one_add_ge hη0.le hη1]
  have hΛη : η / (2 * D) ≤ Λa := by
    rw [div_le_iff₀ (by positivity)]
    have h1 := (le_div_iff₀ hβ0).1 hlog
    nlinarith
  -- the logarithm of η/(2D)
  have hpos2 : 0 < η / (2 * D) := by positivity
  have hlogη : log (η / (2 * D)) = -(log (8 * N * D) + log Q) := by
    rw [hηdef, show 1 / (4 * (N : ℝ) * Q) / (2 * D) = (8 * N * D * Q)⁻¹ by field_simp; ring, log_inv,
      log_mul (by positivity) (by positivity)]
  have hlogQ : log Q = a * log β + log N.factorial + a * log W + ((b : ℝ) * W) * log 2 := by
    rw [hQdef, log_mul (by positivity) (by positivity), log_mul (by positivity) (by positivity),
      log_mul (by positivity) (by positivity), log_pow, log_pow, Real.log_rpow (by norm_num)]
    ring
  have hl8 : log (8 * N * D) ≤ 5 * L ^ 2 + 20 := by
    have h1 : 8 * (N : ℝ) * D ≤ 1152000 * L ^ 4 := by
      rw [hN]
      have : 8 * (2000 * L ^ 2) * D ≤ 8 * (2000 * L ^ 2) * (72 * L ^ 2) :=
        mul_le_mul_of_nonneg_left hD (by positivity)
      nlinarith
    have h2 : log (8 * N * D) ≤ log (1152000 * L ^ 4) := log_le_log (by positivity) h1
    have h2' : log (1152000 * L ^ 4) = log 1152000 + 4 * log L := by
      rw [log_mul (by norm_num) (by positivity), log_pow]
      push_cast
      ring
    have h3 : log (1152000 : ℝ) ≤ 15 := log_le_fifteen (by norm_num) (by norm_num)
    have h4 : log L ≤ L := (log_le_sub_one_of_pos hL0).trans (by linarith)
    have h5 : 4 * L ≤ 5 * L ^ 2 + 5 := by nlinarith
    linarith
  have hfinal : -(3000000 * L ^ 4) ≤ log (η / (2 * D)) := by
    rw [hlogη, hlogQ]
    have key := perturb_exponent_le hL hlβ0 hlβ hlW0 hlW hW0.le hW hlN0 hlN hl8
    have e1 : (a : ℝ) * log β + a * log W ≤ L * (2000 * L) ^ 2 / 2 * (log β + log W) := by
      rw [← mul_add]
      exact mul_le_mul_of_nonneg_right ha (by linarith)
    have e2 : ((b : ℝ) * W) * log 2 ≤ W * (2000 * L) * L ^ 2 / 2 * 0.7 := by
      have h1 : (b : ℝ) * W ≤ ((2000 * L) * L ^ 2 / 2) * W := mul_le_mul_of_nonneg_right hb hW0.le
      have h2 : ((b : ℝ) * W) * log 2 ≤ (((2000 * L) * L ^ 2 / 2) * W) * 0.7 :=
        mul_le_mul h1 hl2 hl20 (by positivity)
      linarith
    have e3 : log (N.factorial : ℝ) ≤ 2000 * L ^ 2 * log N := by rw [← hN]; exact hlogfac
    linarith
  calc exp (-(3000000 * L ^ 4)) ≤ exp (log (η / (2 * D))) := exp_le_exp.2 hfinal
    _ = η / (2 * D) := exp_log hpos2
    _ ≤ Λa := hΛη

end RH.TwoLogs
