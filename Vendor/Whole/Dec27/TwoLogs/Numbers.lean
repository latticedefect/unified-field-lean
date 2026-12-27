import Mathlib

/-!
# The two-log bound: the parameters and their inequalities

Blueprint `dag/plans/2026-12-27_two_logs_blueprint.md` §5. For `L ≥ 41`: `K = 2000 L`, `R' = ⌊√(K + L)⌋ + 1`,
`R = ⌊√(2KL)⌋ + 1 + R'`. Then the zero lemma's conditions hold (`box_cond`, `count_cond`), `R ≤ 72 L` (`gridR_le`), and the
two exponents of the assembly are bounded: the analytic one is below `−log 2` (`analytic_exponent_le`), the perturbation one
is below `2.9·10⁶ L⁴` (`perturb_exponent_le`).
-/

set_option autoImplicit false

namespace RH.TwoLogs

open Real

/-- `R' = ⌊√(K + L)⌋ + 1`, the side of the box of translations. -/
def boxSide (L : ℕ) : ℕ := Nat.sqrt (2000 * L + L) + 1

/-- `R = ⌊√(2KL)⌋ + 1 + R'`, the side of the grid. -/
def gridSide (L : ℕ) : ℕ := Nat.sqrt (2 * (2000 * L) * L) + 1 + boxSide L

/-- **(Z1)**: `K + L − 1 ≤ R'²`. -/
theorem box_cond (L : ℕ) : 2000 * L + L - 1 ≤ boxSide L * boxSide L := by
  unfold boxSide
  have h := Nat.lt_succ_sqrt (2000 * L + L)
  simp only [Nat.succ_eq_add_one] at h
  omega

/-- **(Z2)**: `2(K − 1)(L − 1) < (R − R' + 1)²`. -/
theorem count_cond (L : ℕ) :
    2 * (2000 * L - 1) * (L - 1) < (gridSide L - boxSide L + 1) * (gridSide L - boxSide L + 1) := by
  unfold gridSide
  have h := Nat.lt_succ_sqrt (2 * (2000 * L) * L)
  simp only [Nat.succ_eq_add_one] at h
  have e : Nat.sqrt (2 * (2000 * L) * L) + 1 + boxSide L - boxSide L + 1 = Nat.sqrt (2 * (2000 * L) * L) + 2 := by omega
  rw [e]
  have h2 : 2 * (2000 * L - 1) * (L - 1) ≤ 2 * (2000 * L) * L := by
    apply Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.sub_le _ _)) (Nat.sub_le _ _)
  calc 2 * (2000 * L - 1) * (L - 1) ≤ 2 * (2000 * L) * L := h2
    _ < (Nat.sqrt (2 * (2000 * L) * L) + 1) * (Nat.sqrt (2 * (2000 * L) * L) + 1) := h
    _ ≤ _ := Nat.mul_le_mul (by omega) (by omega)

/-- `R' ≤ 7L + 1` for `L ≥ 41`. -/
theorem boxSide_le {L : ℕ} (hL : 41 ≤ L) : boxSide L ≤ 7 * L + 1 := by
  unfold boxSide
  have : Nat.sqrt (2000 * L + L) < 7 * L + 1 := Nat.sqrt_lt.2 (by nlinarith)
  omega

/-- **`R ≤ 72 L`** for `L ≥ 41`. -/
theorem gridR_le {L : ℕ} (hL : 41 ≤ L) : gridSide L ≤ 72 * L := by
  unfold gridSide
  have h1 : Nat.sqrt (2 * (2000 * L) * L) < 64 * L + 1 := Nat.sqrt_lt.2 (by nlinarith)
  have h2 := boxSide_le hL
  omega

theorem boxSide_pos (L : ℕ) : 0 < boxSide L := by unfold boxSide; omega

theorem boxSide_le_gridSide (L : ℕ) : boxSide L ≤ gridSide L := by unfold gridSide; omega

/-- `log x ≤ x/c + log c − 1`, the tangent at `c`. -/
theorem log_le_tangent {x c : ℝ} (hx : 0 < x) (hc : 0 < c) : log x ≤ x / c + log c - 1 := by
  have h := Real.log_le_sub_one_of_pos (show 0 < x / c by positivity)
  rw [Real.log_div hx.ne' hc.ne'] at h
  linarith

/-- `log a ≤ 12` for `0 < a ≤ 150000`, from `exp 12 ≥ 2.7^12`. -/
theorem log_le_twelve {a : ℝ} (ha : 0 < a) (ha' : a ≤ 150000) : log a ≤ 12 := by
  rw [Real.log_le_iff_le_exp ha]
  have he : (2.7 : ℝ) < exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
  have h12 : (2.7 : ℝ) ^ 12 ≤ exp 1 ^ 12 := pow_le_pow_left₀ (by norm_num) he.le 12
  rw [← Real.exp_nat_mul] at h12
  norm_num at h12
  linarith

/-- `log (1600 L) ≤ L/41 + 11` for `L ≥ 41`. -/
theorem log_rho_le {L : ℝ} (hL : 41 ≤ L) : log (1600 * L) ≤ L / 41 + 11 := by
  have h := log_le_tangent (x := 1600 * L) (c := 65600) (by positivity) (by norm_num)
  have h12 := log_le_twelve (a := 65600) (by norm_num) (by norm_num)
  have : 1600 * L / 65600 = L / 41 := by ring
  linarith

/-- `log (216 L) ≤ L/41 + 11` for `L ≥ 41`. -/
theorem log_W_le {L : ℝ} (hL : 41 ≤ L) : log (216 * L) ≤ L / 41 + 11 := by
  have h1 : log (216 * L) ≤ log (1600 * L) :=
    Real.log_le_log (by positivity) (by nlinarith)
  linarith [log_rho_le hL]

/-- `log (2000 L²) ≤ 2 L² + 6`, the tangent at 1000. -/
theorem log_N_le {L : ℝ} (hL : 41 ≤ L) : log (2000 * L ^ 2) ≤ 2 * L ^ 2 + 6 := by
  have h := log_le_tangent (x := 2000 * L ^ 2) (c := 1000) (by positivity) (by norm_num)
  have h12 := log_le_twelve (a := 1000) (by norm_num) (by norm_num)
  have h7 : log 1000 ≤ 7 := by
    rw [Real.log_le_iff_le_exp (by norm_num)]
    have he : (2.7 : ℝ) < exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
    have h7 : (2.7 : ℝ) ^ 7 ≤ exp 1 ^ 7 := pow_le_pow_left₀ (by norm_num) he.le 7
    rw [← Real.exp_nat_mul] at h7
    norm_num at h7
    linarith
  have : 2000 * L ^ 2 / 1000 = 2 * L ^ 2 := by ring
  linarith

/-- **The analytic exponent.** For `L ≥ 41`, `0 ≤ lb ≤ L`, `0 ≤ lρ ≤ L/41 + 11`, `0 ≤ ρ ≤ 1600 L`, `0 ≤ lN ≤ 2L² + 6`, with
`K = 2000 L` and `N = 2000 L²`: `(LK²/2)(lb + lρ) + ρ K L² /2 · 0.7 + N lN − N(N − 1) ≤ −1`. -/
theorem analytic_exponent_le {L lb lρ ρ lN : ℝ} (hL : 41 ≤ L) (hlb : 0 ≤ lb) (hlb' : lb ≤ L) (hlρ : 0 ≤ lρ)
    (hlρ' : lρ ≤ L / 41 + 11) (hρ : 0 ≤ ρ) (hρ' : ρ ≤ 1600 * L) (hlN : 0 ≤ lN) (hlN' : lN ≤ 2 * L ^ 2 + 6) :
    L * (2000 * L) ^ 2 / 2 * (lb + lρ) + ρ * (2000 * L) * L ^ 2 / 2 * 0.7 + 2000 * L ^ 2 * lN -
      2000 * L ^ 2 * (2000 * L ^ 2 - 1) ≤ -1 := by
  have hL0 : 0 ≤ L := by linarith
  have h1 : L * (2000 * L) ^ 2 / 2 * (lb + lρ) ≤ 2000000 * L ^ 3 * (L + L / 41 + 11) := by
    have : lb + lρ ≤ L + L / 41 + 11 := by linarith
    have hc : 0 ≤ L * (2000 * L) ^ 2 / 2 := by positivity
    calc L * (2000 * L) ^ 2 / 2 * (lb + lρ) ≤ L * (2000 * L) ^ 2 / 2 * (L + L / 41 + 11) :=
          mul_le_mul_of_nonneg_left this hc
      _ = 2000000 * L ^ 3 * (L + L / 41 + 11) := by ring
  have h2 : ρ * (2000 * L) * L ^ 2 / 2 * 0.7 ≤ 1120000 * L ^ 4 := by
    have hc : 0 ≤ (2000 * L) * L ^ 2 / 2 * 0.7 := by positivity
    calc ρ * (2000 * L) * L ^ 2 / 2 * 0.7 = ρ * ((2000 * L) * L ^ 2 / 2 * 0.7) := by ring
      _ ≤ (1600 * L) * ((2000 * L) * L ^ 2 / 2 * 0.7) := mul_le_mul_of_nonneg_right hρ' hc
      _ = 1120000 * L ^ 4 := by ring
  have h3 : 2000 * L ^ 2 * lN ≤ 2000 * L ^ 2 * (2 * L ^ 2 + 6) :=
    mul_le_mul_of_nonneg_left hlN' (by positivity)
  have h4 : 22000000 * L ^ 3 ≤ 22000000 / 41 * L ^ 4 := by
    have : L ^ 3 * 41 ≤ L ^ 3 * L := mul_le_mul_of_nonneg_left hL (by positivity)
    nlinarith
  have h5 : 16000 * L ^ 2 + 12 ≤ 1000 * L ^ 4 := by nlinarith
  nlinarith

/-- **The perturbation exponent.** For `L ≥ 41`, `0 ≤ lb ≤ L`, `0 ≤ lW ≤ L/41 + 11`, `0 ≤ W ≤ 216 L`, `0 ≤ lN ≤ 2L² + 6`,
`l4 ≤ 5L² + 20`: `l4 + (LK²/2)(lb + lW) + N lN + W K L²/2 · 0.7 ≤ 3·10⁶ L⁴`. -/
theorem perturb_exponent_le {L lb lW W lN l4 : ℝ} (hL : 41 ≤ L) (hlb : 0 ≤ lb) (hlb' : lb ≤ L) (hlW : 0 ≤ lW)
    (hlW' : lW ≤ L / 41 + 11) (hW : 0 ≤ W) (hW' : W ≤ 216 * L) (hlN : 0 ≤ lN) (hlN' : lN ≤ 2 * L ^ 2 + 6)
    (hl4 : l4 ≤ 5 * L ^ 2 + 20) :
    l4 + L * (2000 * L) ^ 2 / 2 * (lb + lW) + 2000 * L ^ 2 * lN + W * (2000 * L) * L ^ 2 / 2 * 0.7 ≤
      3000000 * L ^ 4 := by
  have hL0 : 0 ≤ L := by linarith
  have h1 : L * (2000 * L) ^ 2 / 2 * (lb + lW) ≤ 2000000 * L ^ 3 * (L + L / 41 + 11) := by
    have : lb + lW ≤ L + L / 41 + 11 := by linarith
    have hc : 0 ≤ L * (2000 * L) ^ 2 / 2 := by positivity
    calc L * (2000 * L) ^ 2 / 2 * (lb + lW) ≤ L * (2000 * L) ^ 2 / 2 * (L + L / 41 + 11) :=
          mul_le_mul_of_nonneg_left this hc
      _ = 2000000 * L ^ 3 * (L + L / 41 + 11) := by ring
  have h2 : W * (2000 * L) * L ^ 2 / 2 * 0.7 ≤ 151200 * L ^ 4 := by
    have hc : 0 ≤ (2000 * L) * L ^ 2 / 2 * 0.7 := by positivity
    calc W * (2000 * L) * L ^ 2 / 2 * 0.7 = W * ((2000 * L) * L ^ 2 / 2 * 0.7) := by ring
      _ ≤ (216 * L) * ((2000 * L) * L ^ 2 / 2 * 0.7) := mul_le_mul_of_nonneg_right hW' hc
      _ = 151200 * L ^ 4 := by ring
  have h3 : 2000 * L ^ 2 * lN ≤ 2000 * L ^ 2 * (2 * L ^ 2 + 6) :=
    mul_le_mul_of_nonneg_left hlN' (by positivity)
  have h4 : 22000000 * L ^ 3 ≤ 22000000 / 41 * L ^ 4 := by
    have : L ^ 3 * 41 ≤ L ^ 3 * L := mul_le_mul_of_nonneg_left hL (by positivity)
    nlinarith
  have h5 : 17000 * L ^ 2 + 20 ≤ 1000 * L ^ 4 := by nlinarith
  nlinarith

end RH.TwoLogs
