import Vendor.Whole.Dec27.Collatz.OneRunPrime

/-!
# Steiner's theorem: no Collatz cycle with one run of odd steps but `1 → 2 → 1`

Tom, 2026-12-28: "Cycle half. Seek a failing gap prime for every nontrivial pattern", "how compute heavy is it", "with sage",
"do it lets see".

**What was there.** `OneRunPrime`: a one-run pattern (`k` odd steps, then `l` even) is a cycle exactly when
`2^{k+l} − 3^k ∣ 2^l − 1`, which forces `2^{k+l} − 2^l < 3^k < 2^{k+l}` (`one_run_cycle_bits`). `CycleCircuit`: a cycle with one
run is a `Circuit`, with Steiner's equation and divisibility (`circuit_steiner`), `3^k < 2^{k+l}` (`circuit_three_lt`), and through the
tree's two-log bound `k ≤ 1.7·10¹³` (`circuit_run_le`). Mathlib: `Real.hasSum_log_one_add_inv` (the series of `log (1 + 1/a)`).

**The proof** (R. Steiner, 1977; here with explicit, kernel-checked constants).
* §1, `log 2` and `log (3/2)` to 36 digits from 34 and 24 terms of `log (1 + 1/a) = Σ 2/(2k+1) (2a+1)^{−(2k+1)}` with a geometric
  tail (`log_series_bounds`, `log_two_bounds36`, `log_three_halves_bounds36`), so `α = log 3/log 2` to `10⁻³⁴` (`logRatio_bounds`).
* §2, **`best_approx`**: if `p/q`, `p'/q'` have `p'q − pq' = ±1` and `α` lies between them, every `r/k` with `0 < k < q'` has
  `|r − kα| ≥ |p − qα|` (write `(r, k)` in the basis `(p, q)`, `(p', q')`; the coefficients have opposite signs).
* §3, the 29 convergents of `α` up to `q₂₈ = 52449289519716 > 1.7·10¹³`, each consecutive pair with determinant `±1` and `α` between
  them, and at each `|p_m − q_m α| > 3/2^{c_m}` (`steiner_case_m`, `m = 4, …, 27`).
* §4, from the bits: `0 < (k + l) − kα < 3/2^k` (`bits_real`); for `13 ≤ k < q₂₈` this contradicts `best_approx` at the convergents
  around `k`; for `2 ≤ k ≤ 12` a finite check (`small_no_bits`); so **`no_leading_ones`**: for `2 ≤ k ≤ 1.7·10¹³`, `3^k` never
  begins with `k` ones in binary.
* **`steiner`**: every circuit is `n = 1`, `k = 1`, `l = 1`. **`one_run_no_cycle`**, **`one_run_failing_prime_all`**: no one-run
  pattern but `(k, l) = (1, 1)` carries a whole-number cycle, and every other contracting one has a failing gap prime.

**Triviality check.** The constants are certified in the kernel (`norm_num`, `decide`); the series, the best-approximation lemma
and the large-`k` bound are proofs. What the computation does is supply the 29 convergents and 36 digits; Sage gave them and Lean
checks every one. **Not here:** cycles with two or more runs.
-/

set_option autoImplicit false
set_option maxHeartbeats 4000000

noncomputable section

namespace RH.Collatz

open Real Finset

/-! ## 1. The logarithms -/

theorem log_series_bounds {a : ℝ} (ha : 0 < a) (N : ℕ) :
    (∑ k ∈ range N, (2 : ℝ) * (1 / (2 * (k : ℝ) + 1)) * (1 / (2 * a + 1)) ^ (2 * k + 1)) ≤ log (1 + a⁻¹) ∧
      log (1 + a⁻¹) ≤ (∑ k ∈ range N, (2 : ℝ) * (1 / (2 * (k : ℝ) + 1)) * (1 / (2 * a + 1)) ^ (2 * k + 1)) +
        2 * (1 / (2 * (N : ℝ) + 1)) * (1 / (2 * a + 1)) ^ (2 * N + 1) / (1 - (1 / (2 * a + 1)) ^ 2) := by
  have h := Real.hasSum_log_one_add_inv ha
  set r : ℝ := 1 / (2 * a + 1) with hr
  have hr0 : 0 ≤ r := by positivity
  have hr1 : r < 1 := by rw [hr, div_lt_one (by linarith)]; linarith
  set f : ℕ → ℝ := fun k => 2 * (1 / (2 * (k : ℝ) + 1)) * r ^ (2 * k + 1) with hf
  have hf0 : ∀ k, 0 ≤ f k := fun k => by simp only [hf]; positivity
  refine ⟨sum_le_hasSum (range N) (fun i _ => hf0 i) h, ?_⟩
  have htail := (hasSum_nat_add_iff' N).2 h
  have hr2 : r ^ 2 < 1 := by nlinarith
  set c : ℝ := 2 * (1 / (2 * (N : ℝ) + 1)) * r ^ (2 * N + 1) with hc
  have hg := (hasSum_geometric_of_lt_one (by positivity) hr2).mul_left c
  have hle : ∀ k, f (k + N) ≤ c * (r ^ 2) ^ k := by
    intro k
    simp only [hf, hc]
    have e : r ^ (2 * (k + N) + 1) = r ^ (2 * N + 1) * (r ^ 2) ^ k := by
      rw [← pow_mul, ← pow_add]; congr 1; ring
    rw [e]
    have h1 : 1 / (2 * ((k + N : ℕ) : ℝ) + 1) ≤ 1 / (2 * (N : ℝ) + 1) := by
      apply one_div_le_one_div_of_le (by positivity)
      push_cast
      linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
    have h2 : 0 ≤ r ^ (2 * N + 1) * (r ^ 2) ^ k := by positivity
    have h3 : 0 ≤ 1 / (2 * ((k + N : ℕ) : ℝ) + 1) := by positivity
    calc 2 * (1 / (2 * ((k + N : ℕ) : ℝ) + 1)) * (r ^ (2 * N + 1) * (r ^ 2) ^ k)
        ≤ 2 * (1 / (2 * (N : ℝ) + 1)) * (r ^ (2 * N + 1) * (r ^ 2) ^ k) := by gcongr
      _ = 2 * (1 / (2 * (N : ℝ) + 1)) * r ^ (2 * N + 1) * (r ^ 2) ^ k := by ring
  have hcmp := hasSum_le hle htail hg
  have e2 : c / (1 - r ^ 2) = c * (1 - r ^ 2)⁻¹ := div_eq_mul_inv _ _
  linarith

theorem log_two_bounds36 : (693147180559945309417232121458176529 : ℝ) / 10 ^ 36 ≤ log 2 ∧ log 2 ≤ (693147180559945309417232121458176569 : ℝ) / 10 ^ 36 := by
  have h := log_series_bounds (a := 1) one_pos 34
  rw [show (1 : ℝ) + 1⁻¹ = 2 by norm_num] at h
  norm_num [Finset.sum_range_succ] at h
  constructor <;> linarith [h.1, h.2]

theorem log_three_halves_bounds36 : (405465108108164381978013115464349134 : ℝ) / 10 ^ 36 ≤ log (3 / 2) ∧ log (3 / 2) ≤ (405465108108164381978013115464349137 : ℝ) / 10 ^ 36 := by
  have h := log_series_bounds (a := 2) two_pos 24
  rw [show (1 : ℝ) + 2⁻¹ = 3 / 2 by norm_num] at h
  norm_num [Finset.sum_range_succ] at h
  have e : log (3 / 2) = log 3 - log 2 := Real.log_div (by norm_num) (by norm_num)
  constructor <;> linarith [h.1, h.2, e]

theorem log_three_eq : log 3 = log 2 + log (3 / 2) := by
  rw [← Real.log_mul (by norm_num) (by norm_num)]; norm_num

/-- `α = log 3 / log 2`. -/
def logRatio : ℝ := log 3 / log 2

theorem logRatio_bounds : (15849625007211561814537389439478165 : ℝ) / 10 ^ 34 ≤ logRatio ∧ logRatio ≤ (15849625007211561814537389439478166 : ℝ) / 10 ^ 34 := by
  obtain ⟨h2l, h2u⟩ := log_two_bounds36
  obtain ⟨h3l, h3u⟩ := log_three_halves_bounds36
  have h3 := log_three_eq
  have hpos : 0 < log 2 := Real.log_pos (by norm_num)
  unfold logRatio
  constructor
  · rw [le_div_iff₀ hpos]; linarith
  · rw [div_le_iff₀ hpos]; linarith

/-! ## 2. The best approximations -/

theorem abs_le_abs_add_of_mul_nonneg {x y : ℝ} (h : 0 ≤ x * y) : |x| ≤ |x + y| := by
  have : x ^ 2 ≤ (x + y) ^ 2 := by nlinarith [sq_nonneg y]
  exact sq_le_sq.mp this

/-- **Best approximation**: if `p'q − pq' = ±1` and `α` lies between `p/q` and `p'/q'`, then every `r/k` with `0 < k < q'` has
`|r − kα| ≥ |p − qα|`. -/
theorem best_approx {α : ℝ} {p q p' q' : ℤ} (hq : 0 < q) (hq' : 0 < q')
    (hdet : p' * q - p * q' = 1 ∨ p' * q - p * q' = -1)
    (hsign : ((p : ℝ) - q * α) * ((p' : ℝ) - q' * α) ≤ 0) {r k : ℤ} (hk : 0 < k) (hk' : k < q') :
    |(p : ℝ) - q * α| ≤ |(r : ℝ) - k * α| := by
  set D := p' * q - p * q' with hD
  have hD2 : D * D = 1 := by rcases hdet with h | h <;> rw [h] <;> norm_num
  set a : ℤ := D * (k * p' - r * q') with ha
  set b : ℤ := D * (q * r - p * k) with hb
  have hak : a * q + b * q' = k := by
    have : a * q + b * q' = D * D * k := by rw [ha, hb, hD]; ring
    rw [this, hD2, one_mul]
  have har : a * p + b * p' = r := by
    have : a * p + b * p' = D * D * r := by rw [ha, hb, hD]; ring
    rw [this, hD2, one_mul]
  have hsplit : (r : ℝ) - k * α = a * ((p : ℝ) - q * α) + b * ((p' : ℝ) - q' * α) := by
    have h1 : (r : ℝ) = a * p + b * p' := by exact_mod_cast har.symm
    have h2 : (k : ℝ) = a * q + b * q' := by exact_mod_cast hak.symm
    rw [h1, h2]; ring
  set e₁ : ℝ := (p : ℝ) - q * α
  set e₂ : ℝ := (p' : ℝ) - q' * α
  rw [hsplit]
  rcases lt_trichotomy b 0 with hb0 | hb0 | hb0
  · have hbq : b * q' < 0 := mul_neg_of_neg_of_pos hb0 hq'
    have haq : 0 < a * q := by linarith
    have ha0 : 0 < a := by nlinarith
    have ha1 : (1 : ℝ) ≤ a := by exact_mod_cast ha0
    have hb1 : (b : ℝ) < 0 := by exact_mod_cast hb0
    have hxy : 0 ≤ (a * e₁) * (b * e₂) := by
      have : (a * e₁) * (b * e₂) = (a * b) * (e₁ * e₂) := by ring
      rw [this]
      exact mul_nonneg_of_nonpos_of_nonpos (by nlinarith) hsign
    calc |e₁| ≤ |(a : ℝ)| * |e₁| := le_mul_of_one_le_left (abs_nonneg _) (by rw [abs_of_pos (by linarith)]; exact ha1)
      _ = |a * e₁| := (abs_mul _ _).symm
      _ ≤ |a * e₁ + b * e₂| := abs_le_abs_add_of_mul_nonneg hxy
  · rw [hb0] at hak
    simp only [zero_mul, add_zero] at hak
    have ha0 : 0 < a := by nlinarith
    have ha1 : (1 : ℝ) ≤ a := by exact_mod_cast ha0
    rw [hb0]
    simp only [Int.cast_zero, zero_mul, add_zero]
    calc |e₁| ≤ |(a : ℝ)| * |e₁| := le_mul_of_one_le_left (abs_nonneg _) (by rw [abs_of_pos (by linarith)]; exact ha1)
      _ = |a * e₁| := (abs_mul _ _).symm
  · have hbq : q' ≤ b * q' := le_mul_of_one_le_left hq'.le hb0
    have haq : a * q < 0 := by linarith
    have ha0 : a < 0 := by nlinarith
    have ha1 : (a : ℝ) ≤ -1 := by exact_mod_cast (show a ≤ -1 by omega)
    have hb1 : (0 : ℝ) < b := by exact_mod_cast hb0
    have hxy : 0 ≤ (a * e₁) * (b * e₂) := by
      have : (a * e₁) * (b * e₂) = (a * b) * (e₁ * e₂) := by ring
      rw [this]
      exact mul_nonneg_of_nonpos_of_nonpos (by nlinarith) hsign
    calc |e₁| ≤ |(a : ℝ)| * |e₁| := le_mul_of_one_le_left (abs_nonneg _) (by rw [abs_of_neg (by linarith)]; linarith)
      _ = |a * e₁| := (abs_mul _ _).symm
      _ ≤ |a * e₁ + b * e₂| := abs_le_abs_add_of_mul_nonneg hxy

/-! ## 3. The convergents of `log 3 / log 2` -/
theorem steiner_case_4 {k r : ℕ} (hk : 13 ≤ k) (hlo : 12 ≤ k) (hhi : k < 41)
    (hpos : 0 < (r : ℝ) - k * logRatio) (hsmall : (r : ℝ) - k * logRatio < 3 / 2 ^ k) : False := by
  obtain ⟨hl, hu⟩ := logRatio_bounds
  have s1 : (((19 : ℤ) : ℝ) - ((12 : ℤ) : ℝ) * logRatio) < 0 := by push_cast; linarith
  have s2 : 0 < (((65 : ℤ) : ℝ) - ((41 : ℤ) : ℝ) * logRatio) := by push_cast; linarith
  have hsign : (((19 : ℤ) : ℝ) - ((12 : ℤ) : ℝ) * logRatio) * (((65 : ℤ) : ℝ) - ((41 : ℤ) : ℝ) * logRatio) ≤ 0 := by
    nlinarith
  have hb := best_approx (α := logRatio) (p := 19) (q := 12) (p' := 65) (q' := 41) (by norm_num) (by norm_num)
    (by norm_num) hsign (r := (r : ℤ)) (k := (k : ℤ)) (by omega) (by exact_mod_cast hhi)
  have hδ : (3 : ℝ) / 2 ^ 13 ≤ |(((19 : ℤ) : ℝ) - ((12 : ℤ) : ℝ) * logRatio)| := by
    rw [abs_of_neg s1]
    have hn : (3 : ℝ) / 2 ^ 13 ≤ 12 * (15849625007211561814537389439478165 / 10 ^ 34) - 19 := by norm_num
    push_cast; linarith
  have hpow : (3 : ℝ) / 2 ^ k ≤ 3 / 2 ^ 13 :=
    div_le_div_of_nonneg_left (by norm_num) (by positivity) (pow_le_pow_right₀ (by norm_num) (by omega))
  push_cast at hb
  rw [abs_of_pos hpos] at hb
  linarith

theorem steiner_case_5 {k r : ℕ} (hk : 13 ≤ k) (hlo : 41 ≤ k) (hhi : k < 53)
    (hpos : 0 < (r : ℝ) - k * logRatio) (hsmall : (r : ℝ) - k * logRatio < 3 / 2 ^ k) : False := by
  obtain ⟨hl, hu⟩ := logRatio_bounds
  have s1 : 0 < (((65 : ℤ) : ℝ) - ((41 : ℤ) : ℝ) * logRatio) := by push_cast; linarith
  have s2 : (((84 : ℤ) : ℝ) - ((53 : ℤ) : ℝ) * logRatio) < 0 := by push_cast; linarith
  have hsign : (((65 : ℤ) : ℝ) - ((41 : ℤ) : ℝ) * logRatio) * (((84 : ℤ) : ℝ) - ((53 : ℤ) : ℝ) * logRatio) ≤ 0 := by
    nlinarith
  have hb := best_approx (α := logRatio) (p := 65) (q := 41) (p' := 84) (q' := 53) (by norm_num) (by norm_num)
    (by norm_num) hsign (r := (r : ℤ)) (k := (k : ℤ)) (by omega) (by exact_mod_cast hhi)
  have hδ : (3 : ℝ) / 2 ^ 41 ≤ |(((65 : ℤ) : ℝ) - ((41 : ℤ) : ℝ) * logRatio)| := by
    rw [abs_of_pos s1]
    have hn : (3 : ℝ) / 2 ^ 41 ≤ 65 - 41 * (15849625007211561814537389439478166 / 10 ^ 34) := by norm_num
    push_cast; linarith
  have hpow : (3 : ℝ) / 2 ^ k ≤ 3 / 2 ^ 41 :=
    div_le_div_of_nonneg_left (by norm_num) (by positivity) (pow_le_pow_right₀ (by norm_num) (by omega))
  push_cast at hb
  rw [abs_of_pos hpos] at hb
  linarith

theorem steiner_case_6 {k r : ℕ} (hk : 13 ≤ k) (hlo : 53 ≤ k) (hhi : k < 306)
    (hpos : 0 < (r : ℝ) - k * logRatio) (hsmall : (r : ℝ) - k * logRatio < 3 / 2 ^ k) : False := by
  obtain ⟨hl, hu⟩ := logRatio_bounds
  have s1 : (((84 : ℤ) : ℝ) - ((53 : ℤ) : ℝ) * logRatio) < 0 := by push_cast; linarith
  have s2 : 0 < (((485 : ℤ) : ℝ) - ((306 : ℤ) : ℝ) * logRatio) := by push_cast; linarith
  have hsign : (((84 : ℤ) : ℝ) - ((53 : ℤ) : ℝ) * logRatio) * (((485 : ℤ) : ℝ) - ((306 : ℤ) : ℝ) * logRatio) ≤ 0 := by
    nlinarith
  have hb := best_approx (α := logRatio) (p := 84) (q := 53) (p' := 485) (q' := 306) (by norm_num) (by norm_num)
    (by norm_num) hsign (r := (r : ℤ)) (k := (k : ℤ)) (by omega) (by exact_mod_cast hhi)
  have hδ : (3 : ℝ) / 2 ^ 53 ≤ |(((84 : ℤ) : ℝ) - ((53 : ℤ) : ℝ) * logRatio)| := by
    rw [abs_of_neg s1]
    have hn : (3 : ℝ) / 2 ^ 53 ≤ 53 * (15849625007211561814537389439478165 / 10 ^ 34) - 84 := by norm_num
    push_cast; linarith
  have hpow : (3 : ℝ) / 2 ^ k ≤ 3 / 2 ^ 53 :=
    div_le_div_of_nonneg_left (by norm_num) (by positivity) (pow_le_pow_right₀ (by norm_num) (by omega))
  push_cast at hb
  rw [abs_of_pos hpos] at hb
  linarith

theorem steiner_case_7 {k r : ℕ} (hk : 13 ≤ k) (hlo : 306 ≤ k) (hhi : k < 665)
    (hpos : 0 < (r : ℝ) - k * logRatio) (hsmall : (r : ℝ) - k * logRatio < 3 / 2 ^ k) : False := by
  obtain ⟨hl, hu⟩ := logRatio_bounds
  have s1 : 0 < (((485 : ℤ) : ℝ) - ((306 : ℤ) : ℝ) * logRatio) := by push_cast; linarith
  have s2 : (((1054 : ℤ) : ℝ) - ((665 : ℤ) : ℝ) * logRatio) < 0 := by push_cast; linarith
  have hsign : (((485 : ℤ) : ℝ) - ((306 : ℤ) : ℝ) * logRatio) * (((1054 : ℤ) : ℝ) - ((665 : ℤ) : ℝ) * logRatio) ≤ 0 := by
    nlinarith
  have hb := best_approx (α := logRatio) (p := 485) (q := 306) (p' := 1054) (q' := 665) (by norm_num) (by norm_num)
    (by norm_num) hsign (r := (r : ℤ)) (k := (k : ℤ)) (by omega) (by exact_mod_cast hhi)
  have hδ : (3 : ℝ) / 2 ^ 60 ≤ |(((485 : ℤ) : ℝ) - ((306 : ℤ) : ℝ) * logRatio)| := by
    rw [abs_of_pos s1]
    have hn : (3 : ℝ) / 2 ^ 60 ≤ 485 - 306 * (15849625007211561814537389439478166 / 10 ^ 34) := by norm_num
    push_cast; linarith
  have hpow : (3 : ℝ) / 2 ^ k ≤ 3 / 2 ^ 60 :=
    div_le_div_of_nonneg_left (by norm_num) (by positivity) (pow_le_pow_right₀ (by norm_num) (by omega))
  push_cast at hb
  rw [abs_of_pos hpos] at hb
  linarith

theorem steiner_case_8 {k r : ℕ} (hk : 13 ≤ k) (hlo : 665 ≤ k) (hhi : k < 15601)
    (hpos : 0 < (r : ℝ) - k * logRatio) (hsmall : (r : ℝ) - k * logRatio < 3 / 2 ^ k) : False := by
  obtain ⟨hl, hu⟩ := logRatio_bounds
  have s1 : (((1054 : ℤ) : ℝ) - ((665 : ℤ) : ℝ) * logRatio) < 0 := by push_cast; linarith
  have s2 : 0 < (((24727 : ℤ) : ℝ) - ((15601 : ℤ) : ℝ) * logRatio) := by push_cast; linarith
  have hsign : (((1054 : ℤ) : ℝ) - ((665 : ℤ) : ℝ) * logRatio) * (((24727 : ℤ) : ℝ) - ((15601 : ℤ) : ℝ) * logRatio) ≤ 0 := by
    nlinarith
  have hb := best_approx (α := logRatio) (p := 1054) (q := 665) (p' := 24727) (q' := 15601) (by norm_num) (by norm_num)
    (by norm_num) hsign (r := (r : ℤ)) (k := (k : ℤ)) (by omega) (by exact_mod_cast hhi)
  have hδ : (3 : ℝ) / 2 ^ 60 ≤ |(((1054 : ℤ) : ℝ) - ((665 : ℤ) : ℝ) * logRatio)| := by
    rw [abs_of_neg s1]
    have hn : (3 : ℝ) / 2 ^ 60 ≤ 665 * (15849625007211561814537389439478165 / 10 ^ 34) - 1054 := by norm_num
    push_cast; linarith
  have hpow : (3 : ℝ) / 2 ^ k ≤ 3 / 2 ^ 60 :=
    div_le_div_of_nonneg_left (by norm_num) (by positivity) (pow_le_pow_right₀ (by norm_num) (by omega))
  push_cast at hb
  rw [abs_of_pos hpos] at hb
  linarith

theorem steiner_case_9 {k r : ℕ} (hk : 13 ≤ k) (hlo : 15601 ≤ k) (hhi : k < 31867)
    (hpos : 0 < (r : ℝ) - k * logRatio) (hsmall : (r : ℝ) - k * logRatio < 3 / 2 ^ k) : False := by
  obtain ⟨hl, hu⟩ := logRatio_bounds
  have s1 : 0 < (((24727 : ℤ) : ℝ) - ((15601 : ℤ) : ℝ) * logRatio) := by push_cast; linarith
  have s2 : (((50508 : ℤ) : ℝ) - ((31867 : ℤ) : ℝ) * logRatio) < 0 := by push_cast; linarith
  have hsign : (((24727 : ℤ) : ℝ) - ((15601 : ℤ) : ℝ) * logRatio) * (((50508 : ℤ) : ℝ) - ((31867 : ℤ) : ℝ) * logRatio) ≤ 0 := by
    nlinarith
  have hb := best_approx (α := logRatio) (p := 24727) (q := 15601) (p' := 50508) (q' := 31867) (by norm_num) (by norm_num)
    (by norm_num) hsign (r := (r : ℤ)) (k := (k : ℤ)) (by omega) (by exact_mod_cast hhi)
  have hδ : (3 : ℝ) / 2 ^ 60 ≤ |(((24727 : ℤ) : ℝ) - ((15601 : ℤ) : ℝ) * logRatio)| := by
    rw [abs_of_pos s1]
    have hn : (3 : ℝ) / 2 ^ 60 ≤ 24727 - 15601 * (15849625007211561814537389439478166 / 10 ^ 34) := by norm_num
    push_cast; linarith
  have hpow : (3 : ℝ) / 2 ^ k ≤ 3 / 2 ^ 60 :=
    div_le_div_of_nonneg_left (by norm_num) (by positivity) (pow_le_pow_right₀ (by norm_num) (by omega))
  push_cast at hb
  rw [abs_of_pos hpos] at hb
  linarith

theorem steiner_case_10 {k r : ℕ} (hk : 13 ≤ k) (hlo : 31867 ≤ k) (hhi : k < 79335)
    (hpos : 0 < (r : ℝ) - k * logRatio) (hsmall : (r : ℝ) - k * logRatio < 3 / 2 ^ k) : False := by
  obtain ⟨hl, hu⟩ := logRatio_bounds
  have s1 : (((50508 : ℤ) : ℝ) - ((31867 : ℤ) : ℝ) * logRatio) < 0 := by push_cast; linarith
  have s2 : 0 < (((125743 : ℤ) : ℝ) - ((79335 : ℤ) : ℝ) * logRatio) := by push_cast; linarith
  have hsign : (((50508 : ℤ) : ℝ) - ((31867 : ℤ) : ℝ) * logRatio) * (((125743 : ℤ) : ℝ) - ((79335 : ℤ) : ℝ) * logRatio) ≤ 0 := by
    nlinarith
  have hb := best_approx (α := logRatio) (p := 50508) (q := 31867) (p' := 125743) (q' := 79335) (by norm_num) (by norm_num)
    (by norm_num) hsign (r := (r : ℤ)) (k := (k : ℤ)) (by omega) (by exact_mod_cast hhi)
  have hδ : (3 : ℝ) / 2 ^ 60 ≤ |(((50508 : ℤ) : ℝ) - ((31867 : ℤ) : ℝ) * logRatio)| := by
    rw [abs_of_neg s1]
    have hn : (3 : ℝ) / 2 ^ 60 ≤ 31867 * (15849625007211561814537389439478165 / 10 ^ 34) - 50508 := by norm_num
    push_cast; linarith
  have hpow : (3 : ℝ) / 2 ^ k ≤ 3 / 2 ^ 60 :=
    div_le_div_of_nonneg_left (by norm_num) (by positivity) (pow_le_pow_right₀ (by norm_num) (by omega))
  push_cast at hb
  rw [abs_of_pos hpos] at hb
  linarith

theorem steiner_case_11 {k r : ℕ} (hk : 13 ≤ k) (hlo : 79335 ≤ k) (hhi : k < 111202)
    (hpos : 0 < (r : ℝ) - k * logRatio) (hsmall : (r : ℝ) - k * logRatio < 3 / 2 ^ k) : False := by
  obtain ⟨hl, hu⟩ := logRatio_bounds
  have s1 : 0 < (((125743 : ℤ) : ℝ) - ((79335 : ℤ) : ℝ) * logRatio) := by push_cast; linarith
  have s2 : (((176251 : ℤ) : ℝ) - ((111202 : ℤ) : ℝ) * logRatio) < 0 := by push_cast; linarith
  have hsign : (((125743 : ℤ) : ℝ) - ((79335 : ℤ) : ℝ) * logRatio) * (((176251 : ℤ) : ℝ) - ((111202 : ℤ) : ℝ) * logRatio) ≤ 0 := by
    nlinarith
  have hb := best_approx (α := logRatio) (p := 125743) (q := 79335) (p' := 176251) (q' := 111202) (by norm_num) (by norm_num)
    (by norm_num) hsign (r := (r : ℤ)) (k := (k : ℤ)) (by omega) (by exact_mod_cast hhi)
  have hδ : (3 : ℝ) / 2 ^ 60 ≤ |(((125743 : ℤ) : ℝ) - ((79335 : ℤ) : ℝ) * logRatio)| := by
    rw [abs_of_pos s1]
    have hn : (3 : ℝ) / 2 ^ 60 ≤ 125743 - 79335 * (15849625007211561814537389439478166 / 10 ^ 34) := by norm_num
    push_cast; linarith
  have hpow : (3 : ℝ) / 2 ^ k ≤ 3 / 2 ^ 60 :=
    div_le_div_of_nonneg_left (by norm_num) (by positivity) (pow_le_pow_right₀ (by norm_num) (by omega))
  push_cast at hb
  rw [abs_of_pos hpos] at hb
  linarith

theorem steiner_case_12 {k r : ℕ} (hk : 13 ≤ k) (hlo : 111202 ≤ k) (hhi : k < 190537)
    (hpos : 0 < (r : ℝ) - k * logRatio) (hsmall : (r : ℝ) - k * logRatio < 3 / 2 ^ k) : False := by
  obtain ⟨hl, hu⟩ := logRatio_bounds
  have s1 : (((176251 : ℤ) : ℝ) - ((111202 : ℤ) : ℝ) * logRatio) < 0 := by push_cast; linarith
  have s2 : 0 < (((301994 : ℤ) : ℝ) - ((190537 : ℤ) : ℝ) * logRatio) := by push_cast; linarith
  have hsign : (((176251 : ℤ) : ℝ) - ((111202 : ℤ) : ℝ) * logRatio) * (((301994 : ℤ) : ℝ) - ((190537 : ℤ) : ℝ) * logRatio) ≤ 0 := by
    nlinarith
  have hb := best_approx (α := logRatio) (p := 176251) (q := 111202) (p' := 301994) (q' := 190537) (by norm_num) (by norm_num)
    (by norm_num) hsign (r := (r : ℤ)) (k := (k : ℤ)) (by omega) (by exact_mod_cast hhi)
  have hδ : (3 : ℝ) / 2 ^ 60 ≤ |(((176251 : ℤ) : ℝ) - ((111202 : ℤ) : ℝ) * logRatio)| := by
    rw [abs_of_neg s1]
    have hn : (3 : ℝ) / 2 ^ 60 ≤ 111202 * (15849625007211561814537389439478165 / 10 ^ 34) - 176251 := by norm_num
    push_cast; linarith
  have hpow : (3 : ℝ) / 2 ^ k ≤ 3 / 2 ^ 60 :=
    div_le_div_of_nonneg_left (by norm_num) (by positivity) (pow_le_pow_right₀ (by norm_num) (by omega))
  push_cast at hb
  rw [abs_of_pos hpos] at hb
  linarith

theorem steiner_case_13 {k r : ℕ} (hk : 13 ≤ k) (hlo : 190537 ≤ k) (hhi : k < 10590737)
    (hpos : 0 < (r : ℝ) - k * logRatio) (hsmall : (r : ℝ) - k * logRatio < 3 / 2 ^ k) : False := by
  obtain ⟨hl, hu⟩ := logRatio_bounds
  have s1 : 0 < (((301994 : ℤ) : ℝ) - ((190537 : ℤ) : ℝ) * logRatio) := by push_cast; linarith
  have s2 : (((16785921 : ℤ) : ℝ) - ((10590737 : ℤ) : ℝ) * logRatio) < 0 := by push_cast; linarith
  have hsign : (((301994 : ℤ) : ℝ) - ((190537 : ℤ) : ℝ) * logRatio) * (((16785921 : ℤ) : ℝ) - ((10590737 : ℤ) : ℝ) * logRatio) ≤ 0 := by
    nlinarith
  have hb := best_approx (α := logRatio) (p := 301994) (q := 190537) (p' := 16785921) (q' := 10590737) (by norm_num) (by norm_num)
    (by norm_num) hsign (r := (r : ℤ)) (k := (k : ℤ)) (by omega) (by exact_mod_cast hhi)
  have hδ : (3 : ℝ) / 2 ^ 60 ≤ |(((301994 : ℤ) : ℝ) - ((190537 : ℤ) : ℝ) * logRatio)| := by
    rw [abs_of_pos s1]
    have hn : (3 : ℝ) / 2 ^ 60 ≤ 301994 - 190537 * (15849625007211561814537389439478166 / 10 ^ 34) := by norm_num
    push_cast; linarith
  have hpow : (3 : ℝ) / 2 ^ k ≤ 3 / 2 ^ 60 :=
    div_le_div_of_nonneg_left (by norm_num) (by positivity) (pow_le_pow_right₀ (by norm_num) (by omega))
  push_cast at hb
  rw [abs_of_pos hpos] at hb
  linarith

theorem steiner_case_14 {k r : ℕ} (hk : 13 ≤ k) (hlo : 10590737 ≤ k) (hhi : k < 10781274)
    (hpos : 0 < (r : ℝ) - k * logRatio) (hsmall : (r : ℝ) - k * logRatio < 3 / 2 ^ k) : False := by
  obtain ⟨hl, hu⟩ := logRatio_bounds
  have s1 : (((16785921 : ℤ) : ℝ) - ((10590737 : ℤ) : ℝ) * logRatio) < 0 := by push_cast; linarith
  have s2 : 0 < (((17087915 : ℤ) : ℝ) - ((10781274 : ℤ) : ℝ) * logRatio) := by push_cast; linarith
  have hsign : (((16785921 : ℤ) : ℝ) - ((10590737 : ℤ) : ℝ) * logRatio) * (((17087915 : ℤ) : ℝ) - ((10781274 : ℤ) : ℝ) * logRatio) ≤ 0 := by
    nlinarith
  have hb := best_approx (α := logRatio) (p := 16785921) (q := 10590737) (p' := 17087915) (q' := 10781274) (by norm_num) (by norm_num)
    (by norm_num) hsign (r := (r : ℤ)) (k := (k : ℤ)) (by omega) (by exact_mod_cast hhi)
  have hδ : (3 : ℝ) / 2 ^ 60 ≤ |(((16785921 : ℤ) : ℝ) - ((10590737 : ℤ) : ℝ) * logRatio)| := by
    rw [abs_of_neg s1]
    have hn : (3 : ℝ) / 2 ^ 60 ≤ 10590737 * (15849625007211561814537389439478165 / 10 ^ 34) - 16785921 := by norm_num
    push_cast; linarith
  have hpow : (3 : ℝ) / 2 ^ k ≤ 3 / 2 ^ 60 :=
    div_le_div_of_nonneg_left (by norm_num) (by positivity) (pow_le_pow_right₀ (by norm_num) (by omega))
  push_cast at hb
  rw [abs_of_pos hpos] at hb
  linarith

theorem steiner_case_15 {k r : ℕ} (hk : 13 ≤ k) (hlo : 10781274 ≤ k) (hhi : k < 53715833)
    (hpos : 0 < (r : ℝ) - k * logRatio) (hsmall : (r : ℝ) - k * logRatio < 3 / 2 ^ k) : False := by
  obtain ⟨hl, hu⟩ := logRatio_bounds
  have s1 : 0 < (((17087915 : ℤ) : ℝ) - ((10781274 : ℤ) : ℝ) * logRatio) := by push_cast; linarith
  have s2 : (((85137581 : ℤ) : ℝ) - ((53715833 : ℤ) : ℝ) * logRatio) < 0 := by push_cast; linarith
  have hsign : (((17087915 : ℤ) : ℝ) - ((10781274 : ℤ) : ℝ) * logRatio) * (((85137581 : ℤ) : ℝ) - ((53715833 : ℤ) : ℝ) * logRatio) ≤ 0 := by
    nlinarith
  have hb := best_approx (α := logRatio) (p := 17087915) (q := 10781274) (p' := 85137581) (q' := 53715833) (by norm_num) (by norm_num)
    (by norm_num) hsign (r := (r : ℤ)) (k := (k : ℤ)) (by omega) (by exact_mod_cast hhi)
  have hδ : (3 : ℝ) / 2 ^ 60 ≤ |(((17087915 : ℤ) : ℝ) - ((10781274 : ℤ) : ℝ) * logRatio)| := by
    rw [abs_of_pos s1]
    have hn : (3 : ℝ) / 2 ^ 60 ≤ 17087915 - 10781274 * (15849625007211561814537389439478166 / 10 ^ 34) := by norm_num
    push_cast; linarith
  have hpow : (3 : ℝ) / 2 ^ k ≤ 3 / 2 ^ 60 :=
    div_le_div_of_nonneg_left (by norm_num) (by positivity) (pow_le_pow_right₀ (by norm_num) (by omega))
  push_cast at hb
  rw [abs_of_pos hpos] at hb
  linarith

theorem steiner_case_16 {k r : ℕ} (hk : 13 ≤ k) (hlo : 53715833 ≤ k) (hhi : k < 171928773)
    (hpos : 0 < (r : ℝ) - k * logRatio) (hsmall : (r : ℝ) - k * logRatio < 3 / 2 ^ k) : False := by
  obtain ⟨hl, hu⟩ := logRatio_bounds
  have s1 : (((85137581 : ℤ) : ℝ) - ((53715833 : ℤ) : ℝ) * logRatio) < 0 := by push_cast; linarith
  have s2 : 0 < (((272500658 : ℤ) : ℝ) - ((171928773 : ℤ) : ℝ) * logRatio) := by push_cast; linarith
  have hsign : (((85137581 : ℤ) : ℝ) - ((53715833 : ℤ) : ℝ) * logRatio) * (((272500658 : ℤ) : ℝ) - ((171928773 : ℤ) : ℝ) * logRatio) ≤ 0 := by
    nlinarith
  have hb := best_approx (α := logRatio) (p := 85137581) (q := 53715833) (p' := 272500658) (q' := 171928773) (by norm_num) (by norm_num)
    (by norm_num) hsign (r := (r : ℤ)) (k := (k : ℤ)) (by omega) (by exact_mod_cast hhi)
  have hδ : (3 : ℝ) / 2 ^ 60 ≤ |(((85137581 : ℤ) : ℝ) - ((53715833 : ℤ) : ℝ) * logRatio)| := by
    rw [abs_of_neg s1]
    have hn : (3 : ℝ) / 2 ^ 60 ≤ 53715833 * (15849625007211561814537389439478165 / 10 ^ 34) - 85137581 := by norm_num
    push_cast; linarith
  have hpow : (3 : ℝ) / 2 ^ k ≤ 3 / 2 ^ 60 :=
    div_le_div_of_nonneg_left (by norm_num) (by positivity) (pow_le_pow_right₀ (by norm_num) (by omega))
  push_cast at hb
  rw [abs_of_pos hpos] at hb
  linarith

theorem steiner_case_17 {k r : ℕ} (hk : 13 ≤ k) (hlo : 171928773 ≤ k) (hhi : k < 225644606)
    (hpos : 0 < (r : ℝ) - k * logRatio) (hsmall : (r : ℝ) - k * logRatio < 3 / 2 ^ k) : False := by
  obtain ⟨hl, hu⟩ := logRatio_bounds
  have s1 : 0 < (((272500658 : ℤ) : ℝ) - ((171928773 : ℤ) : ℝ) * logRatio) := by push_cast; linarith
  have s2 : (((357638239 : ℤ) : ℝ) - ((225644606 : ℤ) : ℝ) * logRatio) < 0 := by push_cast; linarith
  have hsign : (((272500658 : ℤ) : ℝ) - ((171928773 : ℤ) : ℝ) * logRatio) * (((357638239 : ℤ) : ℝ) - ((225644606 : ℤ) : ℝ) * logRatio) ≤ 0 := by
    nlinarith
  have hb := best_approx (α := logRatio) (p := 272500658) (q := 171928773) (p' := 357638239) (q' := 225644606) (by norm_num) (by norm_num)
    (by norm_num) hsign (r := (r : ℤ)) (k := (k : ℤ)) (by omega) (by exact_mod_cast hhi)
  have hδ : (3 : ℝ) / 2 ^ 60 ≤ |(((272500658 : ℤ) : ℝ) - ((171928773 : ℤ) : ℝ) * logRatio)| := by
    rw [abs_of_pos s1]
    have hn : (3 : ℝ) / 2 ^ 60 ≤ 272500658 - 171928773 * (15849625007211561814537389439478166 / 10 ^ 34) := by norm_num
    push_cast; linarith
  have hpow : (3 : ℝ) / 2 ^ k ≤ 3 / 2 ^ 60 :=
    div_le_div_of_nonneg_left (by norm_num) (by positivity) (pow_le_pow_right₀ (by norm_num) (by omega))
  push_cast at hb
  rw [abs_of_pos hpos] at hb
  linarith

theorem steiner_case_18 {k r : ℕ} (hk : 13 ≤ k) (hlo : 225644606 ≤ k) (hhi : k < 397573379)
    (hpos : 0 < (r : ℝ) - k * logRatio) (hsmall : (r : ℝ) - k * logRatio < 3 / 2 ^ k) : False := by
  obtain ⟨hl, hu⟩ := logRatio_bounds
  have s1 : (((357638239 : ℤ) : ℝ) - ((225644606 : ℤ) : ℝ) * logRatio) < 0 := by push_cast; linarith
  have s2 : 0 < (((630138897 : ℤ) : ℝ) - ((397573379 : ℤ) : ℝ) * logRatio) := by push_cast; linarith
  have hsign : (((357638239 : ℤ) : ℝ) - ((225644606 : ℤ) : ℝ) * logRatio) * (((630138897 : ℤ) : ℝ) - ((397573379 : ℤ) : ℝ) * logRatio) ≤ 0 := by
    nlinarith
  have hb := best_approx (α := logRatio) (p := 357638239) (q := 225644606) (p' := 630138897) (q' := 397573379) (by norm_num) (by norm_num)
    (by norm_num) hsign (r := (r : ℤ)) (k := (k : ℤ)) (by omega) (by exact_mod_cast hhi)
  have hδ : (3 : ℝ) / 2 ^ 60 ≤ |(((357638239 : ℤ) : ℝ) - ((225644606 : ℤ) : ℝ) * logRatio)| := by
    rw [abs_of_neg s1]
    have hn : (3 : ℝ) / 2 ^ 60 ≤ 225644606 * (15849625007211561814537389439478165 / 10 ^ 34) - 357638239 := by norm_num
    push_cast; linarith
  have hpow : (3 : ℝ) / 2 ^ k ≤ 3 / 2 ^ 60 :=
    div_le_div_of_nonneg_left (by norm_num) (by positivity) (pow_le_pow_right₀ (by norm_num) (by omega))
  push_cast at hb
  rw [abs_of_pos hpos] at hb
  linarith

theorem steiner_case_19 {k r : ℕ} (hk : 13 ≤ k) (hlo : 397573379 ≤ k) (hhi : k < 6189245291)
    (hpos : 0 < (r : ℝ) - k * logRatio) (hsmall : (r : ℝ) - k * logRatio < 3 / 2 ^ k) : False := by
  obtain ⟨hl, hu⟩ := logRatio_bounds
  have s1 : 0 < (((630138897 : ℤ) : ℝ) - ((397573379 : ℤ) : ℝ) * logRatio) := by push_cast; linarith
  have s2 : (((9809721694 : ℤ) : ℝ) - ((6189245291 : ℤ) : ℝ) * logRatio) < 0 := by push_cast; linarith
  have hsign : (((630138897 : ℤ) : ℝ) - ((397573379 : ℤ) : ℝ) * logRatio) * (((9809721694 : ℤ) : ℝ) - ((6189245291 : ℤ) : ℝ) * logRatio) ≤ 0 := by
    nlinarith
  have hb := best_approx (α := logRatio) (p := 630138897) (q := 397573379) (p' := 9809721694) (q' := 6189245291) (by norm_num) (by norm_num)
    (by norm_num) hsign (r := (r : ℤ)) (k := (k : ℤ)) (by omega) (by exact_mod_cast hhi)
  have hδ : (3 : ℝ) / 2 ^ 60 ≤ |(((630138897 : ℤ) : ℝ) - ((397573379 : ℤ) : ℝ) * logRatio)| := by
    rw [abs_of_pos s1]
    have hn : (3 : ℝ) / 2 ^ 60 ≤ 630138897 - 397573379 * (15849625007211561814537389439478166 / 10 ^ 34) := by norm_num
    push_cast; linarith
  have hpow : (3 : ℝ) / 2 ^ k ≤ 3 / 2 ^ 60 :=
    div_le_div_of_nonneg_left (by norm_num) (by positivity) (pow_le_pow_right₀ (by norm_num) (by omega))
  push_cast at hb
  rw [abs_of_pos hpos] at hb
  linarith

theorem steiner_case_20 {k r : ℕ} (hk : 13 ≤ k) (hlo : 6189245291 ≤ k) (hhi : k < 6586818670)
    (hpos : 0 < (r : ℝ) - k * logRatio) (hsmall : (r : ℝ) - k * logRatio < 3 / 2 ^ k) : False := by
  obtain ⟨hl, hu⟩ := logRatio_bounds
  have s1 : (((9809721694 : ℤ) : ℝ) - ((6189245291 : ℤ) : ℝ) * logRatio) < 0 := by push_cast; linarith
  have s2 : 0 < (((10439860591 : ℤ) : ℝ) - ((6586818670 : ℤ) : ℝ) * logRatio) := by push_cast; linarith
  have hsign : (((9809721694 : ℤ) : ℝ) - ((6189245291 : ℤ) : ℝ) * logRatio) * (((10439860591 : ℤ) : ℝ) - ((6586818670 : ℤ) : ℝ) * logRatio) ≤ 0 := by
    nlinarith
  have hb := best_approx (α := logRatio) (p := 9809721694) (q := 6189245291) (p' := 10439860591) (q' := 6586818670) (by norm_num) (by norm_num)
    (by norm_num) hsign (r := (r : ℤ)) (k := (k : ℤ)) (by omega) (by exact_mod_cast hhi)
  have hδ : (3 : ℝ) / 2 ^ 60 ≤ |(((9809721694 : ℤ) : ℝ) - ((6189245291 : ℤ) : ℝ) * logRatio)| := by
    rw [abs_of_neg s1]
    have hn : (3 : ℝ) / 2 ^ 60 ≤ 6189245291 * (15849625007211561814537389439478165 / 10 ^ 34) - 9809721694 := by norm_num
    push_cast; linarith
  have hpow : (3 : ℝ) / 2 ^ k ≤ 3 / 2 ^ 60 :=
    div_le_div_of_nonneg_left (by norm_num) (by positivity) (pow_le_pow_right₀ (by norm_num) (by omega))
  push_cast at hb
  rw [abs_of_pos hpos] at hb
  linarith

theorem steiner_case_21 {k r : ℕ} (hk : 13 ≤ k) (hlo : 6586818670 ≤ k) (hhi : k < 65470613321)
    (hpos : 0 < (r : ℝ) - k * logRatio) (hsmall : (r : ℝ) - k * logRatio < 3 / 2 ^ k) : False := by
  obtain ⟨hl, hu⟩ := logRatio_bounds
  have s1 : 0 < (((10439860591 : ℤ) : ℝ) - ((6586818670 : ℤ) : ℝ) * logRatio) := by push_cast; linarith
  have s2 : (((103768467013 : ℤ) : ℝ) - ((65470613321 : ℤ) : ℝ) * logRatio) < 0 := by push_cast; linarith
  have hsign : (((10439860591 : ℤ) : ℝ) - ((6586818670 : ℤ) : ℝ) * logRatio) * (((103768467013 : ℤ) : ℝ) - ((65470613321 : ℤ) : ℝ) * logRatio) ≤ 0 := by
    nlinarith
  have hb := best_approx (α := logRatio) (p := 10439860591) (q := 6586818670) (p' := 103768467013) (q' := 65470613321) (by norm_num) (by norm_num)
    (by norm_num) hsign (r := (r : ℤ)) (k := (k : ℤ)) (by omega) (by exact_mod_cast hhi)
  have hδ : (3 : ℝ) / 2 ^ 60 ≤ |(((10439860591 : ℤ) : ℝ) - ((6586818670 : ℤ) : ℝ) * logRatio)| := by
    rw [abs_of_pos s1]
    have hn : (3 : ℝ) / 2 ^ 60 ≤ 10439860591 - 6586818670 * (15849625007211561814537389439478166 / 10 ^ 34) := by norm_num
    push_cast; linarith
  have hpow : (3 : ℝ) / 2 ^ k ≤ 3 / 2 ^ 60 :=
    div_le_div_of_nonneg_left (by norm_num) (by positivity) (pow_le_pow_right₀ (by norm_num) (by omega))
  push_cast at hb
  rw [abs_of_pos hpos] at hb
  linarith

theorem steiner_case_22 {k r : ℕ} (hk : 13 ≤ k) (hlo : 65470613321 ≤ k) (hhi : k < 137528045312)
    (hpos : 0 < (r : ℝ) - k * logRatio) (hsmall : (r : ℝ) - k * logRatio < 3 / 2 ^ k) : False := by
  obtain ⟨hl, hu⟩ := logRatio_bounds
  have s1 : (((103768467013 : ℤ) : ℝ) - ((65470613321 : ℤ) : ℝ) * logRatio) < 0 := by push_cast; linarith
  have s2 : 0 < (((217976794617 : ℤ) : ℝ) - ((137528045312 : ℤ) : ℝ) * logRatio) := by push_cast; linarith
  have hsign : (((103768467013 : ℤ) : ℝ) - ((65470613321 : ℤ) : ℝ) * logRatio) * (((217976794617 : ℤ) : ℝ) - ((137528045312 : ℤ) : ℝ) * logRatio) ≤ 0 := by
    nlinarith
  have hb := best_approx (α := logRatio) (p := 103768467013) (q := 65470613321) (p' := 217976794617) (q' := 137528045312) (by norm_num) (by norm_num)
    (by norm_num) hsign (r := (r : ℤ)) (k := (k : ℤ)) (by omega) (by exact_mod_cast hhi)
  have hδ : (3 : ℝ) / 2 ^ 60 ≤ |(((103768467013 : ℤ) : ℝ) - ((65470613321 : ℤ) : ℝ) * logRatio)| := by
    rw [abs_of_neg s1]
    have hn : (3 : ℝ) / 2 ^ 60 ≤ 65470613321 * (15849625007211561814537389439478165 / 10 ^ 34) - 103768467013 := by norm_num
    push_cast; linarith
  have hpow : (3 : ℝ) / 2 ^ k ≤ 3 / 2 ^ 60 :=
    div_le_div_of_nonneg_left (by norm_num) (by positivity) (pow_le_pow_right₀ (by norm_num) (by omega))
  push_cast at hb
  rw [abs_of_pos hpos] at hb
  linarith

theorem steiner_case_23 {k r : ℕ} (hk : 13 ≤ k) (hlo : 137528045312 ≤ k) (hhi : k < 753110839881)
    (hpos : 0 < (r : ℝ) - k * logRatio) (hsmall : (r : ℝ) - k * logRatio < 3 / 2 ^ k) : False := by
  obtain ⟨hl, hu⟩ := logRatio_bounds
  have s1 : 0 < (((217976794617 : ℤ) : ℝ) - ((137528045312 : ℤ) : ℝ) * logRatio) := by push_cast; linarith
  have s2 : (((1193652440098 : ℤ) : ℝ) - ((753110839881 : ℤ) : ℝ) * logRatio) < 0 := by push_cast; linarith
  have hsign : (((217976794617 : ℤ) : ℝ) - ((137528045312 : ℤ) : ℝ) * logRatio) * (((1193652440098 : ℤ) : ℝ) - ((753110839881 : ℤ) : ℝ) * logRatio) ≤ 0 := by
    nlinarith
  have hb := best_approx (α := logRatio) (p := 217976794617) (q := 137528045312) (p' := 1193652440098) (q' := 753110839881) (by norm_num) (by norm_num)
    (by norm_num) hsign (r := (r : ℤ)) (k := (k : ℤ)) (by omega) (by exact_mod_cast hhi)
  have hδ : (3 : ℝ) / 2 ^ 60 ≤ |(((217976794617 : ℤ) : ℝ) - ((137528045312 : ℤ) : ℝ) * logRatio)| := by
    rw [abs_of_pos s1]
    have hn : (3 : ℝ) / 2 ^ 60 ≤ 217976794617 - 137528045312 * (15849625007211561814537389439478166 / 10 ^ 34) := by norm_num
    push_cast; linarith
  have hpow : (3 : ℝ) / 2 ^ k ≤ 3 / 2 ^ 60 :=
    div_le_div_of_nonneg_left (by norm_num) (by positivity) (pow_le_pow_right₀ (by norm_num) (by omega))
  push_cast at hb
  rw [abs_of_pos hpos] at hb
  linarith

theorem steiner_case_24 {k r : ℕ} (hk : 13 ≤ k) (hlo : 753110839881 ≤ k) (hhi : k < 5409303924479)
    (hpos : 0 < (r : ℝ) - k * logRatio) (hsmall : (r : ℝ) - k * logRatio < 3 / 2 ^ k) : False := by
  obtain ⟨hl, hu⟩ := logRatio_bounds
  have s1 : (((1193652440098 : ℤ) : ℝ) - ((753110839881 : ℤ) : ℝ) * logRatio) < 0 := by push_cast; linarith
  have s2 : 0 < (((8573543875303 : ℤ) : ℝ) - ((5409303924479 : ℤ) : ℝ) * logRatio) := by push_cast; linarith
  have hsign : (((1193652440098 : ℤ) : ℝ) - ((753110839881 : ℤ) : ℝ) * logRatio) * (((8573543875303 : ℤ) : ℝ) - ((5409303924479 : ℤ) : ℝ) * logRatio) ≤ 0 := by
    nlinarith
  have hb := best_approx (α := logRatio) (p := 1193652440098) (q := 753110839881) (p' := 8573543875303) (q' := 5409303924479) (by norm_num) (by norm_num)
    (by norm_num) hsign (r := (r : ℤ)) (k := (k : ℤ)) (by omega) (by exact_mod_cast hhi)
  have hδ : (3 : ℝ) / 2 ^ 60 ≤ |(((1193652440098 : ℤ) : ℝ) - ((753110839881 : ℤ) : ℝ) * logRatio)| := by
    rw [abs_of_neg s1]
    have hn : (3 : ℝ) / 2 ^ 60 ≤ 753110839881 * (15849625007211561814537389439478165 / 10 ^ 34) - 1193652440098 := by norm_num
    push_cast; linarith
  have hpow : (3 : ℝ) / 2 ^ k ≤ 3 / 2 ^ 60 :=
    div_le_div_of_nonneg_left (by norm_num) (by positivity) (pow_le_pow_right₀ (by norm_num) (by omega))
  push_cast at hb
  rw [abs_of_pos hpos] at hb
  linarith

theorem steiner_case_25 {k r : ℕ} (hk : 13 ≤ k) (hlo : 5409303924479 ≤ k) (hhi : k < 6162414764360)
    (hpos : 0 < (r : ℝ) - k * logRatio) (hsmall : (r : ℝ) - k * logRatio < 3 / 2 ^ k) : False := by
  obtain ⟨hl, hu⟩ := logRatio_bounds
  have s1 : 0 < (((8573543875303 : ℤ) : ℝ) - ((5409303924479 : ℤ) : ℝ) * logRatio) := by push_cast; linarith
  have s2 : (((9767196315401 : ℤ) : ℝ) - ((6162414764360 : ℤ) : ℝ) * logRatio) < 0 := by push_cast; linarith
  have hsign : (((8573543875303 : ℤ) : ℝ) - ((5409303924479 : ℤ) : ℝ) * logRatio) * (((9767196315401 : ℤ) : ℝ) - ((6162414764360 : ℤ) : ℝ) * logRatio) ≤ 0 := by
    nlinarith
  have hb := best_approx (α := logRatio) (p := 8573543875303) (q := 5409303924479) (p' := 9767196315401) (q' := 6162414764360) (by norm_num) (by norm_num)
    (by norm_num) hsign (r := (r : ℤ)) (k := (k : ℤ)) (by omega) (by exact_mod_cast hhi)
  have hδ : (3 : ℝ) / 2 ^ 60 ≤ |(((8573543875303 : ℤ) : ℝ) - ((5409303924479 : ℤ) : ℝ) * logRatio)| := by
    rw [abs_of_pos s1]
    have hn : (3 : ℝ) / 2 ^ 60 ≤ 8573543875303 - 5409303924479 * (15849625007211561814537389439478166 / 10 ^ 34) := by norm_num
    push_cast; linarith
  have hpow : (3 : ℝ) / 2 ^ k ≤ 3 / 2 ^ 60 :=
    div_le_div_of_nonneg_left (by norm_num) (by positivity) (pow_le_pow_right₀ (by norm_num) (by omega))
  push_cast at hb
  rw [abs_of_pos hpos] at hb
  linarith

theorem steiner_case_26 {k r : ℕ} (hk : 13 ≤ k) (hlo : 6162414764360 ≤ k) (hhi : k < 11571718688839)
    (hpos : 0 < (r : ℝ) - k * logRatio) (hsmall : (r : ℝ) - k * logRatio < 3 / 2 ^ k) : False := by
  obtain ⟨hl, hu⟩ := logRatio_bounds
  have s1 : (((9767196315401 : ℤ) : ℝ) - ((6162414764360 : ℤ) : ℝ) * logRatio) < 0 := by push_cast; linarith
  have s2 : 0 < (((18340740190704 : ℤ) : ℝ) - ((11571718688839 : ℤ) : ℝ) * logRatio) := by push_cast; linarith
  have hsign : (((9767196315401 : ℤ) : ℝ) - ((6162414764360 : ℤ) : ℝ) * logRatio) * (((18340740190704 : ℤ) : ℝ) - ((11571718688839 : ℤ) : ℝ) * logRatio) ≤ 0 := by
    nlinarith
  have hb := best_approx (α := logRatio) (p := 9767196315401) (q := 6162414764360) (p' := 18340740190704) (q' := 11571718688839) (by norm_num) (by norm_num)
    (by norm_num) hsign (r := (r : ℤ)) (k := (k : ℤ)) (by omega) (by exact_mod_cast hhi)
  have hδ : (3 : ℝ) / 2 ^ 60 ≤ |(((9767196315401 : ℤ) : ℝ) - ((6162414764360 : ℤ) : ℝ) * logRatio)| := by
    rw [abs_of_neg s1]
    have hn : (3 : ℝ) / 2 ^ 60 ≤ 6162414764360 * (15849625007211561814537389439478165 / 10 ^ 34) - 9767196315401 := by norm_num
    push_cast; linarith
  have hpow : (3 : ℝ) / 2 ^ k ≤ 3 / 2 ^ 60 :=
    div_le_div_of_nonneg_left (by norm_num) (by positivity) (pow_le_pow_right₀ (by norm_num) (by omega))
  push_cast at hb
  rw [abs_of_pos hpos] at hb
  linarith

theorem steiner_case_27 {k r : ℕ} (hk : 13 ≤ k) (hlo : 11571718688839 ≤ k) (hhi : k < 52449289519716)
    (hpos : 0 < (r : ℝ) - k * logRatio) (hsmall : (r : ℝ) - k * logRatio < 3 / 2 ^ k) : False := by
  obtain ⟨hl, hu⟩ := logRatio_bounds
  have s1 : 0 < (((18340740190704 : ℤ) : ℝ) - ((11571718688839 : ℤ) : ℝ) * logRatio) := by push_cast; linarith
  have s2 : (((83130157078217 : ℤ) : ℝ) - ((52449289519716 : ℤ) : ℝ) * logRatio) < 0 := by push_cast; linarith
  have hsign : (((18340740190704 : ℤ) : ℝ) - ((11571718688839 : ℤ) : ℝ) * logRatio) * (((83130157078217 : ℤ) : ℝ) - ((52449289519716 : ℤ) : ℝ) * logRatio) ≤ 0 := by
    nlinarith
  have hb := best_approx (α := logRatio) (p := 18340740190704) (q := 11571718688839) (p' := 83130157078217) (q' := 52449289519716) (by norm_num) (by norm_num)
    (by norm_num) hsign (r := (r : ℤ)) (k := (k : ℤ)) (by omega) (by exact_mod_cast hhi)
  have hδ : (3 : ℝ) / 2 ^ 60 ≤ |(((18340740190704 : ℤ) : ℝ) - ((11571718688839 : ℤ) : ℝ) * logRatio)| := by
    rw [abs_of_pos s1]
    have hn : (3 : ℝ) / 2 ^ 60 ≤ 18340740190704 - 11571718688839 * (15849625007211561814537389439478166 / 10 ^ 34) := by norm_num
    push_cast; linarith
  have hpow : (3 : ℝ) / 2 ^ k ≤ 3 / 2 ^ 60 :=
    div_le_div_of_nonneg_left (by norm_num) (by positivity) (pow_le_pow_right₀ (by norm_num) (by omega))
  push_cast at hb
  rw [abs_of_pos hpos] at hb
  linarith

/-! ## 4. The bits, and the theorem -/

/-- **From the bits to the logarithms**: `2^{k+l} − 2^l < 3^k < 2^{k+l}` gives `0 < (k + l) − kα < 3/2^k`. -/
theorem bits_real {k l : ℕ} (hk : 1 ≤ k) (h1 : 2 ^ (k + l) < 3 ^ k + 2 ^ l) (h2 : 3 ^ k < 2 ^ (k + l)) :
    0 < ((k + l : ℕ) : ℝ) - k * logRatio ∧ ((k + l : ℕ) : ℝ) - k * logRatio < 3 / 2 ^ k := by
  have hA : (2 : ℝ) ≤ 2 ^ k := by
    calc (2 : ℝ) = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ k := pow_le_pow_right₀ (by norm_num) hk
  have hB : (0 : ℝ) < 2 ^ l := by positivity
  have hC : (0 : ℝ) < 3 ^ k := by positivity
  have h1' : (2 : ℝ) ^ k * 2 ^ l < 3 ^ k + 2 ^ l := by
    have := (Nat.cast_lt (α := ℝ)).2 h1; push_cast [pow_add] at this; linarith
  have h2' : (3 : ℝ) ^ k < 2 ^ k * 2 ^ l := by
    have := (Nat.cast_lt (α := ℝ)).2 h2; push_cast [pow_add] at this; linarith
  set x : ℝ := 2 ^ k * 2 ^ l / 3 ^ k with hx
  have hx1 : 1 < x := by rw [hx, lt_div_iff₀ hC]; linarith
  have hlogx : log x = ((k + l : ℕ) : ℝ) * log 2 - k * log 3 := by
    rw [hx, Real.log_div (by positivity) hC.ne', Real.log_mul (by positivity) hB.ne', Real.log_pow, Real.log_pow,
      Real.log_pow]
    push_cast; ring
  have hL0 : 0 < log x := Real.log_pos hx1
  have hLle : log x ≤ x - 1 := Real.log_le_sub_one_of_pos (by linarith)
  have hAB : (2 : ℝ) ^ k * 2 ^ l < 2 * 3 ^ k := by nlinarith
  have hxm : x - 1 < 2 / 2 ^ k := by
    rw [hx, div_sub_one hC.ne', div_lt_div_iff₀ hC (by positivity)]
    nlinarith
  have hlog2 : (2 : ℝ) / 3 < log 2 := by have := Real.log_two_gt_d9; linarith
  have hlog2p : 0 < log 2 := by linarith
  have hlr : ((k + l : ℕ) : ℝ) - k * logRatio = log x / log 2 := by
    rw [hlogx, logRatio]; field_simp
  rw [hlr]
  refine ⟨div_pos hL0 hlog2p, ?_⟩
  rw [div_lt_iff₀ hlog2p]
  have hA0 : (0 : ℝ) < 2 ^ k := by positivity
  have h4 : (2 : ℝ) / 2 ^ k < 3 * log 2 / 2 ^ k := div_lt_div_of_pos_right (by linarith) hA0
  rw [show (3 : ℝ) / 2 ^ k * log 2 = 3 * log 2 / 2 ^ k by ring]
  linarith

/-- The finite range `2 ≤ k ≤ 12`. -/
theorem small_no_bits : ∀ k < 13, ∀ l < 26, 2 ≤ k → ¬ (2 ^ (k + l) < 3 ^ k + 2 ^ l ∧ 3 ^ k < 2 ^ (k + l)) := by
  decide

/-- **For `2 ≤ k ≤ 1.7·10¹³`, `3^k` never begins with `k` ones in binary.** -/
theorem no_leading_ones {k l : ℕ} (hk2 : 2 ≤ k) (hk : k ≤ 17 * 10 ^ 12) :
    ¬ (2 ^ (k + l) < 3 ^ k + 2 ^ l ∧ 3 ^ k < 2 ^ (k + l)) := by
  rintro ⟨h1, h2⟩
  by_cases hsmall : k < 13
  · have hl : l < 26 := by
      have e1 : 2 * 2 ^ l ≤ 2 ^ k * 2 ^ l :=
        Nat.mul_le_mul_right _ (by calc 2 = 2 ^ 1 := rfl
                                     _ ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) (by omega))
      have h1' : 2 ^ k * 2 ^ l < 3 ^ k + 2 ^ l := by rw [← pow_add]; exact h1
      have e2 : 2 ^ l < 3 ^ k := by linarith
      have e3 : 3 ^ k < 2 ^ 26 := by
        calc 3 ^ k ≤ 3 ^ 12 := Nat.pow_le_pow_right (by norm_num) (by omega)
          _ < 2 ^ 26 := by norm_num
      exact (Nat.pow_lt_pow_iff_right (by norm_num : 1 < 2)).1 (show 2 ^ l < 2 ^ 26 by omega)
    exact small_no_bits k hsmall l hl hk2 ⟨h1, h2⟩
  · push Not at hsmall
    obtain ⟨hpos, hlt⟩ := bits_real (by omega) h1 h2
    by_cases c4 : k < 41
    · exact steiner_case_4 hsmall (by omega) c4 hpos hlt
    by_cases c5 : k < 53
    · exact steiner_case_5 hsmall (by omega) c5 hpos hlt
    by_cases c6 : k < 306
    · exact steiner_case_6 hsmall (by omega) c6 hpos hlt
    by_cases c7 : k < 665
    · exact steiner_case_7 hsmall (by omega) c7 hpos hlt
    by_cases c8 : k < 15601
    · exact steiner_case_8 hsmall (by omega) c8 hpos hlt
    by_cases c9 : k < 31867
    · exact steiner_case_9 hsmall (by omega) c9 hpos hlt
    by_cases c10 : k < 79335
    · exact steiner_case_10 hsmall (by omega) c10 hpos hlt
    by_cases c11 : k < 111202
    · exact steiner_case_11 hsmall (by omega) c11 hpos hlt
    by_cases c12 : k < 190537
    · exact steiner_case_12 hsmall (by omega) c12 hpos hlt
    by_cases c13 : k < 10590737
    · exact steiner_case_13 hsmall (by omega) c13 hpos hlt
    by_cases c14 : k < 10781274
    · exact steiner_case_14 hsmall (by omega) c14 hpos hlt
    by_cases c15 : k < 53715833
    · exact steiner_case_15 hsmall (by omega) c15 hpos hlt
    by_cases c16 : k < 171928773
    · exact steiner_case_16 hsmall (by omega) c16 hpos hlt
    by_cases c17 : k < 225644606
    · exact steiner_case_17 hsmall (by omega) c17 hpos hlt
    by_cases c18 : k < 397573379
    · exact steiner_case_18 hsmall (by omega) c18 hpos hlt
    by_cases c19 : k < 6189245291
    · exact steiner_case_19 hsmall (by omega) c19 hpos hlt
    by_cases c20 : k < 6586818670
    · exact steiner_case_20 hsmall (by omega) c20 hpos hlt
    by_cases c21 : k < 65470613321
    · exact steiner_case_21 hsmall (by omega) c21 hpos hlt
    by_cases c22 : k < 137528045312
    · exact steiner_case_22 hsmall (by omega) c22 hpos hlt
    by_cases c23 : k < 753110839881
    · exact steiner_case_23 hsmall (by omega) c23 hpos hlt
    by_cases c24 : k < 5409303924479
    · exact steiner_case_24 hsmall (by omega) c24 hpos hlt
    by_cases c25 : k < 6162414764360
    · exact steiner_case_25 hsmall (by omega) c25 hpos hlt
    by_cases c26 : k < 11571718688839
    · exact steiner_case_26 hsmall (by omega) c26 hpos hlt
    exact steiner_case_27 hsmall (by omega) (by omega) hpos hlt

/-- **Steiner's theorem**: every circuit, a Collatz cycle with one run of odd steps, is `1 → 2 → 1`. -/
theorem steiner {n k l : ℕ} (h : Circuit n k l) : n = 1 ∧ k = 1 ∧ l = 1 := by
  have hk := circuit_run_le h
  have h3 := circuit_three_lt h
  have hst := circuit_steiner h
  have hk1 := h.run
  have hl : 1 ≤ l := by
    by_contra hl0
    have hl0' : l = 0 := by omega
    subst hl0'
    have : 2 ^ k ≤ 3 ^ k := Nat.pow_le_pow_left (by norm_num) k
    simp at h3
    omega
  have hG : (0 : ℤ) < 2 ^ (k + l) - 3 ^ k := by
    have : ((3 ^ k : ℕ) : ℤ) < ((2 ^ (k + l) : ℕ) : ℤ) := by exact_mod_cast h3
    push_cast at this; linarith
  have hlpos : (0 : ℤ) < 2 ^ l - 1 := by
    have : (2 : ℤ) ≤ 2 ^ l := by
      calc (2 : ℤ) = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ l := pow_le_pow_right₀ (by norm_num) hl
    linarith
  set t : ℤ := (((n + 1) / 2 ^ k : ℕ) : ℤ)
  have ht : 1 ≤ t := by
    have ht0 : 0 ≤ t := by positivity
    rcases eq_or_lt_of_le ht0 with h0 | h0
    · rw [← h0, mul_zero] at hst; linarith
    · omega
  have hle : (2 : ℤ) ^ (k + l) - 3 ^ k ≤ 2 ^ l - 1 := by nlinarith
  have hbits : 2 ^ (k + l) < 3 ^ k + 2 ^ l := by
    have : ((2 ^ (k + l) : ℕ) : ℤ) < ((3 ^ k + 2 ^ l : ℕ) : ℤ) := by push_cast; linarith
    exact_mod_cast this
  by_cases hk2 : 2 ≤ k
  · exact absurd ⟨hbits, h3⟩ (no_leading_ones hk2 hk)
  · have hk1' : k = 1 := by omega
    subst hk1'
    have hl1 : l = 1 := by
      have e : 2 ^ (1 + l) = 2 * 2 ^ l := by rw [pow_add]; norm_num
      rw [e] at hbits
      have : 2 ^ l < 2 ^ 2 := by omega
      have := (Nat.pow_lt_pow_iff_right (by norm_num : 1 < 2)).1 this
      omega
    subst hl1
    refine ⟨?_, rfl, rfl⟩
    have e := circuit_linear h
    norm_num at e
    exact_mod_cast e

/-- A one-run pattern's cycle is a circuit. -/
theorem circuit_of_oneRun {k l : ℕ} (hk : 1 ≤ k) {N : ℕ} (hN : orbit N (k + l) = N)
    (hpar : ∀ i < k + l, (orbit N i % 2 = 1 ↔ oneRun k i = true)) : Circuit N k l where
  pos := by
    have h0 := (hpar 0 (by omega)).2 (by simp [oneRun]; omega)
    rw [orbit_zero] at h0
    omega
  run := by omega
  odd := fun i hi => (hpar i (by omega)).2 (by simp [oneRun]; omega)
  even := fun i hi => by
    rw [← orbit_add_steps]
    have h := hpar (k + i) (by omega)
    have hf : oneRun k (k + i) = false := by simp [oneRun]
    rw [hf] at h
    simp at h
    omega
  back := hN

/-- **No one-run pattern but `(k, l) = (1, 1)` carries a whole-number cycle.** -/
theorem one_run_no_cycle {k l : ℕ} (hk : 1 ≤ k) (hne : ¬ (k = 1 ∧ l = 1)) :
    ¬ ∃ N : ℕ, orbit N (k + l) = N ∧ ∀ i < k + l, (orbit N i % 2 = 1 ↔ oneRun k i = true) := by
  rintro ⟨N, hN, hpar⟩
  obtain ⟨-, hk1, hl1⟩ := steiner (circuit_of_oneRun hk hN hpar)
  exact hne ⟨hk1, hl1⟩

/-- **A failing gap prime for every nontrivial contracting one-run pattern.** -/
theorem one_run_failing_prime_all {k l : ℕ} (hk : 1 ≤ k) (hne : ¬ (k = 1 ∧ l = 1)) (hlt : 3 ^ k < 2 ^ (k + l)) :
    (loopMod (oneRun k) (k + l)
      (three_pow_ne_two_pow_of_lt (by rw [patOdd_oneRun]; exact hlt))).legs.Nonempty := by
  have hlt' : 3 ^ patOdd (oneRun k) (k + l) < 2 ^ (k + l) := by rw [patOdd_oneRun]; exact hlt
  rw [Finset.nonempty_iff_ne_empty]
  intro hempty
  have hup : (loopMod (oneRun k) (k + l) (three_pow_ne_two_pow_of_lt hlt')).up = 1 := by
    have hl := loop_legs_eq_den (oneRun k) (k + l) (three_pow_ne_two_pow_of_lt hlt')
    rw [hempty, patLoopPt_den] at hl
    have hne0 := (loopMod (oneRun k) (k + l) (three_pow_ne_two_pow_of_lt hlt')).up_ne_zero
    rcases Nat.primeFactors_eq_empty.1 hl.symm with h | h
    · exact absurd h (by unfold RH.AbsoluteShtuka.LegModification.up; exact hne0)
    · exact h
  have hbal : (loopMod (oneRun k) (k + l) (three_pow_ne_two_pow_of_lt hlt')).Balanced := by
    rw [RH.AbsoluteShtuka.LegModification.balanced_iff, loopMod_down, hup]
  exact one_run_no_cycle hk hne ((cycle_iff_balanced (oneRun k) hlt').2 hbal)

end RH.Collatz
