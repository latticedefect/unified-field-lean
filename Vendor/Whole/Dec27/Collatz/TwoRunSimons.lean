import Vendor.Whole.Dec27.Collatz.OneRunSteiner
import Vendor.Whole.Dec27.Collatz.CycleTwoRuns

/-!
# Simons's theorem: a Collatz cycle with two runs of odd steps is `1 → 2 → 1 → 2 → 1`

Tom, 2026-12-28: "Cycle half. Seek a failing gap prime for every nontrivial pattern"; after Steiner, "yeah go for it".

**What was there.** `CycleTwoRuns`: `TwoRun n k₁ l₁ k₂ l₂`, the two run equations `tworun_eq₁`, `tworun_eq₂`, `3^m < 2^K`
(`tworun_three_lt`), `K ≤ 2m + 1` (`tworun_K_le`), and from the two-log floor every two-run cycle has `K ≤ 1.1·10¹⁴` steps
(`tworun_bound`); `1 → 2 → 1 → 2 → 1` is one (`tworun_one`). Its docstring leaves open that this is the only one (Simons, 2005).
`CycleCircuit`: `odd_run_dvd` (each run starts at `−1 mod 2^k`). `OneRunSteiner`: `logRatio` to `10⁻³⁴`, `best_approx`, the
convergents. `LoopDen`, `EigenLattice`: `cycle_iff_den_one`, `loop_legs_eq_den`.

**The proof.** Write `G = 2^K − 3^m`, `N = n + 1`, `B = b + 1` for the two starts plus one.
* §1, the two run equations solve to `G N = 2^{k₁+l₁+k₂}(2^{l₂} − 1) + 3^{k₂} 2^{k₁}(2^{l₁} − 1)` and the same with the runs
  exchanged (**`tworun_gap_mul`**). With `N ≥ 2^{k₁}`, `B ≥ 2^{k₂}`: `G 2^{k₁} < 2^K + 3^{k₂} 2^{k₁+l₁}` and
  `G 2^{k₂} < 2^K + 3^{k₁} 2^{k₂+l₂}`. One of the two circuits contracts, `3^{kᵢ} < 2^{kᵢ+lᵢ}`; then one inequality gives
  `G 2^{kⱼ} < 2·2^K` and the other `G 2^{kᵢ} < 2^{kⱼ+1} 2^K`, and their product is **`tworun_cube`**: `G³ 2^m < 8 (2^K)³`. The
  gap is at most `2^K · 2^{1−m/3}`: exponentially small in the number of odd steps, however they are split between the runs.
* §2, from `log x ≤ x − 1`: for `m ≥ 22`, `0 < K − mα` and `(K − mα)³ 2^m < 27` (**`tworun_real`**), `α = log 3/log 2`.
* §3, `best_approx` at the convergents `q₄ = 12, …, q₂₉ = 431166034846567 > 1.1·10¹⁴`: below `q_{j+1}` every `|K − mα|` is at
  least `|p_j − q_j α|`, whose cube times `2^{c_j}` is at least `27` (`tworun_window`, `tworun_case_j`, `tworun_no_window`).
* §4, for `m ≤ 21` the divisibility and the two start bounds are checked by the kernel over every split (`tworunCheck`, a
  Boolean evaluated by `decide +kernel`; `tworun_small_check` reads it back): only `(1, 1, 1, 1)`.
* **`tworun_simons`**: every two-run cycle is `n = 1`, `k₁ = l₁ = k₂ = l₂ = 1`. **`two_run_no_cycle`**,
  **`two_run_failing_prime_all`**: no two-run pattern but `(1, 1, 1, 1)` carries a whole-number cycle, and every other
  contracting one has a failing gap prime.

**Triviality check.** `tworun_one` is a `TwoRun`, so `tworun_simons` is not vacuous; `two_run_failing_prime_all` applies to every
contracting `(k₁, l₁, k₂, l₂)` other than `(1, 1, 1, 1)`, e.g. `(2, 2, 1, 1)`. The cube bound and the real bound are proofs; the
convergents are Sage's data checked by `norm_num`, the small range by the kernel's evaluation of `tworunCheck`. **Not here:** three or more runs.
-/

set_option autoImplicit false
set_option maxHeartbeats 4000000

noncomputable section

namespace RH.Collatz

open Real Finset

/-! ## 1. The gap times a start, and the cube bound -/

/-- `2^{k₁+l₁+k₂}(2^{l₂} − 1) + 3^{k₂} 2^{k₁}(2^{l₁} − 1)`: the gap times the first start plus one. -/
def tworunA (k₁ l₁ k₂ l₂ : ℕ) : ℕ := 2 ^ (k₁ + l₁ + k₂) * (2 ^ l₂ - 1) + 3 ^ k₂ * 2 ^ k₁ * (2 ^ l₁ - 1)

theorem tworunA_int (k₁ l₁ k₂ l₂ : ℕ) :
    (tworunA k₁ l₁ k₂ l₂ : ℤ) = 2 ^ (k₁ + l₁ + k₂) * (2 ^ l₂ - 1) + 3 ^ k₂ * 2 ^ k₁ * (2 ^ l₁ - 1) := by
  have h1 : 1 ≤ 2 ^ l₂ := Nat.one_le_two_pow
  have h2 : 1 ≤ 2 ^ l₁ := Nat.one_le_two_pow
  unfold tworunA
  push_cast [Nat.cast_sub h1, Nat.cast_sub h2]
  ring

variable {n k₁ l₁ k₂ l₂ : ℕ}

/-- **The two run equations solved**: `G (n + 1) = A(k₁, l₁, k₂, l₂)` and `G (b + 1) = A(k₂, l₂, k₁, l₁)`. -/
theorem tworun_gap_mul (h : TwoRun n k₁ l₁ k₂ l₂) :
    ((2 : ℤ) ^ (k₁ + l₁ + k₂ + l₂) - 3 ^ (k₁ + k₂)) * (n + 1) = tworunA k₁ l₁ k₂ l₂ ∧
      ((2 : ℤ) ^ (k₁ + l₁ + k₂ + l₂) - 3 ^ (k₁ + k₂)) * (orbit n (k₁ + l₁) + 1) = tworunA k₂ l₂ k₁ l₁ := by
  have e1 : (2 : ℤ) ^ k₁ * (2 ^ l₁ * orbit n (k₁ + l₁) + 1) = 3 ^ k₁ * (n + 1) := by exact_mod_cast tworun_eq₁ h
  have e2 : (2 : ℤ) ^ k₂ * (2 ^ l₂ * n + 1) = 3 ^ k₂ * (orbit n (k₁ + l₁) + 1) := by exact_mod_cast tworun_eq₂ h
  rw [tworunA_int, tworunA_int]
  constructor
  · linear_combination (3 : ℤ) ^ k₂ * e1 + (2 : ℤ) ^ k₁ * 2 ^ l₁ * e2
  · linear_combination (3 : ℤ) ^ k₁ * e2 + (2 : ℤ) ^ k₂ * 2 ^ l₂ * e1

/-- The algebra of the cube bound. -/
theorem cube_core {a a' c c' s t N B : ℤ} (ha : 1 ≤ a) (ha' : 1 ≤ a') (hc : 1 ≤ c) (hc' : 1 ≤ c') (hs : 0 < s)
    (ht : 0 < t) (hsa : s ≤ a * a) (htc : t ≤ c * c) (hG : s * t < a * a' * c * c') (hN : a ≤ N) (hB : c ≤ B)
    (g1 : (a * a' * c * c' - s * t) * N = a * a' * c * (c' - 1) + t * a * (a' - 1))
    (g2 : (a * a' * c * c' - s * t) * B = c * c' * a * (a' - 1) + s * c * (c' - 1)) :
    (a * a' * c * c' - s * t) ^ 3 * (a * c) < 8 * (a * a' * c * c') ^ 3 := by
  set P := a * a' * c * c' with hP
  set G := P - s * t with hGdef
  have hG0 : 0 < G := by rw [hGdef]; linarith
  have hP0 : 0 < P := by rw [hP]; positivity
  have ha0 : 0 < a := by linarith
  have hc0 : 0 < c := by linarith
  have I1 : G * a < P + t * a * a' := by
    have h1 : G * a ≤ G * N := mul_le_mul_of_nonneg_left hN hG0.le
    have g1' : G * N = P - a * a' * c + t * a * a' - t * a := by rw [g1, hP]; ring
    have h2 : 0 < a * a' * c := by positivity
    have h3 : 0 < t * a := by positivity
    linarith
  have I2 : G * c < P + s * c * c' := by
    have h1 : G * c ≤ G * B := mul_le_mul_of_nonneg_left hB hG0.le
    have g2' : G * B = P - c * c' * a + s * c * c' - s * c := by rw [g2, hP]; ring
    have h2 : 0 < c * c' * a := by positivity
    have h3 : 0 < s * c := by positivity
    linarith
  rcases lt_or_ge t (c * c') with htc' | htc'
  · have J1 : G * a < 2 * P := by
      have : t * a * a' < P := by
        rw [hP]
        have : t * (a * a') < c * c' * (a * a') := mul_lt_mul_of_pos_right htc' (by positivity)
        linarith [show t * a * a' = t * (a * a') by ring, show a * a' * c * c' = c * c' * (a * a') by ring]
      linarith
    have J2 : G * c < 2 * a * P := by
      have k1 : s * c * c' ≤ a * P := by
        rw [hP]
        have : s * (c * c') ≤ a * a * (c * c') := mul_le_mul_of_nonneg_right hsa (by positivity)
        have : a * a * (c * c') ≤ a * a * (c * c') * a' := le_mul_of_one_le_right (by positivity) ha'
        nlinarith
      have k2 : P ≤ a * P := le_mul_of_one_le_left hP0.le ha
      linarith
    have hx : (G * a) * (G * a) < (2 * P) * (2 * P) := mul_self_lt_mul_self (by positivity) J1
    have hy : (G * a) * (G * a) * (G * c) < (2 * P) * (2 * P) * (2 * a * P) :=
      mul_lt_mul'' hx J2 (by positivity) (by positivity)
    have hz : a * (G ^ 3 * (a * c)) < a * (8 * P ^ 3) := by
      have e1 : (G * a) * (G * a) * (G * c) = a * (G ^ 3 * (a * c)) := by ring
      have e2 : (2 * P) * (2 * P) * (2 * a * P) = a * (8 * P ^ 3) := by ring
      rw [← e1, ← e2]; exact hy
    exact lt_of_mul_lt_mul_left hz ha0.le
  · have hsa' : s < a * a' := by
      by_contra hh
      push Not at hh
      have : a * a' * (c * c') ≤ s * t := mul_le_mul hh htc' (by positivity) hs.le
      rw [hGdef, hP] at hG0
      nlinarith
    have J1 : G * c < 2 * P := by
      have : s * c * c' < P := by
        rw [hP]
        have : s * (c * c') < a * a' * (c * c') := mul_lt_mul_of_pos_right hsa' (by positivity)
        linarith [show s * c * c' = s * (c * c') by ring, show a * a' * c * c' = a * a' * (c * c') by ring]
      linarith
    have J2 : G * a < 2 * c * P := by
      have k1 : t * a * a' ≤ c * P := by
        rw [hP]
        have : t * (a * a') ≤ c * c * (a * a') := mul_le_mul_of_nonneg_right htc (by positivity)
        have : c * c * (a * a') ≤ c * c * (a * a') * c' := le_mul_of_one_le_right (by positivity) hc'
        nlinarith
      have k2 : P ≤ c * P := le_mul_of_one_le_left hP0.le hc
      linarith
    have hx : (G * c) * (G * c) < (2 * P) * (2 * P) := mul_self_lt_mul_self (by positivity) J1
    have hy : (G * c) * (G * c) * (G * a) < (2 * P) * (2 * P) * (2 * c * P) :=
      mul_lt_mul'' hx J2 (by positivity) (by positivity)
    have hz : c * (G ^ 3 * (a * c)) < c * (8 * P ^ 3) := by
      have e1 : (G * c) * (G * c) * (G * a) = c * (G ^ 3 * (a * c)) := by ring
      have e2 : (2 * P) * (2 * P) * (2 * c * P) = c * (8 * P ^ 3) := by ring
      rw [← e1, ← e2]; exact hy
    exact lt_of_mul_lt_mul_left hz hc0.le

/-- **The cube bound**: on a two-run cycle `G³ 2^m < 8 (2^K)³`, `G = 2^K − 3^m`. -/
theorem tworun_cube (h : TwoRun n k₁ l₁ k₂ l₂) :
    ((2 : ℤ) ^ (k₁ + l₁ + k₂ + l₂) - 3 ^ (k₁ + k₂)) ^ 3 * 2 ^ (k₁ + k₂) < 8 * ((2 : ℤ) ^ (k₁ + l₁ + k₂ + l₂)) ^ 3 := by
  obtain ⟨g1, g2⟩ := tworun_gap_mul h
  rw [tworunA_int] at g1 g2
  have d1 : (2 : ℤ) ^ k₁ ≤ n + 1 := by exact_mod_cast Nat.le_of_dvd (by omega) (odd_run_dvd h.odd₁)
  have d2 : (2 : ℤ) ^ k₂ ≤ orbit n (k₁ + l₁) + 1 := by exact_mod_cast Nat.le_of_dvd (by omega) (odd_run_dvd h.odd₂)
  have h3 : (3 : ℤ) ^ (k₁ + k₂) < 2 ^ (k₁ + l₁ + k₂ + l₂) := by exact_mod_cast tworun_three_lt h
  have sa : (3 : ℤ) ^ k₁ ≤ 2 ^ k₁ * 2 ^ k₁ := by
    rw [← mul_pow]; exact pow_le_pow_left₀ (by norm_num) (by norm_num) _
  have tc : (3 : ℤ) ^ k₂ ≤ 2 ^ k₂ * 2 ^ k₂ := by
    rw [← mul_pow]; exact pow_le_pow_left₀ (by norm_num) (by norm_num) _
  have eK : (2 : ℤ) ^ (k₁ + l₁ + k₂ + l₂) = 2 ^ k₁ * 2 ^ l₁ * 2 ^ k₂ * 2 ^ l₂ := by ring
  have em : (3 : ℤ) ^ (k₁ + k₂) = 3 ^ k₁ * 3 ^ k₂ := by ring
  have em2 : (2 : ℤ) ^ (k₁ + k₂) = 2 ^ k₁ * 2 ^ k₂ := by ring
  rw [eK, em] at h3
  rw [eK, em, em2]
  exact cube_core (one_le_pow₀ (by norm_num)) (one_le_pow₀ (by norm_num)) (one_le_pow₀ (by norm_num))
    (one_le_pow₀ (by norm_num)) (by positivity) (by positivity) sa tc h3 d1 d2
    (by rw [← eK, ← em]; linear_combination g1) (by rw [← eK, ← em]; linear_combination g2)

/-- From the cube bound, for `m ≥ 6` the number of steps is the least `K` with `3^m < 2^K`: `2^K < 2·3^m`. -/
theorem tworun_two_lt (h : TwoRun n k₁ l₁ k₂ l₂) (hm : 6 ≤ k₁ + k₂) :
    2 ^ (k₁ + l₁ + k₂ + l₂) < 2 * 3 ^ (k₁ + k₂) := by
  by_contra hc
  push Not at hc
  have hc' : (2 : ℤ) * 3 ^ (k₁ + k₂) ≤ 2 ^ (k₁ + l₁ + k₂ + l₂) := by exact_mod_cast hc
  have hcube := tworun_cube h
  set P : ℤ := 2 ^ (k₁ + l₁ + k₂ + l₂)
  set Q : ℤ := 3 ^ (k₁ + k₂)
  have hP : 0 < P := by positivity
  have h64 : (64 : ℤ) ≤ 2 ^ (k₁ + k₂) := by
    calc (64 : ℤ) = 2 ^ 6 := by norm_num
      _ ≤ 2 ^ (k₁ + k₂) := pow_le_pow_right₀ (by norm_num) hm
  have hG : P ≤ 2 * (P - Q) := by linarith
  have hG3 : P ^ 3 ≤ 8 * (P - Q) ^ 3 := by
    have := pow_le_pow_left₀ hP.le hG 3
    linarith [show (2 * (P - Q)) ^ 3 = 8 * (P - Q) ^ 3 by ring]
  have h1 : P ^ 3 * 2 ^ (k₁ + k₂) ≤ 8 * (P - Q) ^ 3 * 2 ^ (k₁ + k₂) :=
    mul_le_mul_of_nonneg_right hG3 (by positivity)
  have h2 : 64 * P ^ 3 ≤ P ^ 3 * 2 ^ (k₁ + k₂) := by
    rw [mul_comm]; exact mul_le_mul_of_nonneg_left h64 (by positivity)
  have h3 : (0 : ℤ) < P ^ 3 := by positivity
  nlinarith

/-! ## 2. The real bound -/

/-- **For `m ≥ 22`**: `0 < K − mα` and `(K − mα)³ 2^m < 27`. -/
theorem tworun_real (h : TwoRun n k₁ l₁ k₂ l₂) (hm : 22 ≤ k₁ + k₂) :
    0 < ((k₁ + l₁ + k₂ + l₂ : ℕ) : ℝ) - ((k₁ + k₂ : ℕ) : ℝ) * logRatio ∧
      (((k₁ + l₁ + k₂ + l₂ : ℕ) : ℝ) - ((k₁ + k₂ : ℕ) : ℝ) * logRatio) ^ 3 * 2 ^ (k₁ + k₂) < 27 := by
  set K := k₁ + l₁ + k₂ + l₂ with hK
  set m := k₁ + k₂ with hmdef
  have hc : ((2 : ℝ) ^ K - 3 ^ m) ^ 3 * 2 ^ m < 8 * ((2 : ℝ) ^ K) ^ 3 := by exact_mod_cast tworun_cube h
  have hQP : (3 : ℝ) ^ m < 2 ^ K := by exact_mod_cast tworun_three_lt h
  set P : ℝ := 2 ^ K with hPdef
  set Q : ℝ := 3 ^ m with hQdef
  have hP : 0 < P := by positivity
  have hQ : 0 < Q := by positivity
  set G := P - Q with hGdef
  have hG : 0 < G := by linarith
  have h2m : (2 : ℝ) ^ 22 ≤ 2 ^ m := pow_le_pow_right₀ (by norm_num) hm
  set y := G / P with hydef
  have hy0 : 0 < y := div_pos hG hP
  have hy : y ^ 3 * 2 ^ m < 8 := by
    rw [hydef, div_pow, div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]; linarith
  have hy40 : y ≤ 1 / 40 := by
    by_contra hc'
    push Not at hc'
    have h1 : (1 / 40 : ℝ) ^ 3 < y ^ 3 := pow_lt_pow_left₀ hc' (by norm_num) (by norm_num)
    have h2 : (1 / 40 : ℝ) ^ 3 * 2 ^ 22 ≤ y ^ 3 * 2 ^ m := mul_le_mul h1.le h2m (by positivity) (by positivity)
    norm_num at h2
    linarith
  -- `Λ ≤ G/Q`
  have hlam : logForm K m ≤ G / Q := by
    have e : logForm K m = Real.log (P / Q) := by rw [hPdef, hQdef, ← exp_logForm, Real.log_exp]
    rw [e, hGdef, sub_div, div_self hQ.ne']
    exact Real.log_le_sub_one_of_pos (by positivity)
  have hlam0 : 0 < logForm K m := (logForm_pos_iff K m).2 (tworun_three_lt h)
  -- `Q ≥ 39 P / 40`
  have hQ39 : 39 * P / 40 ≤ Q := by
    have : G ≤ P / 40 := by rw [hydef, div_le_iff₀ hP] at hy40; linarith
    linarith
  have hGQ : G / Q ≤ 40 / 39 * y := by
    rw [hydef, div_le_iff₀ hQ]
    have : 40 / 39 * (G / P) * Q ≥ 40 / 39 * (G / P) * (39 * P / 40) :=
      mul_le_mul_of_nonneg_left hQ39 (by positivity)
    have e : 40 / 39 * (G / P) * (39 * P / 40) = G := by
      rw [show 40 / 39 * (G / P) * (39 * P / 40) = G * (P / P) by ring, div_self hP.ne', mul_one]
    linarith
  -- `t log 2 = Λ`
  have hl2 : 0 < log 2 := Real.log_pos (by norm_num)
  have htl : ((K : ℕ) - (m : ℕ) * logRatio : ℝ) * log 2 = logForm K m := by
    unfold logRatio logForm; rw [sub_mul, mul_assoc, div_mul_cancel₀ _ hl2.ne']
  have hlog2 : (80 : ℝ) / 117 ≤ log 2 := by have := Real.log_two_gt_d9; linarith
  set t : ℝ := (K : ℕ) - (m : ℕ) * logRatio with htdef
  have ht0 : 0 < t := by
    have : 0 < t * log 2 := by rw [htl]; exact hlam0
    by_contra hneg
    push Not at hneg
    nlinarith
  have ht : t ≤ 3 / 2 * y := by
    have h1 : t * log 2 ≤ 40 / 39 * y := by rw [htl]; linarith
    have h2 : 40 / 39 * y ≤ 3 / 2 * y * (80 / 117) := by nlinarith
    have h3 : 3 / 2 * y * (80 / 117) ≤ 3 / 2 * y * log 2 := mul_le_mul_of_nonneg_left hlog2 (by positivity)
    exact le_of_mul_le_mul_right (by linarith) hl2
  refine ⟨ht0, ?_⟩
  have h3 : t ^ 3 ≤ (3 / 2 * y) ^ 3 := pow_le_pow_left₀ ht0.le ht 3
  have h4 : t ^ 3 * 2 ^ m ≤ (3 / 2 * y) ^ 3 * 2 ^ m := mul_le_mul_of_nonneg_right h3 (by positivity)
  have e : (3 / 2 * y) ^ 3 * 2 ^ m = 27 / 8 * (y ^ 3 * 2 ^ m) := by ring
  linarith

/-! ## 3. The convergents -/

/-- **A window**: below `q'`, `|r − mα| ≥ |p − qα| ≥ E`, and `E³ 2^c ≥ 27` with `c ≤ m` contradicts `(r − mα)³ 2^m < 27`. -/
theorem tworun_window {α : ℝ} {p q p' q' : ℤ} (hq : 0 < q) (hq' : 0 < q')
    (hdet : p' * q - p * q' = 1 ∨ p' * q - p * q' = -1)
    (hsign : ((p : ℝ) - q * α) * ((p' : ℝ) - q' * α) ≤ 0) {E : ℝ} (hE0 : 0 ≤ E) (hE : E ≤ |(p : ℝ) - q * α|)
    {c : ℕ} (hEc : 27 ≤ E ^ 3 * 2 ^ c) {r m : ℕ} (hm : 0 < m) (hmq : (m : ℤ) < q') (hcm : c ≤ m)
    (ht : 0 ≤ (r : ℝ) - m * α) (hsmall : ((r : ℝ) - m * α) ^ 3 * 2 ^ m < 27) : False := by
  have hb := best_approx hq hq' hdet hsign (r := (r : ℤ)) (k := (m : ℤ)) (by exact_mod_cast hm) hmq
  push_cast at hb
  rw [abs_of_nonneg ht] at hb
  have h1 : E ≤ (r : ℝ) - m * α := le_trans hE hb
  have h2 : E ^ 3 ≤ ((r : ℝ) - m * α) ^ 3 := pow_le_pow_left₀ hE0 h1 3
  have h3 : (2 : ℝ) ^ c ≤ 2 ^ m := pow_le_pow_right₀ (by norm_num) hcm
  have h4 : E ^ 3 * 2 ^ c ≤ ((r : ℝ) - m * α) ^ 3 * 2 ^ m := mul_le_mul h2 h3 (by positivity) (by positivity)
  linarith

theorem tworun_case_4 {r m : ℕ} (hlo : 22 ≤ m) (hhi : m < 41) (ht : 0 ≤ (r : ℝ) - m * logRatio)
    (hsmall : ((r : ℝ) - m * logRatio) ^ 3 * 2 ^ m < 27) : False := by
  obtain ⟨hl, hu⟩ := logRatio_bounds
  have s1 : (((19 : ℤ) : ℝ) - ((12 : ℤ) : ℝ) * logRatio) < 0 := by push_cast; linarith
  have s2 : 0 < (((65 : ℤ) : ℝ) - ((41 : ℤ) : ℝ) * logRatio) := by push_cast; linarith
  have hsign : (((19 : ℤ) : ℝ) - ((12 : ℤ) : ℝ) * logRatio) * (((65 : ℤ) : ℝ) - ((41 : ℤ) : ℝ) * logRatio) ≤ 0 := by
    nlinarith
  have hE : (195 : ℝ) / 10 ^ 4 ≤ |(((19 : ℤ) : ℝ) - ((12 : ℤ) : ℝ) * logRatio)| := by
    rw [abs_of_neg s1]
    have hn : (195 : ℝ) / 10 ^ 4 ≤ 12 * (15849625007211561814537389439478165 / 10 ^ 34) - 19 := by norm_num
    push_cast; linarith
  exact tworun_window (α := logRatio) (p := 19) (q := 12) (p' := 65) (q' := 41) (by norm_num) (by norm_num)
    (by norm_num) hsign (by norm_num) hE (c := 22) (by norm_num) (by omega) (by exact_mod_cast hhi) hlo ht hsmall

theorem tworun_case_5 {r m : ℕ} (hlo : 41 ≤ m) (hhi : m < 53) (ht : 0 ≤ (r : ℝ) - m * logRatio)
    (hsmall : ((r : ℝ) - m * logRatio) ^ 3 * 2 ^ m < 27) : False := by
  obtain ⟨hl, hu⟩ := logRatio_bounds
  have s1 : 0 < (((65 : ℤ) : ℝ) - ((41 : ℤ) : ℝ) * logRatio) := by push_cast; linarith
  have s2 : (((84 : ℤ) : ℝ) - ((53 : ℤ) : ℝ) * logRatio) < 0 := by push_cast; linarith
  have hsign : (((65 : ℤ) : ℝ) - ((41 : ℤ) : ℝ) * logRatio) * (((84 : ℤ) : ℝ) - ((53 : ℤ) : ℝ) * logRatio) ≤ 0 := by
    nlinarith
  have hE : (165 : ℝ) / 10 ^ 4 ≤ |(((65 : ℤ) : ℝ) - ((41 : ℤ) : ℝ) * logRatio)| := by
    rw [abs_of_pos s1]
    have hn : (165 : ℝ) / 10 ^ 4 ≤ 65 - 41 * (15849625007211561814537389439478166 / 10 ^ 34) := by norm_num
    push_cast; linarith
  exact tworun_window (α := logRatio) (p := 65) (q := 41) (p' := 84) (q' := 53) (by norm_num) (by norm_num)
    (by norm_num) hsign (by norm_num) hE (c := 41) (by norm_num) (by omega) (by exact_mod_cast hhi) hlo ht hsmall

theorem tworun_case_6 {r m : ℕ} (hlo : 53 ≤ m) (hhi : m < 306) (ht : 0 ≤ (r : ℝ) - m * logRatio)
    (hsmall : ((r : ℝ) - m * logRatio) ^ 3 * 2 ^ m < 27) : False := by
  obtain ⟨hl, hu⟩ := logRatio_bounds
  have s1 : (((84 : ℤ) : ℝ) - ((53 : ℤ) : ℝ) * logRatio) < 0 := by push_cast; linarith
  have s2 : 0 < (((485 : ℤ) : ℝ) - ((306 : ℤ) : ℝ) * logRatio) := by push_cast; linarith
  have hsign : (((84 : ℤ) : ℝ) - ((53 : ℤ) : ℝ) * logRatio) * (((485 : ℤ) : ℝ) - ((306 : ℤ) : ℝ) * logRatio) ≤ 0 := by
    nlinarith
  have hE : (301 : ℝ) / 10 ^ 5 ≤ |(((84 : ℤ) : ℝ) - ((53 : ℤ) : ℝ) * logRatio)| := by
    rw [abs_of_neg s1]
    have hn : (301 : ℝ) / 10 ^ 5 ≤ 53 * (15849625007211561814537389439478165 / 10 ^ 34) - 84 := by norm_num
    push_cast; linarith
  exact tworun_window (α := logRatio) (p := 84) (q := 53) (p' := 485) (q' := 306) (by norm_num) (by norm_num)
    (by norm_num) hsign (by norm_num) hE (c := 53) (by norm_num) (by omega) (by exact_mod_cast hhi) hlo ht hsmall

theorem tworun_case_7 {r m : ℕ} (hlo : 200 ≤ m) (hhi : m < 665) (ht : 0 ≤ (r : ℝ) - m * logRatio)
    (hsmall : ((r : ℝ) - m * logRatio) ^ 3 * 2 ^ m < 27) : False := by
  obtain ⟨hl, hu⟩ := logRatio_bounds
  have s1 : 0 < (((485 : ℤ) : ℝ) - ((306 : ℤ) : ℝ) * logRatio) := by push_cast; linarith
  have s2 : (((1054 : ℤ) : ℝ) - ((665 : ℤ) : ℝ) * logRatio) < 0 := by push_cast; linarith
  have hsign : (((485 : ℤ) : ℝ) - ((306 : ℤ) : ℝ) * logRatio) * (((1054 : ℤ) : ℝ) - ((665 : ℤ) : ℝ) * logRatio) ≤ 0 := by
    nlinarith
  have hE : (147 : ℝ) / 10 ^ 5 ≤ |(((485 : ℤ) : ℝ) - ((306 : ℤ) : ℝ) * logRatio)| := by
    rw [abs_of_pos s1]
    have hn : (147 : ℝ) / 10 ^ 5 ≤ 485 - 306 * (15849625007211561814537389439478166 / 10 ^ 34) := by norm_num
    push_cast; linarith
  exact tworun_window (α := logRatio) (p := 485) (q := 306) (p' := 1054) (q' := 665) (by norm_num) (by norm_num)
    (by norm_num) hsign (by norm_num) hE (c := 200) (by norm_num) (by omega) (by exact_mod_cast hhi) hlo ht hsmall

theorem tworun_case_8 {r m : ℕ} (hlo : 200 ≤ m) (hhi : m < 15601) (ht : 0 ≤ (r : ℝ) - m * logRatio)
    (hsmall : ((r : ℝ) - m * logRatio) ^ 3 * 2 ^ m < 27) : False := by
  obtain ⟨hl, hu⟩ := logRatio_bounds
  have s1 : (((1054 : ℤ) : ℝ) - ((665 : ℤ) : ℝ) * logRatio) < 0 := by push_cast; linarith
  have s2 : 0 < (((24727 : ℤ) : ℝ) - ((15601 : ℤ) : ℝ) * logRatio) := by push_cast; linarith
  have hsign : (((1054 : ℤ) : ℝ) - ((665 : ℤ) : ℝ) * logRatio) * (((24727 : ℤ) : ℝ) - ((15601 : ℤ) : ℝ) * logRatio) ≤ 0 := by
    nlinarith
  have hE : (629 : ℝ) / 10 ^ 7 ≤ |(((1054 : ℤ) : ℝ) - ((665 : ℤ) : ℝ) * logRatio)| := by
    rw [abs_of_neg s1]
    have hn : (629 : ℝ) / 10 ^ 7 ≤ 665 * (15849625007211561814537389439478165 / 10 ^ 34) - 1054 := by norm_num
    push_cast; linarith
  exact tworun_window (α := logRatio) (p := 1054) (q := 665) (p' := 24727) (q' := 15601) (by norm_num) (by norm_num)
    (by norm_num) hsign (by norm_num) hE (c := 200) (by norm_num) (by omega) (by exact_mod_cast hhi) hlo ht hsmall

theorem tworun_case_9 {r m : ℕ} (hlo : 200 ≤ m) (hhi : m < 31867) (ht : 0 ≤ (r : ℝ) - m * logRatio)
    (hsmall : ((r : ℝ) - m * logRatio) ^ 3 * 2 ^ m < 27) : False := by
  obtain ⟨hl, hu⟩ := logRatio_bounds
  have s1 : 0 < (((24727 : ℤ) : ℝ) - ((15601 : ℤ) : ℝ) * logRatio) := by push_cast; linarith
  have s2 : (((50508 : ℤ) : ℝ) - ((31867 : ℤ) : ℝ) * logRatio) < 0 := by push_cast; linarith
  have hsign : (((24727 : ℤ) : ℝ) - ((15601 : ℤ) : ℝ) * logRatio) * (((50508 : ℤ) : ℝ) - ((31867 : ℤ) : ℝ) * logRatio) ≤ 0 := by
    nlinarith
  have hE : (262 : ℝ) / 10 ^ 7 ≤ |(((24727 : ℤ) : ℝ) - ((15601 : ℤ) : ℝ) * logRatio)| := by
    rw [abs_of_pos s1]
    have hn : (262 : ℝ) / 10 ^ 7 ≤ 24727 - 15601 * (15849625007211561814537389439478166 / 10 ^ 34) := by norm_num
    push_cast; linarith
  exact tworun_window (α := logRatio) (p := 24727) (q := 15601) (p' := 50508) (q' := 31867) (by norm_num) (by norm_num)
    (by norm_num) hsign (by norm_num) hE (c := 200) (by norm_num) (by omega) (by exact_mod_cast hhi) hlo ht hsmall

theorem tworun_case_10 {r m : ℕ} (hlo : 200 ≤ m) (hhi : m < 79335) (ht : 0 ≤ (r : ℝ) - m * logRatio)
    (hsmall : ((r : ℝ) - m * logRatio) ^ 3 * 2 ^ m < 27) : False := by
  obtain ⟨hl, hu⟩ := logRatio_bounds
  have s1 : (((50508 : ℤ) : ℝ) - ((31867 : ℤ) : ℝ) * logRatio) < 0 := by push_cast; linarith
  have s2 : 0 < (((125743 : ℤ) : ℝ) - ((79335 : ℤ) : ℝ) * logRatio) := by push_cast; linarith
  have hsign : (((50508 : ℤ) : ℝ) - ((31867 : ℤ) : ℝ) * logRatio) * (((125743 : ℤ) : ℝ) - ((79335 : ℤ) : ℝ) * logRatio) ≤ 0 := by
    nlinarith
  have hE : (104 : ℝ) / 10 ^ 7 ≤ |(((50508 : ℤ) : ℝ) - ((31867 : ℤ) : ℝ) * logRatio)| := by
    rw [abs_of_neg s1]
    have hn : (104 : ℝ) / 10 ^ 7 ≤ 31867 * (15849625007211561814537389439478165 / 10 ^ 34) - 50508 := by norm_num
    push_cast; linarith
  exact tworun_window (α := logRatio) (p := 50508) (q := 31867) (p' := 125743) (q' := 79335) (by norm_num) (by norm_num)
    (by norm_num) hsign (by norm_num) hE (c := 200) (by norm_num) (by omega) (by exact_mod_cast hhi) hlo ht hsmall

theorem tworun_case_11 {r m : ℕ} (hlo : 200 ≤ m) (hhi : m < 111202) (ht : 0 ≤ (r : ℝ) - m * logRatio)
    (hsmall : ((r : ℝ) - m * logRatio) ^ 3 * 2 ^ m < 27) : False := by
  obtain ⟨hl, hu⟩ := logRatio_bounds
  have s1 : 0 < (((125743 : ℤ) : ℝ) - ((79335 : ℤ) : ℝ) * logRatio) := by push_cast; linarith
  have s2 : (((176251 : ℤ) : ℝ) - ((111202 : ℤ) : ℝ) * logRatio) < 0 := by push_cast; linarith
  have hsign : (((125743 : ℤ) : ℝ) - ((79335 : ℤ) : ℝ) * logRatio) * (((176251 : ℤ) : ℝ) - ((111202 : ℤ) : ℝ) * logRatio) ≤ 0 := by
    nlinarith
  have hE : (528 : ℝ) / 10 ^ 8 ≤ |(((125743 : ℤ) : ℝ) - ((79335 : ℤ) : ℝ) * logRatio)| := by
    rw [abs_of_pos s1]
    have hn : (528 : ℝ) / 10 ^ 8 ≤ 125743 - 79335 * (15849625007211561814537389439478166 / 10 ^ 34) := by norm_num
    push_cast; linarith
  exact tworun_window (α := logRatio) (p := 125743) (q := 79335) (p' := 176251) (q' := 111202) (by norm_num) (by norm_num)
    (by norm_num) hsign (by norm_num) hE (c := 200) (by norm_num) (by omega) (by exact_mod_cast hhi) hlo ht hsmall

theorem tworun_case_12 {r m : ℕ} (hlo : 200 ≤ m) (hhi : m < 190537) (ht : 0 ≤ (r : ℝ) - m * logRatio)
    (hsmall : ((r : ℝ) - m * logRatio) ^ 3 * 2 ^ m < 27) : False := by
  obtain ⟨hl, hu⟩ := logRatio_bounds
  have s1 : (((176251 : ℤ) : ℝ) - ((111202 : ℤ) : ℝ) * logRatio) < 0 := by push_cast; linarith
  have s2 : 0 < (((301994 : ℤ) : ℝ) - ((190537 : ℤ) : ℝ) * logRatio) := by push_cast; linarith
  have hsign : (((176251 : ℤ) : ℝ) - ((111202 : ℤ) : ℝ) * logRatio) * (((301994 : ℤ) : ℝ) - ((190537 : ℤ) : ℝ) * logRatio) ≤ 0 := by
    nlinarith
  have hE : (519 : ℝ) / 10 ^ 8 ≤ |(((176251 : ℤ) : ℝ) - ((111202 : ℤ) : ℝ) * logRatio)| := by
    rw [abs_of_neg s1]
    have hn : (519 : ℝ) / 10 ^ 8 ≤ 111202 * (15849625007211561814537389439478165 / 10 ^ 34) - 176251 := by norm_num
    push_cast; linarith
  exact tworun_window (α := logRatio) (p := 176251) (q := 111202) (p' := 301994) (q' := 190537) (by norm_num) (by norm_num)
    (by norm_num) hsign (by norm_num) hE (c := 200) (by norm_num) (by omega) (by exact_mod_cast hhi) hlo ht hsmall

theorem tworun_case_13 {r m : ℕ} (hlo : 200 ≤ m) (hhi : m < 10590737) (ht : 0 ≤ (r : ℝ) - m * logRatio)
    (hsmall : ((r : ℝ) - m * logRatio) ^ 3 * 2 ^ m < 27) : False := by
  obtain ⟨hl, hu⟩ := logRatio_bounds
  have s1 : 0 < (((301994 : ℤ) : ℝ) - ((190537 : ℤ) : ℝ) * logRatio) := by push_cast; linarith
  have s2 : (((16785921 : ℤ) : ℝ) - ((10590737 : ℤ) : ℝ) * logRatio) < 0 := by push_cast; linarith
  have hsign : (((301994 : ℤ) : ℝ) - ((190537 : ℤ) : ℝ) * logRatio) * (((16785921 : ℤ) : ℝ) - ((10590737 : ℤ) : ℝ) * logRatio) ≤ 0 := by
    nlinarith
  have hE : (930 : ℝ) / 10 ^ 10 ≤ |(((301994 : ℤ) : ℝ) - ((190537 : ℤ) : ℝ) * logRatio)| := by
    rw [abs_of_pos s1]
    have hn : (930 : ℝ) / 10 ^ 10 ≤ 301994 - 190537 * (15849625007211561814537389439478166 / 10 ^ 34) := by norm_num
    push_cast; linarith
  exact tworun_window (α := logRatio) (p := 301994) (q := 190537) (p' := 16785921) (q' := 10590737) (by norm_num) (by norm_num)
    (by norm_num) hsign (by norm_num) hE (c := 200) (by norm_num) (by omega) (by exact_mod_cast hhi) hlo ht hsmall

theorem tworun_case_14 {r m : ℕ} (hlo : 200 ≤ m) (hhi : m < 10781274) (ht : 0 ≤ (r : ℝ) - m * logRatio)
    (hsmall : ((r : ℝ) - m * logRatio) ^ 3 * 2 ^ m < 27) : False := by
  obtain ⟨hl, hu⟩ := logRatio_bounds
  have s1 : (((16785921 : ℤ) : ℝ) - ((10590737 : ℤ) : ℝ) * logRatio) < 0 := by push_cast; linarith
  have s2 : 0 < (((17087915 : ℤ) : ℝ) - ((10781274 : ℤ) : ℝ) * logRatio) := by push_cast; linarith
  have hsign : (((16785921 : ℤ) : ℝ) - ((10590737 : ℤ) : ℝ) * logRatio) * (((17087915 : ℤ) : ℝ) - ((10781274 : ℤ) : ℝ) * logRatio) ≤ 0 := by
    nlinarith
  have hE : (754 : ℝ) / 10 ^ 10 ≤ |(((16785921 : ℤ) : ℝ) - ((10590737 : ℤ) : ℝ) * logRatio)| := by
    rw [abs_of_neg s1]
    have hn : (754 : ℝ) / 10 ^ 10 ≤ 10590737 * (15849625007211561814537389439478165 / 10 ^ 34) - 16785921 := by norm_num
    push_cast; linarith
  exact tworun_window (α := logRatio) (p := 16785921) (q := 10590737) (p' := 17087915) (q' := 10781274) (by norm_num) (by norm_num)
    (by norm_num) hsign (by norm_num) hE (c := 200) (by norm_num) (by omega) (by exact_mod_cast hhi) hlo ht hsmall

theorem tworun_case_15 {r m : ℕ} (hlo : 200 ≤ m) (hhi : m < 53715833) (ht : 0 ≤ (r : ℝ) - m * logRatio)
    (hsmall : ((r : ℝ) - m * logRatio) ^ 3 * 2 ^ m < 27) : False := by
  obtain ⟨hl, hu⟩ := logRatio_bounds
  have s1 : 0 < (((17087915 : ℤ) : ℝ) - ((10781274 : ℤ) : ℝ) * logRatio) := by push_cast; linarith
  have s2 : (((85137581 : ℤ) : ℝ) - ((53715833 : ℤ) : ℝ) * logRatio) < 0 := by push_cast; linarith
  have hsign : (((17087915 : ℤ) : ℝ) - ((10781274 : ℤ) : ℝ) * logRatio) * (((85137581 : ℤ) : ℝ) - ((53715833 : ℤ) : ℝ) * logRatio) ≤ 0 := by
    nlinarith
  have hE : (176 : ℝ) / 10 ^ 10 ≤ |(((17087915 : ℤ) : ℝ) - ((10781274 : ℤ) : ℝ) * logRatio)| := by
    rw [abs_of_pos s1]
    have hn : (176 : ℝ) / 10 ^ 10 ≤ 17087915 - 10781274 * (15849625007211561814537389439478166 / 10 ^ 34) := by norm_num
    push_cast; linarith
  exact tworun_window (α := logRatio) (p := 17087915) (q := 10781274) (p' := 85137581) (q' := 53715833) (by norm_num) (by norm_num)
    (by norm_num) hsign (by norm_num) hE (c := 200) (by norm_num) (by omega) (by exact_mod_cast hhi) hlo ht hsmall

theorem tworun_case_16 {r m : ℕ} (hlo : 200 ≤ m) (hhi : m < 171928773) (ht : 0 ≤ (r : ℝ) - m * logRatio)
    (hsmall : ((r : ℝ) - m * logRatio) ^ 3 * 2 ^ m < 27) : False := by
  obtain ⟨hl, hu⟩ := logRatio_bounds
  have s1 : (((85137581 : ℤ) : ℝ) - ((53715833 : ℤ) : ℝ) * logRatio) < 0 := by push_cast; linarith
  have s2 : 0 < (((272500658 : ℤ) : ℝ) - ((171928773 : ℤ) : ℝ) * logRatio) := by push_cast; linarith
  have hsign : (((85137581 : ℤ) : ℝ) - ((53715833 : ℤ) : ℝ) * logRatio) * (((272500658 : ℤ) : ℝ) - ((171928773 : ℤ) : ℝ) * logRatio) ≤ 0 := by
    nlinarith
  have hE : (500 : ℝ) / 10 ^ 11 ≤ |(((85137581 : ℤ) : ℝ) - ((53715833 : ℤ) : ℝ) * logRatio)| := by
    rw [abs_of_neg s1]
    have hn : (500 : ℝ) / 10 ^ 11 ≤ 53715833 * (15849625007211561814537389439478165 / 10 ^ 34) - 85137581 := by norm_num
    push_cast; linarith
  exact tworun_window (α := logRatio) (p := 85137581) (q := 53715833) (p' := 272500658) (q' := 171928773) (by norm_num) (by norm_num)
    (by norm_num) hsign (by norm_num) hE (c := 200) (by norm_num) (by omega) (by exact_mod_cast hhi) hlo ht hsmall

theorem tworun_case_17 {r m : ℕ} (hlo : 200 ≤ m) (hhi : m < 225644606) (ht : 0 ≤ (r : ℝ) - m * logRatio)
    (hsmall : ((r : ℝ) - m * logRatio) ^ 3 * 2 ^ m < 27) : False := by
  obtain ⟨hl, hu⟩ := logRatio_bounds
  have s1 : 0 < (((272500658 : ℤ) : ℝ) - ((171928773 : ℤ) : ℝ) * logRatio) := by push_cast; linarith
  have s2 : (((357638239 : ℤ) : ℝ) - ((225644606 : ℤ) : ℝ) * logRatio) < 0 := by push_cast; linarith
  have hsign : (((272500658 : ℤ) : ℝ) - ((171928773 : ℤ) : ℝ) * logRatio) * (((357638239 : ℤ) : ℝ) - ((225644606 : ℤ) : ℝ) * logRatio) ≤ 0 := by
    nlinarith
  have hE : (258 : ℝ) / 10 ^ 11 ≤ |(((272500658 : ℤ) : ℝ) - ((171928773 : ℤ) : ℝ) * logRatio)| := by
    rw [abs_of_pos s1]
    have hn : (258 : ℝ) / 10 ^ 11 ≤ 272500658 - 171928773 * (15849625007211561814537389439478166 / 10 ^ 34) := by norm_num
    push_cast; linarith
  exact tworun_window (α := logRatio) (p := 272500658) (q := 171928773) (p' := 357638239) (q' := 225644606) (by norm_num) (by norm_num)
    (by norm_num) hsign (by norm_num) hE (c := 200) (by norm_num) (by omega) (by exact_mod_cast hhi) hlo ht hsmall

theorem tworun_case_18 {r m : ℕ} (hlo : 200 ≤ m) (hhi : m < 397573379) (ht : 0 ≤ (r : ℝ) - m * logRatio)
    (hsmall : ((r : ℝ) - m * logRatio) ^ 3 * 2 ^ m < 27) : False := by
  obtain ⟨hl, hu⟩ := logRatio_bounds
  have s1 : (((357638239 : ℤ) : ℝ) - ((225644606 : ℤ) : ℝ) * logRatio) < 0 := by push_cast; linarith
  have s2 : 0 < (((630138897 : ℤ) : ℝ) - ((397573379 : ℤ) : ℝ) * logRatio) := by push_cast; linarith
  have hsign : (((357638239 : ℤ) : ℝ) - ((225644606 : ℤ) : ℝ) * logRatio) * (((630138897 : ℤ) : ℝ) - ((397573379 : ℤ) : ℝ) * logRatio) ≤ 0 := by
    nlinarith
  have hE : (242 : ℝ) / 10 ^ 11 ≤ |(((357638239 : ℤ) : ℝ) - ((225644606 : ℤ) : ℝ) * logRatio)| := by
    rw [abs_of_neg s1]
    have hn : (242 : ℝ) / 10 ^ 11 ≤ 225644606 * (15849625007211561814537389439478165 / 10 ^ 34) - 357638239 := by norm_num
    push_cast; linarith
  exact tworun_window (α := logRatio) (p := 357638239) (q := 225644606) (p' := 630138897) (q' := 397573379) (by norm_num) (by norm_num)
    (by norm_num) hsign (by norm_num) hE (c := 200) (by norm_num) (by omega) (by exact_mod_cast hhi) hlo ht hsmall

theorem tworun_case_19 {r m : ℕ} (hlo : 200 ≤ m) (hhi : m < 6189245291) (ht : 0 ≤ (r : ℝ) - m * logRatio)
    (hsmall : ((r : ℝ) - m * logRatio) ^ 3 * 2 ^ m < 27) : False := by
  obtain ⟨hl, hu⟩ := logRatio_bounds
  have s1 : 0 < (((630138897 : ℤ) : ℝ) - ((397573379 : ℤ) : ℝ) * logRatio) := by push_cast; linarith
  have s2 : (((9809721694 : ℤ) : ℝ) - ((6189245291 : ℤ) : ℝ) * logRatio) < 0 := by push_cast; linarith
  have hsign : (((630138897 : ℤ) : ℝ) - ((397573379 : ℤ) : ℝ) * logRatio) * (((9809721694 : ℤ) : ℝ) - ((6189245291 : ℤ) : ℝ) * logRatio) ≤ 0 := by
    nlinarith
  have hE : (152 : ℝ) / 10 ^ 12 ≤ |(((630138897 : ℤ) : ℝ) - ((397573379 : ℤ) : ℝ) * logRatio)| := by
    rw [abs_of_pos s1]
    have hn : (152 : ℝ) / 10 ^ 12 ≤ 630138897 - 397573379 * (15849625007211561814537389439478166 / 10 ^ 34) := by norm_num
    push_cast; linarith
  exact tworun_window (α := logRatio) (p := 630138897) (q := 397573379) (p' := 9809721694) (q' := 6189245291) (by norm_num) (by norm_num)
    (by norm_num) hsign (by norm_num) hE (c := 200) (by norm_num) (by omega) (by exact_mod_cast hhi) hlo ht hsmall

theorem tworun_case_20 {r m : ℕ} (hlo : 200 ≤ m) (hhi : m < 6586818670) (ht : 0 ≤ (r : ℝ) - m * logRatio)
    (hsmall : ((r : ℝ) - m * logRatio) ^ 3 * 2 ^ m < 27) : False := by
  obtain ⟨hl, hu⟩ := logRatio_bounds
  have s1 : (((9809721694 : ℤ) : ℝ) - ((6189245291 : ℤ) : ℝ) * logRatio) < 0 := by push_cast; linarith
  have s2 : 0 < (((10439860591 : ℤ) : ℝ) - ((6586818670 : ℤ) : ℝ) * logRatio) := by push_cast; linarith
  have hsign : (((9809721694 : ℤ) : ℝ) - ((6189245291 : ℤ) : ℝ) * logRatio) * (((10439860591 : ℤ) : ℝ) - ((6586818670 : ℤ) : ℝ) * logRatio) ≤ 0 := by
    nlinarith
  have hE : (138 : ℝ) / 10 ^ 12 ≤ |(((9809721694 : ℤ) : ℝ) - ((6189245291 : ℤ) : ℝ) * logRatio)| := by
    rw [abs_of_neg s1]
    have hn : (138 : ℝ) / 10 ^ 12 ≤ 6189245291 * (15849625007211561814537389439478165 / 10 ^ 34) - 9809721694 := by norm_num
    push_cast; linarith
  exact tworun_window (α := logRatio) (p := 9809721694) (q := 6189245291) (p' := 10439860591) (q' := 6586818670) (by norm_num) (by norm_num)
    (by norm_num) hsign (by norm_num) hE (c := 200) (by norm_num) (by omega) (by exact_mod_cast hhi) hlo ht hsmall

theorem tworun_case_21 {r m : ℕ} (hlo : 200 ≤ m) (hhi : m < 65470613321) (ht : 0 ≤ (r : ℝ) - m * logRatio)
    (hsmall : ((r : ℝ) - m * logRatio) ^ 3 * 2 ^ m < 27) : False := by
  obtain ⟨hl, hu⟩ := logRatio_bounds
  have s1 : 0 < (((10439860591 : ℤ) : ℝ) - ((6586818670 : ℤ) : ℝ) * logRatio) := by push_cast; linarith
  have s2 : (((103768467013 : ℤ) : ℝ) - ((65470613321 : ℤ) : ℝ) * logRatio) < 0 := by push_cast; linarith
  have hsign : (((10439860591 : ℤ) : ℝ) - ((6586818670 : ℤ) : ℝ) * logRatio) * (((103768467013 : ℤ) : ℝ) - ((65470613321 : ℤ) : ℝ) * logRatio) ≤ 0 := by
    nlinarith
  have hE : (146 : ℝ) / 10 ^ 13 ≤ |(((10439860591 : ℤ) : ℝ) - ((6586818670 : ℤ) : ℝ) * logRatio)| := by
    rw [abs_of_pos s1]
    have hn : (146 : ℝ) / 10 ^ 13 ≤ 10439860591 - 6586818670 * (15849625007211561814537389439478166 / 10 ^ 34) := by norm_num
    push_cast; linarith
  exact tworun_window (α := logRatio) (p := 10439860591) (q := 6586818670) (p' := 103768467013) (q' := 65470613321) (by norm_num) (by norm_num)
    (by norm_num) hsign (by norm_num) hE (c := 200) (by norm_num) (by omega) (by exact_mod_cast hhi) hlo ht hsmall

theorem tworun_case_22 {r m : ℕ} (hlo : 200 ≤ m) (hhi : m < 137528045312) (ht : 0 ≤ (r : ℝ) - m * logRatio)
    (hsmall : ((r : ℝ) - m * logRatio) ^ 3 * 2 ^ m < 27) : False := by
  obtain ⟨hl, hu⟩ := logRatio_bounds
  have s1 : (((103768467013 : ℤ) : ℝ) - ((65470613321 : ℤ) : ℝ) * logRatio) < 0 := by push_cast; linarith
  have s2 : 0 < (((217976794617 : ℤ) : ℝ) - ((137528045312 : ℤ) : ℝ) * logRatio) := by push_cast; linarith
  have hsign : (((103768467013 : ℤ) : ℝ) - ((65470613321 : ℤ) : ℝ) * logRatio) * (((217976794617 : ℤ) : ℝ) - ((137528045312 : ℤ) : ℝ) * logRatio) ≤ 0 := by
    nlinarith
  have hE : (665 : ℝ) / 10 ^ 14 ≤ |(((103768467013 : ℤ) : ℝ) - ((65470613321 : ℤ) : ℝ) * logRatio)| := by
    rw [abs_of_neg s1]
    have hn : (665 : ℝ) / 10 ^ 14 ≤ 65470613321 * (15849625007211561814537389439478165 / 10 ^ 34) - 103768467013 := by norm_num
    push_cast; linarith
  exact tworun_window (α := logRatio) (p := 103768467013) (q := 65470613321) (p' := 217976794617) (q' := 137528045312) (by norm_num) (by norm_num)
    (by norm_num) hsign (by norm_num) hE (c := 200) (by norm_num) (by omega) (by exact_mod_cast hhi) hlo ht hsmall

theorem tworun_case_23 {r m : ℕ} (hlo : 200 ≤ m) (hhi : m < 753110839881) (ht : 0 ≤ (r : ℝ) - m * logRatio)
    (hsmall : ((r : ℝ) - m * logRatio) ^ 3 * 2 ^ m < 27) : False := by
  obtain ⟨hl, hu⟩ := logRatio_bounds
  have s1 : 0 < (((217976794617 : ℤ) : ℝ) - ((137528045312 : ℤ) : ℝ) * logRatio) := by push_cast; linarith
  have s2 : (((1193652440098 : ℤ) : ℝ) - ((753110839881 : ℤ) : ℝ) * logRatio) < 0 := by push_cast; linarith
  have hsign : (((217976794617 : ℤ) : ℝ) - ((137528045312 : ℤ) : ℝ) * logRatio) * (((1193652440098 : ℤ) : ℝ) - ((753110839881 : ℤ) : ℝ) * logRatio) ≤ 0 := by
    nlinarith
  have hE : (129 : ℝ) / 10 ^ 14 ≤ |(((217976794617 : ℤ) : ℝ) - ((137528045312 : ℤ) : ℝ) * logRatio)| := by
    rw [abs_of_pos s1]
    have hn : (129 : ℝ) / 10 ^ 14 ≤ 217976794617 - 137528045312 * (15849625007211561814537389439478166 / 10 ^ 34) := by norm_num
    push_cast; linarith
  exact tworun_window (α := logRatio) (p := 217976794617) (q := 137528045312) (p' := 1193652440098) (q' := 753110839881) (by norm_num) (by norm_num)
    (by norm_num) hsign (by norm_num) hE (c := 200) (by norm_num) (by omega) (by exact_mod_cast hhi) hlo ht hsmall

theorem tworun_case_24 {r m : ℕ} (hlo : 200 ≤ m) (hhi : m < 5409303924479) (ht : 0 ≤ (r : ℝ) - m * logRatio)
    (hsmall : ((r : ℝ) - m * logRatio) ^ 3 * 2 ^ m < 27) : False := by
  obtain ⟨hl, hu⟩ := logRatio_bounds
  have s1 : (((1193652440098 : ℤ) : ℝ) - ((753110839881 : ℤ) : ℝ) * logRatio) < 0 := by push_cast; linarith
  have s2 : 0 < (((8573543875303 : ℤ) : ℝ) - ((5409303924479 : ℤ) : ℝ) * logRatio) := by push_cast; linarith
  have hsign : (((1193652440098 : ℤ) : ℝ) - ((753110839881 : ℤ) : ℝ) * logRatio) * (((8573543875303 : ℤ) : ℝ) - ((5409303924479 : ℤ) : ℝ) * logRatio) ≤ 0 := by
    nlinarith
  have hE : (171 : ℝ) / 10 ^ 15 ≤ |(((1193652440098 : ℤ) : ℝ) - ((753110839881 : ℤ) : ℝ) * logRatio)| := by
    rw [abs_of_neg s1]
    have hn : (171 : ℝ) / 10 ^ 15 ≤ 753110839881 * (15849625007211561814537389439478165 / 10 ^ 34) - 1193652440098 := by norm_num
    push_cast; linarith
  exact tworun_window (α := logRatio) (p := 1193652440098) (q := 753110839881) (p' := 8573543875303) (q' := 5409303924479) (by norm_num) (by norm_num)
    (by norm_num) hsign (by norm_num) hE (c := 200) (by norm_num) (by omega) (by exact_mod_cast hhi) hlo ht hsmall

theorem tworun_case_25 {r m : ℕ} (hlo : 200 ≤ m) (hhi : m < 6162414764360) (ht : 0 ≤ (r : ℝ) - m * logRatio)
    (hsmall : ((r : ℝ) - m * logRatio) ^ 3 * 2 ^ m < 27) : False := by
  obtain ⟨hl, hu⟩ := logRatio_bounds
  have s1 : 0 < (((8573543875303 : ℤ) : ℝ) - ((5409303924479 : ℤ) : ℝ) * logRatio) := by push_cast; linarith
  have s2 : (((9767196315401 : ℤ) : ℝ) - ((6162414764360 : ℤ) : ℝ) * logRatio) < 0 := by push_cast; linarith
  have hsign : (((8573543875303 : ℤ) : ℝ) - ((5409303924479 : ℤ) : ℝ) * logRatio) * (((9767196315401 : ℤ) : ℝ) - ((6162414764360 : ℤ) : ℝ) * logRatio) ≤ 0 := by
    nlinarith
  have hE : (951 : ℝ) / 10 ^ 16 ≤ |(((8573543875303 : ℤ) : ℝ) - ((5409303924479 : ℤ) : ℝ) * logRatio)| := by
    rw [abs_of_pos s1]
    have hn : (951 : ℝ) / 10 ^ 16 ≤ 8573543875303 - 5409303924479 * (15849625007211561814537389439478166 / 10 ^ 34) := by norm_num
    push_cast; linarith
  exact tworun_window (α := logRatio) (p := 8573543875303) (q := 5409303924479) (p' := 9767196315401) (q' := 6162414764360) (by norm_num) (by norm_num)
    (by norm_num) hsign (by norm_num) hE (c := 200) (by norm_num) (by omega) (by exact_mod_cast hhi) hlo ht hsmall

theorem tworun_case_26 {r m : ℕ} (hlo : 200 ≤ m) (hhi : m < 11571718688839) (ht : 0 ≤ (r : ℝ) - m * logRatio)
    (hsmall : ((r : ℝ) - m * logRatio) ^ 3 * 2 ^ m < 27) : False := by
  obtain ⟨hl, hu⟩ := logRatio_bounds
  have s1 : (((9767196315401 : ℤ) : ℝ) - ((6162414764360 : ℤ) : ℝ) * logRatio) < 0 := by push_cast; linarith
  have s2 : 0 < (((18340740190704 : ℤ) : ℝ) - ((11571718688839 : ℤ) : ℝ) * logRatio) := by push_cast; linarith
  have hsign : (((9767196315401 : ℤ) : ℝ) - ((6162414764360 : ℤ) : ℝ) * logRatio) * (((18340740190704 : ℤ) : ℝ) - ((11571718688839 : ℤ) : ℝ) * logRatio) ≤ 0 := by
    nlinarith
  have hE : (765 : ℝ) / 10 ^ 16 ≤ |(((9767196315401 : ℤ) : ℝ) - ((6162414764360 : ℤ) : ℝ) * logRatio)| := by
    rw [abs_of_neg s1]
    have hn : (765 : ℝ) / 10 ^ 16 ≤ 6162414764360 * (15849625007211561814537389439478165 / 10 ^ 34) - 9767196315401 := by norm_num
    push_cast; linarith
  exact tworun_window (α := logRatio) (p := 9767196315401) (q := 6162414764360) (p' := 18340740190704) (q' := 11571718688839) (by norm_num) (by norm_num)
    (by norm_num) hsign (by norm_num) hE (c := 200) (by norm_num) (by omega) (by exact_mod_cast hhi) hlo ht hsmall

theorem tworun_case_27 {r m : ℕ} (hlo : 200 ≤ m) (hhi : m < 52449289519716) (ht : 0 ≤ (r : ℝ) - m * logRatio)
    (hsmall : ((r : ℝ) - m * logRatio) ^ 3 * 2 ^ m < 27) : False := by
  obtain ⟨hl, hu⟩ := logRatio_bounds
  have s1 : 0 < (((18340740190704 : ℤ) : ℝ) - ((11571718688839 : ℤ) : ℝ) * logRatio) := by push_cast; linarith
  have s2 : (((83130157078217 : ℤ) : ℝ) - ((52449289519716 : ℤ) : ℝ) * logRatio) < 0 := by push_cast; linarith
  have hsign : (((18340740190704 : ℤ) : ℝ) - ((11571718688839 : ℤ) : ℝ) * logRatio) * (((83130157078217 : ℤ) : ℝ) - ((52449289519716 : ℤ) : ℝ) * logRatio) ≤ 0 := by
    nlinarith
  have hE : (186 : ℝ) / 10 ^ 16 ≤ |(((18340740190704 : ℤ) : ℝ) - ((11571718688839 : ℤ) : ℝ) * logRatio)| := by
    rw [abs_of_pos s1]
    have hn : (186 : ℝ) / 10 ^ 16 ≤ 18340740190704 - 11571718688839 * (15849625007211561814537389439478166 / 10 ^ 34) := by norm_num
    push_cast; linarith
  exact tworun_window (α := logRatio) (p := 18340740190704) (q := 11571718688839) (p' := 83130157078217) (q' := 52449289519716) (by norm_num) (by norm_num)
    (by norm_num) hsign (by norm_num) hE (c := 200) (by norm_num) (by omega) (by exact_mod_cast hhi) hlo ht hsmall

theorem tworun_case_28 {r m : ℕ} (hlo : 200 ≤ m) (hhi : m < 431166034846567) (ht : 0 ≤ (r : ℝ) - m * logRatio)
    (hsmall : ((r : ℝ) - m * logRatio) ^ 3 * 2 ^ m < 27) : False := by
  obtain ⟨hl, hu⟩ := logRatio_bounds
  have s1 : (((83130157078217 : ℤ) : ℝ) - ((52449289519716 : ℤ) : ℝ) * logRatio) < 0 := by push_cast; linarith
  have s2 : 0 < (((683381996816440 : ℤ) : ℝ) - ((431166034846567 : ℤ) : ℝ) * logRatio) := by push_cast; linarith
  have hsign : (((83130157078217 : ℤ) : ℝ) - ((52449289519716 : ℤ) : ℝ) * logRatio) * (((683381996816440 : ℤ) : ℝ) - ((431166034846567 : ℤ) : ℝ) * logRatio) ≤ 0 := by
    nlinarith
  have hE : (208 : ℝ) / 10 ^ 17 ≤ |(((83130157078217 : ℤ) : ℝ) - ((52449289519716 : ℤ) : ℝ) * logRatio)| := by
    rw [abs_of_neg s1]
    have hn : (208 : ℝ) / 10 ^ 17 ≤ 52449289519716 * (15849625007211561814537389439478165 / 10 ^ 34) - 83130157078217 := by norm_num
    push_cast; linarith
  exact tworun_window (α := logRatio) (p := 83130157078217) (q := 52449289519716) (p' := 683381996816440) (q' := 431166034846567) (by norm_num) (by norm_num)
    (by norm_num) hsign (by norm_num) hE (c := 200) (by norm_num) (by omega) (by exact_mod_cast hhi) hlo ht hsmall

/-- **No two-run window**: for `22 ≤ m ≤ 1.1·10¹⁴` nothing has `0 ≤ r − mα` and `(r − mα)³ 2^m < 27`. -/
theorem tworun_no_window {r m : ℕ} (hm22 : 22 ≤ m) (hm : m ≤ 11 * 10 ^ 13) (ht : 0 ≤ (r : ℝ) - m * logRatio)
    (hsmall : ((r : ℝ) - m * logRatio) ^ 3 * 2 ^ m < 27) : False := by
  by_cases c4 : m < 41
  · exact tworun_case_4 (by omega) c4 ht hsmall
  by_cases c5 : m < 53
  · exact tworun_case_5 (by omega) c5 ht hsmall
  by_cases c6 : m < 306
  · exact tworun_case_6 (by omega) c6 ht hsmall
  by_cases c7 : m < 665
  · exact tworun_case_7 (by omega) c7 ht hsmall
  by_cases c8 : m < 15601
  · exact tworun_case_8 (by omega) c8 ht hsmall
  by_cases c9 : m < 31867
  · exact tworun_case_9 (by omega) c9 ht hsmall
  by_cases c10 : m < 79335
  · exact tworun_case_10 (by omega) c10 ht hsmall
  by_cases c11 : m < 111202
  · exact tworun_case_11 (by omega) c11 ht hsmall
  by_cases c12 : m < 190537
  · exact tworun_case_12 (by omega) c12 ht hsmall
  by_cases c13 : m < 10590737
  · exact tworun_case_13 (by omega) c13 ht hsmall
  by_cases c14 : m < 10781274
  · exact tworun_case_14 (by omega) c14 ht hsmall
  by_cases c15 : m < 53715833
  · exact tworun_case_15 (by omega) c15 ht hsmall
  by_cases c16 : m < 171928773
  · exact tworun_case_16 (by omega) c16 ht hsmall
  by_cases c17 : m < 225644606
  · exact tworun_case_17 (by omega) c17 ht hsmall
  by_cases c18 : m < 397573379
  · exact tworun_case_18 (by omega) c18 ht hsmall
  by_cases c19 : m < 6189245291
  · exact tworun_case_19 (by omega) c19 ht hsmall
  by_cases c20 : m < 6586818670
  · exact tworun_case_20 (by omega) c20 ht hsmall
  by_cases c21 : m < 65470613321
  · exact tworun_case_21 (by omega) c21 ht hsmall
  by_cases c22 : m < 137528045312
  · exact tworun_case_22 (by omega) c22 ht hsmall
  by_cases c23 : m < 753110839881
  · exact tworun_case_23 (by omega) c23 ht hsmall
  by_cases c24 : m < 5409303924479
  · exact tworun_case_24 (by omega) c24 ht hsmall
  by_cases c25 : m < 6162414764360
  · exact tworun_case_25 (by omega) c25 ht hsmall
  by_cases c26 : m < 11571718688839
  · exact tworun_case_26 (by omega) c26 ht hsmall
  by_cases c27 : m < 52449289519716
  · exact tworun_case_27 (by omega) c27 ht hsmall
  exact tworun_case_28 (by omega) (by omega) ht hsmall

/-! ## 4. The small range, and the theorem -/

/-- The conditions of the small range, as a Boolean. -/
def tworunCond (m k₁ K l₁ : ℕ) : Bool :=
  Nat.ble 1 k₁ && Nat.blt (3 ^ m) (2 ^ K) && (Nat.blt m 6 || Nat.blt (2 ^ K) (2 * 3 ^ m)) &&
    Nat.ble ((2 ^ K - 3 ^ m) * 2 ^ k₁) (tworunA k₁ l₁ (m - k₁) (K - m - l₁)) &&
    Nat.ble ((2 ^ K - 3 ^ m) * 2 ^ (m - k₁)) (tworunA (m - k₁) (K - m - l₁) k₁ l₁) &&
    Nat.beq (tworunA k₁ l₁ (m - k₁) (K - m - l₁) % (2 ^ K - 3 ^ m)) 0

/-- Every split with `m ≤ 21` that meets the conditions is `(1, 1, 1, 1)`. -/
def tworunCheck : Bool :=
  (List.range 22).all fun m => (List.range m).all fun k₁ => (List.range (2 * m + 2)).all fun K =>
    (List.range (K - m + 1)).all fun l₁ =>
      !tworunCond m k₁ K l₁ || (Nat.beq k₁ 1 && Nat.beq l₁ 1 && Nat.beq m 2 && Nat.beq K 4)

theorem tworunCheck_eq : tworunCheck = true := by decide +kernel

/-- **`m ≤ 21`**, every split: the two start bounds and the divisibility hold only at `(1, 1, 1, 1)`. -/
theorem tworun_small_check : ∀ m < 22, ∀ k₁ < m, ∀ K < 2 * m + 2, 1 ≤ k₁ → 3 ^ m < 2 ^ K → (6 ≤ m → 2 ^ K < 2 * 3 ^ m) →
    ∀ l₁ < K - m + 1, (2 ^ K - 3 ^ m) * 2 ^ k₁ ≤ tworunA k₁ l₁ (m - k₁) (K - m - l₁) →
      (2 ^ K - 3 ^ m) * 2 ^ (m - k₁) ≤ tworunA (m - k₁) (K - m - l₁) k₁ l₁ →
      (2 ^ K - 3 ^ m) ∣ tworunA k₁ l₁ (m - k₁) (K - m - l₁) → k₁ = 1 ∧ l₁ = 1 ∧ m = 2 ∧ K = 4 := by
  intro m hm k₁ hk K hK h1 h3 h6 l₁ hl i1 i2 i3
  have hc := tworunCheck_eq
  simp only [tworunCheck, List.all_eq_true, List.mem_range] at hc
  have hx := hc m hm k₁ hk K hK l₁ hl
  have hcond : tworunCond m k₁ K l₁ = true := by
    simp only [tworunCond, Bool.and_eq_true, Bool.or_eq_true, Nat.ble_eq, Nat.blt_eq, Nat.beq_eq]
    refine ⟨⟨⟨⟨⟨h1, h3⟩, ?_⟩, i1⟩, i2⟩, Nat.mod_eq_zero_of_dvd i3⟩
    by_cases hm6 : 6 ≤ m
    · exact Or.inr (h6 hm6)
    · exact Or.inl (by omega)
  rw [hcond] at hx
  simp only [Bool.not_true, Bool.false_or, Bool.and_eq_true, Nat.beq_eq] at hx
  obtain ⟨⟨⟨a, b⟩, c⟩, d⟩ := hx
  exact ⟨a, b, c, d⟩

/-- **Simons's theorem**: every cycle with two runs of odd steps is `1 → 2 → 1 → 2 → 1`. -/
theorem tworun_simons (h : TwoRun n k₁ l₁ k₂ l₂) : n = 1 ∧ k₁ = 1 ∧ l₁ = 1 ∧ k₂ = 1 ∧ l₂ = 1 := by
  have hk1 := h.run₁
  have hk2 := h.run₂
  by_cases hm : k₁ + k₂ < 22
  · obtain ⟨g1, g2⟩ := tworun_gap_mul h
    have h3 := tworun_three_lt h
    have hK2 := tworun_K_le h
    have h6 : 6 ≤ k₁ + k₂ → 2 ^ (k₁ + l₁ + k₂ + l₂) < 2 * 3 ^ (k₁ + k₂) := tworun_two_lt h
    have hcast : ((2 ^ (k₁ + l₁ + k₂ + l₂) - 3 ^ (k₁ + k₂) : ℕ) : ℤ) = 2 ^ (k₁ + l₁ + k₂ + l₂) - 3 ^ (k₁ + k₂) := by
      have e := Nat.cast_sub (R := ℤ) h3.le
      push_cast at e
      exact e
    have n1 : (2 ^ (k₁ + l₁ + k₂ + l₂) - 3 ^ (k₁ + k₂)) * (n + 1) = tworunA k₁ l₁ k₂ l₂ := by
      rw [← hcast] at g1; exact_mod_cast g1
    have n2 : (2 ^ (k₁ + l₁ + k₂ + l₂) - 3 ^ (k₁ + k₂)) * (orbit n (k₁ + l₁) + 1) = tworunA k₂ l₂ k₁ l₁ := by
      rw [← hcast] at g2; exact_mod_cast g2
    have d1 : 2 ^ k₁ ≤ n + 1 := Nat.le_of_dvd (by omega) (odd_run_dvd h.odd₁)
    have d2 : 2 ^ k₂ ≤ orbit n (k₁ + l₁) + 1 := Nat.le_of_dvd (by omega) (odd_run_dvd h.odd₂)
    have i1 : (2 ^ (k₁ + l₁ + k₂ + l₂) - 3 ^ (k₁ + k₂)) * 2 ^ k₁ ≤ tworunA k₁ l₁ k₂ l₂ := by
      rw [← n1]; exact Nat.mul_le_mul_left _ d1
    have i2 : (2 ^ (k₁ + l₁ + k₂ + l₂) - 3 ^ (k₁ + k₂)) * 2 ^ k₂ ≤ tworunA k₂ l₂ k₁ l₁ := by
      rw [← n2]; exact Nat.mul_le_mul_left _ d2
    have i3 : (2 ^ (k₁ + l₁ + k₂ + l₂) - 3 ^ (k₁ + k₂)) ∣ tworunA k₁ l₁ k₂ l₂ := ⟨n + 1, n1.symm⟩
    have hc := tworun_small_check (k₁ + k₂) hm k₁ (by omega) (k₁ + l₁ + k₂ + l₂) (by omega) hk1 h3 h6 l₁ (by omega)
    have e1 : k₁ + k₂ - k₁ = k₂ := by omega
    have e2 : k₁ + l₁ + k₂ + l₂ - (k₁ + k₂) - l₁ = l₂ := by omega
    rw [e1, e2] at hc
    obtain ⟨hk1', hl1', hm2, hK4⟩ := hc i1 i2 i3
    have hk2' : k₂ = 1 := by omega
    have hl2' : l₂ = 1 := by omega
    subst hk1' hl1' hk2' hl2'
    refine ⟨?_, rfl, rfl, rfl, rfl⟩
    norm_num [tworunA] at n1
    omega
  · exfalso
    push Not at hm
    obtain ⟨ht0, hts⟩ := tworun_real h hm
    have hK := tworun_bound h
    exact tworun_no_window (r := k₁ + l₁ + k₂ + l₂) (m := k₁ + k₂) hm (by omega) (by exact_mod_cast ht0.le)
      (by exact_mod_cast hts)

/-! ## 5. The two-run patterns -/

/-- The pattern with two runs: `k₁` odd steps, `l₁` even, `k₂` odd, then even. -/
def twoRunPat (k₁ l₁ k₂ : ℕ) (i : ℕ) : Bool := decide (i < k₁) || decide (k₁ + l₁ ≤ i ∧ i < k₁ + l₁ + k₂)

theorem patOdd_twoRunPat (k₁ l₁ k₂ l₂ : ℕ) : patOdd (twoRunPat k₁ l₁ k₂) (k₁ + l₁ + k₂ + l₂) = k₁ + k₂ := by
  unfold patOdd
  have e : (range (k₁ + l₁ + k₂ + l₂)).filter (fun i => twoRunPat k₁ l₁ k₂ i = true) =
      range k₁ ∪ Ico (k₁ + l₁) (k₁ + l₁ + k₂) := by
    ext i
    simp only [mem_filter, mem_range, mem_union, mem_Ico, twoRunPat, Bool.or_eq_true, decide_eq_true_eq]
    omega
  have hd : Disjoint (range k₁) (Ico (k₁ + l₁) (k₁ + l₁ + k₂)) := by
    rw [Finset.disjoint_left]
    intro i hi hj
    simp only [mem_range, mem_Ico] at hi hj
    omega
  rw [e, card_union_of_disjoint hd, card_range, Nat.card_Ico]
  omega

/-- A two-run pattern's cycle is a `TwoRun`. -/
theorem tworun_of_pattern {N : ℕ} (hk₁ : 1 ≤ k₁) (hk₂ : 1 ≤ k₂) (hN : orbit N (k₁ + l₁ + k₂ + l₂) = N)
    (hpar : ∀ i < k₁ + l₁ + k₂ + l₂, (orbit N i % 2 = 1 ↔ twoRunPat k₁ l₁ k₂ i = true)) : TwoRun N k₁ l₁ k₂ l₂ where
  pos := by
    have h0 := (hpar 0 (by omega)).2 (by simp only [twoRunPat, Bool.or_eq_true, decide_eq_true_eq]; omega)
    rw [orbit_zero] at h0
    omega
  run₁ := by omega
  run₂ := by omega
  odd₁ := fun i hi => (hpar i (by omega)).2 (by simp only [twoRunPat, Bool.or_eq_true, decide_eq_true_eq]; omega)
  even₁ := fun i hi => by
    rw [← orbit_add_steps]
    have h := hpar (k₁ + i) (by omega)
    have hf : twoRunPat k₁ l₁ k₂ (k₁ + i) = false := by
      simp only [twoRunPat, Bool.or_eq_false_iff, decide_eq_false_iff_not]; omega
    rw [hf] at h
    simp only [Bool.false_eq_true, iff_false] at h
    omega
  odd₂ := fun i hi => by
    rw [← orbit_add_steps]
    exact (hpar (k₁ + l₁ + i) (by omega)).2 (by simp only [twoRunPat, Bool.or_eq_true, decide_eq_true_eq]; omega)
  even₂ := fun i hi => by
    rw [← orbit_add_steps]
    have h := hpar (k₁ + l₁ + k₂ + i) (by omega)
    have hf : twoRunPat k₁ l₁ k₂ (k₁ + l₁ + k₂ + i) = false := by
      simp only [twoRunPat, Bool.or_eq_false_iff, decide_eq_false_iff_not]; omega
    rw [hf] at h
    simp only [Bool.false_eq_true, iff_false] at h
    omega
  back := hN

/-- **No cycle, a leg**: a contracting pattern with no whole-number cycle has a failing gap prime. -/
theorem legs_nonempty_of_no_cycle (ε : ℕ → Bool) {K : ℕ} (hlt : 3 ^ patOdd ε K < 2 ^ K)
    (hno : ¬ ∃ N : ℕ, orbit N K = N ∧ ∀ i < K, (orbit N i % 2 = 1 ↔ ε i = true)) :
    (loopMod ε K (three_pow_ne_two_pow_of_lt hlt)).legs.Nonempty := by
  rw [Finset.nonempty_iff_ne_empty]
  intro hempty
  apply hno
  rw [cycle_iff_den_one ε hlt]
  have hl := loop_legs_eq_den ε K (three_pow_ne_two_pow_of_lt hlt)
  rw [hempty] at hl
  rcases Nat.primeFactors_eq_empty.1 hl.symm with h0 | h1
  · exact absurd h0 (patLoopPt ε K).den_nz
  · exact h1

/-- **No two-run pattern but `(1, 1, 1, 1)` carries a whole-number cycle.** -/
theorem two_run_no_cycle (hk₁ : 1 ≤ k₁) (hk₂ : 1 ≤ k₂) (hne : ¬ (k₁ = 1 ∧ l₁ = 1 ∧ k₂ = 1 ∧ l₂ = 1)) :
    ¬ ∃ N : ℕ, orbit N (k₁ + l₁ + k₂ + l₂) = N ∧
      ∀ i < k₁ + l₁ + k₂ + l₂, (orbit N i % 2 = 1 ↔ twoRunPat k₁ l₁ k₂ i = true) := by
  rintro ⟨N, hN, hpar⟩
  obtain ⟨-, h1, h2, h3, h4⟩ := tworun_simons (tworun_of_pattern hk₁ hk₂ hN hpar)
  exact hne ⟨h1, h2, h3, h4⟩

/-- **A failing gap prime for every nontrivial contracting two-run pattern.** -/
theorem two_run_failing_prime_all (hk₁ : 1 ≤ k₁) (hk₂ : 1 ≤ k₂) (hne : ¬ (k₁ = 1 ∧ l₁ = 1 ∧ k₂ = 1 ∧ l₂ = 1))
    (hlt : 3 ^ (k₁ + k₂) < 2 ^ (k₁ + l₁ + k₂ + l₂)) :
    (loopMod (twoRunPat k₁ l₁ k₂) (k₁ + l₁ + k₂ + l₂)
      (three_pow_ne_two_pow_of_lt (by rw [patOdd_twoRunPat]; exact hlt))).legs.Nonempty :=
  legs_nonempty_of_no_cycle _ (by rw [patOdd_twoRunPat]; exact hlt) (two_run_no_cycle hk₁ hk₂ hne)

/-- **At most two runs**: a Collatz cycle with one or two runs of odd steps is `1 → 2 → 1`, once or twice round. -/
theorem le_two_runs_trivial :
    (∀ {n k l : ℕ}, Circuit n k l → n = 1 ∧ k = 1 ∧ l = 1) ∧
      (∀ {n k₁ l₁ k₂ l₂ : ℕ}, TwoRun n k₁ l₁ k₂ l₂ → n = 1 ∧ k₁ = 1 ∧ l₁ = 1 ∧ k₂ = 1 ∧ l₂ = 1) :=
  ⟨fun h => steiner h, fun h => tworun_simons h⟩

end RH.Collatz
