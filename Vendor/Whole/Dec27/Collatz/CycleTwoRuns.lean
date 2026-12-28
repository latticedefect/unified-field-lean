import Vendor.Whole.Dec27.Collatz.CycleLens

/-!
# Cycles with two runs of odd steps are finitely many

Tom, 2026-12-27: "Two runs", "Extend the run identity to cycles with two odd runs; no numerical certificate".

**Two runs** (`TwoRun n k₁ l₁ k₂ l₂`): from `n`, `k₁ ≥ 1` odd steps, `l₁` even, `k₂ ≥ 1` odd, `l₂` even, back to `n`; `b` is the start of
the second run. The run identity `RH.Collatz.odd_run` on each run, with `even_run` between them, gives two equations
(**`tworun_eq₁`**, **`tworun_eq₂`**):

  `2^{k₁} (2^{l₁} b + 1) = 3^{k₁} (n + 1)`,   `2^{k₂} (2^{l₂} n + 1) = 3^{k₂} (b + 1)`.

Their product is the class of the cycle (**`tworun_class`**): `2^K n b = (3^{k₁}(n + 1) − 2^{k₁}) (3^{k₂}(b + 1) − 2^{k₂})`, `K` the
number of steps, `m = k₁ + k₂`. So `3^m < 2^K` (`tworun_three_lt`), `2^K n b < 3^m (n + 1)(b + 1)` (`tworun_lt`), and
`0 < Λ < (n + b + 1)/(n b)` (**`tworun_logForm_lt`**), `Λ = K log 2 − m log 3`: the heat is at most about the sum of one over the
two starts. Also `K ≤ 2m + 1` (`tworun_K_le`).

**The smaller start** (`tworun_small_start`). Let `s` be the smaller of `n` and `b`. Then `Λ < 3/s`, and `2^m ≤ 2 (s + 1)³`: each run
starts at `−1 mod 2^k` (`odd_run_dvd`), so `2^{kᵢ} ≤` its start `+ 1`, and the run from `s` carries it up by less than `3^k`, at most
`(s + 1)²`, to the other start.

**The floor.** `RH.TwoLogs.twoLog_lower` gives `exp(−3·10⁶ L⁴) ≤ Λ < 3/s`, so `s < 3 exp(3·10⁶ L⁴)`; then
`2^K ≤ 2^{2m+1} ≤ 8 (s + 1)⁶` and `K < 3.6·10⁷ L⁴ + 22` (`tworun_K_lt`), `L = max(41, ⌈log K⌉)`. **`tworun_bound`**: every cycle with
two runs of odd steps has `K ≤ 1.1·10¹⁴` steps. There are finitely many, each found among finitely many patterns, with no numerical
certificate. `1 → 2 → 1 → 2 → 1` is one (`tworun_one`).

**Triviality check.** `tworun_eq₁`, `tworun_eq₂` are the run identity twice; `tworun_class` their product. The content is
`tworun_bound`: the product bounds the heat by the smaller start, the start's residue bounds the runs by the start, and the clock
determinants bound the start. **Not here:** that `1 → 2 → 1` is the only cycle with two runs (Simons, 2005, by a computation);
cycles with three or more runs, where the same chain gives a bound that grows with the number of runs.
-/

set_option autoImplicit false

noncomputable section

namespace RH.Collatz

open Finset Real RH.TwoLogs

/-- A cycle with two runs of odd steps: from `n > 0`, `k₁ ≥ 1` odd steps, `l₁` even, `k₂ ≥ 1` odd, `l₂` even, back to `n`. -/
structure TwoRun (n k₁ l₁ k₂ l₂ : ℕ) : Prop where
  pos : 0 < n
  run₁ : 0 < k₁
  run₂ : 0 < k₂
  odd₁ : ∀ i < k₁, orbit n i % 2 = 1
  even₁ : ∀ i < l₁, orbit (orbit n k₁) i % 2 = 0
  odd₂ : ∀ i < k₂, orbit (orbit n (k₁ + l₁)) i % 2 = 1
  even₂ : ∀ i < l₂, orbit (orbit n (k₁ + l₁ + k₂)) i % 2 = 0
  back : orbit n (k₁ + l₁ + k₂ + l₂) = n

variable {n k₁ l₁ k₂ l₂ : ℕ}

/-! ## 1. The two run equations and their product -/

/-- **The first run**: `2^{k₁} (2^{l₁} b + 1) = 3^{k₁} (n + 1)`. -/
theorem tworun_eq₁ (h : TwoRun n k₁ l₁ k₂ l₂) :
    2 ^ k₁ * (2 ^ l₁ * orbit n (k₁ + l₁) + 1) = 3 ^ k₁ * (n + 1) := by
  have e1 := odd_run h.odd₁
  have e2 := even_run h.even₁
  rw [← orbit_add_steps] at e2
  rw [e2]
  exact e1

/-- **The second run**: `2^{k₂} (2^{l₂} n + 1) = 3^{k₂} (b + 1)`. -/
theorem tworun_eq₂ (h : TwoRun n k₁ l₁ k₂ l₂) :
    2 ^ k₂ * (2 ^ l₂ * n + 1) = 3 ^ k₂ * (orbit n (k₁ + l₁) + 1) := by
  have e1 := odd_run h.odd₂
  have e2 := even_run h.even₂
  rw [← orbit_add_steps, h.back] at e2
  rw [← orbit_add_steps] at e1
  rw [e2]
  exact e1

theorem tworun_mid_pos (h : TwoRun n k₁ l₁ k₂ l₂) : 0 < orbit n (k₁ + l₁) := orbit_pos h.pos _

/-- **The class of a two-run cycle**: `2^K n b = (3^{k₁}(n + 1) − 2^{k₁}) (3^{k₂}(b + 1) − 2^{k₂})`. -/
theorem tworun_class (h : TwoRun n k₁ l₁ k₂ l₂) :
    (2 : ℤ) ^ (k₁ + l₁ + k₂ + l₂) * (n * orbit n (k₁ + l₁)) =
      (3 ^ k₁ * (n + 1) - 2 ^ k₁) * (3 ^ k₂ * (orbit n (k₁ + l₁) + 1) - 2 ^ k₂) := by
  have e1 : (2 : ℤ) ^ k₁ * (2 ^ l₁ * orbit n (k₁ + l₁) + 1) = 3 ^ k₁ * (n + 1) := by exact_mod_cast tworun_eq₁ h
  have e2 : (2 : ℤ) ^ k₂ * (2 ^ l₂ * n + 1) = 3 ^ k₂ * (orbit n (k₁ + l₁) + 1) := by exact_mod_cast tworun_eq₂ h
  have f1 : (2 : ℤ) ^ (k₁ + l₁) * orbit n (k₁ + l₁) = 3 ^ k₁ * (n + 1) - 2 ^ k₁ := by
    rw [pow_add]; linear_combination e1
  have f2 : (2 : ℤ) ^ (k₂ + l₂) * n = 3 ^ k₂ * (orbit n (k₁ + l₁) + 1) - 2 ^ k₂ := by
    rw [pow_add]; linear_combination e2
  rw [← f1, ← f2, show k₁ + l₁ + k₂ + l₂ = (k₁ + l₁) + (k₂ + l₂) by ring, pow_add]
  ring

theorem two_pow_lt_three_pow' {k : ℕ} (hk : 0 < k) : (2 : ℤ) ^ k < 3 ^ k := by
  exact_mod_cast Nat.pow_lt_pow_left (by norm_num) hk.ne'

/-- **The heat is positive**: `3^m < 2^K`. -/
theorem tworun_three_lt (h : TwoRun n k₁ l₁ k₂ l₂) : 3 ^ (k₁ + k₂) < 2 ^ (k₁ + l₁ + k₂ + l₂) := by
  have hc := tworun_class h
  set b := orbit n (k₁ + l₁)
  have hb : (0 : ℤ) < b := by exact_mod_cast tworun_mid_pos h
  have hn : (0 : ℤ) < n := by exact_mod_cast h.pos
  have u := two_pow_lt_three_pow' h.run₁
  have v := two_pow_lt_three_pow' h.run₂
  have h3a : (0 : ℤ) < 3 ^ k₁ := by positivity
  have h3b : (0 : ℤ) < 3 ^ k₂ := by positivity
  have hnb : (0 : ℤ) < n * b := by positivity
  have P : (0 : ℤ) ≤ 3 ^ k₁ * n := by positivity
  have Q : (0 : ℤ) ≤ 3 ^ k₂ * b := by positivity
  have key : (3 : ℤ) ^ (k₁ + k₂) * (n * b) < 2 ^ (k₁ + l₁ + k₂ + l₂) * (n * b) := by
    rw [hc, pow_add]
    have e : ((3 : ℤ) ^ k₁ * (n + 1) - 2 ^ k₁) * (3 ^ k₂ * (b + 1) - 2 ^ k₂) =
        (3 ^ k₁ * n + (3 ^ k₁ - 2 ^ k₁)) * (3 ^ k₂ * b + (3 ^ k₂ - 2 ^ k₂)) := by ring
    rw [e]
    nlinarith [mul_pos (sub_pos.2 u) (sub_pos.2 v), mul_nonneg P (sub_pos.2 v).le, mul_nonneg (sub_pos.2 u).le Q]
  have := lt_of_mul_lt_mul_right key hnb.le
  exact_mod_cast this

/-- `2^K n b < 3^m (n + 1)(b + 1)`. -/
theorem tworun_lt (h : TwoRun n k₁ l₁ k₂ l₂) :
    (2 : ℤ) ^ (k₁ + l₁ + k₂ + l₂) * (n * orbit n (k₁ + l₁)) < 3 ^ (k₁ + k₂) * ((n + 1) * (orbit n (k₁ + l₁) + 1)) := by
  rw [tworun_class h]
  set b := orbit n (k₁ + l₁)
  have hb : (0 : ℤ) < b := by exact_mod_cast tworun_mid_pos h
  have hn : (0 : ℤ) < n := by exact_mod_cast h.pos
  have u := two_pow_lt_three_pow' h.run₁
  have h2a : (0 : ℤ) < 2 ^ k₁ := by positivity
  have h2b : (0 : ℤ) < 2 ^ k₂ := by positivity
  have hA : (2 : ℤ) ^ k₁ < 3 ^ k₁ * (n + 1) := by nlinarith
  have hB : (0 : ℤ) < 3 ^ k₂ * (b + 1) := by positivity
  rw [pow_add]
  nlinarith [mul_pos h2a hB, mul_pos h2b (sub_pos.2 hA)]

/-- **`K ≤ 2m + 1`.** -/
theorem tworun_K_le (h : TwoRun n k₁ l₁ k₂ l₂) : k₁ + l₁ + k₂ + l₂ ≤ 2 * (k₁ + k₂) + 1 := by
  have hl := tworun_lt h
  set b := orbit n (k₁ + l₁)
  have hb : (1 : ℤ) ≤ b := by exact_mod_cast tworun_mid_pos h
  have hn : (1 : ℤ) ≤ n := by exact_mod_cast h.pos
  have h4 : ((n : ℤ) + 1) * (b + 1) ≤ 4 * (n * b) := by nlinarith
  have h3 : (0 : ℤ) < 3 ^ (k₁ + k₂) := by positivity
  have hnb : (0 : ℤ) < n * b := by positivity
  have h1 : (2 : ℤ) ^ (k₁ + l₁ + k₂ + l₂) * (n * b) < 4 * 3 ^ (k₁ + k₂) * (n * b) := by nlinarith
  have h2 : (2 : ℤ) ^ (k₁ + l₁ + k₂ + l₂) < 4 * 3 ^ (k₁ + k₂) := lt_of_mul_lt_mul_right h1 hnb.le
  have h34 : (3 : ℤ) ^ (k₁ + k₂) ≤ 4 ^ (k₁ + k₂) := pow_le_pow_left₀ (by norm_num) (by norm_num) _
  have h5 : (2 : ℤ) ^ (k₁ + l₁ + k₂ + l₂) < 2 ^ (2 * (k₁ + k₂) + 2) := by
    rw [pow_succ, pow_succ, pow_mul]
    norm_num
    linarith
  have := (pow_lt_pow_iff_right₀ (by norm_num : (1 : ℤ) < 2)).1 h5
  omega

/-- **`0 < Λ < (n + b + 1)/(n b)`.** -/
theorem tworun_logForm_lt (h : TwoRun n k₁ l₁ k₂ l₂) :
    0 < logForm (k₁ + l₁ + k₂ + l₂) (k₁ + k₂) ∧
      logForm (k₁ + l₁ + k₂ + l₂) (k₁ + k₂) < ((n : ℝ) + orbit n (k₁ + l₁) + 1) / (n * orbit n (k₁ + l₁)) := by
  refine ⟨(logForm_pos_iff _ _).2 (tworun_three_lt h), ?_⟩
  have hl := tworun_lt h
  set b := orbit n (k₁ + l₁)
  have hb : (0 : ℝ) < b := by exact_mod_cast tworun_mid_pos h
  have hn : (0 : ℝ) < n := by exact_mod_cast h.pos
  have hl' : (2 : ℝ) ^ (k₁ + l₁ + k₂ + l₂) * (n * b) < 3 ^ (k₁ + k₂) * ((n + 1) * (b + 1)) := by exact_mod_cast hl
  have hx := add_one_le_exp (logForm (k₁ + l₁ + k₂ + l₂) (k₁ + k₂))
  rw [exp_logForm] at hx
  have h3 : (0 : ℝ) < 3 ^ (k₁ + k₂) := by positivity
  have hnb : (0 : ℝ) < n * b := by positivity
  have key : (2 : ℝ) ^ (k₁ + l₁ + k₂ + l₂) / 3 ^ (k₁ + k₂) - 1 < (n + b + 1) / (n * b) := by
    rw [div_sub_one h3.ne', div_lt_div_iff₀ h3 hnb]
    nlinarith
  linarith

/-! ## 2. The smaller start -/

/-- **The smaller start bounds the heat and the odd steps**: some `s ≥ 1` has `Λ < 3/s` and `2^m ≤ 2 (s + 1)³`. -/
theorem tworun_small_start (h : TwoRun n k₁ l₁ k₂ l₂) :
    ∃ s : ℕ, 0 < s ∧ logForm (k₁ + l₁ + k₂ + l₂) (k₁ + k₂) < 3 / s ∧ 2 ^ (k₁ + k₂) ≤ 2 * (s + 1) ^ 3 := by
  have hΛ := (tworun_logForm_lt h).2
  have e1 := tworun_eq₁ h
  have e2 := tworun_eq₂ h
  set b := orbit n (k₁ + l₁) with hbdef
  have hb := tworun_mid_pos h
  have hn := h.pos
  have d1 : 2 ^ k₁ ≤ n + 1 := Nat.le_of_dvd (by omega) (odd_run_dvd h.odd₁)
  have d2 : 2 ^ k₂ ≤ b + 1 := Nat.le_of_dvd (by omega) (odd_run_dvd h.odd₂)
  have hbR : (0 : ℝ) < b := by exact_mod_cast hb
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  by_cases hnb : n ≤ b
  · refine ⟨n, hn, ?_, ?_⟩
    · have hnbR : (n : ℝ) ≤ b := by exact_mod_cast hnb
      have hb1 : (1 : ℝ) ≤ b := by exact_mod_cast hb
      have : ((n : ℝ) + b + 1) / (n * b) ≤ 3 / n := by
        rw [div_le_div_iff₀ (by positivity) hnR]
        nlinarith
      linarith
    · have h4 : 3 ^ k₁ ≤ (n + 1) ^ 2 := by
        calc 3 ^ k₁ ≤ 4 ^ k₁ := Nat.pow_le_pow_left (by norm_num) _
          _ = (2 ^ k₁) ^ 2 := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
          _ ≤ (n + 1) ^ 2 := Nat.pow_le_pow_left d1 2
      have hb' : 2 ^ k₁ * b ≤ 3 ^ k₁ * (n + 1) := by
        have : 2 ^ k₁ * b ≤ 2 ^ k₁ * (2 ^ l₁ * b) := Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left _ (by positivity))
        have e1' : 2 ^ k₁ * (2 ^ l₁ * b) + 2 ^ k₁ = 3 ^ k₁ * (n + 1) := by rw [← e1]; ring
        have hc : 0 ≤ 2 ^ k₁ := Nat.zero_le _
        linarith
      calc 2 ^ (k₁ + k₂) = 2 ^ k₁ * 2 ^ k₂ := pow_add _ _ _
        _ ≤ 2 ^ k₁ * (b + 1) := Nat.mul_le_mul_left _ d2
        _ ≤ 3 ^ k₁ * (n + 1) + 2 ^ k₁ := by nlinarith
        _ ≤ (n + 1) ^ 2 * (n + 1) + (n + 1) := by nlinarith
        _ ≤ 2 * (n + 1) ^ 3 := by nlinarith
  · push_neg at hnb
    refine ⟨b, hb, ?_, ?_⟩
    · have hbnR : (b : ℝ) ≤ n := by exact_mod_cast hnb.le
      have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
      have : ((n : ℝ) + b + 1) / (n * b) ≤ 3 / b := by
        rw [div_le_div_iff₀ (by positivity) hbR]
        nlinarith
      linarith
    · have h4 : 3 ^ k₂ ≤ (b + 1) ^ 2 := by
        calc 3 ^ k₂ ≤ 4 ^ k₂ := Nat.pow_le_pow_left (by norm_num) _
          _ = (2 ^ k₂) ^ 2 := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
          _ ≤ (b + 1) ^ 2 := Nat.pow_le_pow_left d2 2
      have hn' : 2 ^ k₂ * n ≤ 3 ^ k₂ * (b + 1) := by
        have : 2 ^ k₂ * n ≤ 2 ^ k₂ * (2 ^ l₂ * n) := Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left _ (by positivity))
        have e2' : 2 ^ k₂ * (2 ^ l₂ * n) + 2 ^ k₂ = 3 ^ k₂ * (b + 1) := by rw [← e2]; ring
        have hc : 0 ≤ 2 ^ k₂ := Nat.zero_le _
        linarith
      calc 2 ^ (k₁ + k₂) = 2 ^ k₂ * 2 ^ k₁ := by rw [pow_add, mul_comm]
        _ ≤ 2 ^ k₂ * (n + 1) := Nat.mul_le_mul_left _ d1
        _ ≤ 3 ^ k₂ * (b + 1) + 2 ^ k₂ := by nlinarith
        _ ≤ (b + 1) ^ 2 * (b + 1) + (b + 1) := by nlinarith
        _ ≤ 2 * (b + 1) ^ 3 := by nlinarith

/-! ## 3. The floor -/

/-- A power of `y` beats `exp y`'s competitors with a larger constant: `10⁸ (y + 1)⁴ + 10⁸ < e^y` for `y ≥ 41`. -/
theorem poly_lt_exp_big {y : ℝ} (hy : 41 ≤ y) : 100000000 * (y + 1) ^ 4 + 100000000 < exp y := by
  have h24 := Real.pow_div_factorial_le_exp y (by linarith) 24
  have hz : (41 : ℝ) ^ 4 ≤ y ^ 4 := pow_le_pow_left₀ (by norm_num) hy 4
  have h20 : (41 : ℝ) ^ 20 ≤ y ^ 20 := pow_le_pow_left₀ (by norm_num) hy 20
  have hy1 : (y + 1) ^ 4 ≤ (42 / 41) ^ 4 * y ^ 4 := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (by linarith) (by linarith) 4
  have hf : ((Nat.factorial 24 : ℕ) : ℝ) = 620448401733239439360000 := by norm_num [Nat.factorial]
  rw [hf, show y ^ 24 = y ^ 20 * y ^ 4 by ring] at h24
  have hm : (41 : ℝ) ^ 20 * y ^ 4 ≤ y ^ 20 * y ^ 4 := mul_le_mul_of_nonneg_right h20 (by positivity)
  have hw : (41 : ℝ) ^ 20 * y ^ 4 / 620448401733239439360000 ≤ exp y := by
    calc (41 : ℝ) ^ 20 * y ^ 4 / 620448401733239439360000 ≤ y ^ 20 * y ^ 4 / 620448401733239439360000 :=
          div_le_div_of_nonneg_right hm (by norm_num)
      _ ≤ exp y := h24
  nlinarith

/-- **`K < 3.6·10⁷ L⁴ + 22`** on a two-run cycle, `L = max(41, ⌈log K⌉)`. -/
theorem tworun_K_lt (h : TwoRun n k₁ l₁ k₂ l₂) :
    ((k₁ + l₁ + k₂ + l₂ : ℕ) : ℝ) <
      36000000 * (twoLogL (k₁ + l₁ + k₂ + l₂) (k₁ + k₂) : ℝ) ^ 4 + 22 := by
  set K := k₁ + l₁ + k₂ + l₂ with hKdef
  set m := k₁ + k₂ with hmdef
  set X := 3000000 * (twoLogL K m : ℝ) ^ 4 with hXdef
  obtain ⟨hpos, -⟩ := tworun_logForm_lt h
  obtain ⟨s, hs0, hsΛ, hsm⟩ := tworun_small_start h
  have hfl := twoLog_lower K m (by have := h.run₁; omega) (by have := h.run₁; omega)
  rw [← logForm_eq_twoLog, abs_of_pos hpos] at hfl
  -- `s < 3 e^X`
  have hsR : (0 : ℝ) < s := by exact_mod_cast hs0
  have h1 : exp (-X) < 3 / s := lt_of_le_of_lt hfl hsΛ
  rw [lt_div_iff₀ hsR] at h1
  have hX0 : 0 ≤ X := by positivity
  have hsX : (s : ℝ) < 3 * exp X := by
    have he : exp (-X) * exp X = 1 := by rw [← exp_add]; simp
    calc (s : ℝ) = exp (-X) * s * exp X := by rw [mul_comm (exp (-X)), mul_assoc, he, mul_one]
      _ < 3 * exp X := mul_lt_mul_of_pos_right h1 (exp_pos X)
  have hs1 : (s : ℝ) + 1 < 4 * exp X := by have := one_le_exp hX0; linarith
  -- `2^K ≤ 8 (s + 1)^6`
  have hK2 := tworun_K_le h
  have h2K : 2 ^ K ≤ 8 * (s + 1) ^ 6 := by
    calc 2 ^ K ≤ 2 ^ (2 * m + 1) := Nat.pow_le_pow_right (by norm_num) hK2
      _ = 2 * (2 ^ m) ^ 2 := by rw [show 2 * m + 1 = m * 2 + 1 by ring, pow_succ, pow_mul]; ring
      _ ≤ 2 * (2 * (s + 1) ^ 3) ^ 2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hsm 2)
      _ = 8 * (s + 1) ^ 6 := by ring
  have h2KR : (2 : ℝ) ^ K ≤ 8 * ((s : ℝ) + 1) ^ 6 := by exact_mod_cast h2K
  have h6 : ((s : ℝ) + 1) ^ 6 < (4 * exp X) ^ 6 := pow_lt_pow_left₀ hs1 (by positivity) (by norm_num)
  have h46 : (4 * exp X) ^ 6 = 4096 * exp (6 * X) := by
    rw [mul_pow, ← exp_nat_mul]; norm_num
  -- `e^{K/2} ≤ 2^K`
  have he2 : exp (1 / 2 : ℝ) ≤ 2 := by
    have h1 : exp (1 / 2 : ℝ) ^ 2 = exp 1 := by rw [← exp_nat_mul]; norm_num
    have h2 : exp (1 : ℝ) < 4 := by have := Real.exp_one_lt_d9; linarith
    nlinarith [exp_pos (1 / 2 : ℝ)]
  have hk2 : exp ((K : ℝ) / 2) ≤ 2 ^ K := by
    rw [show (K : ℝ) / 2 = K * (1 / 2) by ring, exp_nat_mul]
    exact pow_le_pow_left₀ (exp_pos _).le he2 K
  have hlog : Real.log 32768 < 11 := by
    have : Real.log 32768 = 15 * Real.log 2 := by
      rw [show (32768 : ℝ) = 2 ^ 15 by norm_num, Real.log_pow]; norm_num
    rw [this]
    have := Real.log_two_lt_d9
    linarith
  have hlt : exp ((K : ℝ) / 2) < exp (6 * X + 11) := by
    have hA : exp ((K : ℝ) / 2) < 32768 * exp (6 * X) := by nlinarith [exp_pos (6 * X)]
    have hB : 32768 * exp (6 * X) < exp (6 * X + 11) := by
      rw [exp_add]
      have : (32768 : ℝ) < exp 11 := by
        rw [← exp_log (by norm_num : (0 : ℝ) < 32768)]
        exact exp_lt_exp.2 hlog
      nlinarith [exp_pos (6 * X)]
    linarith
  have := exp_lt_exp.1 hlt
  rw [hXdef] at this
  push_cast
  linarith

/-- **Every cycle with two runs of odd steps has at most `1.1·10¹⁴` steps.** -/
theorem tworun_bound (h : TwoRun n k₁ l₁ k₂ l₂) : k₁ + l₁ + k₂ + l₂ ≤ 11 * 10 ^ 13 := by
  have hk := tworun_K_lt h
  set K := k₁ + l₁ + k₂ + l₂ with hKdef
  set m := k₁ + k₂ with hmdef
  set L := twoLogL K m with hLdef
  have hmK : m ≤ K := by omega
  have hmax : max K m = K := max_eq_left hmK
  have hL : L = max 41 ⌈log ((K : ℕ) : ℝ)⌉₊ := by rw [hLdef, twoLogL, hmax]
  by_cases hc : ⌈log ((K : ℕ) : ℝ)⌉₊ ≤ 41
  · have : L = 41 := by rw [hL]; exact max_eq_left hc
    rw [this] at hk
    have h11 : (K : ℝ) < 11 * 10 ^ 13 + 1 := by norm_num at hk ⊢; linarith
    have hk' : K < 11 * 10 ^ 13 + 1 := by exact_mod_cast h11
    omega
  · exfalso
    push_neg at hc
    set y := log ((K : ℕ) : ℝ) with hydef
    have hy : (41 : ℝ) < y := Nat.lt_ceil.1 hc
    have hLy : L = ⌈y⌉₊ := by rw [hL]; exact max_eq_right hc.le
    have hL1 : (L : ℝ) < y + 1 := by rw [hLy]; exact Nat.ceil_lt_add_one (by linarith)
    have hL0 : (0 : ℝ) ≤ L := Nat.cast_nonneg _
    have hK0 : (0 : ℝ) < ((K : ℕ) : ℝ) := by have := h.run₁; positivity
    have hexp : exp y = ((K : ℕ) : ℝ) := by rw [hydef, exp_log hK0]
    have hL4 : (L : ℝ) ^ 4 ≤ (y + 1) ^ 4 := pow_le_pow_left₀ hL0 hL1.le 4
    have := poly_lt_exp_big hy.le
    nlinarith

/-- `1 → 2 → 1 → 2 → 1` is a two-run cycle, `k₁ = l₁ = k₂ = l₂ = 1`. -/
theorem tworun_one : TwoRun 1 1 1 1 1 :=
  ⟨by norm_num, by norm_num, by norm_num, by decide, by decide, by decide, by decide, by decide⟩

end RH.Collatz
