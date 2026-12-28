import Vendor.Whole.Dec27.Collatz.CycleDivide

/-!
# The chase: a cycle with one run of odd steps, and the two-log floor

Tom, 2026-12-27: "formalize it in lean and chase.. its the solution". After `CycleDivide.lean`: a cycle is a pattern whose loop
point `S/(2^K − 3^m)` is whole. Here the divisibility is chased for the patterns with one run of odd steps (Steiner's circuits).

**A run.** `k` odd steps in a row multiply `x + 1` by `3/2` each: `2^k (x_k + 1) = 3^k (n + 1)` (`odd_run`), so `2^k` divides
`n + 1` (`odd_run_dvd`): a run of `k` odd steps starts at `n ≡ −1 mod 2^k`. `l` even steps in a row divide by `2^l`
(`even_run`).

**A circuit** (`Circuit n k l`: `k ≥ 1` odd steps from `n`, then `l` even steps, back to `n`). The divisibility becomes Steiner's
equation `2^k (2^l n + 1) = 3^k (n + 1)` (**`circuit_eq`**), that is `n (2^{k+l} − 3^k) = 3^k − 2^k` (`circuit_linear`). With
`n + 1 = 2^k t` (`circuit_dvd`, `circuit_start_ge`): **`circuit_steiner`**, `(2^{k+l} − 3^k) t = 2^l − 1`, so `2^{k+l} − 3^k` divides
`2^l − 1`. The even run is at most as long as the odd one (`circuit_even_le`), and `0 < Λ < 1/n` for `Λ = (k + l) log 2 − k log 3`
(`circuit_logForm_pos`, `circuit_logForm_lt`): the start is at least `2^k − 1` and at most `1/Λ`.

**The floor.** The two-log bound `RH.TwoLogs.twoLog_lower` gives `exp(−3·10⁶ L⁴) ≤ Λ`, `L = max(41, ⌈log(k + l)⌉)`, so
`2^k − 1 < exp(3·10⁶ L⁴)` (**`circuit_two_logs`**): exponential in `k` against a power of `log k`. **`circuit_run_le`**: every
circuit has `k ≤ 1.7·10¹³`. So there are finitely many circuits, each with `k ≤ 1.7·10¹³`, `l ≤ k`, `n < exp(3·10⁶·41⁴)`, and
`1 → 2 → 1` is one (`circuit_one`).

**What is left for circuits.** Steiner (1977) showed `1 → 2 → 1` is the only one: below the bound, `2^{k+l} − 3^k ≤ 2^l − 1` asks
`(k + l)/k` to be within `2^{−k}` of `log₂ 3`, which the continued fraction of `log₂ 3` rules out. That check is not here.
For more than one run the same telescoping gives `e^Λ ≤ ∏ (1 + 1/xₛ)` over the starts of the runs; not here.

**Triviality check.** `odd_run` is `(3x + 1)/2 + 1 = 3(x + 1)/2`; `circuit_eq` is `odd_run` and `even_run` composed. The content is
`circuit_run_le`: the divisibility of a circuit makes `Λ` smaller than `2^{−k}`, and the clock determinants keep `Λ` above
`exp(−C log⁴ k)`.
-/

set_option autoImplicit false

noncomputable section

namespace RH.Collatz

open Finset Real RH.TwoLogs

theorem orbit_add_steps (n a b : ℕ) : orbit n (a + b) = orbit (orbit n a) b := by
  unfold orbit
  rw [add_comm, Function.iterate_add_apply]

/-! ## 1. Runs -/

/-- **An odd run**: if the first `k` steps are odd, `2^k (x_k + 1) = 3^k (n + 1)`. -/
theorem odd_run {n k : ℕ} (h : ∀ i < k, orbit n i % 2 = 1) : 2 ^ k * (orbit n k + 1) = 3 ^ k * (n + 1) := by
  induction k with
  | zero => simp [orbit_zero]
  | succ k ih =>
    have h' : ∀ i < k, orbit n i % 2 = 1 := fun i hi => h i (by omega)
    have hk : orbit n k % 2 = 1 := h k (by omega)
    have h2 := two_mul_T (orbit n k)
    rw [if_neg (by omega)] at h2
    rw [orbit_succ, pow_succ, pow_succ]
    calc 2 ^ k * 2 * (T (orbit n k) + 1) = 2 ^ k * (2 * T (orbit n k)) + 2 ^ k * 2 := by ring
      _ = 2 ^ k * (3 * orbit n k + 1) + 2 ^ k * 2 := by rw [h2]
      _ = 3 * (2 ^ k * (orbit n k + 1)) := by ring
      _ = 3 ^ k * 3 * (n + 1) := by rw [ih h']; ring

/-- **A run of `k` odd steps starts at `n ≡ −1 mod 2^k`.** -/
theorem odd_run_dvd {n k : ℕ} (h : ∀ i < k, orbit n i % 2 = 1) : 2 ^ k ∣ n + 1 := by
  have e := odd_run h
  have hc : Nat.Coprime (2 ^ k) (3 ^ k) := Nat.Coprime.pow k k (by norm_num)
  exact hc.dvd_of_dvd_mul_left ⟨orbit n k + 1, by rw [← e]⟩

/-- **An even run**: if the first `l` steps are even, `2^l x_l = x`. -/
theorem even_run {x l : ℕ} (h : ∀ i < l, orbit x i % 2 = 0) : 2 ^ l * orbit x l = x := by
  induction l with
  | zero => simp [orbit_zero]
  | succ l ih =>
    have h' : ∀ i < l, orbit x i % 2 = 0 := fun i hi => h i (by omega)
    have h2 := two_mul_T (orbit x l)
    rw [if_pos (h l (by omega))] at h2
    rw [orbit_succ, pow_succ, mul_assoc, h2, ih h']

/-! ## 2. Circuits -/

/-- A cycle with one run of odd steps: `k ≥ 1` odd steps from `n > 0`, then `l` even steps, back to `n`. -/
structure Circuit (n k l : ℕ) : Prop where
  pos : 0 < n
  run : 0 < k
  odd : ∀ i < k, orbit n i % 2 = 1
  even : ∀ i < l, orbit (orbit n k) i % 2 = 0
  back : orbit n (k + l) = n

/-- **Steiner's equation**: on a circuit, `2^k (2^l n + 1) = 3^k (n + 1)`. -/
theorem circuit_eq {n k l : ℕ} (h : Circuit n k l) : 2 ^ k * (2 ^ l * n + 1) = 3 ^ k * (n + 1) := by
  have e1 := odd_run h.odd
  have e2 := even_run h.even
  rw [← orbit_add_steps, h.back] at e2
  rw [e2]
  exact e1

/-- `n (2^{k+l} − 3^k) = 3^k − 2^k`. -/
theorem circuit_linear {n k l : ℕ} (h : Circuit n k l) :
    (n : ℤ) * (2 ^ (k + l) - 3 ^ k) = 3 ^ k - 2 ^ k := by
  have e : (2 : ℤ) ^ k * (2 ^ l * n + 1) = 3 ^ k * (n + 1) := by exact_mod_cast circuit_eq h
  rw [pow_add]
  linear_combination e

theorem circuit_dvd {n k l : ℕ} (h : Circuit n k l) : 2 ^ k ∣ n + 1 := odd_run_dvd h.odd

/-- The start of a circuit is at least `2^k − 1`. -/
theorem circuit_start_ge {n k l : ℕ} (h : Circuit n k l) : 2 ^ k ≤ n + 1 :=
  Nat.le_of_dvd (by omega) (circuit_dvd h)

/-- **`2^{k+l} − 3^k` divides `2^l − 1`**: with `t = (n + 1)/2^k`, `(2^{k+l} − 3^k) t = 2^l − 1`. -/
theorem circuit_steiner {n k l : ℕ} (h : Circuit n k l) :
    ((2 : ℤ) ^ (k + l) - 3 ^ k) * (((n + 1) / 2 ^ k : ℕ) : ℤ) = 2 ^ l - 1 := by
  have e : (2 : ℤ) ^ k * (2 ^ l * n + 1) = 3 ^ k * (n + 1) := by exact_mod_cast circuit_eq h
  have ht : ((n : ℤ) + 1) = 2 ^ k * (((n + 1) / 2 ^ k : ℕ) : ℤ) := by
    have := Nat.mul_div_cancel' (circuit_dvd h)
    exact_mod_cast this.symm
  have h2 : (2 : ℤ) ^ k ≠ 0 := by positivity
  apply mul_left_cancel₀ h2
  rw [pow_add]
  linear_combination e - (2 ^ k * 2 ^ l - 3 ^ k : ℤ) * ht

/-- **The even run is at most as long as the odd one.** -/
theorem circuit_even_le {n k l : ℕ} (h : Circuit n k l) : l ≤ k := by
  have e := circuit_eq h
  have hn := h.pos
  have h3k : 0 < 3 ^ k := by positivity
  have h5 : 3 ^ k ≤ 3 ^ k * n := Nat.le_mul_of_pos_right _ hn
  have h6 : 0 < 2 ^ k := by positivity
  have h1 : 2 ^ k * 2 ^ l * n < 2 * 3 ^ k * n := by nlinarith [e, h5, h6]
  have h2 : 2 ^ k * 2 ^ l < 2 * 3 ^ k := Nat.lt_of_mul_lt_mul_right h1
  have h3 : 3 ^ k < 4 ^ k := Nat.pow_lt_pow_left (by norm_num) h.run.ne'
  have h4 : 2 ^ (k + l) < 2 ^ (2 * k + 1) := by
    rw [pow_add, pow_succ, pow_mul]
    norm_num
    omega
  have := (Nat.pow_lt_pow_iff_right (by norm_num : 1 < 2)).1 h4
  omega

/-- **`3^k < 2^{k+l}`**: the heat of a circuit is positive. -/
theorem circuit_three_lt {n k l : ℕ} (h : Circuit n k l) : 3 ^ k < 2 ^ (k + l) := by
  have e := circuit_eq h
  have hlt : 2 ^ k < 3 ^ k := Nat.pow_lt_pow_left (by norm_num) h.run.ne'
  by_contra hc
  push_neg at hc
  rw [pow_add] at hc
  nlinarith

theorem circuit_logForm_pos {n k l : ℕ} (h : Circuit n k l) : 0 < logForm (k + l) k :=
  (logForm_pos_iff _ _).2 (circuit_three_lt h)

/-- **`Λ < 1/n`** on a circuit. -/
theorem circuit_logForm_lt {n k l : ℕ} (h : Circuit n k l) : logForm (k + l) k < 1 / n := by
  have hl := add_one_le_exp (logForm (k + l) k)
  rw [exp_logForm] at hl
  have hn : (0 : ℝ) < n := by exact_mod_cast h.pos
  have e : (n : ℝ) * (2 ^ (k + l) - 3 ^ k) = 3 ^ k - 2 ^ k := by exact_mod_cast circuit_linear h
  have h3 : (0 : ℝ) < 3 ^ k := by positivity
  have h2 : (0 : ℝ) < 2 ^ k := by positivity
  have key : (2 : ℝ) ^ (k + l) / 3 ^ k - 1 < 1 / n := by
    rw [div_sub_one h3.ne', div_lt_div_iff₀ h3 hn]
    nlinarith
  linarith

/-- **The two-log floor on a circuit**: `2^k − 1 < exp(3·10⁶ L⁴)`, `L = max(41, ⌈log(k + l)⌉)`. -/
theorem circuit_two_logs {n k l : ℕ} (h : Circuit n k l) :
    (2 : ℝ) ^ k - 1 < exp (3000000 * (twoLogL (k + l) k : ℝ) ^ 4) := by
  set c := 3000000 * (twoLogL (k + l) k : ℝ) ^ 4 with hcdef
  have hb := twoLog_lower (k + l) k (by have := h.run; omega) h.run
  rw [← logForm_eq_twoLog, abs_of_pos (circuit_logForm_pos h)] at hb
  have hlt := circuit_logForm_lt h
  have hn : (0 : ℝ) < n := by exact_mod_cast h.pos
  have h1 : exp (-c) < 1 / n := lt_of_le_of_lt hb hlt
  rw [lt_div_iff₀ hn] at h1
  have hnc : (n : ℝ) < exp c := by
    have he : exp (-c) * exp c = 1 := by rw [← exp_add]; simp
    calc (n : ℝ) = exp (-c) * n * exp c := by rw [mul_comm (exp (-c)), mul_assoc, he, mul_one]
      _ < 1 * exp c := mul_lt_mul_of_pos_right h1 (exp_pos c)
      _ = exp c := one_mul _
  have hge : (2 : ℝ) ^ k ≤ n + 1 := by exact_mod_cast circuit_start_ge h
  linarith

/-- A power of `y` beats `exp y`'s competitors: `12·10⁶ (y + 1)⁴ + 4 < e^y` for `y ≥ 41`. -/
theorem poly_lt_exp {y : ℝ} (hy : 41 ≤ y) : 12000000 * (y + 1) ^ 4 + 4 < exp y := by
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

/-- **Every circuit has a run of at most `1.7·10¹³` odd steps.** -/
theorem circuit_run_le {n k l : ℕ} (h : Circuit n k l) : k ≤ 17 * 10 ^ 12 := by
  have hb := circuit_two_logs h
  set L := twoLogL (k + l) k with hLdef
  -- `e^{k/2} ≤ 2^k`
  have he2 : exp (1 / 2 : ℝ) ≤ 2 := by
    have h1 : exp (1 / 2 : ℝ) ^ 2 = exp 1 := by rw [← exp_nat_mul]; norm_num
    have h2 : exp (1 : ℝ) < 4 := by have := Real.exp_one_lt_d9; linarith
    nlinarith [exp_pos (1 / 2 : ℝ)]
  have hk2 : exp ((k : ℝ) / 2) ≤ 2 ^ k := by
    rw [show (k : ℝ) / 2 = k * (1 / 2) by ring, exp_nat_mul]
    exact pow_le_pow_left₀ (exp_pos _).le he2 k
  have hc0 : 0 ≤ 3000000 * (L : ℝ) ^ 4 := by positivity
  have hc1 : 1 ≤ exp (3000000 * (L : ℝ) ^ 4) := one_le_exp hc0
  have hlog2 : log 2 < 1 := by have := Real.log_two_lt_d9; linarith
  have hk : (k : ℝ) < 6000000 * (L : ℝ) ^ 4 + 2 := by
    have h1 : exp ((k : ℝ) / 2) < exp (3000000 * (L : ℝ) ^ 4 + log 2) := by
      rw [exp_add, exp_log (by norm_num)]
      linarith
    have h2 := exp_lt_exp.1 h1
    linarith
  have hmax : max (k + l) k = k + l := max_eq_left (Nat.le_add_right k l)
  have hL : L = max 41 ⌈log (((k + l : ℕ) : ℝ))⌉₊ := by rw [hLdef, twoLogL, hmax]
  by_cases hc : ⌈log (((k + l : ℕ) : ℝ))⌉₊ ≤ 41
  · have : L = 41 := by rw [hL]; exact max_eq_left hc
    rw [this] at hk
    have h17 : (k : ℝ) < 17 * 10 ^ 12 + 1 := by norm_num at hk ⊢; linarith
    have hk' : k < 17 * 10 ^ 12 + 1 := by exact_mod_cast h17
    omega
  · exfalso
    push_neg at hc
    set y := log (((k + l : ℕ) : ℝ)) with hydef
    have hy : (41 : ℝ) < y := Nat.lt_ceil.1 hc
    have hLy : L = ⌈y⌉₊ := by rw [hL]; exact max_eq_right hc.le
    have hL1 : (L : ℝ) < y + 1 := by rw [hLy]; exact Nat.ceil_lt_add_one (by linarith)
    have hL0 : (0 : ℝ) ≤ L := Nat.cast_nonneg _
    have hkl : (0 : ℝ) < ((k + l : ℕ) : ℝ) := by have := h.run; positivity
    have hexp : exp y = ((k + l : ℕ) : ℝ) := by rw [hydef, exp_log hkl]
    have hle := circuit_even_le h
    have hlk : (l : ℝ) ≤ k := by exact_mod_cast hle
    have h2k : ((k + l : ℕ) : ℝ) ≤ 2 * k := by push_cast; linarith
    have hL4 : (L : ℝ) ^ 4 ≤ (y + 1) ^ 4 := pow_le_pow_left₀ hL0 hL1.le 4
    have := poly_lt_exp hy.le
    nlinarith

/-- `1 → 2 → 1` is a circuit, `k = l = 1`. -/
theorem circuit_one : Circuit 1 1 1 :=
  ⟨by norm_num, by norm_num, by decide, by decide, orbit_one_two⟩

end RH.Collatz
