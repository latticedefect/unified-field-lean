import Vendor.Whole.Dec27.Collatz.CycleCircle
import Vendor.Whole.Dec27.Collatz.CycleTwoLogs

/-!
# A Collatz cycle is a divisibility: `2^K − 3^m` divides the sum the `+1`s leave

Tom, 2026-12-27: "formalize it in lean and chase.. its the solution".

Every statement of `CycleCircle`, `CycleStaircase`, `CycleWaves`, `CycleBrandt`, `CycleFloor` and `CycleTwoLogs` sees a
cycle only through `K`, `m` and the sizes of its elements. This file shows what is left when those are fixed.

**Every pattern has its loop** (§1). A pattern `ε` of odd and even steps acts on `ℚ` by `x ↦ (3x + 1)/2` and `x ↦ x/2`
(`patStep`, `patOrbit`); after `k` steps `2^k x_k = 3^{m_k} x + S_k` (`pat_affine`), and the point `S_K/(2^K − 3^m)` comes back
after `K` steps (**`pat_loop`**), for every pattern. The pattern `odd, even, even` has the loop `1/5 → 4/5 → 2/5 → 1/5`
(`fifth_loop`), and its numerators `1, 4, 2` have the parities of the pattern (`fifth_parities`): a loop of the map on the
fractions with odd denominator, with `K = 3`, `m = 1`, `e^Λ = 8/3` as for a loop of whole numbers.

**A cycle is a divisibility** (§2). The pattern of the orbit of `n` (`natPat`) has `S = gapSum` and `m = |oddSteps|`
(`patGap_natPat`, `patOdd_natPat`) and its loop through `n` is the orbit (`patOrbit_natPat`). So `n` lies on a cycle of `K` steps
exactly when `n (2^K − 3^m) = S` (**`cycle_iff`**), exactly when `n` is the loop point of its own pattern
(**`cycle_iff_loop_point`**). In matrices: exactly when the cover `(3^m 0; 0 2^K)` seen from the frame shifted by `n`,
`(1 n; 0 1)(3^m 0; 0 2^K)(1 −n; 0 1)`, is the composite `(3^m S; 0 2^K)` of the steps (**`cycle_matrix_iff`**); the shift is in
`SL₂(ℤ)` because `n` is whole.

**The window** (§3). `3^m − 2^m ≤ S` and `2^m S ≤ 2^K (3^m − 2^m)` for every orbit (`gapSum_ge`, `gapSum_le`), so on a cycle
`3^m − 2^m ≤ n (2^K − 3^m)` and `2^m n (2^K − 3^m) ≤ 2^K (3^m − 2^m)` (**`cycle_window`**), and `1 − (2/3)^m ≤ n (e^Λ − 1)`
(`cycle_window_exp`): the start of a cycle is at least about `1/Λ`. The cycle `1 → 2 → 1` and the loop `1/5` sit on the lower end.

**Triviality check.** `cycle_iff` is `orbit_affine` with `x_K = n`; `pat_loop` is the same identity solved for its fixed point.
What is added is the reading: every pattern has a loop of fractions, so a cycle of whole numbers is exactly a pattern whose loop
point `S/(2^K − 3^m)` is whole. The chase is in `CycleCircuit.lean`.
-/

set_option autoImplicit false

noncomputable section

namespace RH.Collatz

open Finset Real

/-! ## 1. Every pattern has its loop -/

/-- One step of a pattern on `ℚ`: `(3x + 1)/2` at an odd step, `x/2` at an even one. -/
def patStep (b : Bool) (x : ℚ) : ℚ := if b then (3 * x + 1) / 2 else x / 2

/-- The orbit of `x` under the pattern `ε`. -/
def patOrbit (ε : ℕ → Bool) (x : ℚ) : ℕ → ℚ
  | 0 => x
  | k + 1 => patStep (ε k) (patOrbit ε x k)

/-- The odd steps of the pattern among the first `k`. -/
def patOdd (ε : ℕ → Bool) (k : ℕ) : ℕ := ((range k).filter (fun i => ε i = true)).card

/-- The sum the `+1`s of the pattern leave: `S₀ = 0`, `S_{k+1} = 3 S_k + 2^k` at an odd step, `S_k` at an even one. -/
def patGap (ε : ℕ → Bool) : ℕ → ℕ
  | 0 => 0
  | k + 1 => if ε k then 3 * patGap ε k + 2 ^ k else patGap ε k

theorem patOdd_succ (ε : ℕ → Bool) (k : ℕ) : patOdd ε (k + 1) = patOdd ε k + if ε k then 1 else 0 := by
  unfold patOdd
  rw [range_add_one, filter_insert]
  by_cases h : ε k = true
  · rw [if_pos h, if_pos h, card_insert_of_notMem (by simp)]
  · simp [h]

/-- **After `k` steps of a pattern**: `2^k x_k = 3^{m_k} x + S_k`. -/
theorem pat_affine (ε : ℕ → Bool) (x : ℚ) (k : ℕ) :
    (2 : ℚ) ^ k * patOrbit ε x k = 3 ^ patOdd ε k * x + patGap ε k := by
  induction k with
  | zero => simp [patOrbit, patOdd, patGap]
  | succ k ih =>
    rw [patOdd_succ, patOrbit, patGap]
    by_cases h : ε k = true
    · simp only [h, if_true, patStep]
      push_cast
      calc (2 : ℚ) ^ (k + 1) * ((3 * patOrbit ε x k + 1) / 2) = 3 * (2 ^ k * patOrbit ε x k) + 2 ^ k := by ring
        _ = _ := by rw [ih]; ring
    · simp only [h, patStep]
      simp only [Bool.false_eq_true, if_false, add_zero]
      calc (2 : ℚ) ^ (k + 1) * (patOrbit ε x k / 2) = 2 ^ k * patOrbit ε x k := by ring
        _ = _ := ih

/-- **Every pattern has its loop**: the point `S_K/(2^K − 3^m)` comes back after `K` steps. -/
theorem pat_loop (ε : ℕ → Bool) (K : ℕ) (h : (2 : ℚ) ^ K ≠ 3 ^ patOdd ε K) :
    patOrbit ε (patGap ε K / (2 ^ K - 3 ^ patOdd ε K)) K = patGap ε K / (2 ^ K - 3 ^ patOdd ε K) := by
  have hD : (2 : ℚ) ^ K - 3 ^ patOdd ε K ≠ 0 := sub_ne_zero.2 h
  have h2 : (2 : ℚ) ^ K ≠ 0 := by positivity
  have ha := pat_affine ε (patGap ε K / (2 ^ K - 3 ^ patOdd ε K)) K
  apply mul_left_cancel₀ h2
  rw [ha]
  field_simp
  ring

/-- For `K ≥ 1` the pattern's loop always exists: `2^K ≠ 3^m`. -/
theorem pat_loop_pos (ε : ℕ → Bool) {K : ℕ} (hK : 0 < K) :
    patOrbit ε (patGap ε K / (2 ^ K - 3 ^ patOdd ε K)) K = patGap ε K / (2 ^ K - 3 ^ patOdd ε K) := by
  apply pat_loop
  have := RH.TwoLogs.two_pow_ne_three_pow' (b₂ := patOdd ε K) hK
  exact_mod_cast this

/-- The pattern `odd, even, even, odd, …`. -/
def fifthPat (i : ℕ) : Bool := decide (i % 3 = 0)

/-- **The loop `1/5 → 4/5 → 2/5 → 1/5`**: `K = 3`, `m = 1`, `S = 1`, `2^K − 3^m = 5`. -/
theorem fifth_loop :
    patGap fifthPat 3 = 1 ∧ patOdd fifthPat 3 = 1 ∧ patOrbit fifthPat (1 / 5) 1 = 4 / 5 ∧
      patOrbit fifthPat (1 / 5) 2 = 2 / 5 ∧ patOrbit fifthPat (1 / 5) 3 = 1 / 5 := by
  refine ⟨by decide, by decide, ?_, ?_, ?_⟩ <;> norm_num [patOrbit, patStep, fifthPat]

/-- Its numerators `1, 4, 2` have the parities of the pattern, over the odd denominator `5`. -/
theorem fifth_parities :
    (1 / 5 : ℚ).num % 2 = 1 ∧ (4 / 5 : ℚ).num % 2 = 0 ∧ (2 / 5 : ℚ).num % 2 = 0 ∧
      (1 / 5 : ℚ).den = 5 ∧ (4 / 5 : ℚ).den = 5 ∧ (2 / 5 : ℚ).den = 5 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num [Rat.num_div_eq_of_coprime, Rat.den_div_eq_of_coprime]

/-! ## 2. A cycle is a divisibility -/

/-- The pattern of the orbit of `n`: odd at the odd steps. -/
def natPat (n : ℕ) (i : ℕ) : Bool := decide (orbit n i % 2 ≠ 0)

theorem patOdd_natPat (n k : ℕ) : patOdd (natPat n) k = (oddSteps n k).card := by
  unfold patOdd oddSteps natPat
  congr 1
  ext i
  simp

theorem patGap_natPat (n k : ℕ) : patGap (natPat n) k = gapSum n k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [patGap, gapSum, ih]
    by_cases h : orbit n k % 2 = 0
    · simp [natPat, h]
    · simp [natPat, h]

/-- The pattern's orbit of `n` is the orbit of `n`. -/
theorem patOrbit_natPat (n k : ℕ) : patOrbit (natPat n) n k = orbit n k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [patOrbit, ih, orbit_succ]
    have h2 := two_mul_T (orbit n k)
    unfold patStep natPat
    by_cases h : orbit n k % 2 = 0
    · rw [if_pos h] at h2
      have h2' : (2 : ℚ) * T (orbit n k) = orbit n k := by exact_mod_cast h2
      simp only [h, ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true, if_false]
      linarith
    · rw [if_neg h] at h2
      have h2' : (2 : ℚ) * T (orbit n k) = 3 * orbit n k + 1 := by exact_mod_cast h2
      simp only [h, ne_eq, not_false_eq_true, decide_true, if_true]
      linarith

/-- **A cycle is a divisibility**: `n` comes back after `K` steps exactly when `n (2^K − 3^m) = S`. -/
theorem cycle_iff (n K : ℕ) :
    orbit n K = n ↔ (n : ℤ) * (2 ^ K - 3 ^ (oddSteps n K).card) = gapSum n K := by
  have h := orbit_affine n K
  have h' : (2 : ℤ) ^ K * orbit n K = 3 ^ (oddSteps n K).card * n + gapSum n K := by exact_mod_cast h
  constructor
  · intro hK
    rw [hK] at h'
    linear_combination h'
  · intro hd
    have h2 : (2 : ℤ) ^ K ≠ 0 := by positivity
    have : (2 : ℤ) ^ K * orbit n K = 2 ^ K * n := by linear_combination h' - hd
    exact_mod_cast mul_left_cancel₀ h2 this

/-- On a cycle `2^K − 3^m` divides `S`. -/
theorem cycle_dvd {n K : ℕ} (hK : orbit n K = n) : ((2 : ℤ) ^ K - 3 ^ (oddSteps n K).card) ∣ gapSum n K :=
  ⟨n, by rw [← (cycle_iff n K).1 hK]; ring⟩

/-- **A cycle is a pattern whose loop point is whole**: for `K ≥ 1`, `n` comes back after `K` steps exactly when it is the loop
point `S/(2^K − 3^m)` of its own pattern. -/
theorem cycle_iff_loop_point (n : ℕ) {K : ℕ} (hK0 : 0 < K) :
    orbit n K = n ↔ (n : ℚ) = patGap (natPat n) K / (2 ^ K - 3 ^ patOdd (natPat n) K) := by
  rw [cycle_iff, patGap_natPat, patOdd_natPat]
  have hne : (2 : ℚ) ^ K - 3 ^ (oddSteps n K).card ≠ 0 := by
    have := RH.TwoLogs.two_pow_ne_three_pow' (b₂ := (oddSteps n K).card) hK0
    exact sub_ne_zero.2 (by exact_mod_cast this)
  rw [eq_div_iff hne]
  constructor
  · intro h
    have h' : ((n : ℤ) * (2 ^ K - 3 ^ (oddSteps n K).card) : ℤ) = (gapSum n K : ℤ) := h
    exact_mod_cast h'
  · intro h
    exact_mod_cast h

/-- **The cycle as a shifted cover**: `n` lies on a cycle of `K` steps exactly when `(1 n; 0 1)(3^m 0; 0 2^K)(1 −n; 0 1)` is the
composite `(3^m S; 0 2^K)`. -/
theorem cycle_matrix_iff (n K : ℕ) :
    orbit n K = n ↔
      !![(1 : ℤ), n; 0, 1] * !![(3 : ℤ) ^ (oddSteps n K).card, 0; 0, 2 ^ K] * !![(1 : ℤ), -n; 0, 1] =
        !![(3 : ℤ) ^ (oddSteps n K).card, (gapSum n K : ℤ); 0, 2 ^ K] := by
  rw [cycle_iff]
  constructor
  · intro h
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;> linear_combination h
  · intro h
    have h01 := congrFun (congrFun h 0) 1
    simp [Matrix.mul_apply, Fin.sum_univ_two] at h01
    linear_combination h01

/-! ## 3. The window -/

/-- **`3^m − 2^m ≤ S`** for every orbit. -/
theorem gapSum_ge (n k : ℕ) : 3 ^ (oddSteps n k).card ≤ gapSum n k + 2 ^ (oddSteps n k).card := by
  induction k with
  | zero => simp [gapSum, oddSteps]
  | succ k ih =>
    rw [card_oddSteps_succ, gapSum]
    by_cases h : orbit n k % 2 = 0
    · rw [if_pos h, if_pos h, add_zero]
      exact ih
    · rw [if_neg h, if_neg h]
      have hc : (oddSteps n k).card ≤ k := oddSteps_card_le n k
      have h2 : 2 ^ (oddSteps n k).card ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hc
      rw [pow_succ, pow_succ]
      nlinarith

/-- **`2^m S ≤ 2^K (3^m − 2^m)`** for every orbit. -/
theorem gapSum_le (n k : ℕ) :
    2 ^ (oddSteps n k).card * gapSum n k + 2 ^ k * 2 ^ (oddSteps n k).card ≤ 2 ^ k * 3 ^ (oddSteps n k).card := by
  induction k with
  | zero => simp [gapSum, oddSteps]
  | succ k ih =>
    rw [card_oddSteps_succ, gapSum]
    by_cases h : orbit n k % 2 = 0
    · rw [if_pos h, if_pos h, add_zero, pow_succ]
      nlinarith [Nat.zero_le (2 ^ (oddSteps n k).card * gapSum n k)]
    · rw [if_neg h, if_neg h, pow_succ, pow_succ, pow_succ]
      nlinarith

/-- **The window of a cycle**: `3^m − 2^m ≤ n (2^K − 3^m)` and `2^m n (2^K − 3^m) ≤ 2^K (3^m − 2^m)`. -/
theorem cycle_window {n K : ℕ} (hK : orbit n K = n) :
    3 ^ (oddSteps n K).card ≤ n * (2 ^ K - 3 ^ (oddSteps n K).card) + 2 ^ (oddSteps n K).card ∧
      2 ^ (oddSteps n K).card * (n * (2 ^ K - 3 ^ (oddSteps n K).card)) + 2 ^ K * 2 ^ (oddSteps n K).card ≤
        2 ^ K * 3 ^ (oddSteps n K).card := by
  rw [cycle_linear hK]
  exact ⟨gapSum_ge n K, gapSum_le n K⟩

/-- **The start of a cycle is at least about `1/Λ`**: `1 − (2/3)^m ≤ n (e^Λ − 1)`. -/
theorem cycle_window_exp {n K : ℕ} (hn : 0 < n) (hK0 : 0 < K) (hK : orbit n K = n) :
    1 - ((2 : ℝ) / 3) ^ (oddSteps n K).card ≤ n * (exp (logForm K (oddSteps n K).card) - 1) := by
  have hlt := (three_pow_lt_two_pow hn hK0 hK).2
  have hw := (cycle_window hK).1
  have hsub : ((2 ^ K - 3 ^ (oddSteps n K).card : ℕ) : ℝ) = (2 : ℝ) ^ K - 3 ^ (oddSteps n K).card := by
    rw [Nat.cast_sub hlt.le]; push_cast; ring
  have hw' : (3 : ℝ) ^ (oddSteps n K).card ≤ n * ((2 : ℝ) ^ K - 3 ^ (oddSteps n K).card) + 2 ^ (oddSteps n K).card := by
    rw [← hsub]; exact_mod_cast hw
  have h3 : (0 : ℝ) < 3 ^ (oddSteps n K).card := by positivity
  rw [exp_logForm, div_pow]
  rw [show (n : ℝ) * ((2 : ℝ) ^ K / 3 ^ (oddSteps n K).card - 1) =
      (n * ((2 : ℝ) ^ K - 3 ^ (oddSteps n K).card)) / 3 ^ (oddSteps n K).card by field_simp]
  rw [sub_le_iff_le_add, ← add_div, le_div_iff₀ h3, one_mul]
  linarith

/-- The cycle `1 → 2 → 1` is on the lower end of its window: `3 − 2 = 1 · (4 − 3)`. -/
theorem trivial_window : 3 ^ (oddSteps 1 2).card = 1 * (2 ^ 2 - 3 ^ (oddSteps 1 2).card) + 2 ^ (oddSteps 1 2).card := by
  rw [oddSteps_one_two]
  rfl

end RH.Collatz
