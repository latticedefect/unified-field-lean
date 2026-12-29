import Vendor.Whole.Dec29.CollatzWindow.Twist

/-!
# The thermal and time-reversal forms of a Collatz cycle, against its charge

Tom, 2026-12-29: "Physics attack. Use the Boltzmann and time-reversal forms in Lean to look for a contradiction from the charge".

**What was there.** The orbit product `2^k ∏_{i<k} x_{i+1} = ∏_even x ∏_odd (3x + 1)` (`RH.Collatz.two_pow_mul_prod`); the heights
`3S = 3^m Σ_{odd j} 2^j/3^{c(j)}` (`patGap_heights`, §115), which is the Boltzmann form once `2^j = 4^{c(j)} 2^{j − 2c(j)}`; the heat
bounds `n₀^m 2^K ≤ (3n₀ + 1)^m`, `(3N + 1)^m ≤ N^m 2^K` and `K ≤ 2m` (`heat_bounds`, `K_le_two_m`, §281); the corner of the pattern read
backwards as the `q = 3` corner `C₃` (`RH.CollatzKnot.corner_three`, §276); the charged twist (`ChargedTwist`, §294).

**1. The second law of the walk.** Along any orbit `2^k x_k ∏_{odd i<k} x_i = x_0 ∏_{odd i<k} (3x_i + 1)` (**`prefix_product`**).
* **`second_law_least`**: read from the least point `n₀`, every prefix has `2^k n₀^{c_k} ≤ (3n₀ + 1)^{c_k}`: the height `k − 2c_k` of the
  walk stays below `−c_k (2 − log₂ (3 + 1/n₀))`, falling at least at the rate of the hottest point.
* **`second_law_max`**: read from the largest point `N`, `(3N + 1)^{c_k} ≤ 2^k N^{c_k}`: it falls at most at the rate of the coldest.

**2. The charge window.** With `c = 2m − K`:
* **`charge_window`**: `(4n₀)^m ≤ 2^c (3n₀ + 1)^m` and `2^c (3N + 1)^m ≤ (4N)^m`: the charge per odd step lies between
  `log₂ (4n₀/(3n₀ + 1))` and `log₂ (4N/(3N + 1))`, the slopes of the hottest and the coldest point.
* **`charge_lower`**: if `n₀ ≥ 3`, `6^m ≤ 5^m 2^c`: a cycle whose least point is at least 3 has charge at least `m log₂ (6/5) ≈ 0.26 m`.

**3. Time reversal is a mirror.** In a field, `C_k = Σ_{odd j<k} 3^{c(j)} 2^k/2^{j+1}` (**`corner_heights`**), against
`3S = 3^m Σ 2^j/3^{c(j)}`.
* **`reversal_mirror`**: term by term, `(2^j/3^{c(j)}) · (3^{c(j)} 2^K/2^{j+1}) = 2^K/2`: reversing the orbit inverts each phase, up to
  one constant; modulo the gap `2^K ≡ 3^m`.
* **`reversal_uncertainty`**: by Cauchy–Schwarz, `S · C₃ ≥ m² 3^m 2^K/6`: a pattern and its reverse cannot both have small corners.
  **`cycle_reversal_uncertainty`**: on a cycle through `n`, `n (2^K − 3^m) C₃ ≥ m² 3^m 2^K/6`; `ground_state_saturates`: `1 → 2 → 1`
  meets it with equality.

**What it teaches, and where it stops.** The walk of a cycle has a second law: read from its hottest point it falls at least at
that point's rate, from its coldest at most at that one's, and its charge per odd step is pinned between the two rates. A cycle whose
least point is at least 3 carries charge at least `0.26 m`; the ground state carries none. Time reversal inverts every phase, and a
pattern and its reverse are bound together by an uncertainty relation that the ground state saturates. None of this contradicts a
charged cycle: every statement is a size, the window (`window_nonempty`) already shows that sizes exclude no `(K, m)`, and the charge
window is never empty. The contradiction, if there is one, has to come from the phases themselves, `Σ τⱼ ≡ 0` at every prime power of
the gap, which neither the temperature nor the charge controls.

**Triviality check.** `prefix_product` is `two_pow_mul_prod` with the even points cancelled; `second_law_*` are `3x + 1 ≤ (3n₀ + 1)x/n₀`
term by term; `charge_window` is `heat_bounds` times `2^c`; `corner_heights` is the recursion of the corner; `reversal_mirror` is one line;
`reversal_uncertainty` is `Finset.sum_mul_sq_le_sq_mul_sq`. **Not here:** a contradiction; any control of the phases at a prime.
-/

set_option autoImplicit false

noncomputable section

namespace RH.CollatzWindow

open Finset Real RH.Collatz

/-! ## 1. The second law of the walk -/

/-- **The prefix product**: `2^k x_k ∏_{odd i<k} x_i = x_0 ∏_{odd i<k} (3x_i + 1)`. -/
theorem prefix_product {n : ℕ} (hn : 0 < n) (k : ℕ) :
    2 ^ k * orbit n k * ∏ i ∈ oddSteps n k, orbit n i = n * ∏ i ∈ oddSteps n k, (3 * orbit n i + 1) := by
  have h := two_pow_mul_prod n k
  have e : (∏ i ∈ range k, orbit n (i + 1)) * n = (∏ i ∈ range k, orbit n i) * orbit n k := by
    rw [← prod_range_succ (fun i => orbit n i) k, prod_range_succ' (fun i => orbit n i) k, orbit_zero]
  have hE : 0 < ∏ i ∈ evenSteps n k, orbit n i := prod_pos fun i _ => orbit_pos hn i
  apply Nat.eq_of_mul_eq_mul_left hE
  calc (∏ i ∈ evenSteps n k, orbit n i) * (2 ^ k * orbit n k * ∏ i ∈ oddSteps n k, orbit n i)
      = 2 ^ k * ((∏ i ∈ range k, orbit n i) * orbit n k) := by rw [prod_split]; ring
    _ = 2 ^ k * ((∏ i ∈ range k, orbit n (i + 1)) * n) := by rw [e]
    _ = (2 ^ k * ∏ i ∈ range k, orbit n (i + 1)) * n := by ring
    _ = _ := by rw [h]; ring

/-- **The second law from the hottest point**: read from the least point, `2^k n₀^{c_k} ≤ (3n₀ + 1)^{c_k}`. -/
theorem second_law_least {n : ℕ} (hn : 0 < n) (hmin : ∀ i, n ≤ orbit n i) (k : ℕ) :
    2 ^ k * n ^ (oddSteps n k).card ≤ (3 * n + 1) ^ (oddSteps n k).card := by
  have h := prefix_product hn k
  have hP : 0 < ∏ i ∈ oddSteps n k, orbit n i := prod_pos fun i _ => orbit_pos hn i
  have hle : ∏ i ∈ oddSteps n k, ((3 * orbit n i + 1) * n) ≤ ∏ i ∈ oddSteps n k, ((3 * n + 1) * orbit n i) :=
    prod_le_prod (fun i _ => Nat.zero_le _) fun i _ => by have := hmin i; nlinarith
  rw [prod_mul_distrib, prod_mul_distrib, prod_const, prod_const] at hle
  have hk := hmin k
  have key : n * (2 ^ k * n ^ (oddSteps n k).card * ∏ i ∈ oddSteps n k, orbit n i) ≤
      n * ((3 * n + 1) ^ (oddSteps n k).card * ∏ i ∈ oddSteps n k, orbit n i) := by
    calc n * (2 ^ k * n ^ (oddSteps n k).card * ∏ i ∈ oddSteps n k, orbit n i)
        ≤ orbit n k * (2 ^ k * n ^ (oddSteps n k).card * ∏ i ∈ oddSteps n k, orbit n i) := Nat.mul_le_mul_right _ hk
      _ = (2 ^ k * orbit n k * ∏ i ∈ oddSteps n k, orbit n i) * n ^ (oddSteps n k).card := by ring
      _ = n * ((∏ i ∈ oddSteps n k, (3 * orbit n i + 1)) * n ^ (oddSteps n k).card) := by rw [h]; ring
      _ ≤ n * ((3 * n + 1) ^ (oddSteps n k).card * ∏ i ∈ oddSteps n k, orbit n i) := Nat.mul_le_mul_left _ hle
  have := Nat.le_of_mul_le_mul_left key hn
  exact Nat.le_of_mul_le_mul_right this hP

/-- **The second law from the coldest point**: read from the largest point, `(3N + 1)^{c_k} ≤ 2^k N^{c_k}`. -/
theorem second_law_max {N : ℕ} (hN : 0 < N) (hmax : ∀ i, orbit N i ≤ N) (k : ℕ) :
    (3 * N + 1) ^ (oddSteps N k).card ≤ 2 ^ k * N ^ (oddSteps N k).card := by
  have h := prefix_product hN k
  have hP : 0 < ∏ i ∈ oddSteps N k, orbit N i := prod_pos fun i _ => orbit_pos hN i
  have hle : ∏ i ∈ oddSteps N k, ((3 * N + 1) * orbit N i) ≤ ∏ i ∈ oddSteps N k, ((3 * orbit N i + 1) * N) :=
    prod_le_prod (fun i _ => Nat.zero_le _) fun i _ => by have := hmax i; nlinarith
  rw [prod_mul_distrib, prod_mul_distrib, prod_const, prod_const] at hle
  have hk := hmax k
  have key : N * ((3 * N + 1) ^ (oddSteps N k).card * ∏ i ∈ oddSteps N k, orbit N i) ≤
      N * (2 ^ k * N ^ (oddSteps N k).card * ∏ i ∈ oddSteps N k, orbit N i) := by
    calc N * ((3 * N + 1) ^ (oddSteps N k).card * ∏ i ∈ oddSteps N k, orbit N i)
        ≤ N * ((∏ i ∈ oddSteps N k, (3 * orbit N i + 1)) * N ^ (oddSteps N k).card) := Nat.mul_le_mul_left _ hle
      _ = (2 ^ k * orbit N k * ∏ i ∈ oddSteps N k, orbit N i) * N ^ (oddSteps N k).card := by rw [h]; ring
      _ = orbit N k * (2 ^ k * N ^ (oddSteps N k).card * ∏ i ∈ oddSteps N k, orbit N i) := by ring
      _ ≤ N * (2 ^ k * N ^ (oddSteps N k).card * ∏ i ∈ oddSteps N k, orbit N i) := Nat.mul_le_mul_right _ hk
  have := Nat.le_of_mul_le_mul_left key hN
  exact Nat.le_of_mul_le_mul_right this hP

/-! ## 2. The charge window -/

/-- The heat from the hottest point alone: `n₀^m 2^K ≤ (3n₀ + 1)^m`. -/
theorem heat_least {n K n₀ : ℕ} (hn : 0 < n) (hK : orbit n K = n) (h₀ : ∀ i, n₀ ≤ orbit n i) :
    n₀ ^ (oddSteps n K).card * 2 ^ K ≤ (3 * n₀ + 1) ^ (oddSteps n K).card := by
  have h := heat_product hn hK
  have hP := prod_odd_pos (K := K) hn
  have hle : ∏ i ∈ oddSteps n K, ((3 * orbit n i + 1) * n₀) ≤ ∏ i ∈ oddSteps n K, ((3 * n₀ + 1) * orbit n i) :=
    prod_le_prod (fun i _ => Nat.zero_le _) fun i _ => by have := h₀ i; nlinarith
  rw [prod_mul_distrib, prod_mul_distrib, prod_const, prod_const, ← h] at hle
  have : n₀ ^ (oddSteps n K).card * 2 ^ K * ∏ i ∈ oddSteps n K, orbit n i ≤
      (3 * n₀ + 1) ^ (oddSteps n K).card * ∏ i ∈ oddSteps n K, orbit n i := by
    calc _ = 2 ^ K * (∏ i ∈ oddSteps n K, orbit n i) * n₀ ^ (oddSteps n K).card := by ring
      _ ≤ _ := hle
  exact Nat.le_of_mul_le_mul_right this hP

theorem four_pow_split {K m : ℕ} (hle : K ≤ 2 * m) : (4 : ℕ) ^ m = 2 ^ (2 * m - K) * 2 ^ K := by
  rw [← pow_add, Nat.sub_add_cancel hle, pow_mul]; norm_num

/-- **The charge window**: `(4n₀)^m ≤ 2^c (3n₀ + 1)^m` and `2^c (3N + 1)^m ≤ (4N)^m`, `c = 2m − K`. -/
theorem charge_window {n K n₀ N : ℕ} (hn : 0 < n) (hK : orbit n K = n) (h₀ : ∀ i, n₀ ≤ orbit n i)
    (hN : ∀ i, orbit n i ≤ N) :
    (4 * n₀) ^ (oddSteps n K).card ≤ 2 ^ (2 * (oddSteps n K).card - K) * (3 * n₀ + 1) ^ (oddSteps n K).card ∧
      2 ^ (2 * (oddSteps n K).card - K) * (3 * N + 1) ^ (oddSteps n K).card ≤ (4 * N) ^ (oddSteps n K).card := by
  have h2 := (heat_bounds hn hK h₀ hN).2
  have h1 := heat_least hn hK h₀
  have e4 := four_pow_split (K_le_two_m hn hK)
  set m := (oddSteps n K).card
  constructor
  · calc (4 * n₀) ^ m = 2 ^ (2 * m - K) * (n₀ ^ m * 2 ^ K) := by rw [mul_pow, e4]; ring
      _ ≤ 2 ^ (2 * m - K) * (3 * n₀ + 1) ^ m := Nat.mul_le_mul_left _ h1
  · calc 2 ^ (2 * m - K) * (3 * N + 1) ^ m ≤ 2 ^ (2 * m - K) * (N ^ m * 2 ^ K) := Nat.mul_le_mul_left _ h2
      _ = (4 * N) ^ m := by rw [mul_pow, e4]; ring

/-- **A cycle whose least point is at least 3 has charge at least `m log₂ (6/5)`**: `6^m ≤ 5^m 2^c`. -/
theorem charge_lower {n K n₀ : ℕ} (hn : 0 < n) (hK : orbit n K = n) (h₀ : ∀ i, n₀ ≤ orbit n i) (h3 : 3 ≤ n₀) :
    6 ^ (oddSteps n K).card ≤ 5 ^ (oddSteps n K).card * 2 ^ (2 * (oddSteps n K).card - K) := by
  have h1 := heat_least hn hK h₀
  have e4 := four_pow_split (K_le_two_m hn hK)
  set m := (oddSteps n K).card
  set c := 2 * m - K
  have w : (4 * n₀) ^ m ≤ 2 ^ c * (3 * n₀ + 1) ^ m := by
    calc (4 * n₀) ^ m = 2 ^ c * (n₀ ^ m * 2 ^ K) := by rw [mul_pow, e4]; ring
      _ ≤ 2 ^ c * (3 * n₀ + 1) ^ m := Nat.mul_le_mul_left _ h1
  have r : 6 * (3 * n₀ + 1) ≤ 5 * (4 * n₀) := by omega
  have rp : (6 * (3 * n₀ + 1)) ^ m ≤ (5 * (4 * n₀)) ^ m := Nat.pow_le_pow_left r m
  rw [mul_pow, mul_pow] at rp
  have hpos : 0 < (3 * n₀ + 1) ^ m := by positivity
  have : 6 ^ m * (3 * n₀ + 1) ^ m ≤ 5 ^ m * 2 ^ c * (3 * n₀ + 1) ^ m := by
    calc 6 ^ m * (3 * n₀ + 1) ^ m ≤ 5 ^ m * (4 * n₀) ^ m := rp
      _ ≤ 5 ^ m * (2 ^ c * (3 * n₀ + 1) ^ m) := Nat.mul_le_mul_left _ w
      _ = 5 ^ m * 2 ^ c * (3 * n₀ + 1) ^ m := by ring
  exact Nat.le_of_mul_le_mul_right this hpos

/-! ## 3. Time reversal is a mirror -/

/-- **The corner of the pattern read backwards, term by term**: `C_k = Σ_{odd j<k} 3^{c(j)} 2^k/2^{j+1}`. -/
theorem corner_heights {F : Type*} [Field F] (h2 : (2 : F) ≠ 0) (ε : ℕ → Bool) : ∀ k,
    ((RH.CollatzKnot.corner 3 ε k : ℤ) : F) =
      ∑ j ∈ (range k).filter (fun j => ε j = true), (3 : F) ^ patOdd ε j * 2 ^ k / 2 ^ (j + 1)
  | 0 => by simp [RH.CollatzKnot.corner]
  | k + 1 => by
    rw [RH.CollatzKnot.corner, range_add_one, filter_insert]
    push_cast
    rw [corner_heights h2 ε k]
    have hk : k ∉ (range k).filter (fun j => ε j = true) := by simp
    cases h : ε k
    · simp only [Bool.false_eq_true, if_false, add_zero]
      rw [mul_sum]
      refine sum_congr rfl fun j _ => ?_
      rw [pow_succ]; ring
    · simp only [if_true]
      rw [sum_insert hk]
      have e1 : (2 : F) * ∑ j ∈ (range k).filter (fun j => ε j = true), (3 : F) ^ patOdd ε j * 2 ^ k / 2 ^ (j + 1) =
          ∑ j ∈ (range k).filter (fun j => ε j = true), (3 : F) ^ patOdd ε j * 2 ^ (k + 1) / 2 ^ (j + 1) := by
        rw [mul_sum]; refine sum_congr rfl fun j _ => ?_; rw [pow_succ]; ring
      have e2 : (3 : F) ^ patOdd ε k * 2 ^ (k + 1) / 2 ^ (k + 1) = 3 ^ patOdd ε k := by field_simp
      rw [e1, e2]; ring

/-- **Reversing the orbit inverts each phase**, up to one constant: `(2^j/3^c)(3^c 2^K/2^{j+1}) = 2^K/2`. -/
theorem reversal_mirror {F : Type*} [Field F] (h2 : (2 : F) ≠ 0) (h3 : (3 : F) ≠ 0) (j c K : ℕ) :
    ((2 : F) ^ j / 3 ^ c) * (3 ^ c * 2 ^ K / 2 ^ (j + 1)) = 2 ^ K / 2 := by
  field_simp
  ring

/-! ## 4. The time-reversal uncertainty -/

/-- **A pattern and its reverse cannot both have small corners**: `S · C₃ ≥ m² 3^m 2^K/6`. -/
theorem reversal_uncertainty (ε : ℕ → Bool) (K : ℕ) :
    (patOdd ε K : ℝ) ^ 2 * 3 ^ patOdd ε K * 2 ^ K / 6 ≤ (patGap ε K : ℝ) * (RH.CollatzKnot.corner 3 ε K : ℝ) := by
  set s := (range K).filter (fun j => ε j = true) with hs
  set a : ℕ → ℝ := fun j => 2 ^ j / 3 ^ patOdd ε j
  set b : ℕ → ℝ := fun j => 3 ^ patOdd ε j * 2 ^ K / 2 ^ (j + 1)
  have hS : 3 * (patGap ε K : ℝ) = 3 ^ patOdd ε K * ∑ j ∈ s, a j := patGap_heights (by norm_num) ε K
  have hC : ((RH.CollatzKnot.corner 3 ε K : ℤ) : ℝ) = ∑ j ∈ s, b j := corner_heights (by norm_num) ε K
  have ha : ∀ j, 0 ≤ a j := fun j => by positivity
  have hb : ∀ j, 0 ≤ b j := fun j => by positivity
  have hab : ∀ j, √(a j) * √(b j) = √(2 ^ K / 2) := fun j => by
    rw [← Real.sqrt_mul (ha j), show a j * b j = 2 ^ K / 2 from reversal_mirror (by norm_num) (by norm_num) j _ K]
  have cs := Finset.sum_mul_sq_le_sq_mul_sq s (fun j => √(a j)) (fun j => √(b j))
  simp only [hab, sum_const, nsmul_eq_mul, Real.sq_sqrt (ha _), Real.sq_sqrt (hb _)] at cs
  have hcard : (s.card : ℝ) = patOdd ε K := by rw [hs]; rfl
  rw [hcard, mul_pow, Real.sq_sqrt (by positivity)] at cs
  have e : (patGap ε K : ℝ) * ((RH.CollatzKnot.corner 3 ε K : ℤ) : ℝ) = 3 ^ patOdd ε K / 3 * ((∑ j ∈ s, a j) * ∑ j ∈ s, b j) := by
    rw [hC]; field_simp; linear_combination (∑ j ∈ s, b j) * hS
  have h3 : (0 : ℝ) < 3 ^ patOdd ε K / 3 := by positivity
  calc (patOdd ε K : ℝ) ^ 2 * 3 ^ patOdd ε K * 2 ^ K / 6 = 3 ^ patOdd ε K / 3 * ((patOdd ε K : ℝ) ^ 2 * (2 ^ K / 2)) := by ring
    _ ≤ 3 ^ patOdd ε K / 3 * ((∑ j ∈ s, a j) * ∑ j ∈ s, b j) := by gcongr
    _ = _ := by rw [e]

/-- **On a cycle through `n`**: `n (2^K − 3^m) C₃ ≥ m² 3^m 2^K/6`, `C₃` the corner of the pattern read backwards. -/
theorem cycle_reversal_uncertainty {n K : ℕ} (hK : orbit n K = n) :
    ((oddSteps n K).card : ℝ) ^ 2 * 3 ^ (oddSteps n K).card * 2 ^ K / 6 ≤
      (n : ℝ) * ((2 : ℝ) ^ K - 3 ^ (oddSteps n K).card) * (RH.CollatzKnot.corner 3 (natPat n) K : ℝ) := by
  have h := reversal_uncertainty (natPat n) K
  rw [patOdd_natPat, patGap_natPat] at h
  have hc := (cycle_iff n K).1 hK
  have hc' : (n : ℝ) * ((2 : ℝ) ^ K - 3 ^ (oddSteps n K).card) = (gapSum n K : ℝ) := by exact_mod_cast hc
  rw [hc']; exact h

/-- **The ground state saturates it**: on `1 → 2 → 1`, `S = 1`, `C₃ = 2`, and `m² 3^m 2^K/6 = 2`. -/
theorem ground_state_saturates :
    patGap (natPat 1) 2 = 1 ∧ RH.CollatzKnot.corner 3 (natPat 1) 2 = 2 ∧ patOdd (natPat 1) 2 = 1 ∧
      ((1 : ℝ) ^ 2 * 3 ^ 1 * 2 ^ 2 / 6 = (1 : ℝ) * 2) := by
  refine ⟨by decide, by decide, by decide, by norm_num⟩

end RH.CollatzWindow
