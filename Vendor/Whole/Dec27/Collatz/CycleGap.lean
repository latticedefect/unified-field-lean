import Mathlib

/-!
# The Collatz map: the cycle equation and the gap of a cycle

The map in Terras's form, `T n = n / 2` for even `n` and `(3n + 1) / 2` for odd `n` (`T`). One step doubles to
`2 T n = n` or `3n + 1` (`two_mul_T`). Along a closed orbit `n → T n → ⋯ → T^K n = n` of a positive `n` with `m` odd
steps, the product of the elements is the same before and after one step, so

  `2^K · ∏ xᵢ = ∏_{even} xᵢ · ∏_{odd} (3xᵢ + 1)`                  (`two_pow_mul_prod_cycle`),

the cycle equation in product form. From it:

* `three_pow_lt_two_pow`: a cycle has at least one odd step and `3^m < 2^K`.
* `cycle_gap`: if `n₀` is at most every element of the cycle, `(3n₀ + 1) · (2^K − 3^m) ≤ m · 2^K`. The gap
  `2^K − 3^m` of a cycle bounds its least element: a cycle whose least element is `n₀` has
  `2^K / 3^m ≤ 1 + m / (3 n₀)` up to the `+1`, so `K / m` is close to `log 3 / log 2` exactly when the cycle sits high.
* `cycle_gap_trivial`: the cycle `1 → 2 → 1` meets `cycle_gap` with equality, `4 · 1 = 1 · 4`.

The bound comes from `prod_succ_mul_le`: for `a ≤ fᵢ`, `(a + 1) ∏ (fᵢ + 1) ≤ |s| ∏ (fᵢ + 1) + (a + 1) ∏ fᵢ`, the
discrete form of `∏ (1 + 1/(3xᵢ)) − 1 ≤ m / (3 n₀)` up to the factor `∏ (1 + 1/(3xᵢ))`.
-/

set_option autoImplicit false

namespace RH.Collatz

open Finset

/-- **The Collatz map**, Terras's form: `n / 2` on even `n`, `(3n + 1) / 2` on odd `n`. -/
def T (n : ℕ) : ℕ := if n % 2 = 0 then n / 2 else (3 * n + 1) / 2

/-- One step doubled: `2 T n` is `n` for even `n` and `3n + 1` for odd `n`. -/
theorem two_mul_T (n : ℕ) : 2 * T n = if n % 2 = 0 then n else 3 * n + 1 := by
  unfold T
  split_ifs with h <;> omega

theorem T_pos {n : ℕ} (hn : 0 < n) : 0 < T n := by
  unfold T
  split_ifs with h <;> omega

/-- The orbit of `n`: `orbit n i = T^i n`. -/
def orbit (n i : ℕ) : ℕ := T^[i] n

theorem orbit_zero (n : ℕ) : orbit n 0 = n := rfl

theorem orbit_succ (n i : ℕ) : orbit n (i + 1) = T (orbit n i) := by
  unfold orbit
  rw [Function.iterate_succ_apply']

theorem orbit_pos {n : ℕ} (hn : 0 < n) (i : ℕ) : 0 < orbit n i := by
  induction i with
  | zero => simpa [orbit_zero] using hn
  | succ i ih => rw [orbit_succ]; exact T_pos ih

/-- The even steps among the first `K`. -/
def evenSteps (n K : ℕ) : Finset ℕ := (range K).filter (fun i => orbit n i % 2 = 0)

/-- The odd steps among the first `K`. -/
def oddSteps (n K : ℕ) : Finset ℕ := (range K).filter (fun i => ¬ orbit n i % 2 = 0)

/-- `2^K ∏_{i<K} T^{i+1} n = ∏_{even} T^i n · ∏_{odd} (3 T^i n + 1)`, for every orbit. -/
theorem two_pow_mul_prod (n K : ℕ) :
    2 ^ K * ∏ i ∈ range K, orbit n (i + 1) =
      (∏ i ∈ evenSteps n K, orbit n i) * ∏ i ∈ oddSteps n K, (3 * orbit n i + 1) := by
  have step : ∀ i, 2 * orbit n (i + 1) =
      if orbit n i % 2 = 0 then orbit n i else 3 * orbit n i + 1 := fun i => by
    rw [orbit_succ, two_mul_T]
  calc 2 ^ K * ∏ i ∈ range K, orbit n (i + 1)
      = ∏ i ∈ range K, (2 * orbit n (i + 1)) := by
        rw [prod_mul_distrib, prod_const, card_range]
    _ = ∏ i ∈ range K, (if orbit n i % 2 = 0 then orbit n i else 3 * orbit n i + 1) :=
        prod_congr rfl fun i _ => step i
    _ = _ := prod_ite _ _

/-- On a closed orbit the product of the elements is unchanged by one step. -/
theorem prod_shift_cycle {n K : ℕ} (hn : 0 < n) (hK : orbit n K = n) :
    ∏ i ∈ range K, orbit n (i + 1) = ∏ i ∈ range K, orbit n i := by
  have h1 := prod_range_succ (fun i => orbit n i) K
  have h2 := prod_range_succ' (fun i => orbit n i) K
  rw [hK] at h1
  rw [orbit_zero] at h2
  exact Nat.eq_of_mul_eq_mul_right hn (h2.symm.trans h1)

/-- The product of a cycle splits over its even and odd steps. -/
theorem prod_split (n K : ℕ) :
    ∏ i ∈ range K, orbit n i = (∏ i ∈ evenSteps n K, orbit n i) * ∏ i ∈ oddSteps n K, orbit n i :=
  (prod_filter_mul_prod_filter_not (range K) (fun i => orbit n i % 2 = 0) _).symm

theorem prod_orbit_pos {n : ℕ} (hn : 0 < n) (s : Finset ℕ) : 0 < ∏ i ∈ s, orbit n i :=
  prod_pos fun i _ => orbit_pos hn i

/-- **The cycle equation, product form.** On a closed orbit,
`2^K ∏ xᵢ = ∏_{even} xᵢ · ∏_{odd} (3xᵢ + 1)`. -/
theorem two_pow_mul_prod_cycle {n K : ℕ} (hn : 0 < n) (hK : orbit n K = n) :
    2 ^ K * ∏ i ∈ range K, orbit n i =
      (∏ i ∈ evenSteps n K, orbit n i) * ∏ i ∈ oddSteps n K, (3 * orbit n i + 1) := by
  rw [← prod_shift_cycle hn hK]
  exact two_pow_mul_prod n K

/-- `∏_{odd} 3xᵢ = 3^m ∏_{odd} xᵢ`. -/
theorem prod_three_mul (n K : ℕ) :
    ∏ i ∈ oddSteps n K, (3 * orbit n i) = 3 ^ (oddSteps n K).card * ∏ i ∈ oddSteps n K, orbit n i := by
  rw [prod_mul_distrib, prod_const]

/-- **A cycle has an odd step, and `3^m < 2^K`.** -/
theorem three_pow_lt_two_pow {n K : ℕ} (hn : 0 < n) (hK0 : 0 < K) (hK : orbit n K = n) :
    (oddSteps n K).Nonempty ∧ 3 ^ (oddSteps n K).card < 2 ^ K := by
  have hcyc := two_pow_mul_prod_cycle hn hK
  have hP := prod_orbit_pos hn (range K)
  have hE := prod_orbit_pos hn (evenSteps n K)
  have hO := prod_orbit_pos hn (oddSteps n K)
  rw [prod_split] at hcyc hP
  by_cases hne : (oddSteps n K).Nonempty
  · refine ⟨hne, ?_⟩
    have hlt : ∏ i ∈ oddSteps n K, (3 * orbit n i) < ∏ i ∈ oddSteps n K, (3 * orbit n i + 1) :=
      prod_lt_prod_of_nonempty (fun i _ => by have := orbit_pos hn i; omega) (fun i _ => by omega) hne
    rw [prod_three_mul] at hlt
    have h3 : 3 ^ (oddSteps n K).card *
        ((∏ i ∈ evenSteps n K, orbit n i) * ∏ i ∈ oddSteps n K, orbit n i) <
        2 ^ K * ((∏ i ∈ evenSteps n K, orbit n i) * ∏ i ∈ oddSteps n K, orbit n i) := by
      rw [hcyc]
      calc 3 ^ (oddSteps n K).card *
            ((∏ i ∈ evenSteps n K, orbit n i) * ∏ i ∈ oddSteps n K, orbit n i)
          = (∏ i ∈ evenSteps n K, orbit n i) *
              (3 ^ (oddSteps n K).card * ∏ i ∈ oddSteps n K, orbit n i) := by ring
        _ < (∏ i ∈ evenSteps n K, orbit n i) * ∏ i ∈ oddSteps n K, (3 * orbit n i + 1) :=
            Nat.mul_lt_mul_of_pos_left hlt hE
    exact Nat.lt_of_mul_lt_mul_right h3
  · exfalso
    rw [not_nonempty_iff_eq_empty] at hne
    rw [hne, prod_empty, prod_empty, mul_one] at hcyc
    have : 2 ^ K = 1 := Nat.eq_of_mul_eq_mul_right hE (by rw [one_mul]; exact hcyc)
    have : 2 ≤ 2 ^ K := Nat.le_self_pow hK0.ne' 2
    omega

/-- **The discrete gap.** For `a ≤ fᵢ` on `s`: `(a + 1) ∏ (fᵢ + 1) ≤ |s| ∏ (fᵢ + 1) + (a + 1) ∏ fᵢ`, i.e.
`(a + 1)(∏ (fᵢ + 1) − ∏ fᵢ) ≤ |s| ∏ (fᵢ + 1)`. -/
theorem prod_succ_mul_le {ι : Type*} (s : Finset ι) (f : ι → ℕ) (a : ℕ) (ha : ∀ i ∈ s, a ≤ f i) :
    (a + 1) * ∏ i ∈ s, (f i + 1) ≤ s.card * ∏ i ∈ s, (f i + 1) + (a + 1) * ∏ i ∈ s, f i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert j s hj ih =>
    rw [prod_insert hj, prod_insert hj, card_insert_of_notMem hj]
    have ih' := ih fun i hi => ha i (mem_insert_of_mem hi)
    have hb := ha j (mem_insert_self j s)
    have k1 := Nat.mul_le_mul_left (f j) ih'
    have k2 := Nat.mul_le_mul_right (∏ i ∈ s, (f i + 1)) hb
    nlinarith [k1, k2, Nat.zero_le (s.card * ∏ i ∈ s, (f i + 1))]

/-- **The gap of a cycle, additive form.** If `n₀` is at most every element of a closed orbit with `m` odd steps
among `K`, then `(3n₀ + 1) 2^K ≤ m 2^K + (3n₀ + 1) 3^m`. -/
theorem cycle_gap_add {n K n₀ : ℕ} (hn : 0 < n) (hK : orbit n K = n)
    (h₀ : ∀ i ∈ range K, n₀ ≤ orbit n i) :
    (3 * n₀ + 1) * 2 ^ K ≤
      (oddSteps n K).card * 2 ^ K + (3 * n₀ + 1) * 3 ^ (oddSteps n K).card := by
  set E := ∏ i ∈ evenSteps n K, orbit n i with hEdef
  set O := ∏ i ∈ oddSteps n K, orbit n i with hOdef
  set O1 := ∏ i ∈ oddSteps n K, (3 * orbit n i + 1) with hO1def
  set m := (oddSteps n K).card with hm
  have hcyc := two_pow_mul_prod_cycle hn hK
  rw [prod_split] at hcyc
  have hP : 0 < E * O := Nat.mul_pos (prod_orbit_pos hn _) (prod_orbit_pos hn _)
  have key := prod_succ_mul_le (oddSteps n K) (fun i => 3 * orbit n i) (3 * n₀) fun i hi =>
    Nat.mul_le_mul_left 3 (h₀ i (mem_filter.1 hi).1)
  rw [prod_three_mul] at key
  -- key : (3n₀ + 1) O1 ≤ m O1 + (3n₀ + 1) (3^m O)
  have hmul := Nat.mul_le_mul_left E key
  apply Nat.le_of_mul_le_mul_right (c := E * O) _ hP
  calc (3 * n₀ + 1) * 2 ^ K * (E * O) = (3 * n₀ + 1) * (2 ^ K * (E * O)) := by ring
    _ = (3 * n₀ + 1) * (E * O1) := by rw [hcyc]
    _ = E * ((3 * n₀ + 1) * O1) := by ring
    _ ≤ E * (m * O1 + (3 * n₀ + 1) * (3 ^ m * O)) := hmul
    _ = m * (E * O1) + (3 * n₀ + 1) * 3 ^ m * (E * O) := by ring
    _ = m * (2 ^ K * (E * O)) + (3 * n₀ + 1) * 3 ^ m * (E * O) := by rw [hcyc]
    _ = (m * 2 ^ K + (3 * n₀ + 1) * 3 ^ m) * (E * O) := by ring

/-- **The gap of a cycle.** If `n₀` is at most every element of a closed orbit of a positive `n` with `m` odd steps
among `K`, then `(3n₀ + 1)(2^K − 3^m) ≤ m 2^K`. -/
theorem cycle_gap {n K n₀ : ℕ} (hn : 0 < n) (hK : orbit n K = n)
    (h₀ : ∀ i ∈ range K, n₀ ≤ orbit n i) :
    (3 * n₀ + 1) * (2 ^ K - 3 ^ (oddSteps n K).card) ≤ (oddSteps n K).card * 2 ^ K := by
  have h := cycle_gap_add hn hK h₀
  rw [Nat.mul_sub]
  omega

/-- The cycle `1 → 2 → 1`: two steps, one odd. -/
theorem orbit_one_two : orbit 1 2 = 1 := by decide

theorem oddSteps_one_two : oddSteps 1 2 = {0} := by decide

/-- **The trivial cycle meets the gap with equality**: `(3 · 1 + 1)(2² − 3¹) = 4 = 1 · 2²`. -/
theorem cycle_gap_trivial :
    (3 * 1 + 1) * (2 ^ 2 - 3 ^ (oddSteps 1 2).card) = (oddSteps 1 2).card * 2 ^ 2 := by
  rw [oddSteps_one_two]
  rfl

end RH.Collatz
