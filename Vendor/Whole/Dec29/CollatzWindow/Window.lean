import Vendor.Whole.Dec29.CollatzKnot.CollatzKnot
import Vendor.Whole.Dec28.CollatzTable.FrobeniusAngle
import Vendor.Whole.Dec27.Collatz.CycleResidue

/-!
# The cycle window against every other bound: the heat ceiling, the bracket, the convergents, the residues, the deficit

Tom, 2026-12-29: "we have a lower bound form another section you just haven't connecte the dots", "can you fucking try",
"try all of them".

**What was there.** The window `1 − (2/3)^m ≤ n (e^Λ − 1)` at every point of a cycle and its integer form
`3^m − 2^m ≤ n (2^K − 3^m)` (`RH.Collatz.cycle_window_exp`, `cycle_window`, §103); the edge `(3n₀ + 1)(1 − e^{−Λ}) ≤ m`
(`RH.CollatzTable.cycle_edge`) and the gap (`cycle_gap`); the product form `2^K ∏ x = ∏_even x ∏_odd (3x + 1)`
(`two_pow_mul_prod_cycle`); the runs, the 2-adic chain and the 3-adic ends (`run_facts`, `runs_chain`, `odd_run`, `run_end_ge`,
§110, §113); the convergents (`RH.CollatzTable.cycle_convergent`, §191); the knot `2m − K` of every cycle's billiard orbit
(`RH.CollatzKnot.collatz_cycle_link`, §270); the composite `(3^m S; 0 2^K)` (`holo_eq`). The nearest bound on `K` against `m`
was `tworun_K_le`, `K ≤ 2m + 1`, for two runs only.

**1. The heat ceiling and the knot.** The heat of a cycle is a product over its odd points, `2^K/3^m = ∏ (1 + 1/(3x))`
(**`heat_product`**), and each factor is at most `4/3`, with equality only at `x = 1`.
* **`two_pow_le_four_pow`**: `2^K ≤ 4^m` on every cycle; **`K_le_two_m`**: `K ≤ 2m`.
* **`four_pow_iff`**: `2^K = 4^m` exactly when every odd point is `1`; **`knot_zero_iff`**: `K = 2m` exactly when the cycle is
  `1 → 2 → 1`.
* **`cycle_knot_nonneg`**, **`cycle_knot_pos`**: the billiard orbit of every Collatz cycle links the trefoil `2m − K ≥ 0` times, and
  every cycle other than `1 → 2 → 1` links it at least once, with no hypothesis on its least element.
* **`heat_bounds`**: `n₀^m 2^K ≤ (3n₀ + 1)^m` and `(3N + 1)^m ≤ N^m 2^K`: the least and the largest point bound the heat from the two
  sides, to the `m`-th power.

**2. The window against the edge and the floors: the bracket.**
* **`least_bracket`**: `1 − (2/3)^m ≤ n₀ (e^Λ − 1)` and `(3n₀ + 1)(1 − e^{−Λ}) ≤ m`: the least element is `1/Λ` up to a factor `m`.
* **`window_nonempty`**, **`window_point`**: `2·3^m − 3·2^m ≤ (m − 1) 2^K` whenever `3^m < 2^K`, so `x = (3^m − 2^m)/(2^K − 3^m)` meets
  both bounds: the window and the edge exclude no `(K, m)`, and the two-log and Liouville floors, which bound `Λ` from below, only
  move the window.

**3. The window against the convergents.**
* **`convergent_or_small`**: either `n₀ < 2m²` or `K/m` is a convergent of `log₂ 3`; **`small_heat`**: in the first case
  `1 − (2/3)^m < 2m² (e^Λ − 1)`; **`small_runs`**: and `2^m ≤ (2m²)^{(3^r − 1)/2}` for its `r` runs.
* **`convergent_heat`**: at a convergent `K/m = p_j/q_j`, `Λ ≤ m log 2/(d_j d_{j+1})`, `d` the denominators of the continued
  fraction of `log₂ 3` (Mathlib's `abs_sub_convs_le`); **`convergent_least`**, **`least_lower_bound`**: so the window bounds the
  least element from below by the next denominator, `1 − (2/3)^m ≤ n₀ (exp (m log 2/(d_j d_{j+1})) − 1)`, that is
  `n₀ ≳ d_j d_{j+1}/(m log 2)`: the next era of the billiard's history of `log₂ 3`.

**4. The window against the residues.**
* **`three_adic_iff_two_adic`**: a run of `k` odd steps from `x` to `y` has `3^k ≤ y + 1` exactly when `2^k ≤ x + 1`: the 3-adic end
  carries the 2-adic start's information, run by run.
* **`runs_two_adic_max`**, **`runs_three_adic_max`**: `2^m ≤ (N + 1)^r` and `3^m ≤ (N + 1)^r` for the largest point `N`;
  **`max_window`**: `2^m N (2^K − 3^m) < 2^K 3^m`.

**5. The window against the deficit.**
* **`letter_comm`**: the two Collatz steps fail to commute by one unit in the corner, `AB − BA = E₁₂`.
* **`holo_sub_same_count`**, **`same_count_cycle_iff`**: two patterns with the same counts differ only in the corner, and if one
  closes the other closes exactly when the gap divides the difference of their corners. A closing pattern to compare with exists
  for the counts `(2m, m)`, and there every cycle is `1 → 2 → 1` (`knot_zero_iff`).

**What it teaches.** The window and the edge pin a cycle's least element to `1/Λ` up to a factor `m`, and no `(K, m)` falls outside;
the residues, at 2 and at 3, say the same thing run by run; the floors move `Λ`, not the window. The new fact is the ceiling: each
odd point heats the cycle by at most `4/3`, so `K ≤ 2m`, and only `1 → 2 → 1` reaches it. On the billiard this is the knot: every
Collatz cycle links the trefoil a non-negative number of times, and only the trivial cycle is unlinked.

**Triviality check.** `heat_product` is `two_pow_mul_prod_cycle` with the even points cancelled; `two_pow_le_four_pow` is
`3x + 1 ≤ 4x`; the equality case uses the strict product inequality. `least_bracket` joins two theorems that were there;
`window_nonempty` is an inequality between powers. `three_adic_iff_two_adic` is `odd_run`. `same_count_cycle_iff` is
`pattern_cycle_iff` twice. `convergent_heat` is Mathlib's error bound for the continued fraction, put through `logForm`. **Not here:** a bound on the
many-short-runs cycles, which none of these pairings gives: every bound here is a size, and the window shows sizes exclude no
`(K, m)`.
-/

set_option autoImplicit false

noncomputable section

namespace RH.CollatzWindow

open Finset Real RH.Collatz

/-! ## 1. The heat ceiling and the knot -/

theorem prod_split (n K : ℕ) :
    ∏ i ∈ range K, orbit n i = (∏ i ∈ evenSteps n K, orbit n i) * ∏ i ∈ oddSteps n K, orbit n i :=
  (prod_filter_mul_prod_filter_not (range K) (fun i => orbit n i % 2 = 0) (orbit n)).symm

/-- **The heat product**: on a cycle, `2^K ∏_odd x = ∏_odd (3x + 1)`, that is `2^K/3^m = ∏ (1 + 1/(3x))`. -/
theorem heat_product {n K : ℕ} (hn : 0 < n) (hK : orbit n K = n) :
    2 ^ K * ∏ i ∈ oddSteps n K, orbit n i = ∏ i ∈ oddSteps n K, (3 * orbit n i + 1) := by
  have h := two_pow_mul_prod_cycle hn hK
  rw [prod_split] at h
  have hE : 0 < ∏ i ∈ evenSteps n K, orbit n i := prod_pos fun i _ => orbit_pos hn i
  apply Nat.eq_of_mul_eq_mul_left hE
  rw [← h]; ring

theorem prod_odd_pos {n K : ℕ} (hn : 0 < n) : 0 < ∏ i ∈ oddSteps n K, orbit n i := prod_pos fun i _ => orbit_pos hn i

/-- **The heat ceiling**: `2^K ≤ 4^m` on every cycle. -/
theorem two_pow_le_four_pow {n K : ℕ} (hn : 0 < n) (hK : orbit n K = n) : 2 ^ K ≤ 4 ^ (oddSteps n K).card := by
  have h := heat_product hn hK
  have hle : ∏ i ∈ oddSteps n K, (3 * orbit n i + 1) ≤ ∏ i ∈ oddSteps n K, (4 * orbit n i) :=
    prod_le_prod (fun i _ => Nat.zero_le _) fun i _ => by have := orbit_pos hn i; omega
  rw [prod_mul_distrib, prod_const, ← h] at hle
  exact Nat.le_of_mul_le_mul_right hle (prod_odd_pos hn)

/-- **A cycle has at most twice as many steps as odd steps.** -/
theorem K_le_two_m {n K : ℕ} (hn : 0 < n) (hK : orbit n K = n) : K ≤ 2 * (oddSteps n K).card := by
  have h := two_pow_le_four_pow hn hK
  rw [show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_mul] at h
  exact (Nat.pow_le_pow_iff_right (by norm_num)).1 h

/-- **The ceiling is reached exactly when every odd point is `1`.** -/
theorem four_pow_iff {n K : ℕ} (hn : 0 < n) (hK : orbit n K = n) :
    2 ^ K = 4 ^ (oddSteps n K).card ↔ ∀ i ∈ oddSteps n K, orbit n i = 1 := by
  have h := heat_product hn hK
  constructor
  · intro e
    by_contra hc
    push Not at hc
    obtain ⟨i, hi, hne⟩ := hc
    have hlt : ∏ i ∈ oddSteps n K, (3 * orbit n i + 1) < ∏ i ∈ oddSteps n K, (4 * orbit n i) :=
      prod_lt_prod (fun j _ => by positivity) (fun j _ => by have := orbit_pos hn j; omega)
        ⟨i, hi, by have := orbit_pos hn i; omega⟩
    rw [prod_mul_distrib, prod_const, ← h, e] at hlt
    exact lt_irrefl _ hlt
  · intro hall
    have e1 : ∏ i ∈ oddSteps n K, orbit n i = 1 := prod_eq_one hall
    have e2 : ∏ i ∈ oddSteps n K, (3 * orbit n i + 1) = 4 ^ (oddSteps n K).card := by
      rw [prod_congr rfl fun i hi => by rw [hall i hi]]; simp
    rw [e1, e2, mul_one] at h
    exact h

theorem orbit_two_mem (j : ℕ) : orbit 2 j = 1 ∨ orbit 2 j = 2 := by
  rcases j with _ | j
  · right; rfl
  · have h1 : orbit 2 1 = 1 := by decide
    have := orbit_after_one h1 j
    rwa [add_comm] at this

/-- **`K = 2m` exactly on `1 → 2 → 1`.** -/
theorem knot_zero_iff {n K : ℕ} (hn : 0 < n) (hK0 : 0 < K) (hK : orbit n K = n) :
    K = 2 * (oddSteps n K).card ↔ n = 1 ∨ n = 2 := by
  have e4 : (4 : ℕ) ^ (oddSteps n K).card = 2 ^ (2 * (oddSteps n K).card) := by
    rw [show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_mul]
  constructor
  · intro hk
    have h4 : 2 ^ K = 4 ^ (oddSteps n K).card := by rw [e4, ← hk]
    have hall := (four_pow_iff hn hK).1 h4
    obtain ⟨i, hi⟩ := (three_pow_lt_two_pow hn hK0 hK).1
    have hi1 := hall i hi
    have hiK : i < K := (mem_range.1 (mem_filter.1 hi).1)
    have := orbit_after_one hi1 (K - i)
    rwa [show i + (K - i) = K by omega, hK] at this
  · intro h12
    have mem : ∀ j, orbit n j = 1 ∨ orbit n j = 2 := by
      rcases h12 with rfl | rfl
      · exact orbit_one_mem
      · exact orbit_two_mem
    have hall : ∀ i ∈ oddSteps n K, orbit n i = 1 := by
      intro i hi
      have hodd := (mem_filter.1 hi).2
      rcases mem i with e | e
      · exact e
      · rw [e] at hodd; exact absurd rfl hodd
    have h4 := (four_pow_iff hn hK).2 hall
    rw [e4] at h4
    exact Nat.pow_right_injective (le_refl 2) h4

/-- **Every Collatz cycle's billiard orbit links the trefoil a non-negative number of times.** -/
theorem cycle_knot_nonneg {n K : ℕ} (hn : 0 < n) (hK : orbit n K = n) : 0 ≤ 2 * ((oddSteps n K).card : ℤ) - K := by
  have := K_le_two_m hn hK
  omega

/-- **Every cycle other than `1 → 2 → 1` links it at least once**, and its orbit on the three-sphere has Gauss linking number
`2m − K` with the trefoil (`RH.CollatzKnot.collatz_cycle_link`). -/
theorem cycle_knot_pos {n K : ℕ} (hn : 0 < n) (hK0 : 0 < K) (hK : orbit n K = n) (hnt : n ≠ 1 ∧ n ≠ 2) :
    1 ≤ 2 * ((oddSteps n K).card : ℤ) - K ∧
      RH.GhysLink.I (RH.CollatzKnot.collatzLoop (natPat n) K) RH.GhysLink.knot =
        ((2 * ((oddSteps n K).card : ℤ) - K : ℤ) : ℝ) := by
  refine ⟨?_, (RH.CollatzKnot.collatz_cycle_link hn hK0 hK).2⟩
  have hle := K_le_two_m hn hK
  have hne : K ≠ 2 * (oddSteps n K).card := fun e => by
    rcases (knot_zero_iff hn hK0 hK).1 e with h | h
    · exact hnt.1 h
    · exact hnt.2 h
  omega

/-! ## 2. The window against the edge and the floors -/

/-- **The bracket**: the least element of a cycle is `1/Λ` up to a factor `m`. -/
theorem least_bracket {n₀ K : ℕ} (hn : 0 < n₀) (hK0 : 0 < K) (hK : orbit n₀ K = n₀) (hmin : ∀ i ∈ range K, n₀ ≤ orbit n₀ i) :
    1 - ((2 : ℝ) / 3) ^ (oddSteps n₀ K).card ≤ n₀ * (exp (logForm K (oddSteps n₀ K).card) - 1) ∧
      ((3 * n₀ + 1 : ℕ) : ℝ) * (1 - exp (-(logForm K (oddSteps n₀ K).card))) ≤ (oddSteps n₀ K).card :=
  ⟨cycle_window_exp hn hK0 hK, RH.CollatzTable.cycle_edge hn hK hmin⟩

/-- **The window and the edge exclude no `(K, m)`**: `2·3^m − 3·2^m ≤ (m − 1) 2^K` whenever `3^m < 2^K`. -/
theorem window_nonempty {K m : ℕ} (hm : 1 ≤ m) (h : 3 ^ m < 2 ^ K) :
    (2 : ℤ) * 3 ^ m - 3 * 2 ^ m ≤ ((m : ℤ) - 1) * 2 ^ K := by
  have h' : (3 : ℤ) ^ m < 2 ^ K := by exact_mod_cast h
  have hP : (0 : ℤ) < 2 ^ K := by positivity
  have h2 : (0 : ℤ) ≤ 2 ^ m := by positivity
  rcases (show m = 1 ∨ m = 2 ∨ 3 ≤ m by omega) with rfl | rfl | h3
  · norm_num
  · norm_num at h' ⊢; linarith
  · have hm3 : (3 : ℤ) ≤ m := by exact_mod_cast h3
    nlinarith [mul_nonneg (sub_nonneg.2 hm3) hP.le]

/-- **A point in every window**: `x = (3^m − 2^m)/(2^K − 3^m)` has `3^m − 2^m ≤ x D` and `(3x + 1) D ≤ m 2^K`. -/
theorem window_point {K m : ℕ} (hm : 1 ≤ m) (h : 3 ^ m < 2 ^ K) :
    let D : ℚ := 2 ^ K - 3 ^ m
    let x : ℚ := (3 ^ m - 2 ^ m) / D
    (3 : ℚ) ^ m - 2 ^ m ≤ x * D ∧ (3 * x + 1) * D ≤ m * 2 ^ K := by
  intro D x
  have hD : (0 : ℚ) < D := by
    have : (3 : ℚ) ^ m < 2 ^ K := by exact_mod_cast h
    show (0 : ℚ) < 2 ^ K - 3 ^ m; linarith
  have hx : x * D = 3 ^ m - 2 ^ m := div_mul_cancel₀ _ hD.ne'
  have w := window_nonempty hm h
  have w' : (2 : ℚ) * 3 ^ m - 3 * 2 ^ m ≤ ((m : ℚ) - 1) * 2 ^ K := by exact_mod_cast w
  refine ⟨hx.ge, ?_⟩
  have : (3 * x + 1) * D = 3 * (x * D) + D := by ring
  rw [this, hx]
  show 3 * ((3 : ℚ) ^ m - 2 ^ m) + (2 ^ K - 3 ^ m) ≤ m * 2 ^ K
  linarith

/-! ## 3. The window against the convergents -/

/-- **Either the least element is below `2m²`, or `K/m` is a convergent of `log₂ 3`.** -/
theorem convergent_or_small {n₀ K : ℕ} (hn : 0 < n₀) (hK0 : 0 < K) (hK : orbit n₀ K = n₀)
    (hmin : ∀ i ∈ range K, n₀ ≤ orbit n₀ i) :
    n₀ < 2 * (oddSteps n₀ K).card ^ 2 ∨ ∃ j, ((K : ℚ) / (oddSteps n₀ K).card) = logRatio.convergent j := by
  by_cases h : 2 * (oddSteps n₀ K).card ^ 2 ≤ n₀
  · exact Or.inr (RH.CollatzTable.cycle_convergent hn hK0 hK hmin h)
  · exact Or.inl (by omega)

/-- **Below `2m²` the heat is at least about `1/(2m²)`.** -/
theorem small_heat {n₀ K : ℕ} (hn : 0 < n₀) (hK0 : 0 < K) (hK : orbit n₀ K = n₀) (hs : n₀ < 2 * (oddSteps n₀ K).card ^ 2) :
    1 - ((2 : ℝ) / 3) ^ (oddSteps n₀ K).card < 2 * (oddSteps n₀ K).card ^ 2 * (exp (logForm K (oddSteps n₀ K).card) - 1) := by
  have w := cycle_window_exp hn hK0 hK
  have hlt := (three_pow_lt_two_pow hn hK0 hK).2
  have hpos : 0 < exp (logForm K (oddSteps n₀ K).card) - 1 := by
    rw [exp_logForm, sub_pos, one_lt_div (by positivity)]; exact_mod_cast hlt
  have hs' : (n₀ : ℝ) < 2 * (oddSteps n₀ K).card ^ 2 := by exact_mod_cast hs
  nlinarith

/-- **At a convergent the heat is at most `m log 2/(d_j d_{j+1})`**, `d` the denominators of the continued fraction of `log₂ 3`. -/
theorem convergent_heat {K m : ℕ} (j : ℕ) (hc : ((K : ℚ) / m) = logRatio.convergent j) (hm : 0 < m) :
    logForm K m ≤ m * log 2 / ((GenContFract.of logRatio).dens j * (GenContFract.of logRatio).dens (j + 1)) := by
  have hnt : ¬ (GenContFract.of logRatio).TerminatedAt j := fun ht => by
    obtain ⟨q, hq⟩ := (GenContFract.terminates_iff_rat logRatio).1 ⟨j, ht⟩
    exact RH.CollatzTable.logRatio_irrational ⟨q, hq.symm⟩
  have hb := GenContFract.abs_sub_convs_le hnt
  rw [Real.convs_eq_convergent] at hb
  have hcR : ((K : ℝ) / m) = (logRatio.convergent j : ℝ) := by
    have := congrArg (fun q : ℚ => (q : ℝ)) hc; push_cast at this; exact this
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have l2 : 0 < log 2 := log_pos (by norm_num)
  have eL : logForm K m = (K - m * logRatio) * log 2 := by
    rw [logForm, logRatio]; field_simp
  have eK : (K : ℝ) - m * logRatio = m * ((logRatio.convergent j : ℝ) - logRatio) := by
    rw [← hcR]; field_simp
  rw [eL, eK, div_eq_mul_one_div (m * log 2)]
  have : (logRatio.convergent j : ℝ) - logRatio ≤ |logRatio - (logRatio.convergent j : ℝ)| := by
    rw [abs_sub_comm]; exact le_abs_self _
  calc (m : ℝ) * ((logRatio.convergent j : ℝ) - logRatio) * log 2
      ≤ m * |logRatio - (logRatio.convergent j : ℝ)| * log 2 := by gcongr
    _ ≤ m * (1 / ((GenContFract.of logRatio).dens j * (GenContFract.of logRatio).dens (j + 1))) * log 2 := by gcongr
    _ = _ := by ring

/-- **At a convergent the window bounds the least element from below by the next denominator**:
`1 − (2/3)^m ≤ n₀ (exp (m log 2/(d_j d_{j+1})) − 1)`, so `n₀` is at least about `d_j d_{j+1}/(m log 2)`. -/
theorem convergent_least {n₀ K : ℕ} (hn : 0 < n₀) (hK0 : 0 < K) (hK : orbit n₀ K = n₀) (j : ℕ)
    (hc : ((K : ℚ) / (oddSteps n₀ K).card) = logRatio.convergent j) :
    1 - ((2 : ℝ) / 3) ^ (oddSteps n₀ K).card ≤
      n₀ * (exp ((oddSteps n₀ K).card * log 2 /
        ((GenContFract.of logRatio).dens j * (GenContFract.of logRatio).dens (j + 1))) - 1) := by
  have w := cycle_window_exp hn hK0 hK
  have hm : 0 < (oddSteps n₀ K).card := Finset.card_pos.2 (three_pow_lt_two_pow hn hK0 hK).1
  have hh := convergent_heat j hc hm
  refine w.trans ?_
  gcongr

/-- **The least element against the convergents**: either `n₀ < 2m²`, or `K/m` is a convergent `p_j/q_j` and `n₀` is at least about
`d_j d_{j+1}/(m log 2)`. -/
theorem least_lower_bound {n₀ K : ℕ} (hn : 0 < n₀) (hK0 : 0 < K) (hK : orbit n₀ K = n₀) (hmin : ∀ i ∈ range K, n₀ ≤ orbit n₀ i) :
    n₀ < 2 * (oddSteps n₀ K).card ^ 2 ∨ ∃ j, ((K : ℚ) / (oddSteps n₀ K).card) = logRatio.convergent j ∧
      1 - ((2 : ℝ) / 3) ^ (oddSteps n₀ K).card ≤
        n₀ * (exp ((oddSteps n₀ K).card * log 2 /
          ((GenContFract.of logRatio).dens j * (GenContFract.of logRatio).dens (j + 1))) - 1) := by
  rcases convergent_or_small hn hK0 hK hmin with h | ⟨j, hj⟩
  · exact Or.inl h
  · exact Or.inr ⟨j, hj, convergent_least hn hK0 hK j hj⟩

/-- **The heat from both ends**: `n₀^m 2^K ≤ (3n₀ + 1)^m` at the least point and `(3N + 1)^m ≤ N^m 2^K` at the largest. -/
theorem heat_bounds {n K n₀ N : ℕ} (hn : 0 < n) (hK : orbit n K = n) (h₀ : ∀ i, n₀ ≤ orbit n i) (hN : ∀ i, orbit n i ≤ N) :
    n₀ ^ (oddSteps n K).card * 2 ^ K ≤ (3 * n₀ + 1) ^ (oddSteps n K).card ∧
      (3 * N + 1) ^ (oddSteps n K).card ≤ N ^ (oddSteps n K).card * 2 ^ K := by
  have h := heat_product hn hK
  have hP := prod_odd_pos (K := K) hn
  constructor
  · -- `(3x + 1) n₀ ≤ (3n₀ + 1) x` for `x ≥ n₀`
    have hle : ∏ i ∈ oddSteps n K, ((3 * orbit n i + 1) * n₀) ≤ ∏ i ∈ oddSteps n K, ((3 * n₀ + 1) * orbit n i) :=
      prod_le_prod (fun i _ => Nat.zero_le _) fun i _ => by have := h₀ i; nlinarith
    rw [prod_mul_distrib, prod_mul_distrib, prod_const, prod_const, ← h] at hle
    have : n₀ ^ (oddSteps n K).card * 2 ^ K * ∏ i ∈ oddSteps n K, orbit n i ≤
        (3 * n₀ + 1) ^ (oddSteps n K).card * ∏ i ∈ oddSteps n K, orbit n i := by
      calc _ = 2 ^ K * (∏ i ∈ oddSteps n K, orbit n i) * n₀ ^ (oddSteps n K).card := by ring
        _ ≤ _ := hle
    exact Nat.le_of_mul_le_mul_right this hP
  · -- `(3N + 1) x ≤ (3x + 1) N` for `x ≤ N`
    have hle : ∏ i ∈ oddSteps n K, ((3 * N + 1) * orbit n i) ≤ ∏ i ∈ oddSteps n K, ((3 * orbit n i + 1) * N) :=
      prod_le_prod (fun i _ => Nat.zero_le _) fun i _ => by have := hN i; nlinarith
    rw [prod_mul_distrib, prod_mul_distrib, prod_const, prod_const, ← h] at hle
    have : (3 * N + 1) ^ (oddSteps n K).card * ∏ i ∈ oddSteps n K, orbit n i ≤
        N ^ (oddSteps n K).card * 2 ^ K * ∏ i ∈ oddSteps n K, orbit n i := by
      calc _ ≤ 2 ^ K * (∏ i ∈ oddSteps n K, orbit n i) * N ^ (oddSteps n K).card := hle
        _ = _ := by ring
    exact Nat.le_of_mul_le_mul_right this hP

/-- **And its runs**: `2^m ≤ (2m²)^{(3^r − 1)/2}`. -/
theorem small_runs {n₀ : ℕ} {R : List (ℕ × ℕ)} (hruns : RunsFrom n₀ 0 R) (hs : n₀ + 1 ≤ 2 * runOdd R ^ 2) :
    2 ^ runOdd R ≤ (2 * runOdd R ^ 2) ^ runExp R.length := by
  have h := runs_chain R 0 hruns
  rw [orbit_zero] at h
  exact h.trans (Nat.pow_le_pow_left hs _)

/-! ## 4. The window against the residues -/

/-- **The 3-adic end carries the 2-adic start's information**: for a run of `k` odd steps, `3^k ≤ y + 1 ↔ 2^k ≤ x + 1`. -/
theorem three_adic_iff_two_adic {n k : ℕ} (h : ∀ i < k, orbit n i % 2 = 1) : 3 ^ k ≤ orbit n k + 1 ↔ 2 ^ k ≤ n + 1 := by
  have e := odd_run h
  constructor
  · intro h3
    have : 3 ^ k * 2 ^ k ≤ 3 ^ k * (n + 1) := by
      rw [← e, mul_comm (3 ^ k)]; exact Nat.mul_le_mul_left _ h3
    exact Nat.le_of_mul_le_mul_left this (by positivity)
  · intro h2
    have : 2 ^ k * 3 ^ k ≤ 2 ^ k * (orbit n k + 1) := by
      rw [e, mul_comm (2 ^ k)]; exact Nat.mul_le_mul_left _ h2
    exact Nat.le_of_mul_le_mul_left this (by positivity)

/-- **The 2-adic product against the largest point**: `2^m ≤ (N + 1)^r`. -/
theorem runs_two_adic_max {n N : ℕ} (hN : ∀ j, orbit n j ≤ N) :
    ∀ (R : List (ℕ × ℕ)) (u : ℕ), RunsFrom n u R → 2 ^ runOdd R ≤ (N + 1) ^ R.length
  | [], _, _ => by simp [runOdd]
  | (k, l) :: R, u, ⟨hk, _, ho, he, hR⟩ => by
    have f := (run_facts hk ho he).2.2.1
    have ih := runs_two_adic_max hN R (u + k + l) hR
    rw [runOdd, pow_add, List.length_cons, pow_succ']
    exact Nat.mul_le_mul (f.trans (Nat.succ_le_succ (hN u))) ih

/-- **The 3-adic product against the largest point**: `3^m ≤ (N + 1)^r`. -/
theorem runs_three_adic_max {n N : ℕ} (hN : ∀ j, orbit n j ≤ N) :
    ∀ (R : List (ℕ × ℕ)) (u : ℕ), RunsFrom n u R → 3 ^ runOdd R ≤ (N + 1) ^ R.length
  | [], _, _ => by simp [runOdd]
  | (k, l) :: R, u, ⟨_, _, ho, _, hR⟩ => by
    have ho' : ∀ i < k, orbit (orbit n u) i % 2 = 1 := fun i hi => by rw [← orbit_add_steps]; exact ho i hi
    have f := run_end_ge ho'
    rw [← orbit_add_steps] at f
    have ih := runs_three_adic_max hN R (u + k + l) hR
    rw [runOdd, pow_add, List.length_cons, pow_succ']
    exact Nat.mul_le_mul (f.trans (Nat.succ_le_succ (hN (u + k)))) ih

/-- **The window at the largest point**: `2^m N (2^K − 3^m) < 2^K 3^m`. -/
theorem max_window {N K : ℕ} (hK : orbit N K = N) :
    2 ^ (oddSteps N K).card * (N * (2 ^ K - 3 ^ (oddSteps N K).card)) < 2 ^ K * 3 ^ (oddSteps N K).card := by
  have w := (cycle_window hK).2
  have : 0 < 2 ^ K * 2 ^ (oddSteps N K).card := by positivity
  omega

/-! ## 5. The window against the deficit -/

/-- **The two Collatz steps fail to commute by one unit in the corner.** -/
theorem letter_comm : letter true * letter false - letter false * letter true = !![0, 1; 0, 0] := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [letter]

/-- **Two patterns with the same counts differ only in the corner.** -/
theorem holo_sub_same_count {ε ε' : ℕ → Bool} {K : ℕ} (h : patOdd ε K = patOdd ε' K) :
    holo ε K - holo ε' K = !![0, (patGap ε K : ℤ) - patGap ε' K; 0, 0] := by
  rw [holo_eq, holo_eq, h]
  ext i j; fin_cases i <;> fin_cases j <;> simp

/-- **Against a closing pattern with the same counts**, a pattern closes exactly when the gap divides the difference of corners. -/
theorem same_count_cycle_iff {ε ε' : ℕ → Bool} {K : ℕ} (hlt : 3 ^ patOdd ε K < 2 ^ K) (h : patOdd ε K = patOdd ε' K)
    (hε : ∃ N : ℕ, orbit N K = N ∧ ∀ i < K, (orbit N i % 2 = 1 ↔ ε i = true)) :
    (∃ N : ℕ, orbit N K = N ∧ ∀ i < K, (orbit N i % 2 = 1 ↔ ε' i = true)) ↔
      ((2 : ℤ) ^ K - 3 ^ patOdd ε K) ∣ ((patGap ε K : ℤ) - patGap ε' K) := by
  have dε := (pattern_cycle_iff ε hlt).1 hε
  rw [pattern_cycle_iff ε' (h ▸ hlt), ← h]
  constructor
  · intro d; exact dvd_sub dε d
  · intro d; have := dvd_sub dε d; simpa using this

end RH.CollatzWindow
