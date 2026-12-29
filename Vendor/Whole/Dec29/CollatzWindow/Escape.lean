import Vendor.Whole.Dec29.CollatzWindow.Interference

/-!
# The escape half, pointwise: an orbit that never reaches 1 winds round the cusp at near-critical speed forever

Tom, 2026-12-29: "Divergence half. Turn to the escape half: a pointwise statement that no single orbit climbs into the cusp".

**What was there.** The least value of an orbit that never reaches 1 is at least 2 and never drops (`RH.Collatz.least_not_drops`), and the
numbers that never drop have density zero (`density_not_drops`, §138): the averaged statement, the Collatz form of Root I's
`noEscape` (no mass escapes up the cusp). `NoDivergence` (§132). The second law from the least point (`second_law_least`, §300). The
billiard word of a pattern links the trefoil `2c_k − k` times (`RH.CollatzKnot.bword_turns_links`, §270). Every cycle has `3^m < 2^K`.

**1. The kernel's check.** `reachesOne`, `reachesOne_spec`; **`checkUpTo_eq`**: every `n ≤ 1199` reaches `1` within 300 steps (the
longest takes 115), evaluated by `decide +kernel`; **`verified`**. **`escape_avoids_small`**: an orbit that never reaches 1 never
visits a number up to 1199.

**2. The second law of an escape.** **`escape_least`**: such an orbit has a point `x ≥ 1200` that no later point goes below.
**`escape_second_law`**: read from `x`, every prefix has `2^k x^{c_k} ≤ (3x + 1)^{c_k}`.

**3. Its winding round the cusp.** **`winding_of_second_law`**: then `2c_k − k ≥ k (2 log 2/log (3 + 1/x) − 1)`.
**`escape_winds`**: for every `n` whose orbit never reaches 1 there is a point `x ≥ 1200` on it whose billiard path links the trefoil
`2c_k − k` times in its first `k` steps, and `2c_k − k ≥ k (2 log 2/log (3 + 1/1200) − 1)` at every `k`: at least `0.26154 k`.
**`divergent_winds`**: in particular every unbounded orbit does.

**4. Against the cycles.** **`cycle_below_critical`**: every cycle has `2m − K < K (2 log 2/log 3 − 1)`: its winding per step is below the
critical rate `2/log₂ 3 − 1 = 0.26186`.

**5. The same check closes the small cycles.** **`smallGapCheck_eq`**: for `m ≤ 74`, `K ≤ 148`, `3^m < 2^K`, `m 2^K < 3601 (2^K − 3^m)`
(kernel). **`small_cycles`**: so by the edge (`cycle_gap`) a cycle with at most 74 odd steps has its least point below 1200, which reaches
1: no nontrivial cycle has at most 74 odd steps, whatever its runs. **`chargedTwist_small`**: the charged twist for every pattern with
at most 74 odd steps.

**What it teaches.** On the billiard an escaping orbit is a path that winds round the cusp, linking the trefoil, at a rate of at least
`0.26154` per step at every prefix, read from its lowest point; the critical rate is `2/log₂ 3 − 1 = 0.26186`, which no cycle reaches
on average. So an escape would have to hold its winding within `0.0004` of the critical rate forever, prefix by prefix. The averaged
statement, that almost no number does this, is in the tree (`density_not_drops`); the pointwise one, that no number does, is the
escape half of the conjecture, and it is not proved here.

**Triviality check.** `checkUpTo_eq` is an evaluation; `escape_avoids_small` and `escape_least` are `verified` and `least_not_drops`;
`escape_second_law` is `second_law_least`; `winding_of_second_law` is the logarithm of it; `cycle_below_critical` is `3^m < 2^K`.
`small_cycles` is the edge against the check. **Not here:** `NoDivergence`; any bound on the height of an orbit in terms of its
start; the charged twist above 74 odd steps.
-/

set_option autoImplicit false

noncomputable section

namespace RH.CollatzWindow

open Finset Real RH.Collatz

/-! ## 1. The kernel's check -/

/-- Does the orbit of `n` reach `1` within `fuel` steps? -/
def reachesOne : ℕ → ℕ → Bool
  | _, 0 => false
  | n, fuel + 1 => n == 1 || reachesOne (T n) fuel

theorem orbit_succ' (n k : ℕ) : orbit n (k + 1) = orbit (T n) k := by
  rw [show k + 1 = 1 + k by ring, orbit_add_steps, orbit_succ, orbit_zero]

theorem reachesOne_spec : ∀ fuel n, reachesOne n fuel = true → ∃ k, orbit n k = 1
  | 0, n, h => by simp [reachesOne] at h
  | fuel + 1, n, h => by
    simp only [reachesOne, Bool.or_eq_true, beq_iff_eq] at h
    rcases h with h | h
    · exact ⟨0, by rw [orbit_zero, h]⟩
    · obtain ⟨k, hk⟩ := reachesOne_spec fuel (T n) h
      exact ⟨k + 1, by rw [orbit_succ', hk]⟩

/-- Every `n` from 1 to 1199 reaches `1` within 300 steps. -/
def checkUpTo : Bool := (List.range 1199).all fun i => reachesOne (i + 1) 300

theorem checkUpTo_eq : checkUpTo = true := by decide +kernel

/-- **Every `n ≤ 1199` reaches 1.** -/
theorem verified {n : ℕ} (h1 : 1 ≤ n) (h2 : n ≤ 1199) : ∃ k, orbit n k = 1 := by
  have h := checkUpTo_eq
  unfold checkUpTo at h
  rw [List.all_eq_true] at h
  have := h (n - 1) (List.mem_range.2 (by omega))
  rw [show n - 1 + 1 = n by omega] at this
  exact reachesOne_spec 300 n this

/-- **An orbit that never reaches 1 never visits a number up to 1199.** -/
theorem escape_avoids_small {n : ℕ} (hn : 0 < n) (h1 : ∀ k, orbit n k ≠ 1) (j : ℕ) : 1199 < orbit n j := by
  by_contra h
  push Not at h
  obtain ⟨k, hk⟩ := verified (orbit_pos hn j) h
  exact h1 (j + k) (by rw [orbit_add_steps, hk])

/-! ## 2. The second law of an escape -/

/-- **The least point of an escape**: at least 1200, and no later point goes below it. -/
theorem escape_least {n : ℕ} (hn : 0 < n) (h1 : ∀ k, orbit n k ≠ 1) :
    ∃ i, 1200 ≤ orbit n i ∧ ∀ j, orbit n i ≤ orbit (orbit n i) j := by
  obtain ⟨i, -, -, hmin⟩ := least_not_drops hn h1
  exact ⟨i, escape_avoids_small hn h1 i, fun j => by rw [← orbit_add_steps]; exact hmin (i + j)⟩

/-- **The second law of an escape**: read from its least point `x ≥ 1200`, every prefix has `2^k x^{c_k} ≤ (3x + 1)^{c_k}`. -/
theorem escape_second_law {n : ℕ} (hn : 0 < n) (h1 : ∀ k, orbit n k ≠ 1) :
    ∃ i, 1200 ≤ orbit n i ∧ ∀ k, 2 ^ k * orbit n i ^ (oddSteps (orbit n i) k).card ≤
      (3 * orbit n i + 1) ^ (oddSteps (orbit n i) k).card := by
  obtain ⟨i, hx, hmin⟩ := escape_least hn h1
  exact ⟨i, hx, second_law_least (by omega) hmin⟩

/-! ## 3. Its winding round the cusp -/

/-- **The second law as winding**: `2^k x^c ≤ (3x + 1)^c` gives `2c − k ≥ k (2 log 2/log (3 + 1/x) − 1)`. -/
theorem winding_of_second_law {x k c : ℕ} (hx : 0 < x) (h : 2 ^ k * x ^ c ≤ (3 * x + 1) ^ c) :
    (k : ℝ) * (2 * log 2 / log (3 + 1 / (x : ℝ)) - 1) ≤ 2 * c - k := by
  have hx' : (0 : ℝ) < x := by exact_mod_cast hx
  have hL : 0 < log (3 + 1 / (x : ℝ)) := log_pos (by have h0 : (0 : ℝ) < 1 / (x : ℝ) := (by positivity); linarith)
  have hR : ((2 : ℝ) ^ k) ≤ (3 + 1 / (x : ℝ)) ^ c := by
    have hc : ((2 : ℝ) ^ k * (x : ℝ) ^ c) ≤ (3 * (x : ℝ) + 1) ^ c := by exact_mod_cast h
    have e : (3 * (x : ℝ) + 1) ^ c = (3 + 1 / (x : ℝ)) ^ c * (x : ℝ) ^ c := by
      rw [← mul_pow]; congr 1; field_simp
    rw [e] at hc
    exact le_of_mul_le_mul_right hc (by positivity)
  have hlog : (k : ℝ) * log 2 ≤ c * log (3 + 1 / (x : ℝ)) := by
    have := Real.log_le_log (by positivity) hR
    rwa [Real.log_pow, Real.log_pow] at this
  have : (k : ℝ) * (2 * log 2 / log (3 + 1 / (x : ℝ))) ≤ 2 * c := by
    rw [mul_div_assoc', div_le_iff₀ hL]; nlinarith
  linarith

/-- **An orbit that never reaches 1 winds round the cusp at near-critical speed forever**: it has a point `x ≥ 1200` whose
billiard path links the trefoil `2c_k − k` times in its first `k` steps, with `2c_k − k ≥ k (2 log 2/log (3 + 1/1200) − 1)`. -/
theorem escape_winds {n : ℕ} (hn : 0 < n) (h1 : ∀ k, orbit n k ≠ 1) :
    ∃ x, 1200 ≤ x ∧ (∃ i, orbit n i = x) ∧ ∀ k,
      RH.EraKnot.Turns (RH.CollatzKnot.bword (natPat x) k) (2 * ((oddSteps x k).card : ℤ) - k) ∧
      RH.GhysLink.Links (RH.CollatzKnot.bword (natPat x) k) (2 * ((oddSteps x k).card : ℤ) - k) ∧
      (k : ℝ) * (2 * log 2 / log (3 + 1 / (1200 : ℝ)) - 1) ≤ 2 * (oddSteps x k).card - k := by
  obtain ⟨i, hx, hlaw⟩ := escape_second_law hn h1
  refine ⟨orbit n i, hx, ⟨i, rfl⟩, fun k => ?_⟩
  have hTL := RH.CollatzKnot.bword_turns_links (natPat (orbit n i)) k
  rw [patOdd_natPat] at hTL
  refine ⟨hTL.1, hTL.2, ?_⟩
  have hw := winding_of_second_law (by omega) (hlaw k)
  refine le_trans ?_ hw
  have hx' : (1200 : ℝ) ≤ orbit n i := by exact_mod_cast hx
  have hL1 : 0 < log (3 + 1 / (orbit n i : ℝ)) := log_pos (by have h0 : (0 : ℝ) < 1 / (orbit n i : ℝ) := (by positivity); linarith)
  have hmono : log (3 + 1 / (orbit n i : ℝ)) ≤ log (3 + 1 / (1200 : ℝ)) := by
    apply Real.log_le_log (by positivity)
    have : 1 / (orbit n i : ℝ) ≤ 1 / 1200 := one_div_le_one_div_of_le (by norm_num) hx'
    linarith
  have hk : (0 : ℝ) ≤ k := by positivity
  have h2 : 2 * log 2 / log (3 + 1 / (1200 : ℝ)) ≤ 2 * log 2 / log (3 + 1 / (orbit n i : ℝ)) :=
    div_le_div_of_nonneg_left (by positivity) hL1 hmono
  nlinarith

/-- **Every unbounded orbit winds that way.** -/
theorem divergent_winds {n : ℕ} (hn : 0 < n) (hunb : ¬ ∃ B, ∀ k, orbit n k ≤ B) :
    ∃ x, 1200 ≤ x ∧ (∃ i, orbit n i = x) ∧ ∀ k : ℕ,
      (k : ℝ) * (2 * log 2 / log (3 + 1 / (1200 : ℝ)) - 1) ≤ 2 * (oddSteps x k).card - k := by
  have h1 : ∀ k, orbit n k ≠ 1 := by
    intro k hk
    apply hunb
    refine ⟨(range (k + 1)).sup (orbit n) + 2, fun j => ?_⟩
    rcases le_or_gt j k with hj | hj
    · have : orbit n j ≤ (range (k + 1)).sup (orbit n) := le_sup (f := orbit n) (mem_range.2 (by omega))
      omega
    · have := orbit_after_one hk (j - k)
      rw [show k + (j - k) = j by omega] at this
      omega
  obtain ⟨x, hx, hi, hall⟩ := escape_winds hn h1
  exact ⟨x, hx, hi, fun k => (hall k).2.2⟩

/-! ## 4. Against the cycles -/

/-- **Every cycle winds below the critical rate**: `2m − K < K (2 log 2/log 3 − 1)`. -/
theorem cycle_below_critical {n K : ℕ} (hn : 0 < n) (hK0 : 0 < K) (hK : orbit n K = n) :
    (2 * (oddSteps n K).card - K : ℝ) < K * (2 * log 2 / log 3 - 1) := by
  have hlt := (three_pow_lt_two_pow hn hK0 hK).2
  have h3 : 0 < log (3 : ℝ) := log_pos (by norm_num)
  have hl : ((oddSteps n K).card : ℝ) * log 3 < K * log 2 := by
    have : ((3 : ℝ) ^ (oddSteps n K).card) < 2 ^ K := by exact_mod_cast hlt
    have := Real.log_lt_log (by positivity) this
    rwa [Real.log_pow, Real.log_pow] at this
  have : 2 * ((oddSteps n K).card : ℝ) < K * (2 * log 2 / log 3) := by
    rw [mul_div_assoc', lt_div_iff₀ h3]; nlinarith
  linarith

/-! ## 5. The same check closes every cycle with at most 74 odd steps -/

/-- For every `m ≤ 74` and `K ≤ 148` with `3^m < 2^K`: `m 2^K < 3601 (2^K − 3^m)`. -/
def smallGapCheck : Bool :=
  (List.range 75).all fun m => (List.range 149).all fun K => decide (3 ^ m < 2 ^ K → m * 2 ^ K < 3601 * (2 ^ K - 3 ^ m))

theorem smallGapCheck_eq : smallGapCheck = true := by decide +kernel

/-- **No nontrivial cycle has at most 74 odd steps**, whatever its runs: by the edge its least point is below 1200, and every number
up to 1199 reaches 1. -/
theorem small_cycles {n K : ℕ} (hn : 0 < n) (hK0 : 0 < K) (hK : orbit n K = n) (hm : (oddSteps n K).card ≤ 74) :
    n = 1 ∨ n = 2 := by
  obtain ⟨t, ht, htmin⟩ := Finset.exists_min_image (range K) (orbit n) ⟨0, mem_range.2 hK0⟩
  have h₀ : ∀ i ∈ range K, orbit n t ≤ orbit n i := fun i hi => htmin i hi
  have hgap := cycle_gap hn hK h₀
  have hlt := (three_pow_lt_two_pow hn hK0 hK).2
  have hK2 := K_le_two_m hn hK
  have hsmall : orbit n t ≤ 1199 := by
    by_contra hc
    push Not at hc
    have hchk := smallGapCheck_eq
    unfold smallGapCheck at hchk
    rw [List.all_eq_true] at hchk
    have h1 := hchk (oddSteps n K).card (List.mem_range.2 (by omega))
    rw [List.all_eq_true] at h1
    have h2 := h1 K (List.mem_range.2 (by omega))
    rw [decide_eq_true_eq] at h2
    have h3 := h2 hlt
    have : 3601 * (2 ^ K - 3 ^ (oddSteps n K).card) ≤ (3 * orbit n t + 1) * (2 ^ K - 3 ^ (oddSteps n K).card) :=
      Nat.mul_le_mul_right _ (by omega)
    omega
  obtain ⟨k, hk0⟩ := verified (orbit_pos hn t) hsmall
  have hk : orbit n (t + k) = 1 := by rw [orbit_add_steps]; exact hk0
  have hq := orbit_after_one hk (K * (t + k + 1) - (t + k))
  have hle : t + k ≤ K * (t + k + 1) := by nlinarith
  rw [show t + k + (K * (t + k + 1) - (t + k)) = K * (t + k + 1) by omega, orbit_mod hK, Nat.mul_mod_right,
    orbit_zero] at hq
  exact hq

/-- **The charged twist for every pattern with at most 74 odd steps.** -/
theorem chargedTwist_small {ε : ℕ → Bool} {K : ℕ} (hm : 0 < patOdd ε K) (h74 : patOdd ε K ≤ 74)
    (hlt : 3 ^ patOdd ε K < 2 ^ K) (hK : K < 2 * patOdd ε K) : ¬ TwistTrivial ε K := by
  intro ht
  obtain ⟨N, hN0, hN, hcard, -⟩ := pattern_point hm ((twist_iff_closes ε hlt).1 ht)
  have hK0 : 0 < K := by
    rcases Nat.eq_zero_or_pos K with h | h
    · subst h; simp at hlt
    · exact h
  have h12 := small_cycles hN0 hK0 hN (by rw [hcard]; exact h74)
  have := (knot_zero_iff hN0 hK0 hN).2 h12
  omega

end RH.CollatzWindow
