import Vendor.Whole.Dec29.CollatzWindow.Escape

/-!
# The check raised to a million: no nontrivial cycle has fewer than 2966 odd steps

Tom, 2026-12-29: "Raise the check. Extend the kernel check past 1199 to lift the small-cycle bound above 74 odd steps".

**What was there.** `verified` (§309): every `n ≤ 1199` reaches 1, by following each orbit down to 1 in the kernel; `small_cycles`:
with the edge `cycle_gap` (§132, `(3n₀ + 1)(2^K − 3^m) ≤ m 2^K` for the least point `n₀` of a cycle) no nontrivial cycle has at most
74 odd steps. `escape_winds`: an orbit that never reaches 1 winds from its least point at rate at least `2 log 2/log (3 + 1/1200) − 1`.

**1. The drop.** Following each orbit to 1 costs the length of the orbit; following it only until it first falls below its start
costs the stopping time, which is short (at most 176 steps for every start up to a million, at stdout; the kernel allows 300). `drops`, **`drops_spec`**. Then strong
induction: **`reach_of_drops`**: if every `2 ≤ n ≤ N` falls below itself, every `1 ≤ n ≤ N` reaches 1.

**2. Three classes by hand, one by the kernel.** An even `n ≥ 2` falls in one step (**`even_drops`**); `n = 4j + 1` with `j ≥ 1`
goes to `6j + 2` and then `3j + 1` (**`one_mod_four_drops`**). Only `n ≡ 3 (mod 4)` is left to the kernel: **`block_0` … `block_7`**,
eight blocks of 31250 starts each, evaluated by `decide +kernel`, cover every `n = 4j + 3 < 10^6`. **`all_drop`**,
**`verified_million`**: every `n ≤ 10^6` reaches 1.

**3. The edge, once per number of odd steps.** The edge bound `m 2^K/(2^K − 3^m)` decreases in `K` (**`gap_step`**, **`gap_mono`**),
so for each `m` only the least `K` with `3^m < 2^K` needs checking. **`pairCheck_eq`**: for every `1 ≤ m ≤ 2965`, at that `K`,
`m 2^K < 3000004 (2^K − 3^m)` (kernel); **`pairCheck_spec`** extends it to every `K` with `3^m < 2^K`.

**4. The cycles.** **`cycle_trivial_of_reach`**: if every number up to `B` reaches 1 and `m 2^K < c (2^K − 3^m)` with `c ≤ 3B + 4`, the cycle is
`1 → 2 → 1`. **`cycles_million`**: no nontrivial cycle has at most 2965 odd steps; **`cycle_long`**: every nontrivial cycle has at least
2966 odd steps and at least 4701 steps. **`chargedTwist_million`**: the charged twist for every pattern with at most 2965 odd steps.

**5. The escape.** **`escape_avoids_million`**: an orbit that never reaches 1 never visits a number up to `10^6`;
**`escape_winds_million`**: from its least point `x > 10^6` it winds round the cusp at rate at least `2 log 2/log (3 + 1/1000001) − 1`
at every prefix, `0.2618591…`, against the critical rate `2/log₂ 3 − 1 = 0.2618595…` that no cycle reaches (`cycle_below_critical`).

**What it teaches.** The first `m` the check cannot pass is where `m log₂ 3` falls just short of a whole number: `971 log₂ 3 =
1538.9986`, `2966 log₂ 3 = 4700.9988`. There the gap `2^K − 3^m` is smallest against `3^m`, the edge allows the highest least point,
and a cycle has the most room. The finite check climbs by the continued fraction of `log₂ 3`, as the window theorems (§281) say it
must: raising `N` tenfold moved the bound from 970 to 2965 odd steps. An escape's winding is pinned within `4 · 10^-7` of the critical
rate at every prefix. (The `10^5` figure, 970, is at stdout.)

**Triviality check.** `block_i` and `pairCheck_eq` are evaluations; the rest is the edge, monotonicity in `K` and strong induction.
Published computer searches go far higher (every start below `2^68` falls); the point here is that this check is kernel-checked in
the tree. **Not here:** `NoDivergence`; the charged twist above 2965 odd steps.
-/

set_option autoImplicit false

noncomputable section

namespace RH.CollatzWindow

open Finset Real RH.Collatz

/-! ## 1. The drop -/

/-- Does the orbit through `y` fall below `n` within `fuel` steps? -/
def drops (n : ℕ) : ℕ → ℕ → Bool
  | _, 0 => false
  | y, fuel + 1 => decide (y < n) || drops n (T y) fuel

theorem drops_spec (n : ℕ) : ∀ fuel y, drops n y fuel = true → ∃ k, orbit y k < n
  | 0, y, h => by simp [drops] at h
  | fuel + 1, y, h => by
    simp only [drops, Bool.or_eq_true, decide_eq_true_eq] at h
    rcases h with h | h
    · exact ⟨0, by rw [orbit_zero]; exact h⟩
    · obtain ⟨k, hk⟩ := drops_spec n fuel (T y) h
      exact ⟨k + 1, by rw [orbit_succ']; exact hk⟩

/-- **Strong induction**: if every `2 ≤ n ≤ N` falls below itself, every `1 ≤ n ≤ N` reaches 1. -/
theorem reach_of_drops {N : ℕ} (hd : ∀ n, 2 ≤ n → n ≤ N → ∃ k, orbit n k < n) :
    ∀ n, 1 ≤ n → n ≤ N → ∃ k, orbit n k = 1 := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro h1 hN
    rcases Nat.lt_or_ge n 2 with h | h
    · exact ⟨0, by rw [orbit_zero]; omega⟩
    · obtain ⟨k, hk⟩ := hd n h hN
      obtain ⟨j, hj⟩ := ih (orbit n k) hk (orbit_pos (by omega) k) (by omega)
      exact ⟨k + j, by rw [orbit_add_steps, hj]⟩

/-! ## 2. Three classes by hand, one by the kernel -/

/-- An even `n ≥ 2` falls in one step. -/
theorem even_drops {n : ℕ} (h2 : 2 ≤ n) (he : n % 2 = 0) : ∃ k, orbit n k < n :=
  ⟨1, by rw [orbit_succ, orbit_zero]; unfold T; rw [if_pos he]; omega⟩

/-- `n = 4j + 1` with `j ≥ 1` goes to `6j + 2` and then to `3j + 1`. -/
theorem one_mod_four_drops {n : ℕ} (h2 : 2 ≤ n) (h1 : n % 4 = 1) : ∃ k, orbit n k < n := by
  refine ⟨2, ?_⟩
  rw [orbit_succ, orbit_succ, orbit_zero]
  have e1 : T n = (3 * n + 1) / 2 := by unfold T; rw [if_neg (by omega)]
  have e2 : T ((3 * n + 1) / 2) = (3 * n + 1) / 4 := by unfold T; rw [if_pos (by omega)]; omega
  rw [e1, e2]
  omega

/-- Every start `4(lo + i) + 3` with `i < k` falls below itself within 300 steps. -/
def drop3Range (lo : ℕ) : ℕ → Bool
  | 0 => true
  | k + 1 => drops (4 * (lo + k) + 3) (T (4 * (lo + k) + 3)) 300 && drop3Range lo k

theorem drop3Range_spec (lo : ℕ) : ∀ k, drop3Range lo k = true →
    ∀ j, lo ≤ j → j < lo + k → ∃ t, orbit (4 * j + 3) t < 4 * j + 3
  | 0, _, j, h1, h2 => by omega
  | k + 1, h, j, h1, h2 => by
    simp only [drop3Range, Bool.and_eq_true] at h
    rcases Nat.lt_or_ge j (lo + k) with hj | hj
    · exact drop3Range_spec lo k h.2 j h1 hj
    · obtain rfl : j = lo + k := by omega
      obtain ⟨t, ht⟩ := drops_spec _ 300 _ h.1
      exact ⟨t + 1, by rw [orbit_succ']; exact ht⟩

theorem block_0 : drop3Range 0 31250 = true := by decide +kernel
theorem block_1 : drop3Range 31250 31250 = true := by decide +kernel
theorem block_2 : drop3Range 62500 31250 = true := by decide +kernel
theorem block_3 : drop3Range 93750 31250 = true := by decide +kernel
theorem block_4 : drop3Range 125000 31250 = true := by decide +kernel
theorem block_5 : drop3Range 156250 31250 = true := by decide +kernel
theorem block_6 : drop3Range 187500 31250 = true := by decide +kernel
theorem block_7 : drop3Range 218750 31250 = true := by decide +kernel

/-- **Every `2 ≤ n ≤ 10^6` falls below itself.** -/
theorem all_drop {n : ℕ} (h2 : 2 ≤ n) (hN : n ≤ 1000000) : ∃ k, orbit n k < n := by
  rcases (show n % 4 = 0 ∨ n % 4 = 1 ∨ n % 4 = 2 ∨ n % 4 = 3 by omega) with h | h | h | h
  · exact even_drops h2 (by omega)
  · exact one_mod_four_drops h2 h
  · exact even_drops h2 (by omega)
  · obtain ⟨j, rfl⟩ : ∃ j, n = 4 * j + 3 := ⟨n / 4, by omega⟩
    rcases (show j < 31250 ∨ (31250 ≤ j ∧ j < 62500) ∨ (62500 ≤ j ∧ j < 93750) ∨ (93750 ≤ j ∧ j < 125000) ∨
        (125000 ≤ j ∧ j < 156250) ∨ (156250 ≤ j ∧ j < 187500) ∨ (187500 ≤ j ∧ j < 218750) ∨
        (218750 ≤ j ∧ j < 250000) by omega) with h | h | h | h | h | h | h | h
    · exact drop3Range_spec _ _ block_0 j (by omega) (by omega)
    · exact drop3Range_spec _ _ block_1 j h.1 (by omega)
    · exact drop3Range_spec _ _ block_2 j h.1 (by omega)
    · exact drop3Range_spec _ _ block_3 j h.1 (by omega)
    · exact drop3Range_spec _ _ block_4 j h.1 (by omega)
    · exact drop3Range_spec _ _ block_5 j h.1 (by omega)
    · exact drop3Range_spec _ _ block_6 j h.1 (by omega)
    · exact drop3Range_spec _ _ block_7 j h.1 (by omega)

/-- **Every `n ≤ 10^6` reaches 1.** -/
theorem verified_million {n : ℕ} (h1 : 1 ≤ n) (hN : n ≤ 1000000) : ∃ k, orbit n k = 1 :=
  reach_of_drops (fun _ h2 hN' => all_drop h2 hN') n h1 hN

/-! ## 3. The edge, once per number of odd steps -/

/-- One more step of `K` keeps the edge: `m a < c (a − b)` gives `m (2a) < c (2a − b)`. -/
theorem gap_step {m c a b : ℕ} (h : m * a < c * (a - b)) : m * (2 * a) < c * (2 * a - b) :=
  calc m * (2 * a) = 2 * (m * a) := by ring
    _ < 2 * (c * (a - b)) := by omega
    _ = c * (2 * (a - b)) := by ring
    _ ≤ c * (2 * a - b) := Nat.mul_le_mul_left _ (by omega)

/-- **The edge bound decreases in `K`.** -/
theorem gap_mono {m c b L : ℕ} (h : m * 2 ^ L < c * (2 ^ L - b)) : ∀ d, m * 2 ^ (L + d) < c * (2 ^ (L + d) - b)
  | 0 => h
  | d + 1 => by
    rw [show L + (d + 1) = (L + d) + 1 by ring, pow_succ, mul_comm _ 2]
    exact gap_step (gap_mono h d)

/-- From `K`, climb while `2^(K+1) ≤ b`. -/
def climb (b : ℕ) : ℕ → ℕ → ℕ
  | K, 0 => K
  | K, fuel + 1 => if 2 ^ (K + 1) ≤ b then climb b (K + 1) fuel else K

/-- `⌊log₂ 3^m⌋`, climbed from `⌊1.584 m⌋` (the check below confirms `2^L ≤ 3^m < 2^(L+1)`). -/
def lowK (m : ℕ) : ℕ := climb (3 ^ m) (1584 * m / 1000) 10

/-- For every `1 ≤ m ≤ M`: `2^L ≤ 3^m` and `m 2^(L+1) < c (2^(L+1) − 3^m)` at `L = lowK m`. -/
def pairCheck (c : ℕ) : ℕ → Bool
  | 0 => true
  | m + 1 => (decide (2 ^ lowK (m + 1) ≤ 3 ^ (m + 1)) &&
      decide ((m + 1) * 2 ^ (lowK (m + 1) + 1) < c * (2 ^ (lowK (m + 1) + 1) - 3 ^ (m + 1)))) && pairCheck c m

theorem pairCheck_spec (c : ℕ) : ∀ M, pairCheck c M = true →
    ∀ m, 1 ≤ m → m ≤ M → ∀ K, 3 ^ m < 2 ^ K → m * 2 ^ K < c * (2 ^ K - 3 ^ m)
  | 0, _, m, h1, hM, _, _ => by omega
  | M + 1, h, m, h1, hM, K, hK => by
    simp only [pairCheck, Bool.and_eq_true, decide_eq_true_eq] at h
    rcases Nat.lt_or_ge m (M + 1) with hlt | hge
    · exact pairCheck_spec c M h.2 m h1 (by omega) K hK
    · obtain rfl : m = M + 1 := by omega
      obtain ⟨⟨hL, hgap⟩, -⟩ := h
      have hLK : lowK (M + 1) < K := (Nat.pow_lt_pow_iff_right (by norm_num)).1 (lt_of_le_of_lt hL hK)
      have := gap_mono hgap (K - (lowK (M + 1) + 1))
      rwa [show lowK (M + 1) + 1 + (K - (lowK (M + 1) + 1)) = K by omega] at this

/-- **The edge for every `m ≤ 2965` at least point above `10^6`** (`3000004 = 3 · 10^6 + 4`). -/
theorem pairCheck_eq : pairCheck 3000004 2965 = true := by decide +kernel

/-! ## 4. The cycles -/

/-- **A cycle whose edge puts its least point at most `B`, where everything reaches 1, is `1 → 2 → 1`.** -/
theorem cycle_trivial_of_reach {n K B c : ℕ} (hn : 0 < n) (hK0 : 0 < K) (hK : orbit n K = n)
    (hreach : ∀ x, 1 ≤ x → x ≤ B → ∃ k, orbit x k = 1) (hc : c ≤ 3 * B + 4)
    (hgap : (oddSteps n K).card * 2 ^ K < c * (2 ^ K - 3 ^ (oddSteps n K).card)) : n = 1 ∨ n = 2 := by
  obtain ⟨t, ht, htmin⟩ := Finset.exists_min_image (range K) (orbit n) ⟨0, mem_range.2 hK0⟩
  have hg := cycle_gap hn hK (fun i hi => htmin i hi)
  have hsmall : orbit n t ≤ B := by
    by_contra hcon
    push Not at hcon
    have : c * (2 ^ K - 3 ^ (oddSteps n K).card) ≤ (3 * orbit n t + 1) * (2 ^ K - 3 ^ (oddSteps n K).card) :=
      Nat.mul_le_mul_right _ (by omega)
    omega
  obtain ⟨k, hk0⟩ := hreach _ (orbit_pos hn t) hsmall
  have hk : orbit n (t + k) = 1 := by rw [orbit_add_steps]; exact hk0
  have hq := orbit_after_one hk (K * (t + k + 1) - (t + k))
  have hle : t + k ≤ K * (t + k + 1) := by nlinarith
  rw [show t + k + (K * (t + k + 1) - (t + k)) = K * (t + k + 1) by omega, orbit_mod hK, Nat.mul_mod_right,
    orbit_zero] at hq
  exact hq

/-- **No nontrivial cycle has at most 2965 odd steps.** -/
theorem cycles_million {n K : ℕ} (hn : 0 < n) (hK0 : 0 < K) (hK : orbit n K = n) (hm : (oddSteps n K).card ≤ 2965) :
    n = 1 ∨ n = 2 := by
  obtain ⟨hne, hlt⟩ := three_pow_lt_two_pow hn hK0 hK
  exact cycle_trivial_of_reach hn hK0 hK (fun x h1 h2 => verified_million h1 h2) (le_refl _)
    (pairCheck_spec _ 2965 pairCheck_eq _ (Finset.card_pos.2 hne) hm K hlt)

set_option exponentiation.threshold 5000 in
/-- **Every nontrivial cycle has at least 2966 odd steps and at least 4701 steps.** -/
theorem cycle_long {n K : ℕ} (hn : 0 < n) (hK0 : 0 < K) (hK : orbit n K = n) (hnt : ¬ (n = 1 ∨ n = 2)) :
    2966 ≤ (oddSteps n K).card ∧ 4701 ≤ K := by
  have hm : 2966 ≤ (oddSteps n K).card := by
    by_contra h
    exact hnt (cycles_million hn hK0 hK (by omega))
  refine ⟨hm, ?_⟩
  have hlt := (three_pow_lt_two_pow hn hK0 hK).2
  have h1 : (2 : ℕ) ^ 4700 < 3 ^ 2966 := by decide +kernel
  have h2 : (3 : ℕ) ^ 2966 ≤ 3 ^ (oddSteps n K).card := Nat.pow_le_pow_right (by norm_num) hm
  have : 4700 < K := (Nat.pow_lt_pow_iff_right (by norm_num)).1 ((lt_of_lt_of_le h1 h2).trans hlt)
  omega

/-- **The charged twist for every pattern with at most 2965 odd steps.** -/
theorem chargedTwist_million {ε : ℕ → Bool} {K : ℕ} (hm : 0 < patOdd ε K) (h2965 : patOdd ε K ≤ 2965)
    (hlt : 3 ^ patOdd ε K < 2 ^ K) (hK : K < 2 * patOdd ε K) : ¬ TwistTrivial ε K := by
  intro ht
  obtain ⟨N, hN0, hN, hcard, -⟩ := pattern_point hm ((twist_iff_closes ε hlt).1 ht)
  have hK0 : 0 < K := by
    rcases Nat.eq_zero_or_pos K with h | h
    · subst h; simp at hlt
    · exact h
  have h12 := cycles_million hN0 hK0 hN (by rw [hcard]; exact h2965)
  have := (knot_zero_iff hN0 hK0 hN).2 h12
  omega

/-! ## 5. The escape -/

/-- **An orbit that never reaches 1 never visits a number up to `10^6`.** -/
theorem escape_avoids_million {n : ℕ} (hn : 0 < n) (h1 : ∀ k, orbit n k ≠ 1) (j : ℕ) : 1000000 < orbit n j := by
  by_contra h
  push Not at h
  obtain ⟨k, hk⟩ := verified_million (orbit_pos hn j) h
  exact h1 (j + k) (by rw [orbit_add_steps, hk])

/-- **An escape winds within `4 · 10^-7` of the critical rate**: from its least point `x > 10^6`, whose billiard path links the
trefoil `2c_k − k` times in its first `k` steps, `2c_k − k ≥ k (2 log 2/log (3 + 1/1000001) − 1)` at every `k`. -/
theorem escape_winds_million {n : ℕ} (hn : 0 < n) (h1 : ∀ k, orbit n k ≠ 1) :
    ∃ x, 1000001 ≤ x ∧ (∃ i, orbit n i = x) ∧ ∀ k,
      RH.EraKnot.Turns (RH.CollatzKnot.bword (natPat x) k) (2 * ((oddSteps x k).card : ℤ) - k) ∧
      RH.GhysLink.Links (RH.CollatzKnot.bword (natPat x) k) (2 * ((oddSteps x k).card : ℤ) - k) ∧
      (k : ℝ) * (2 * log 2 / log (3 + 1 / (1000001 : ℝ)) - 1) ≤ 2 * (oddSteps x k).card - k := by
  obtain ⟨i, -, -, hmin⟩ := least_not_drops hn h1
  have hx : 1000001 ≤ orbit n i := escape_avoids_million hn h1 i
  have hlaw := second_law_least (n := orbit n i) (by omega) (fun j => by rw [← orbit_add_steps]; exact hmin (i + j))
  refine ⟨orbit n i, hx, ⟨i, rfl⟩, fun k => ?_⟩
  have hTL := RH.CollatzKnot.bword_turns_links (natPat (orbit n i)) k
  rw [patOdd_natPat] at hTL
  refine ⟨hTL.1, hTL.2, ?_⟩
  have hw := winding_of_second_law (by omega) (hlaw k)
  refine le_trans ?_ hw
  have hx' : (1000001 : ℝ) ≤ orbit n i := by exact_mod_cast hx
  have hL1 : 0 < log (3 + 1 / (orbit n i : ℝ)) :=
    log_pos (by have h0 : (0 : ℝ) < 1 / (orbit n i : ℝ) := (by positivity); linarith)
  have hmono : log (3 + 1 / (orbit n i : ℝ)) ≤ log (3 + 1 / (1000001 : ℝ)) := by
    apply Real.log_le_log (by positivity)
    have : 1 / (orbit n i : ℝ) ≤ 1 / 1000001 := one_div_le_one_div_of_le (by norm_num) hx'
    linarith
  have hk : (0 : ℝ) ≤ k := by positivity
  have h2 : 2 * log 2 / log (3 + 1 / (1000001 : ℝ)) ≤ 2 * log 2 / log (3 + 1 / (orbit n i : ℝ)) :=
    div_le_div_of_nonneg_left (by positivity) hL1 hmono
  nlinarith

end RH.CollatzWindow
