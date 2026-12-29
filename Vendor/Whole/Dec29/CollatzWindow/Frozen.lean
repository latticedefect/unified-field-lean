import Vendor.Whole.Dec29.CollatzWindow.PhaseShare

/-!
# Frozen means descent, relativistically: a whole number with a periodic word is a cycle, and an escape must ride the light cone with a word that never repeats for long

Tom, 2026-12-29: "frozen mean decesne releatistically down", "Start it".

**What was there.** `prefix_product` (§300: `2^k x_k ∏_odd x_i = n ∏_odd (3x_i + 1)`), `cycle_rapidity`, `cycle_levels`,
`escape_deficit` (§328: an escape rides within `C/x` of the critical rate from its least point `x > 10^6`); `both_readings` (§320: a whole
number is a word whose 2-adic reading has stopped moving); Terras's `word_dvd` (two starts with one word of length `k` differ by a multiple
of `2^k`); `orbit_mod`; `cycle_long` (§314: a nontrivial cycle has at least 2966 odd steps).

**1. The rapidity of an open path.** **`prefix_rapidity`**: for every start `n` and every `k`,
`log x_k − log n = −(k log 2 − m log 3) + Σ_odd log (1 + 1/(3x_i))`: the boosts give the heat, each odd level its rest-mass rapidity.
**`prefix_levels`**: the correction lies between `Σ 1/(3x_i + 1)` and `Σ 1/(3x_i)`. **`above_start_iff`**: the orbit is at or above its start
at step `k` exactly when its heat `k log 2 − m log 3` is paid by its rest-mass rapidities.

**2. Frozen and periodic is a cycle.** **`periodic_stretch_cycle`**: if the word of `y` is `K`-periodic on its first `(t + 1)K` letters and
`y`, `T^K(y)` are both below `2^{tK}`, then `T^K(y) = y`: the two starts share a word of length `tK`, so they differ by a multiple of `2^{tK}`
(Terras). **`periodic_word_cycle`**: a word that is periodic forever makes `y` a cycle point. **`unbounded_word_aperiodic`**: so the word of a
divergent orbit is never eventually periodic. **`unbounded_no_long_repeat`**: and at level `y` it cannot repeat a block of length `K` for
`(t + 1)K` letters with `2^{tK}` above both `y` and `T^K(y)`. At stdout the bound is sharp: `1 + 4^t` repeats the ground-state block `10`
exactly `t = log₄` of itself times.

**3. The escape, relativistically.** **`escape_dichotomy`**: an orbit of `n > 0` that never reaches 1 is either bounded, and then it enters a
cycle other than `1 → 2 → 1`, of at least 2966 odd steps and 4701 steps; or unbounded, and then its word is never eventually periodic and,
from a point `x > 10^6`, its winding stays within `C/x` of the critical rate at every prefix (`escape_deficit`).

**What it teaches.** A whole number is a frozen 2-adic reading; a periodic word is a rational 2-adic reading, its loop point. When both hold
the number is its loop point and comes back: frozen and periodic means a cycle. So an escape has to carry an infinite amount of information
in its word: at level `y` no block of length `K` may repeat for much more than `log₂ y / K` turns, while the path rides within `0.383/x` of the
light cone. In relativistic terms the escape is a fixed event accelerated along the light cone forever, powered by its rest-mass
rapidities `log (1 + 1/(3x_i))`, whose word may never settle. That no whole number does this is the escape half, still open.

**Triviality check.** `prefix_rapidity` is the logarithm of `prefix_product`; `periodic_stretch_cycle` is `word_dvd` with a size bound;
`periodic_word_cycle` lets `t` grow; `escape_dichotomy` is the pigeonhole principle, `cycle_long` and `escape_deficit`. No range moves.
**Not here:** `NoDivergence`.
-/

set_option autoImplicit false

noncomputable section

namespace RH.CollatzWindow

open Finset Real RH.Collatz

/-! ## 1. The rapidity of an open path -/

/-- **The rapidity of an open path**: `log x_k − log n = −(k log 2 − m log 3) + Σ_odd log (1 + 1/(3x_i))`. -/
theorem prefix_rapidity {n : ℕ} (hn : 0 < n) (k : ℕ) :
    log (orbit n k : ℝ) - log n =
      -(k * log 2 - (oddSteps n k).card * log 3) + ∑ i ∈ oddSteps n k, log (1 + 1 / (3 * (orbit n i : ℝ))) := by
  have hpos : ∀ i, (0 : ℝ) < orbit n i := fun i => by exact_mod_cast orbit_pos hn i
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hprod : (2 : ℝ) ^ k * orbit n k * ∏ i ∈ oddSteps n k, (orbit n i : ℝ) =
      n * ∏ i ∈ oddSteps n k, (3 * (orbit n i : ℝ) + 1) := by
    exact_mod_cast prefix_product hn k
  have hl := congrArg Real.log hprod
  rw [Real.log_mul (by have := hpos k; positivity) (prod_ne_zero_iff.2 fun i _ => (hpos i).ne'),
    Real.log_mul (by positivity) (hpos k).ne', Real.log_pow,
    Real.log_mul hn'.ne' (prod_ne_zero_iff.2 fun i _ => by have := hpos i; positivity),
    Real.log_prod (fun i _ => (hpos i).ne'), Real.log_prod (fun i _ => by have := hpos i; positivity)] at hl
  have hterm : ∀ i ∈ oddSteps n k, log (1 + 1 / (3 * (orbit n i : ℝ))) =
      log (3 * (orbit n i : ℝ) + 1) - log 3 - log (orbit n i : ℝ) := by
    intro i _
    have hx := hpos i
    rw [show (1 : ℝ) + 1 / (3 * (orbit n i : ℝ)) = (3 * (orbit n i : ℝ) + 1) / (3 * (orbit n i : ℝ)) by field_simp,
      Real.log_div (by positivity) (by positivity), Real.log_mul (by norm_num) hx.ne']
    ring
  rw [sum_congr rfl hterm, sum_sub_distrib, sum_sub_distrib, sum_const, nsmul_eq_mul]
  linarith

/-- **The rest-mass correction lies between `Σ 1/(3x_i + 1)` and `Σ 1/(3x_i)`.** -/
theorem prefix_levels {n : ℕ} (hn : 0 < n) (k : ℕ) :
    ∑ i ∈ oddSteps n k, 1 / (3 * (orbit n i : ℝ) + 1) ≤
        log (orbit n k : ℝ) - log n + (k * log 2 - (oddSteps n k).card * log 3) ∧
      log (orbit n k : ℝ) - log n + (k * log 2 - (oddSteps n k).card * log 3) ≤
        ∑ i ∈ oddSteps n k, 1 / (3 * (orbit n i : ℝ)) := by
  rw [prefix_rapidity hn k, neg_add_cancel_comm]
  have hpos : ∀ i, (0 : ℝ) < orbit n i := fun i => by exact_mod_cast orbit_pos hn i
  constructor
  · apply sum_le_sum
    intro i _
    have hx := hpos i
    have h := Real.one_sub_inv_le_log_of_pos (x := 1 + 1 / (3 * (orbit n i : ℝ))) (by positivity)
    have e : 1 - (1 + 1 / (3 * (orbit n i : ℝ)))⁻¹ = 1 / (3 * (orbit n i : ℝ) + 1) := by field_simp; ring
    linarith
  · apply sum_le_sum
    intro i _
    have hx := hpos i
    have h := Real.log_le_sub_one_of_pos (x := 1 + 1 / (3 * (orbit n i : ℝ))) (by positivity)
    linarith

/-- **At or above its start exactly when the heat is paid by the rest-mass rapidities.** -/
theorem above_start_iff {n : ℕ} (hn : 0 < n) (k : ℕ) :
    n ≤ orbit n k ↔
      k * log 2 - (oddSteps n k).card * log 3 ≤ ∑ i ∈ oddSteps n k, log (1 + 1 / (3 * (orbit n i : ℝ))) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hx : (0 : ℝ) < orbit n k := by exact_mod_cast orbit_pos hn k
  have h := prefix_rapidity hn k
  rw [← Nat.cast_le (α := ℝ), ← Real.log_le_log_iff hn' hx]
  constructor <;> intro h' <;> linarith

/-! ## 2. Frozen and periodic is a cycle -/

theorem natPat_shift (n k j : ℕ) : natPat (orbit n k) j = natPat n (k + j) := by
  unfold natPat; rw [orbit_add_steps]

/-- **A periodic stretch at a low level is a cycle**: if the word of `y` is `K`-periodic on its first `(t + 1)K` letters and `y`, `T^K(y)`
are below `2^{tK}`, then `T^K(y) = y`. -/
theorem periodic_stretch_cycle {y K t : ℕ} (hper : ∀ i < t * K, natPat y (i + K) = natPat y i)
    (hy : y < 2 ^ (t * K)) (hT : orbit y K < 2 ^ (t * K)) : orbit y K = y := by
  have hpar : ∀ i < t * K, orbit (orbit y K) i % 2 = orbit y i % 2 := by
    intro i hi
    have h := hper i hi
    rw [← orbit_add_steps, show K + i = i + K by ring]
    simp only [natPat, decide_eq_decide] at h
    omega
  have hd := word_dvd hpar
  have h1 : ((y : ℕ) : ℤ) < 2 ^ (t * K) := by exact_mod_cast hy
  have h2 : ((orbit y K : ℕ) : ℤ) < 2 ^ (t * K) := by exact_mod_cast hT
  have h0 : (0 : ℤ) ≤ (y : ℕ) := Nat.cast_nonneg _
  have h0' : (0 : ℤ) ≤ (orbit y K : ℕ) := Nat.cast_nonneg _
  have := Int.eq_zero_of_abs_lt_dvd hd (abs_sub_lt_iff.2 ⟨by linarith, by linarith⟩)
  omega

/-- **A word periodic forever makes a cycle point.** -/
theorem periodic_word_cycle {y K : ℕ} (hK : 0 < K) (hper : ∀ i, natPat y (i + K) = natPat y i) : orbit y K = y := by
  set t := y + orbit y K + 1 with ht
  have hbig : t ≤ 2 ^ (t * K) :=
    le_trans Nat.lt_two_pow_self.le (Nat.pow_le_pow_right (by norm_num) (Nat.le_mul_of_pos_right t hK))
  exact periodic_stretch_cycle (t := t) (fun i _ => hper i) (by omega) (by omega)

/-- An orbit that returns to a value is bounded. -/
theorem bounded_of_return {n k K : ℕ} (hK : 0 < K) (h : orbit (orbit n k) K = orbit n k) : ∃ B, ∀ j, orbit n j ≤ B := by
  refine ⟨(range k).sup (orbit n) + (range K).sup (orbit (orbit n k)), fun j => ?_⟩
  rcases Nat.lt_or_ge j k with hj | hj
  · have : orbit n j ≤ (range k).sup (orbit n) := le_sup (f := orbit n) (mem_range.2 hj)
    omega
  · have e : orbit n j = orbit (orbit n k) ((j - k) % K) := by
      rw [← orbit_mod h, ← orbit_add_steps, show k + (j - k) = j by omega]
    have : orbit (orbit n k) ((j - k) % K) ≤ (range K).sup (orbit (orbit n k)) :=
      le_sup (f := orbit (orbit n k)) (mem_range.2 (Nat.mod_lt _ hK))
    omega

/-- **The word of a divergent orbit is never eventually periodic.** -/
theorem unbounded_word_aperiodic {n : ℕ} (hunb : ¬ ∃ B, ∀ k, orbit n k ≤ B) :
    ¬ ∃ k K, 0 < K ∧ ∀ i, natPat n (k + i + K) = natPat n (k + i) := by
  rintro ⟨k, K, hK, hper⟩
  have hy : ∀ i, natPat (orbit n k) (i + K) = natPat (orbit n k) i := by
    intro i; rw [natPat_shift, natPat_shift, ← add_assoc]; exact hper i
  exact hunb (bounded_of_return hK (periodic_word_cycle hK hy))

/-- **A divergent orbit never repeats for long at a low level**: a `K`-periodic stretch of `(t + 1)K` letters from `y = x_k` needs `2^{tK}`
at most `y` or at most `T^K(y)`. -/
theorem unbounded_no_long_repeat {n : ℕ} (hunb : ¬ ∃ B, ∀ k, orbit n k ≤ B) (k K t : ℕ) (hK : 0 < K)
    (hper : ∀ i < t * K, natPat n (k + i + K) = natPat n (k + i)) :
    2 ^ (t * K) ≤ orbit n k ∨ 2 ^ (t * K) ≤ orbit (orbit n k) K := by
  by_contra hc
  push Not at hc
  have hy : ∀ i < t * K, natPat (orbit n k) (i + K) = natPat (orbit n k) i := by
    intro i hi; rw [natPat_shift, natPat_shift, ← add_assoc]; exact hper i hi
  exact hunb (bounded_of_return hK (periodic_stretch_cycle hy hc.1 hc.2))

/-! ## 3. The escape, relativistically -/

/-- **The escape dichotomy**: an orbit of `n > 0` that never reaches 1 either enters a cycle other than `1 → 2 → 1`, of at least 2966 odd
steps and 4701 steps, or is unbounded, with a word that is never eventually periodic and a winding within `C/x` of the critical rate
from a point `x > 10^6`. -/
theorem escape_dichotomy {n : ℕ} (hn : 0 < n) (h1 : ∀ k, orbit n k ≠ 1) :
    (∃ y K, (∃ i, orbit n i = y) ∧ 0 < K ∧ orbit y K = y ∧ ¬ (y = 1 ∨ y = 2) ∧
        2966 ≤ (oddSteps y K).card ∧ 4701 ≤ K) ∨
      ((¬ ∃ B, ∀ k, orbit n k ≤ B) ∧ (¬ ∃ k K, 0 < K ∧ ∀ i, natPat n (k + i + K) = natPat n (k + i)) ∧
        ∃ x, 1000001 ≤ x ∧ (∃ i, orbit n i = x) ∧ ∀ k : ℕ,
          (k : ℝ) * (2 * log 2 / log 3 - 1 - 2 * log 2 / (3 * log 3 ^ 2 * x)) ≤ 2 * (oddSteps x k).card - k) := by
  by_cases hb : ∃ B, ∀ k, orbit n k ≤ B
  · left
    obtain ⟨B, hB⟩ := hb
    obtain ⟨a, ha, b, hb', hab, heq⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to (s := range (B + 2))
      (t := range (B + 1)) (f := orbit n) (by simp) (fun j _ => mem_range.2 (Nat.lt_succ_of_le (hB j)))
    have key : ∀ i j, i < j → orbit n i = orbit n j → ∃ y K, (∃ i, orbit n i = y) ∧ 0 < K ∧ orbit y K = y ∧
        ¬ (y = 1 ∨ y = 2) ∧ 2966 ≤ (oddSteps y K).card ∧ 4701 ≤ K := by
      intro i j hij he
      have hc : orbit (orbit n i) (j - i) = orbit n i := by
        rw [← orbit_add_steps, show i + (j - i) = j by omega, he]
      have hnt : ¬ (orbit n i = 1 ∨ orbit n i = 2) := by
        rintro (h | h)
        · exact h1 i h
        · exact h1 (i + 1) (by rw [orbit_succ, h]; rfl)
      obtain ⟨hm, hK⟩ := cycle_long (orbit_pos hn i) (by omega) hc hnt
      exact ⟨orbit n i, j - i, ⟨i, rfl⟩, by omega, hc, hnt, hm, hK⟩
    rcases Nat.lt_or_gt_of_ne hab with h | h
    · exact key a b h heq
    · exact key b a h heq.symm
  · right
    exact ⟨hb, unbounded_word_aperiodic hb, escape_deficit hn h1⟩

end RH.CollatzWindow
