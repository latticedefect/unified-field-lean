import Vendor.Whole.Dec27.Collatz.CycleRuns

/-!
# The Collatz conjecture is no nontrivial cycle and no divergent orbit

Tom, 2026-12-27: "prove collatz".

**The statement** (§1). `CollatzConjecture`: every positive integer reaches 1 under Terras's map `T` (`RH.Collatz.T`).
`NoNontrivialCycle`: every positive integer on a cycle is 1 or 2, the cycle `1 → 2 → 1`. `NoDivergence`: every orbit of a positive
integer is bounded.

**The reduction** (§2). **`collatz_iff`**: `CollatzConjecture ⟺ NoNontrivialCycle ∧ NoDivergence`. One way: an orbit that
reaches 1 stays in `{1, 2}` (`orbit_one_mem`), so it is bounded, and a cycle that meets 1 has its start in `{1, 2}`. The other: a
bounded orbit takes `B + 2` steps through at most `B + 1` values, so two agree (pigeonhole), the orbit enters a cycle there,
and the cycle is `1 → 2 → 1`.

**What the tree has on each half.** On cycles: a cycle is a pattern with `2^K − 3^m ∣ S` (`RH.Collatz.pattern_cycle_iff`); every
cycle is a list of `r` runs with `K < (8·10¹³ · 3^r (r + 1))²` (`RH.Collatz.cycle_runs`); the condition at every prime of the gap
(`cycle_heights_mod`) and every power of 5 (`cycle_every_five_power`, `cycle_icosian`). On both halves at once: `Words`
(`least_not_drops`, `density_not_drops`), where the least element of a second cycle or of an escaping orbit is a number that
never drops below itself, and the numbers that never drop have density zero.

**Triviality check.** The reduction is pigeonhole and the orbit of 1. **Not here:** `NoNontrivialCycle`, `NoDivergence`,
`CollatzConjecture`; none is proved.
-/

set_option autoImplicit false

noncomputable section

namespace RH.Collatz

open Finset

/-! ## 1. The statement -/

/-- **The Collatz conjecture** (Terras's form): every positive integer reaches 1. -/
def CollatzConjecture : Prop := ∀ n : ℕ, 0 < n → ∃ k, orbit n k = 1

/-- **No nontrivial cycle**: every positive integer on a cycle is 1 or 2. -/
def NoNontrivialCycle : Prop := ∀ n K : ℕ, 0 < n → 0 < K → orbit n K = n → n = 1 ∨ n = 2

/-- **No divergence**: every orbit of a positive integer is bounded. -/
def NoDivergence : Prop := ∀ n : ℕ, 0 < n → ∃ B : ℕ, ∀ k, orbit n k ≤ B

/-! ## 2. The reduction -/

/-- The orbit of 1 stays in `{1, 2}`. -/
theorem orbit_one_mem (j : ℕ) : orbit 1 j = 1 ∨ orbit 1 j = 2 := by
  induction j with
  | zero => left; rfl
  | succ j ih =>
    rw [orbit_succ]
    rcases ih with h | h
    · right; rw [h]; decide
    · left; rw [h]; decide

/-- An orbit that reaches 1 at step `k` is in `{1, 2}` from then on. -/
theorem orbit_after_one {n k : ℕ} (hk : orbit n k = 1) (j : ℕ) : orbit n (k + j) = 1 ∨ orbit n (k + j) = 2 := by
  rw [orbit_add_steps, hk]
  exact orbit_one_mem j

/-- **The Collatz conjecture is no nontrivial cycle and no divergent orbit.** -/
theorem collatz_iff : CollatzConjecture ↔ NoNontrivialCycle ∧ NoDivergence := by
  constructor
  · intro hC
    refine ⟨fun n K hn hK0 hK => ?_, fun n hn => ?_⟩
    · obtain ⟨k, hk⟩ := hC n hn
      set i := k % K with hi
      have hiK : i < K := Nat.mod_lt _ hK0
      have h1 : orbit n i = 1 := by rw [← orbit_mod hK k]; exact hk
      have := orbit_after_one h1 (K - i)
      rw [show i + (K - i) = K by omega, hK] at this
      exact this
    · obtain ⟨k, hk⟩ := hC n hn
      refine ⟨(range (k + 1)).sup (orbit n) + 2, fun j => ?_⟩
      rcases le_or_gt j k with hj | hj
      · have : orbit n j ≤ (range (k + 1)).sup (orbit n) := le_sup (f := orbit n) (mem_range.2 (by omega))
        omega
      · have := orbit_after_one hk (j - k)
        rw [show k + (j - k) = j by omega] at this
        omega
  · rintro ⟨hcyc, hdiv⟩ n hn
    obtain ⟨B, hB⟩ := hdiv n hn
    have hmaps : ∀ i ∈ range (B + 2), orbit n i ∈ range (B + 1) := fun i _ => mem_range.2 (by have := hB i; omega)
    have hcard : (range (B + 1)).card < (range (B + 2)).card := by simp
    obtain ⟨i, hi, j, hj, hij, heq⟩ := exists_ne_map_eq_of_card_lt_of_maps_to hcard hmaps
    wlog hlt : i < j generalizing i j
    · exact this j hj i hi (Ne.symm hij) heq.symm (by omega)
    have hcyc' : orbit (orbit n i) (j - i) = orbit n i := by
      rw [← orbit_add_steps, show i + (j - i) = j by omega]
      exact heq.symm
    rcases hcyc (orbit n i) (j - i) (orbit_pos hn i) (by omega) hcyc' with h | h
    · exact ⟨i, h⟩
    · refine ⟨i + 1, ?_⟩
      rw [orbit_succ, h]
      decide

/-- **The conjecture from its two halves.** -/
theorem collatz_of_halves (hcyc : NoNontrivialCycle) (hdiv : NoDivergence) : CollatzConjecture :=
  collatz_iff.2 ⟨hcyc, hdiv⟩

/-- **On the cycle half, what is proved**: every cycle of a positive integer, read from its least element, is a list of `r ≥ 1` runs
with `K < (8·10¹³ · 3^r (r + 1))²` (`cycle_runs`); `NoNontrivialCycle` asks that the least element be 1. -/
theorem cycle_half_known {n K : ℕ} (hn : 0 < n) (hK0 : 0 < K) (hK : orbit n K = n) :
    ∃ t < K, ∃ R : List (ℕ × ℕ), R ≠ [] ∧ RunsFrom (orbit n t) 0 R ∧ runLen R = K ∧
      (K : ℝ) < (8 * 10 ^ 13 * 3 ^ R.length * (R.length + 1)) ^ 2 :=
  cycle_runs hn hK0 hK

end RH.Collatz
