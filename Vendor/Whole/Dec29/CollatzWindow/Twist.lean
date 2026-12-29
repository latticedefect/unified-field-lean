import Vendor.Whole.Dec29.CollatzWindow.Window
import Vendor.Whole.Dec27.Collatz.TwoRunSimons
import Vendor.Whole.Dec27.Collatz.Conjecture
import Vendor.Whole.Dec28.CollatzTable.LevelCurve
import Vendor.Whole.Dec29.CollatzKnot.Length

/-!
# The cusp twist of a Collatz pattern: nontrivial at charge ≤ 0, for one and two runs, below gap 7; the cycle half is the charged twist

Tom, 2026-12-29: "prove the cusp twist is nontrivial in lean".

**What was there.** Modulo its gap `D = 2^K − 3^m` the composite of a contracting pattern is `3^m` times a translation about the
cusp, of order `D/gcd(D, S)`, and it is trivial exactly when the pattern closes (`RH.CollatzTable.holo_mod_gap_translation`,
`addOrderOf_gap_translation`, `cycle_iff_translation_order_one`, §192), that is exactly when `D ∣ S` (`RH.Collatz.pattern_cycle_iff`).
The heat ceiling `K ≤ 2m` and its equality case (`RH.CollatzWindow.K_le_two_m`, `knot_zero_iff`, §281). Steiner's and Simons's
theorems on patterns (`one_run_no_cycle`, `two_run_no_cycle`, §182, §187); every nontrivial cycle has gap at least 7
(`nontrivial_cycle_gap_ge_seven`, §191); the conjecture's cycle half `NoNontrivialCycle` (`RH.Collatz.Conjecture`, §132).

**The twist.** `TwistTrivial ε K`: the gap divides the corner, `D ∣ S`. **`twist_iff_order_one`**: it is the turn of order one about the
cusp; **`twist_iff_closes`**: it is the pattern closing on a whole number. The charge of the pattern's billiard orbit is `2m − K`.

**Proved nontrivial.**
* `orbit_zero_zero`, **`pattern_point`**: a closing pattern with an odd step closes at a positive point with its counts.
* **`twist_nontrivial_of_negative_charge`**: every contracting pattern with `K > 2m` (charge below zero) has a nontrivial twist.
* **`twist_trivial_charge_zero`**: a pattern with `K = 2m` (charge zero) has a trivial twist only if it is the pattern of `1` or of `2`,
  the ground state `1 → 2 → 1` gone round `m` times.
* **`twist_nontrivial_one_run`**, **`twist_nontrivial_two_runs`**: every contracting pattern of one or two runs of odd steps other than
  the ground state's has a nontrivial twist (Steiner, Simons).
* **`twist_nontrivial_small_gap`**: every pattern with an odd step and gap below 7 other than `odd, even` has a nontrivial twist.

**What is left, exactly.** `ChargedTwist`: every contracting pattern with an odd step and positive charge (`K < 2m`) has a nontrivial
twist. **`noNontrivialCycle_iff_chargedTwist`**: the cycle half of the Collatz conjecture is exactly `ChargedTwist`. The charge-zero
and negative-charge patterns are done above, so nothing else is left in the cycle half. **`chargedTwist_le_two_runs`**: the
statement holds for every charged pattern of one or two runs.

**What it teaches.** The cusp twist is the cycle test, and the knot sorts the patterns. Below charge zero no pattern closes, because
an odd point heats the orbit by at most `4/3`; at charge zero only the ground state closes; so a second cycle would be a charged
billiard orbit, linking the trefoil at least once, whose turn about the cusp of `X(D)` is the identity. That is the whole cycle half,
and it is proved here for one and two runs and for gaps below 7.

**Triviality check.** `twist_iff_closes` is `pattern_cycle_iff`; `twist_nontrivial_of_negative_charge` is `K_le_two_m` through
`pattern_point`; `noNontrivialCycle_iff_chargedTwist` uses `knot_zero_iff` in both directions, and is bookkeeping once the heat
ceiling is in: its content is that the uncharged patterns need no further work. **Not here:** `ChargedTwist` for three or more runs.
-/

set_option autoImplicit false

noncomputable section

namespace RH.CollatzWindow

open Finset RH.Collatz

/-- **The twist about the cusp is trivial**: the gap divides the corner. -/
def TwistTrivial (ε : ℕ → Bool) (K : ℕ) : Prop := ((2 : ℤ) ^ K - 3 ^ patOdd ε K) ∣ (patGap ε K : ℤ)

/-- **It is the pattern closing on a whole number.** -/
theorem twist_iff_closes (ε : ℕ → Bool) {K : ℕ} (hlt : 3 ^ patOdd ε K < 2 ^ K) :
    TwistTrivial ε K ↔ ∃ N : ℕ, orbit N K = N ∧ ∀ i < K, (orbit N i % 2 = 1 ↔ ε i = true) :=
  (pattern_cycle_iff ε hlt).symm

/-- **It is the turn of order one about the cusp of `X(D)`.** -/
theorem twist_iff_order_one (ε : ℕ → Bool) {K : ℕ} (hlt : 3 ^ patOdd ε K < 2 ^ K)
    (u : (ZMod (2 ^ K - 3 ^ patOdd ε K))ˣ) :
    TwistTrivial ε K ↔
      addOrderOf (((u⁻¹ : (ZMod (2 ^ K - 3 ^ patOdd ε K))ˣ) : ZMod (2 ^ K - 3 ^ patOdd ε K)) * patGap ε K) = 1 := by
  rw [twist_iff_closes ε hlt]
  exact RH.CollatzTable.cycle_iff_translation_order_one ε hlt u

theorem orbit_zero_zero : ∀ i, orbit 0 i = 0
  | 0 => rfl
  | i + 1 => by rw [orbit_succ, orbit_zero_zero i]; rfl

/-- **A closing pattern with an odd step closes at a positive point with its counts.** -/
theorem pattern_point {ε : ℕ → Bool} {K : ℕ} (hm : 0 < patOdd ε K)
    (hc : ∃ N : ℕ, orbit N K = N ∧ ∀ i < K, (orbit N i % 2 = 1 ↔ ε i = true)) :
    ∃ N : ℕ, 0 < N ∧ orbit N K = N ∧ (oddSteps N K).card = patOdd ε K ∧ ∀ i < K, natPat N i = ε i := by
  obtain ⟨N, hN, hpar⟩ := hc
  have hnat : ∀ i < K, natPat N i = ε i := by
    intro i hi
    have := hpar i hi
    unfold natPat
    cases h : ε i
    · have : ¬ orbit N i % 2 = 1 := by rw [this, h]; decide
      simp only [decide_eq_false_iff_not, not_not]; omega
    · have : orbit N i % 2 = 1 := by rw [this, h]
      simp only [decide_eq_true_eq]; omega
  have hcard : (oddSteps N K).card = patOdd ε K := by
    rw [← patOdd_natPat]; exact RH.CollatzKnot.patOdd_congr K hnat
  refine ⟨N, ?_, hN, hcard, hnat⟩
  rcases Nat.eq_zero_or_pos N with h0 | hp
  · exfalso
    subst h0
    have : (oddSteps 0 K).card = 0 := by
      rw [card_eq_zero, oddSteps, filter_eq_empty_iff]
      intro i _; rw [orbit_zero_zero]; simp
    omega
  · exact hp

/-- **Below charge zero no pattern closes**: a contracting pattern with an odd step and `K > 2m` has a nontrivial twist. -/
theorem twist_nontrivial_of_negative_charge {ε : ℕ → Bool} {K : ℕ} (hm : 0 < patOdd ε K) (hK : 2 * patOdd ε K < K) :
    ¬ TwistTrivial ε K := by
  have hlt : 3 ^ patOdd ε K < 2 ^ K := by
    calc 3 ^ patOdd ε K < 4 ^ patOdd ε K := Nat.pow_lt_pow_left (by norm_num) hm.ne'
      _ = 2 ^ (2 * patOdd ε K) := by rw [pow_mul]; norm_num
      _ ≤ 2 ^ K := Nat.pow_le_pow_right (by norm_num) hK.le
  intro ht
  obtain ⟨N, hN0, hN, hcard, -⟩ := pattern_point hm ((twist_iff_closes ε hlt).1 ht)
  have := K_le_two_m hN0 hN
  omega

/-- **At charge zero only the ground state closes**: a pattern with an odd step, `K = 2m` and a trivial twist is the pattern of `1`
or of `2`. -/
theorem twist_trivial_charge_zero {ε : ℕ → Bool} {K : ℕ} (hm : 0 < patOdd ε K) (hK : K = 2 * patOdd ε K)
    (ht : TwistTrivial ε K) : ∃ N, (N = 1 ∨ N = 2) ∧ ∀ i < K, ε i = natPat N i := by
  have hlt : 3 ^ patOdd ε K < 2 ^ K := by
    calc 3 ^ patOdd ε K < 4 ^ patOdd ε K := Nat.pow_lt_pow_left (by norm_num) hm.ne'
      _ = 2 ^ (2 * patOdd ε K) := by rw [pow_mul]; norm_num
      _ = 2 ^ K := by rw [← hK]
  obtain ⟨N, hN0, hN, hcard, hnat⟩ := pattern_point hm ((twist_iff_closes ε hlt).1 ht)
  have hK0 : 0 < K := by omega
  have h12 := (knot_zero_iff hN0 hK0 hN).1 (by rw [hcard]; exact hK)
  exact ⟨N, h12, fun i hi => (hnat i hi).symm⟩

/-- **One run** (Steiner): every contracting one-run pattern other than `odd, even` has a nontrivial twist. -/
theorem twist_nontrivial_one_run {k l : ℕ} (hk : 1 ≤ k) (hne : ¬ (k = 1 ∧ l = 1)) (hlt : 3 ^ k < 2 ^ (k + l)) :
    ¬ TwistTrivial (oneRun k) (k + l) := by
  have hlt' : 3 ^ patOdd (oneRun k) (k + l) < 2 ^ (k + l) := by rw [patOdd_oneRun]; exact hlt
  rw [twist_iff_closes _ hlt']
  exact one_run_no_cycle hk hne

/-- **Two runs** (Simons): every contracting two-run pattern other than the ground state's has a nontrivial twist. -/
theorem twist_nontrivial_two_runs {k₁ l₁ k₂ l₂ : ℕ} (hk₁ : 1 ≤ k₁) (hk₂ : 1 ≤ k₂)
    (hne : ¬ (k₁ = 1 ∧ l₁ = 1 ∧ k₂ = 1 ∧ l₂ = 1)) (hlt : 3 ^ (k₁ + k₂) < 2 ^ (k₁ + l₁ + k₂ + l₂)) :
    ¬ TwistTrivial (twoRunPat k₁ l₁ k₂) (k₁ + l₁ + k₂ + l₂) := by
  have hlt' : 3 ^ patOdd (twoRunPat k₁ l₁ k₂) (k₁ + l₁ + k₂ + l₂) < 2 ^ (k₁ + l₁ + k₂ + l₂) := by
    rw [patOdd_twoRunPat]; exact hlt
  rw [twist_iff_closes _ hlt']
  exact two_run_no_cycle hk₁ hk₂ hne

/-- **Below gap 7**: a pattern with an odd step and `2^K − 3^m < 7` has a trivial twist only at `K = 2`, `m = 1`. -/
theorem twist_nontrivial_small_gap {ε : ℕ → Bool} {K : ℕ} (hm : 0 < patOdd ε K) (hlt : 3 ^ patOdd ε K < 2 ^ K)
    (hD : 2 ^ K - 3 ^ patOdd ε K < 7) (ht : TwistTrivial ε K) : K = 2 ∧ patOdd ε K = 1 := by
  obtain ⟨N, hN0, hN, hcard, -⟩ := pattern_point hm ((twist_iff_closes ε hlt).1 ht)
  have hK0 : 0 < K := by
    rcases Nat.eq_zero_or_pos K with h | h
    · subst h; simp at hlt
    · exact h
  by_contra hnt
  have := RH.CollatzTable.nontrivial_cycle_gap_ge_seven hN0 hK0 hN (by rw [hcard]; exact hnt)
  rw [hcard] at this
  omega

/-! ## What is left -/

/-- **The charged twist**: every contracting pattern with an odd step and positive charge `2m − K` has a nontrivial twist. -/
def ChargedTwist : Prop :=
  ∀ (ε : ℕ → Bool) (K : ℕ), 0 < patOdd ε K → 3 ^ patOdd ε K < 2 ^ K → K < 2 * patOdd ε K → ¬ TwistTrivial ε K

/-- **The cycle half of the Collatz conjecture is exactly the charged twist.** -/
theorem noNontrivialCycle_iff_chargedTwist : NoNontrivialCycle ↔ ChargedTwist := by
  constructor
  · intro hC ε K hm hlt hK ht
    obtain ⟨N, hN0, hN, hcard, -⟩ := pattern_point hm ((twist_iff_closes ε hlt).1 ht)
    have hK0 : 0 < K := by
      rcases Nat.eq_zero_or_pos K with h | h
      · subst h; simp at hlt
      · exact h
    have h12 := hC N K hN0 hK0 hN
    have := (knot_zero_iff hN0 hK0 hN).2 h12
    omega
  · intro hT n K hn hK0 hK
    have hle := K_le_two_m hn hK
    rcases hle.lt_or_eq with hlt2 | heq
    · exfalso
      have hm : 0 < patOdd (natPat n) K := by
        rw [patOdd_natPat]; exact Finset.card_pos.2 (three_pow_lt_two_pow hn hK0 hK).1
      have hlt : 3 ^ patOdd (natPat n) K < 2 ^ K := by
        rw [patOdd_natPat]; exact (three_pow_lt_two_pow hn hK0 hK).2
      apply hT (natPat n) K hm hlt (by rw [patOdd_natPat]; exact hlt2)
      rw [twist_iff_closes _ hlt]
      refine ⟨n, hK, fun i _ => ?_⟩
      unfold natPat
      constructor
      · intro h; simp [h]
      · intro h; simp only [decide_eq_true_eq] at h; omega
    · exact (knot_zero_iff hn hK0 hK).1 heq

/-- **The charged twist for one and two runs**: proved. -/
theorem chargedTwist_le_two_runs :
    (∀ {k l : ℕ}, 1 ≤ k → ¬ (k = 1 ∧ l = 1) → 3 ^ k < 2 ^ (k + l) → ¬ TwistTrivial (oneRun k) (k + l)) ∧
      (∀ {k₁ l₁ k₂ l₂ : ℕ}, 1 ≤ k₁ → 1 ≤ k₂ → ¬ (k₁ = 1 ∧ l₁ = 1 ∧ k₂ = 1 ∧ l₂ = 1) →
        3 ^ (k₁ + k₂) < 2 ^ (k₁ + l₁ + k₂ + l₂) → ¬ TwistTrivial (twoRunPat k₁ l₁ k₂) (k₁ + l₁ + k₂ + l₂)) :=
  ⟨fun hk hne hlt => twist_nontrivial_one_run hk hne hlt, fun hk₁ hk₂ hne hlt => twist_nontrivial_two_runs hk₁ hk₂ hne hlt⟩

end RH.CollatzWindow
