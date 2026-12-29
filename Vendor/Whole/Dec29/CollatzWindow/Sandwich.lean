import Vendor.Whole.Dec29.CollatzWindow.Frozen
import Vendor.Whole.Dec27.Collatz.CycleAbc
import Vendor.Whole.Dec27.Collatz.CycleTwoLogs

/-!
# The least element of a nontrivial cycle, between the million check and the abc and two-log ceilings

Tom, 2026-12-29: "you're not looking for things we already have that would fit and close it", "Wire it".

**What was there.** Read from its least element `n₀`, a cycle of `K` steps, `m` of them odd:
* `RH.Collatz.cycle_least_le_abc` (`CycleAbc`, §Dec27): OpenAI's effective abc on `3^m + (2^K − 3^m) = 2^K` gives, for every `δ > 0`,
  `(3n₀ + 1)^{1+δ} ≤ cutoff δ · (6m)^{1+δ} · (2^K)^δ`, so `n₀ ≤ C(δ) m 2^{δK/(1+δ)}`.
* `RH.Collatz.cycle_least_twoLogs` (`CycleTwoLogs`, on `Dec27/TwoLogs`): with no hypothesis, the linear form in two logarithms gives
  `3n₀ + 1 ≤ 2m · exp(3·10⁶ L⁴)`, `L = max(41, ⌈log K⌉)`.
* `least_bracket` (§281): `1 − (2/3)^m ≤ n₀ (e^Λ − 1)` and `(3n₀ + 1)(1 − e^{−Λ}) ≤ m`, `Λ = K log 2 − m log 3`: `n₀` is `1/Λ` up to
  a factor `m`.
* `verified_million`, `cycle_long` (§314): every number up to `10^6` reaches 1; a nontrivial cycle has `m ≥ 2966`, `K ≥ 4701`.

**1. The sandwich.** **`least_above_million`**: the least element of a nontrivial cycle exceeds `10^6`. **`cycle_sandwich`**: for a
nontrivial cycle read from its least element, all of the above at once: `10^6 < n₀`, `m ≥ 2966`, `K ≥ 4701`, the bracket by `1/Λ`, the
two-log ceiling, and the abc ceiling for every `δ > 0`.

**2. The missing input, named.** **`least_rotation`**: every nontrivial cycle can be read from its least element. `LeastBeatsAbc`: for
some `δ > 0`, the least element of every nontrivial cycle lies above the abc ceiling, `(3n₀ + 1)^{1+δ} > cutoff δ (6m)^{1+δ} (2^K)^δ`.
**`noNontrivialCycle_of_leastBeatsAbc`**: that statement gives `NoNontrivialCycle`. It is the open input of the cycle half in the form the
tree's ceilings ask for: a lower bound on the least element that grows with `K` faster than `m 2^{δK/(1+δ)}`.

**What it teaches.** The tree squeezes the least element of a nontrivial cycle from both sides: above by the arithmetic of `2` and `3`
(effective abc: subexponential in `K`; two logarithms: quasi-polynomial, `e^{C (log K)⁴}`), below by the finite check (`10^6`) and by the
heat (`≳ 1/Λ`). The lower bounds do not grow with `K`: `1/Λ` is at most the abc ceiling over `m`, because abc bounds `Λ` from below too,
and the bracket's two sides differ only by `m/3` (`window_nonempty`). So the sandwich never closes by itself; closing it needs a lower
bound in `K`, `LeastBeatsAbc`, and nothing in the tree provides one.

**Triviality check.** `cycle_sandwich` collects proved theorems; `least_rotation` is `orbit_mod`; `noNontrivialCycle_of_leastBeatsAbc`
is the contrapositive of `cycle_least_le_abc` and is conditional on the open input. No range moves.
-/

set_option autoImplicit false

noncomputable section

namespace RH.CollatzWindow

open Finset Real RH.Collatz

/-- **The least element of a nontrivial cycle exceeds `10^6`.** -/
theorem least_above_million {n₀ K : ℕ} (hn : 0 < n₀) (hK0 : 0 < K) (hK : orbit n₀ K = n₀)
    (hnt : ¬ (n₀ = 1 ∨ n₀ = 2)) : 1000000 < n₀ := by
  by_contra h
  push Not at h
  obtain ⟨k, hk⟩ := verified_million hn h
  have hq := orbit_after_one hk (K * (k + 1) - k)
  have hle : k ≤ K * (k + 1) := by nlinarith
  rw [show k + (K * (k + 1) - k) = K * (k + 1) by omega, orbit_mod hK, Nat.mul_mod_right, orbit_zero] at hq
  exact hnt hq

/-- **The sandwich**: for a nontrivial cycle read from its least element `n₀`, with `m` odd steps among `K`. -/
theorem cycle_sandwich {n₀ K : ℕ} (hn : 0 < n₀) (hK0 : 0 < K) (hK : orbit n₀ K = n₀)
    (hmin : ∀ i ∈ range K, n₀ ≤ orbit n₀ i) (hnt : ¬ (n₀ = 1 ∨ n₀ = 2)) :
    1000000 < n₀ ∧ 2966 ≤ (oddSteps n₀ K).card ∧ 4701 ≤ K ∧
      1 - ((2 : ℝ) / 3) ^ (oddSteps n₀ K).card ≤ n₀ * (exp (logForm K (oddSteps n₀ K).card) - 1) ∧
      ((3 * n₀ + 1 : ℕ) : ℝ) * (1 - exp (-(logForm K (oddSteps n₀ K).card))) ≤ (oddSteps n₀ K).card ∧
      ((3 * n₀ + 1 : ℕ) : ℝ) ≤
        2 * (oddSteps n₀ K).card * exp (3000000 * (RH.TwoLogs.twoLogL K (oddSteps n₀ K).card : ℝ) ^ 4) ∧
      ∀ δ : ℝ, 0 < δ → ((3 * n₀ + 1 : ℕ) : ℝ) ^ (1 + δ) ≤
        (OAI.NumberTheory.ABC.Effective.cutoff δ : ℝ) * ((6 * (oddSteps n₀ K).card : ℕ) : ℝ) ^ (1 + δ) *
          ((2 ^ K : ℕ) : ℝ) ^ δ := by
  obtain ⟨hm, hKl⟩ := cycle_long hn hK0 hK hnt
  obtain ⟨hb1, hb2⟩ := least_bracket hn hK0 hK hmin
  exact ⟨least_above_million hn hK0 hK hnt, hm, hKl, hb1, hb2, cycle_least_twoLogs hn hK0 hK hmin,
    fun δ hδ => cycle_least_le_abc δ hδ hn hK0 hK hmin⟩

/-! ## 2. The missing input, named -/

/-- **Every cycle can be read from its least element**, and that element is trivial only if the cycle is. -/
theorem least_rotation {n K : ℕ} (hn : 0 < n) (hK0 : 0 < K) (hK : orbit n K = n) :
    ∃ n₀, (∃ t, orbit n t = n₀) ∧ 0 < n₀ ∧ orbit n₀ K = n₀ ∧ (∀ i ∈ range K, n₀ ≤ orbit n₀ i) ∧
      ((n₀ = 1 ∨ n₀ = 2) → n = 1 ∨ n = 2) := by
  obtain ⟨t, ht, htmin⟩ := Finset.exists_min_image (range K) (orbit n) ⟨0, mem_range.2 hK0⟩
  refine ⟨orbit n t, ⟨t, rfl⟩, orbit_pos hn t, ?_, ?_, ?_⟩
  · rw [← orbit_add_steps, orbit_mod hK, show (t + K) % K = t % K by simp, ← orbit_mod hK]
  · intro i _
    rw [← orbit_add_steps, orbit_mod hK (t + i)]
    exact htmin _ (mem_range.2 (Nat.mod_lt _ hK0))
  · intro h12
    have h1 : ∃ s, orbit n s = 1 := by
      rcases h12 with h | h
      · exact ⟨t, h⟩
      · exact ⟨t + 1, by rw [orbit_succ, h]; rfl⟩
    obtain ⟨s, hs⟩ := h1
    have hq := orbit_after_one hs (K * (s + 1) - s)
    have hle : s ≤ K * (s + 1) := by nlinarith
    rw [show s + (K * (s + 1) - s) = K * (s + 1) by omega, orbit_mod hK, Nat.mul_mod_right, orbit_zero] at hq
    exact hq

/-- **The missing input**: for some `δ > 0`, the least element of every nontrivial cycle lies above the abc ceiling. -/
def LeastBeatsAbc : Prop :=
  ∃ δ : ℝ, 0 < δ ∧ ∀ n₀ K : ℕ, 0 < n₀ → 0 < K → orbit n₀ K = n₀ → (∀ i ∈ range K, n₀ ≤ orbit n₀ i) →
    ¬ (n₀ = 1 ∨ n₀ = 2) →
      (OAI.NumberTheory.ABC.Effective.cutoff δ : ℝ) * ((6 * (oddSteps n₀ K).card : ℕ) : ℝ) ^ (1 + δ) *
        ((2 ^ K : ℕ) : ℝ) ^ δ < ((3 * n₀ + 1 : ℕ) : ℝ) ^ (1 + δ)

/-- **The missing input closes the cycle half**: it contradicts the abc ceiling at every nontrivial cycle. -/
theorem noNontrivialCycle_of_leastBeatsAbc (h : LeastBeatsAbc) : NoNontrivialCycle := by
  intro n K hn hK0 hK
  obtain ⟨δ, hδ, hbeat⟩ := h
  obtain ⟨n₀, -, hn₀, hK₀, hmin, htriv⟩ := least_rotation hn hK0 hK
  by_contra hnt
  have hnt₀ : ¬ (n₀ = 1 ∨ n₀ = 2) := fun h12 => hnt (htriv h12)
  have hgt := hbeat n₀ K hn₀ hK0 hK₀ hmin hnt₀
  have hle := cycle_least_le_abc δ hδ hn₀ hK0 hK₀ hmin
  linarith

end RH.CollatzWindow
