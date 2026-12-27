import Vendor.Whole.Dec27.Collatz.CycleLog
import Vendor.Whole.Dec25.PenroseFigures.ImpossibleStaircase

/-!
# A Collatz cycle is Penrose's staircase, and its heat is `K log 2 − m log 3`

Tom, 2026-12-27: "we use it with hartnold and maybe it goes up same idea we seems to go 1, 4, 2, 1 look at the explainer
video scripts". The explainer's staircase (`scripts/explainer/sec/p5_stairs.py`, §49 of the script): "go once round, and
multiply the misfits; if they make one, the thing can be built" (`RH.PenroseFigures.possible_iff`), and for a spinning
hole "what fails to close is the heat" (`hole_staircase`, `kerr_impossible`). The loop `1 → 4 → 2 → 1` climbs and comes
back to where it started.

**The steps of a cycle are branches of the covers.** On Hartnoll and Yang's table the sum over the covers of degree `p` is
`coverOp p F z = F(p z) + Σ_{j < p} F((z + j)/p)` (`RH.GravityLaw.HoleLattice.coverOp`). An even step `n ↦ n/2` is the
branch `j = 0` of `p = 2`; an odd step `n ↦ (3n + 1)/2` is the branch `z ↦ 3z` of `p = 3` followed by the branch `j = 1`
of `p = 2`. Composed along `K` steps with `m` odd ones they make the affine map `x ↦ (3^m x + S)/2^K`
(`orbit_affine`), whose fixed point is the cycle: `n (2^K − 3^m) = S` (`cycle_linear`).

**The staircase.** Read a cycle of `K = k + 1` steps as `K` pieces round a loop, the joint at `i` being the ratio
`x_{i+1}/x_i` (`stepFig`). It closes (`stepFig_possible`). Split each ratio as a bare step, `1/2` or `3/2`
(`naiveFig`), times what the `+1` adds, `1` or `1 + 1/(3x_i)` (`heatFig`; `stepFig_eq`). The bare steps make Penrose's
impossible staircase: their class is `3^m/2^K ≠ 1` (`naiveFig_class`, `naiveFig_impossible`). The `+1`s carry the
opposite class, `2^K/3^m = e^Λ` (`heatFig_class`).

**The hole.** That class is the growth per turn of the light of a Kerr hole (`RH.PenroseFigures.every_staircase_is_a_hole`),
and its heat over one turn, `2πκ/Ω`, is the linear form `Λ = K log 2 − m log 3` (`cycle_hole`). The hole is hot, never
at full spin, since `2^K ≠ 3^m`. With `RH.Collatz.cycle_least_logForm`, `(3n₀ + 1) Λ ≤ m (1 + Λ)`: the colder the hole of
a cycle, the higher the cycle may sit (`collatz_staircase`).

**Not here.** A lower bound for the heat. This identifies `Λ` as the heat of the hole of a cycle; it does not bound it
from below.
-/

set_option autoImplicit false

noncomputable section

namespace RH.Collatz

open Finset Real RH.PenroseFigures RH.HoleComplexTime RH.KerrComplexTime

/-! ## 1. The composite of the steps -/

/-- The sum that the `+1`s leave: `S₀ = 0`, `S_{k+1} = S_k` after an even step and `3 S_k + 2^k` after an odd one. -/
def gapSum (n : ℕ) : ℕ → ℕ
  | 0 => 0
  | k + 1 => if orbit n k % 2 = 0 then gapSum n k else 3 * gapSum n k + 2 ^ k

theorem card_oddSteps_succ (n k : ℕ) :
    (oddSteps n (k + 1)).card = (oddSteps n k).card + if orbit n k % 2 = 0 then 0 else 1 := by
  unfold oddSteps
  rw [range_add_one, filter_insert]
  by_cases h : orbit n k % 2 = 0
  · simp [h]
  · rw [if_pos h, if_neg h, card_insert_of_notMem (by simp)]

/-- **The composite of `k` steps**: `2^k x_k = 3^{m_k} n + S_k`, the map `x ↦ (3^m x + S)/2^k`. -/
theorem orbit_affine (n k : ℕ) : 2 ^ k * orbit n k = 3 ^ (oddSteps n k).card * n + gapSum n k := by
  induction k with
  | zero => simp [orbit_zero, gapSum, oddSteps]
  | succ k ih =>
    have h2 := two_mul_T (orbit n k)
    rw [card_oddSteps_succ, gapSum, orbit_succ]
    by_cases h : orbit n k % 2 = 0
    · rw [if_pos h] at h2
      rw [if_pos h, if_pos h, add_zero]
      calc 2 ^ (k + 1) * T (orbit n k) = 2 ^ k * (2 * T (orbit n k)) := by ring
        _ = 2 ^ k * orbit n k := by rw [h2]
        _ = _ := ih
    · rw [if_neg h] at h2
      rw [if_neg h, if_neg h]
      calc 2 ^ (k + 1) * T (orbit n k) = 2 ^ k * (2 * T (orbit n k)) := by ring
        _ = 3 * (2 ^ k * orbit n k) + 2 ^ k := by rw [h2]; ring
        _ = 3 ^ ((oddSteps n k).card + 1) * n + (3 * gapSum n k + 2 ^ k) := by rw [ih]; ring

/-- **The cycle equation, linear form**: `n (2^K − 3^m) = S`. -/
theorem cycle_linear {n K : ℕ} (hK : orbit n K = n) :
    n * (2 ^ K - 3 ^ (oddSteps n K).card) = gapSum n K := by
  have h := orbit_affine n K
  rw [hK] at h
  rw [Nat.mul_sub, mul_comm n, mul_comm n]
  omega

/-! ## 2. The staircase of a cycle -/

/-- The element `x_j` of the orbit, as a unit of `ℝ`. -/
def orbitUnit {n : ℕ} (hn : 0 < n) (j : ℕ) : ℝˣ :=
  Units.mk0 (orbit n j : ℝ) (Nat.cast_ne_zero.2 (orbit_pos hn j).ne')

/-- The joint at `i` of the loop of `k + 1` steps: `x_{i+1}/x_i`. -/
def stepFig {n : ℕ} (hn : 0 < n) (k : ℕ) : Fin (k + 1) → ℝˣ := fun i =>
  orbitUnit hn ((i : ℕ) + 1) / orbitUnit hn i

/-- The bare step: `1/2` after an even element, `3/2` after an odd one. -/
def naiveFig (n k : ℕ) : Fin (k + 1) → ℝˣ := fun i =>
  Units.mk0 (if orbit n i % 2 = 0 then 1 / 2 else 3 / 2) (by split_ifs <;> norm_num)

/-- What the `+1` adds: `1` after an even element, `1 + 1/(3x)` after an odd one. -/
def heatFig {n : ℕ} (hn : 0 < n) (k : ℕ) : Fin (k + 1) → ℝˣ := fun i =>
  Units.mk0 (if orbit n i % 2 = 0 then 1 else 1 + 1 / (3 * (orbit n i : ℝ)))
    (by
      split_ifs
      · norm_num
      · have := orbit_pos hn i
        positivity)

/-- **Each joint is a bare step times what the `+1` adds.** -/
theorem stepFig_eq {n : ℕ} (hn : 0 < n) (k : ℕ) (i : Fin (k + 1)) :
    stepFig hn k i = naiveFig n k i * heatFig hn k i := by
  have hx : (0 : ℝ) < orbit n i := by exact_mod_cast orbit_pos hn i
  have h2 : (2 : ℝ) * orbit n ((i : ℕ) + 1) =
      if orbit n i % 2 = 0 then (orbit n i : ℝ) else 3 * orbit n i + 1 := by
    rw [orbit_succ]
    have := two_mul_T (orbit n i)
    split_ifs with h
    · rw [if_pos h] at this; exact_mod_cast this
    · rw [if_neg h] at this; exact_mod_cast this
  ext
  simp only [stepFig, naiveFig, heatFig, orbitUnit, Units.val_div_eq_div_val, Units.val_mul, Units.val_mk0]
  split_ifs with h
  · rw [if_pos h] at h2
    field_simp
    linarith
  · rw [if_neg h] at h2
    field_simp
    linarith

/-- **The cycle closes**: the product of its joints is one. -/
theorem stepFig_class {n k : ℕ} (hn : 0 < n) (hK : orbit n (k + 1) = n) : ∏ i, stepFig hn k i = 1 := by
  simp only [stepFig]
  rw [Fin.prod_univ_eq_prod_range (fun j => orbitUnit hn (j + 1) / orbitUnit hn j) (k + 1),
    Finset.prod_range_div (fun j => orbitUnit hn j), div_eq_one]
  ext
  simp [orbitUnit, hK, orbit_zero]

theorem stepFig_possible {n k : ℕ} (hn : 0 < n) (hK : orbit n (k + 1) = n) : Possible (stepFig hn k) :=
  (possible_iff _).2 (stepFig_class hn hK)

/-- **The class of the bare steps is `3^m/2^K`.** -/
theorem naiveFig_class (n k : ℕ) :
    ((∏ i, naiveFig n k i : ℝˣ) : ℝ) = (3 : ℝ) ^ (oddSteps n (k + 1)).card / 2 ^ (k + 1) := by
  rw [Units.coe_prod]
  simp only [naiveFig, Units.val_mk0]
  rw [Fin.prod_univ_eq_prod_range (fun j => if orbit n j % 2 = 0 then (1 / 2 : ℝ) else 3 / 2) (k + 1), prod_ite,
    prod_const, prod_const]
  have hc := card_filter_add_card_filter_not (s := range (k + 1)) (fun j => orbit n j % 2 = 0)
  rw [card_range] at hc
  change (1 / 2 : ℝ) ^ (evenSteps n (k + 1)).card * (3 / 2) ^ (oddSteps n (k + 1)).card = _
  have hc' : (evenSteps n (k + 1)).card + (oddSteps n (k + 1)).card = k + 1 := hc
  have h2 : (2 : ℝ) ^ (k + 1) = 2 ^ (evenSteps n (k + 1)).card * 2 ^ (oddSteps n (k + 1)).card := by
    rw [← pow_add, hc']
  rw [h2, div_pow, div_pow, one_pow]
  field_simp

/-- **Penrose's staircase**: on a cycle the bare steps, `×1/2` and `×3/2`, do not close. -/
theorem naiveFig_impossible {n k : ℕ} (hn : 0 < n) (hK : orbit n (k + 1) = n) : ¬Possible (naiveFig n k) := by
  rw [possible_iff]
  intro h
  have hc := naiveFig_class n k
  rw [h, Units.val_one, eq_div_iff (by positivity), one_mul] at hc
  have hlt := (three_pow_lt_two_pow hn (Nat.succ_pos k) hK).2
  have : ((3 ^ (oddSteps n (k + 1)).card : ℕ) : ℝ) = ((2 ^ (k + 1) : ℕ) : ℝ) := by push_cast; linarith
  exact absurd (by exact_mod_cast this) (ne_of_lt hlt)

/-- **The `+1`s carry the opposite class**: `∏ (1 + 1/(3xᵢ)) = 2^K/3^m = e^Λ`. -/
theorem heatFig_class {n k : ℕ} (hn : 0 < n) (hK : orbit n (k + 1) = n) :
    ((∏ i, heatFig hn k i : ℝˣ) : ℝ) = (2 : ℝ) ^ (k + 1) / 3 ^ (oddSteps n (k + 1)).card ∧
      ((∏ i, heatFig hn k i : ℝˣ) : ℝ) = exp (logForm (k + 1) (oddSteps n (k + 1)).card) := by
  have h1 := stepFig_class hn hK
  simp_rw [stepFig_eq hn k, prod_mul_distrib] at h1
  have h2 := congrArg (fun u : ℝˣ => (u : ℝ)) h1
  simp only [Units.val_mul, Units.val_one] at h2
  rw [naiveFig_class] at h2
  have e : ((∏ i, heatFig hn k i : ℝˣ) : ℝ) = (2 : ℝ) ^ (k + 1) / 3 ^ (oddSteps n (k + 1)).card := by
    rw [eq_div_iff (by positivity)]
    field_simp at h2
    linarith
  exact ⟨e, by rw [e, exp_logForm]⟩

/-! ## 3. The hole of a cycle -/

/-- **The hole of a cycle.** There is a Kerr hole whose light grows by `2^K/3^m` in one turn, and its heat over one turn,
`2πκ/Ω`, is `Λ = K log 2 − m log 3`. -/
theorem cycle_hole {n k : ℕ} (hn : 0 < n) (hK : orbit n (k + 1) = n) :
    ∃ M a : ℝ, 0 < a ∧ a < M ∧
      (turnFactor (kp M a) (omp M a) : ℝ) = (2 : ℝ) ^ (k + 1) / 3 ^ (oddSteps n (k + 1)).card ∧
      2 * π * kp M a / omp M a = logForm (k + 1) (oddSteps n (k + 1)).card := by
  have hlt := (three_pow_lt_two_pow hn (Nat.succ_pos k) hK).2
  have hS : 1 < (2 : ℝ) ^ (k + 1) / 3 ^ (oddSteps n (k + 1)).card := by
    rw [one_lt_div (by positivity)]
    exact_mod_cast hlt
  obtain ⟨M, a, ha, haM, hT⟩ := every_staircase_is_a_hole hS
  refine ⟨M, a, ha, haM, hT, ?_⟩
  rw [← log_turn, hT, ← exp_logForm, log_exp]

/-- **A Collatz cycle is Penrose's staircase, heated by `K log 2 − m log 3`.** For a closed orbit of a positive `n` with
`K = k + 1` steps, `m` of them odd, and any lower bound `n₀` of it: the steps close; the bare steps `×1/2`, `×3/2` do not,
their class being `3^m/2^K`; the `+1`s carry `e^Λ`; there is a Kerr hole whose heat over one turn is `Λ`; and
`(3n₀ + 1) Λ ≤ m (1 + Λ)`. -/
theorem collatz_staircase {n k n₀ : ℕ} (hn : 0 < n) (hK : orbit n (k + 1) = n)
    (h₀ : ∀ i ∈ range (k + 1), n₀ ≤ orbit n i) :
    Possible (stepFig hn k) ∧ ¬Possible (naiveFig n k) ∧
      ((∏ i, heatFig hn k i : ℝˣ) : ℝ) = exp (logForm (k + 1) (oddSteps n (k + 1)).card) ∧
      (∃ M a : ℝ, 0 < a ∧ a < M ∧ 2 * π * kp M a / omp M a = logForm (k + 1) (oddSteps n (k + 1)).card) ∧
      ((3 * n₀ + 1 : ℕ) : ℝ) * logForm (k + 1) (oddSteps n (k + 1)).card ≤
        (oddSteps n (k + 1)).card * (1 + logForm (k + 1) (oddSteps n (k + 1)).card) := by
  obtain ⟨M, a, ha, haM, -, hheat⟩ := cycle_hole hn hK
  exact ⟨stepFig_possible hn hK, naiveFig_impossible hn hK, (heatFig_class hn hK).2, ⟨M, a, ha, haM, hheat⟩,
    cycle_least_logForm hn (Nat.succ_pos k) hK h₀⟩

/-- The loop `1 → 2 → 1` (in the form `1 → 4 → 2 → 1` with the halving after `3n + 1` taken at once): `K = 2`, `m = 1`,
the class of its bare steps is `3/4`, and its heat is `Λ = 2 log 2 − log 3 = log (4/3)`. -/
theorem trivial_staircase : logForm 2 (oddSteps 1 2).card = log (4 / 3) := by
  rw [oddSteps_one_two, card_singleton, logForm]
  rw [show (4 / 3 : ℝ) = 2 ^ 2 / 3 by norm_num, log_div (by norm_num) (by norm_num), log_pow]
  push_cast
  ring

end RH.Collatz
