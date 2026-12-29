import Vendor.Whole.Dec29.DedekindSum.Formula
import Vendor.Whole.Dec27.Collatz.LoopBench
import Vendor.Whole.Dec27.Collatz.CycleRuns
import Vendor.Whole.Dec28.CollatzTable.CollatzTable

/-!
# A Collatz pattern as a closed orbit of the billiard, and its knot

Tom, 2026-12-29: "Join Collatz to the knots. Write a Collatz pattern as a billiard word, compute its linking number, set it
against the cycle test".

**What was there.** The two shears `T = (1 1; 0 1)` and `R = (1 0; 1 1)` (`RH.DedekindSum.shT`, `shR`); `Turns`, `Links` and
their additivity on matrices without negative entries (`RH.EraKnot.Turns.mul`, `RH.GhysLink.Links.mul`), `T` with `+1` and `R`
with `−1` (`links_T₁'`, `links_R₁'`); Rademacher's function from the entries, `(a + d)/c − 12 s(d, c) − 3` (`rademacher`); the
geodesic of a matrix with its axis (`RH.EraKnot.Axis`), the turns of `Δ` along it (`Axis.cycle_winds`) and Gauss's integral with
the trefoil (`RH.GhysLink.cycle_link`, `cycle_off`); the billiard's eras as `Am a = (a 1; 1 0)`, `Am a · Am b = T^a R^b`. On the
Collatz side: patterns and their counts (`RH.Collatz.patOdd`), a cycle exactly when `2^K − 3^m ∣ S` (`pattern_cycle_iff`), the
same-count pair `1010`, `0110` (`same_count_test`), every cycle a list of runs read from its least element (`cycle_decompose`,
`RunsFrom`), and `0 < K − m log₂ 3`, `(K − m log₂ 3) log 2 ≤ 2m/(3n₀ + 1)` (`RH.CollatzTable.cycle_approx`).

**1. The billiard word.** `bword ε k`: the shears in the order of the steps, `T` at an odd step and `R` at an even one.
* **`bword_turns_links`**: it turns `log Δ`, and links the trefoil, `2m − k` times, `m` the odd steps.
* `bword_dedekind`: so Dedekind's formula of the word is `2m − k`: `(a + d)/c − 12 s(d, c) − 3 = 2m − k`.
* **`runs_word`**, **`cycle_eras`**: a list of runs `(k₁, l₁), …, (k_r, l_r)` has the word `∏ Am kⱼ · Am lⱼ`, the billiard's matrix of
  `2r` eras of lengths `k₁, l₁, …`: read from its least element, a Collatz cycle is the billiard cycle whose eras are its runs.

**2. The closed orbit and its knot.**
* `axis_of_pos`: every matrix without negative entries, with `c > 0` and trace above 2, has its axis (`eig`, `fixPt`).
* `bword_low`, `bword_top`, `trace_gt_two`, **`bword_axis`**: a pattern with both letters has one.
* **`pattern_link`**, **`pattern_winds`**, **`pattern_ghys`**: along that closed orbit the discriminant runs round zero `2m − K` times,
  and Gauss's linking number with the trefoil, seen from any point on neither curve, is `2m − K`.
* `cycle_letters`, **`collatz_cycle_link`**, **`collatz_cycle_ghys`**: every Collatz cycle has both letters, and its orbit links the
  trefoil `2m − K` times.
* `bword_add`, `natPat_shift`, **`cycle_conj`**: the points of one Collatz cycle give conjugate words, `P W_a = W₀ P` with `P`
  without negative entries: a Collatz cycle is one closed orbit of the billiard, whichever point it is read from.

**3. Against the cycle test.**
* **`cycle_link_floor`**: if `2m < (3n₀ + 1) log 2`, the linking number of the cycle is `⌊m (2 − log₂ 3)⌋`: a function of `m` alone.
* **`cycle_link_pos`**: with `m ≥ 3` as well, it is at least `1`. **`trivial_link`**: `1 → 2 → 1`, gone round `t` times, has `0`.
* **`no_link_criterion`**: no predicate of `K` and the linking number decides which contracting patterns carry cycles: `1010`
  and `0110` both have `0`, and only the first closes.
* `last_letter`, `cancel_shear`, **`bword_inj`**, **`cycle_iff_of_bword`**: the billiard word determines the pattern, so whether a
  pattern closes is a property of its word.
* `bword_congr`, `pos_is_bword`, **`every_word_is_a_pattern`**: every matrix without negative entries and of determinant one is the
  word of a pattern. With `bword_inj`, patterns of `k` steps and such words of `k` letters correspond one to one: the closed
  orbits of the billiard are the cyclic Collatz patterns with both letters, and the cycles are some of them.
* **`test_words`**: the words of `1010` and `0110` are `(5 3; 3 2)` and `(3 2; 4 3)`, traces `7` and `6`: the billiard's length
  separates the pair that every trace of the Collatz composite and the linking number confuse.

**What it teaches.** On words without negative entries Rademacher's function is additive with `T ↦ 1`, `R ↦ −1`, so the knot of a
Collatz orbit counts letters: `2m − K`, the odd steps less the even ones. That is the count again, the diagonal of the composite in
another form, and the cycle test cannot be read off it. On a cycle whose least element is not small it is pinned to
`⌊m (2 − log₂ 3)⌋`, the fractional part of `m log₂ 3` deciding `K`; `1 → 2 → 1` is the unknotted one, `0`. The order of the
steps lives in the rest of the orbit, in its length `2 log λ`, with `λ + 1/λ` the trace, and the Dedekind sum of its row, which
Dedekind's formula ties to the trace by `12 s(d, c) = (a + d)/c − 3 − (2m − K)`. The word is complete, so the cycles are a set of
closed orbits of the billiard, and the question is which.

**Triviality check.** `bword_turns_links` is `Turns.mul` and `Links.mul` letter by letter: the content is that the Collatz letters
are the billiard's shears with the tree's signs, and the closed-orbit statements around it (`bword_axis`, `pattern_ghys`,
`cycle_conj`, `cycle_eras`). `cycle_link_floor` is `cycle_approx` and `Int.floor_eq_iff`. `bword_inj` and `pos_is_bword` are the
freeness of the two shears among matrices without negative entries, the second by the induction of `pos_word`. `no_link_criterion` is `same_count_test`. **Not here:** a property of the billiard
class, other than being the class of a cycle, that singles the Collatz cycles out; the Gauss periodic point of a Collatz word.
-/

set_option autoImplicit false

noncomputable section

namespace RH.CollatzKnot

open Finset Matrix RH.Collatz RH.EraKnot RH.GhysLink RH.DedekindSum RH.HopfLink RH.GravityLaw.ClassicalLimit

/-! ## 1. The billiard word of a pattern -/

/-- The shear of one step: `T` at an odd step, `R` at an even one. -/
def shear : Bool → M2
  | true => shT
  | false => shR

/-- **The billiard word** of the first `k` steps of a pattern: the shears in the order of the steps, later steps on the
right. -/
def bword (ε : ℕ → Bool) : ℕ → M2
  | 0 => !![1, 0; 0, 1]
  | k + 1 => bword ε k * shear (ε k)

theorem bword_zero (ε : ℕ → Bool) : bword ε 0 = !![1, 0; 0, 1] := rfl

theorem mul_id2 (M : M2) : M * !![1, 0; 0, 1] = M := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

theorem bword_succ (ε : ℕ → Bool) (k : ℕ) : bword ε (k + 1) = bword ε k * shear (ε k) := rfl

/-- The count moves by one at each step: up at an odd step, down at an even one. -/
theorem count_succ (ε : ℕ → Bool) (k : ℕ) :
    2 * (patOdd ε (k + 1) : ℤ) - ((k + 1 : ℕ) : ℤ) = (2 * (patOdd ε k : ℤ) - k) + (if ε k then 1 else -1) := by
  rw [patOdd_succ]
  cases ε k <;> simp <;> ring

/-- **The billiard word of a pattern turns `log Δ`, and links the trefoil, `2m − k` times**: one for each odd step, less one
for each even step. -/
theorem bword_turns_links (ε : ℕ → Bool) (k : ℕ) :
    Turns (bword ε k) (2 * (patOdd ε k : ℤ) - k) ∧ Links (bword ε k) (2 * (patOdd ε k : ℤ) - k) := by
  induction k with
  | zero =>
    have e : 2 * (patOdd ε 0 : ℤ) - ((0 : ℕ) : ℤ) = 0 := by simp [patOdd]
    have t := turns_one
    have l := links_one
    rw [Matrix.one_fin_two] at t l
    rw [bword_zero, e]
    exact ⟨t, l⟩
  | succ k ih =>
    obtain ⟨t, l⟩ := ih
    rw [bword_succ, count_succ]
    cases h : ε k
    · exact ⟨t.mul links_R₁'.1, l.mul links_R₁'.2⟩
    · exact ⟨t.mul links_T₁'.1, l.mul links_T₁'.2⟩

theorem bword_pos (ε : ℕ → Bool) (k : ℕ) : Pos (bword ε k) := (bword_turns_links ε k).1.1

/-- **Dedekind's formula for the word of a pattern**: `(a + d)/c − 12 s(d, c) − 3 = 2m − k`. -/
theorem bword_dedekind (ε : ℕ → Bool) (k : ℕ) (hc : 0 < bword ε k 1 0) :
    turnsOf (bword ε k) = 2 * (patOdd ε k : ℚ) - k := by
  rw [← rademacher hc (bword_turns_links ε k).1]; push_cast; ring

/-! ### The runs are the eras -/

/-- The billiard's matrix of the eras `k₁, l₁, k₂, l₂, …` of a list of runs. -/
def runWord : List (ℕ × ℕ) → M2
  | [] => !![1, 0; 0, 1]
  | (k, l) :: R => Am k * Am l * runWord R

/-- The word splits where the steps do. -/
theorem bword_add (ε : ℕ → Bool) (a : ℕ) : ∀ b, bword ε (a + b) = bword ε a * bword (fun i => ε (a + i)) b
  | 0 => by rw [add_zero, bword_zero, mul_id2]
  | b + 1 => by
    rw [← add_assoc, bword_succ, bword_add ε a b, bword_succ, mul_assoc]

theorem bword_true (ε : ℕ → Bool) : ∀ k, (∀ i < k, ε i = true) → bword ε k = !![1, (k : ℤ); 0, 1]
  | 0, _ => by rw [bword_zero]; ext i j; fin_cases i <;> fin_cases j <;> simp
  | k + 1, h => by
    rw [bword_succ, bword_true ε k (fun i hi => h i (by omega)), h k (by omega)]
    change !![1, (k : ℤ); 0, 1] * shT = _
    rw [mul_T]; ext i j; fin_cases i <;> fin_cases j <;> simp; ring

theorem bword_false (ε : ℕ → Bool) : ∀ k, (∀ i < k, ε i = false) → bword ε k = !![1, 0; (k : ℤ), 1]
  | 0, _ => by rw [bword_zero]; ext i j; fin_cases i <;> fin_cases j <;> simp
  | k + 1, h => by
    rw [bword_succ, bword_false ε k (fun i hi => h i (by omega)), h k (by omega)]
    change !![1, 0; (k : ℤ), 1] * shR = _
    rw [mul_R]; ext i j; fin_cases i <;> fin_cases j <;> simp

theorem natPat_odd {n j : ℕ} (h : orbit n j % 2 = 1) : natPat n j = true := by simp [natPat, h]
theorem natPat_even {n j : ℕ} (h : orbit n j % 2 = 0) : natPat n j = false := by simp [natPat, h]

/-- **A list of runs has the word of its eras**: `k` odd steps then `l` even steps is `T^k R^l = Am k · Am l`. -/
theorem runs_word (n : ℕ) : ∀ (R : List (ℕ × ℕ)) (u : ℕ), RunsFrom n u R →
    bword (fun i => natPat n (u + i)) (runLen R) = runWord R
  | [], _, _ => by simp [runLen, runWord, bword]
  | (k, l) :: R, u, ⟨_, _, ho, he, hR⟩ => by
    have e1 : bword (fun i => natPat n (u + i)) k = !![1, (k : ℤ); 0, 1] :=
      bword_true _ k fun i hi => natPat_odd (ho i hi)
    have e2 : bword (fun i => natPat n (u + (k + i))) l = !![1, 0; (l : ℤ), 1] :=
      bword_false _ l fun i hi => natPat_even (by rw [← add_assoc]; exact he i hi)
    have e3 : bword (fun i => natPat n (u + (k + l + i))) (runLen R) = runWord R := by
      have := runs_word n R (u + k + l) hR
      simpa only [add_assoc] using this
    rw [runLen, bword_add, bword_add, e1]
    simp only [add_assoc] at e2 e3 ⊢
    rw [e2, e3, runWord]
    congr 1
    ext i j; fin_cases i <;> fin_cases j <;> simp [Am, Matrix.mul_apply, Fin.sum_univ_two]; ring

/-- **Read from its least element, a Collatz cycle is the billiard cycle whose eras are its runs.** -/
theorem cycle_eras {n K : ℕ} (hn : 0 < n) (hK0 : 0 < K) (hK : orbit n K = n) :
    ∃ t < K, (∀ i, orbit n t ≤ orbit (orbit n t) i) ∧ ∃ R : List (ℕ × ℕ), R ≠ [] ∧ RunsFrom (orbit n t) 0 R ∧
      runLen R = K ∧ bword (natPat (orbit n t)) K = runWord R := by
  obtain ⟨t, ht, hmin, -, R, hR, hruns, hlen⟩ := cycle_decompose hn hK0 hK
  refine ⟨t, ht, hmin, R, hR, hruns, hlen, ?_⟩
  have := runs_word (orbit n t) R 0 hruns
  simp only [zero_add] at this
  rw [← hlen, this]

/-! ## 2. The closed orbit and its knot -/

/-- The larger eigenvalue of a matrix of determinant one. -/
def eig (M : M2) : ℝ := (((M 0 0 + M 1 1 : ℤ) : ℝ) + Real.sqrt (((M 0 0 + M 1 1 : ℤ) : ℝ) ^ 2 - 4)) / 2

/-- The fixed point in front. -/
def fixPt (M : M2) : ℝ := (eig M - M 1 1) / M 1 0

/-- **Every matrix without negative entries, with `c > 0` and trace above `2`, has its axis.** -/
theorem axis_of_pos {M : M2} (h : Pos M) (hc : 0 < M 1 0) (ht : 2 < M 0 0 + M 1 1) : Axis M (fixPt M) (eig M) := by
  set t : ℝ := ((M 0 0 + M 1 1 : ℤ) : ℝ) with ht'
  have t2 : (2 : ℝ) < t := by rw [ht']; exact_mod_cast ht
  have hs : 0 ≤ t ^ 2 - 4 := by nlinarith
  have sq := Real.sq_sqrt hs
  have sp : 0 < Real.sqrt (t ^ 2 - 4) := Real.sqrt_pos.2 (by nlinarith)
  have c0 : (0 : ℝ) < M 1 0 := by exact_mod_cast hc
  have dt : (M 0 0 : ℝ) * M 1 1 - M 0 1 * M 1 0 = 1 := by exact_mod_cast h.det
  have tt : t = (M 0 0 : ℝ) + M 1 1 := by rw [ht']; push_cast; ring
  have e : eig M = (t + Real.sqrt (t ^ 2 - 4)) / 2 := rfl
  have quad : eig M ^ 2 - t * eig M + 1 = 0 := by rw [e]; linear_combination sq / 4
  have cy : (M 1 0 : ℝ) * fixPt M = eig M - M 1 1 := by rw [fixPt]; field_simp
  refine ⟨h, hc, ?_, by linarith, by rw [e]; linarith⟩
  have k : (M 1 0 : ℝ) * ((M 0 0 : ℝ) * fixPt M + M 0 1 - eig M * fixPt M) = 0 := by
    linear_combination ((M 0 0 : ℝ) - eig M) * cy - quad - eig M * tt - dt
  rcases mul_eq_zero.1 k with z | z
  · exact absurd z c0.ne'
  · linarith

/-- Both entries off the diagonal positive: the trace is at least `3`. -/
theorem trace_gt_two {M : M2} (h : Pos M) (hb : 0 < M 0 1) (hc : 0 < M 1 0) : 2 < M 0 0 + M 1 1 := by
  have a := Pos.a_pos h
  have d := Pos.d_pos h
  have det := h.det
  by_contra k
  have a1 : M 0 0 = 1 := by omega
  have d1 : M 1 1 = 1 := by omega
  rw [a1, d1] at det
  nlinarith [mul_pos hb hc]

/-- An even step makes the lower corner positive, and it stays so. -/
theorem bword_low (ε : ℕ → Bool) : ∀ k, (∃ i < k, ε i = false) → 0 < bword ε k 1 0
  | 0, ⟨i, hi, _⟩ => absurd hi (Nat.not_lt_zero i)
  | k + 1, ⟨i, hi, he⟩ => by
    have P := bword_pos ε k
    rw [bword_succ]
    cases h : ε k
    · change 0 < (bword ε k * shR) 1 0
      rw [mul_R]; simp; have := Pos.d_pos P; have := P.c; omega
    · change 0 < (bword ε k * shT) 1 0
      rw [mul_T]; simp
      have ne : i ≠ k := fun e => by rw [e, h] at he; exact absurd he (by decide)
      exact bword_low ε k ⟨i, by omega, he⟩

/-- An odd step makes the upper corner positive, and it stays so. -/
theorem bword_top (ε : ℕ → Bool) : ∀ k, (∃ i < k, ε i = true) → 0 < bword ε k 0 1
  | 0, ⟨i, hi, _⟩ => absurd hi (Nat.not_lt_zero i)
  | k + 1, ⟨i, hi, he⟩ => by
    have P := bword_pos ε k
    rw [bword_succ]
    cases h : ε k
    · change 0 < (bword ε k * shR) 0 1
      rw [mul_R]; simp
      have ne : i ≠ k := fun e => by rw [e, h] at he; exact absurd he (by decide)
      exact bword_top ε k ⟨i, by omega, he⟩
    · change 0 < (bword ε k * shT) 0 1
      rw [mul_T]; simp; have := Pos.a_pos P; have := P.b; omega

/-- **A pattern with both letters has a closed orbit of the billiard.** -/
theorem bword_axis (ε : ℕ → Bool) (K : ℕ) (hT : ∃ i < K, ε i = true) (hR : ∃ i < K, ε i = false) :
    Axis (bword ε K) (fixPt (bword ε K)) (eig (bword ε K)) :=
  axis_of_pos (bword_pos ε K) (bword_low ε K hR) (trace_gt_two (bword_pos ε K) (bword_top ε K hT) (bword_low ε K hR))

/-- The orbit of the pattern on the three-sphere: `(g₄, g₆)` of its lattices, once round. -/
def collatzLoop (ε : ℕ → Bool) (K : ℕ) : ℝ → V4 := cycleLoop (bword ε K) (fixPt (bword ε K)) (eig (bword ε K))

section
variable (ε : ℕ → Bool) (K : ℕ) (hT : ∃ i < K, ε i = true) (hR : ∃ i < K, ε i = false)
include hT hR

/-- **Along the orbit of a pattern the discriminant runs round zero `2m − K` times.** -/
theorem pattern_winds : Winds (fun s => latticeDelta (w₁ (bword ε K) (fixPt (bword ε K)) (eig (bword ε K)) s) (w₂ s))
    (Real.log (eig (bword ε K))) (2 * (patOdd ε K : ℤ) - K) :=
  (bword_axis ε K hT hR).cycle_winds (bword_turns_links ε K).1

/-- **Gauss's integral of the orbit of a pattern with the trefoil is `2m − K`.** -/
theorem pattern_link : Loop (collatzLoop ε K) ∧ I (collatzLoop ε K) knot = ((2 * (patOdd ε K : ℤ) - K : ℤ) : ℝ) :=
  cycle_link (bword_axis ε K hT hR) (bword_turns_links ε K).2

/-- **Ghys's theorem for a Collatz pattern**: laid out in space from any point on neither curve, the orbit of the pattern and
the trefoil have the linking number `2m − K`. -/
theorem pattern_ghys (p : Sph) (h₁ : ∀ t, collatzLoop ε K t ≠ p.1) (h₂ : ∀ u, knot u ≠ p.1) :
    gaussLink (fun t => st (spin p.1 (collatzLoop ε K t))) (fun u => st (spin p.1 (knot u))) =
      ((2 * (patOdd ε K : ℤ) - K : ℤ) : ℝ) := by
  obtain ⟨L, e⟩ := pattern_link ε K hT hR
  rw [I_gauss (L.spin p.2) (knot_loop.spin p.2) (fun t k => h₁ t ((spin_eq_pole p.2).1 k))
    (fun u k => h₂ u ((spin_eq_pole p.2).1 k)), I_view L knot_loop (cycle_off (bword_axis ε K hT hR)) p, e]
end

/-- A Collatz cycle has an odd step and an even one. -/
theorem cycle_letters {n K : ℕ} (hn : 0 < n) (hK0 : 0 < K) (hK : orbit n K = n) :
    (∃ i < K, natPat n i = true) ∧ (∃ i < K, natPat n i = false) := by
  obtain ⟨hne, hlt⟩ := three_pow_lt_two_pow hn hK0 hK
  constructor
  · obtain ⟨i, hi⟩ := hne
    rw [oddSteps, mem_filter, mem_range] at hi
    exact ⟨i, hi.1, by simp [natPat, hi.2]⟩
  · by_contra h
    push Not at h
    have hc : (oddSteps n K).card = K := by
      rw [oddSteps, filter_true_of_mem, card_range]
      intro i hi
      have := h i (mem_range.1 hi)
      simpa [natPat] using this
    rw [hc] at hlt
    exact absurd hlt (not_lt.2 (Nat.pow_le_pow_left (by norm_num) K))

section
variable {n K : ℕ} (hn : 0 < n) (hK0 : 0 < K) (hK : orbit n K = n)
include hn hK0 hK

/-- **The orbit of a Collatz cycle links the trefoil `2m − K` times.** -/
theorem collatz_cycle_link :
    Loop (collatzLoop (natPat n) K) ∧ I (collatzLoop (natPat n) K) knot = ((2 * ((oddSteps n K).card : ℤ) - K : ℤ) : ℝ) := by
  obtain ⟨hT, hR⟩ := cycle_letters hn hK0 hK
  have := pattern_link (natPat n) K hT hR
  rwa [patOdd_natPat] at this

/-- **Ghys's theorem for a Collatz cycle.** -/
theorem collatz_cycle_ghys (p : Sph) (h₁ : ∀ t, collatzLoop (natPat n) K t ≠ p.1) (h₂ : ∀ u, knot u ≠ p.1) :
    gaussLink (fun t => st (spin p.1 (collatzLoop (natPat n) K t))) (fun u => st (spin p.1 (knot u))) =
      ((2 * ((oddSteps n K).card : ℤ) - K : ℤ) : ℝ) := by
  obtain ⟨hT, hR⟩ := cycle_letters hn hK0 hK
  have := pattern_ghys (natPat n) K hT hR p h₁ h₂
  rwa [patOdd_natPat] at this
end

/-! ### One cycle, one orbit -/

theorem natPat_shift (n a : ℕ) : natPat (orbit n a) = fun i => natPat n (a + i) := by
  funext i; simp only [natPat, orbit_add_steps]

/-- **The points of a Collatz cycle give conjugate words**: read from the `a`-th point the word is `P⁻¹ W₀ P`, `P` the word of
the first `a` steps. -/
theorem cycle_conj {n K : ℕ} (hK : orbit n K = n) (a : ℕ) :
    Pos (bword (natPat n) a) ∧ bword (natPat n) a * bword (natPat (orbit n a)) K = bword (natPat n) K * bword (natPat n) a := by
  refine ⟨bword_pos _ _, ?_⟩
  have e : (fun i => natPat n (K + i)) = natPat n := by
    funext i; simp only [natPat, orbit_add_steps, hK]
  rw [natPat_shift, ← bword_add, add_comm, bword_add, e]

/-! ## 3. Against the cycle test -/

/-- **On a cycle whose least element is not small, the linking number is `⌊m (2 − log₂ 3)⌋`.** -/
theorem cycle_link_floor {n K n₀ : ℕ} (hn : 0 < n) (hK0 : 0 < K) (hK : orbit n K = n) (h₀ : ∀ i ∈ range K, n₀ ≤ orbit n i)
    (hbig : 2 * ((oddSteps n K).card : ℝ) < (3 * n₀ + 1) * Real.log 2) :
    2 * ((oddSteps n K).card : ℤ) - K = ⌊((oddSteps n K).card : ℝ) * (2 - logRatio)⌋ := by
  set m := (oddSteps n K).card with hm
  have l2 : Real.log 2 < 1 := by have := Real.log_two_lt_d9; linarith
  have l0 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hpos : (0 : ℝ) < 3 * n₀ + 1 := by positivity
  have hnat : 2 * m ≤ 3 * n₀ + 1 := by
    have : 2 * (m : ℝ) < 3 * n₀ + 1 := by nlinarith
    exact_mod_cast this.le
  obtain ⟨hp, hb⟩ := RH.CollatzTable.cycle_approx hn hK0 hK h₀ hnat
  rw [← hm] at hp hb
  have hq : 2 * (m : ℝ) / (3 * n₀ + 1) < Real.log 2 := by rw [div_lt_iff₀ hpos]; linarith
  have h1 : (K : ℝ) - m * logRatio < 1 := by
    by_contra k
    push Not at k
    nlinarith
  rw [eq_comm, Int.floor_eq_iff]
  push_cast
  constructor <;> linarith

/-- **With `m ≥ 3` the linking number is at least `1`.** -/
theorem cycle_link_pos {n K n₀ : ℕ} (hn : 0 < n) (hK0 : 0 < K) (hK : orbit n K = n) (h₀ : ∀ i ∈ range K, n₀ ≤ orbit n i)
    (hbig : 2 * ((oddSteps n K).card : ℝ) < (3 * n₀ + 1) * Real.log 2) (hm : 3 ≤ (oddSteps n K).card) :
    1 ≤ 2 * ((oddSteps n K).card : ℤ) - K := by
  rw [cycle_link_floor hn hK0 hK h₀ hbig, Int.le_floor]
  have hL := logRatio_bounds.2
  have : (3 : ℝ) ≤ (oddSteps n K).card := by exact_mod_cast hm
  push_cast
  nlinarith

theorem orbit_one_even (t : ℕ) : orbit 1 (2 * t) = 1 ∧ orbit 1 (2 * t + 1) = 2 := by
  induction t with
  | zero => exact ⟨rfl, by decide⟩
  | succ t ih =>
    have e : orbit 1 (2 * (t + 1)) = 1 := by
      rw [show 2 * (t + 1) = 2 * t + 1 + 1 by ring, orbit_succ, ih.2]; decide
    exact ⟨e, by rw [orbit_succ, e]; decide⟩

/-- **`1 → 2 → 1`, gone round `t` times, has linking number `0`.** -/
theorem trivial_link (t : ℕ) : 2 * (patOdd (natPat 1) (2 * t) : ℤ) - ((2 * t : ℕ) : ℤ) = 0 := by
  have h : ∀ t, patOdd (natPat 1) (2 * t) = t := fun t => by
    induction t with
    | zero => simp [patOdd]
    | succ t ih =>
      rw [show 2 * (t + 1) = 2 * t + 1 + 1 by ring, patOdd_succ, patOdd_succ, ih]
      simp [natPat, (orbit_one_even t).1, (orbit_one_even t).2]
  rw [h]; push_cast; ring

/-- **No predicate of `K` and the linking number decides which contracting patterns carry cycles.** -/
theorem no_link_criterion : ¬ ∃ F : ℕ → ℤ → Prop, ∀ (ε : ℕ → Bool) (K : ℕ), 3 ^ patOdd ε K < 2 ^ K →
    ((∃ N : ℕ, orbit N K = N ∧ ∀ i < K, (orbit N i % 2 = 1 ↔ ε i = true)) ↔ F K (2 * (patOdd ε K : ℤ) - K)) := by
  rintro ⟨F, hF⟩
  obtain ⟨hc, -, -, h1, h2⟩ := same_count_test
  have a := (hF pat1010 4 test_lt.1).1 h1
  rw [hc] at a
  exact h2 ((hF pat0110 4 test_lt.2).2 a)

/-! ### The word is complete -/

/-- The inverse shears. -/
def shearInv : Bool → M2
  | true => !![1, -1; 0, 1]
  | false => !![1, 0; -1, 1]

theorem shear_mul_inv (b : Bool) : shear b * shearInv b = 1 := by
  cases b <;> (ext i j; fin_cases i <;> fin_cases j <;> simp [shear, shearInv, shT, shR, Matrix.mul_apply, Fin.sum_univ_two])

theorem cancel_shear {N N' : M2} (b : Bool) (e : N * shear b = N' * shear b) : N = N' :=
  calc N = N * shear b * shearInv b := by rw [mul_assoc, shear_mul_inv, mul_one]
    _ = N' * shear b * shearInv b := by rw [e]
    _ = N' := by rw [mul_assoc, shear_mul_inv, mul_one]

/-- **The last letter of a word is read off its columns.** -/
theorem last_letter {N N' : M2} (hN : Pos N) (hN' : Pos N') (e : N * shT = N' * shR) : False := by
  rw [mul_T, mul_R] at e
  have e00 := congrFun (congrFun e 0) 0
  have e01 := congrFun (congrFun e 0) 1
  simp at e00 e01
  have := Pos.a_pos hN'
  have := hN.b
  omega

/-- **The billiard word determines the pattern.** -/
theorem bword_inj {ε ε' : ℕ → Bool} : ∀ k, bword ε k = bword ε' k → ∀ i < k, ε i = ε' i
  | 0, _, i, hi => absurd hi (Nat.not_lt_zero i)
  | k + 1, e, i, hi => by
    rw [bword_succ, bword_succ] at e
    have hl : ε k = ε' k := by
      cases h : ε k <;> cases h' : ε' k
      all_goals first
        | rfl
        | (rw [h, h'] at e
           simp only [shear] at e
           first
             | exact (last_letter (bword_pos ε' k) (bword_pos ε k) e.symm).elim
             | exact (last_letter (bword_pos ε k) (bword_pos ε' k) e).elim)
    rw [hl] at e
    rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi | hi
    · exact bword_inj k (cancel_shear _ e) i hi
    · rw [hi]; exact hl

/-- The word of the first `k` steps sees only those steps. -/
theorem bword_congr {ε ε' : ℕ → Bool} : ∀ k, (∀ i < k, ε i = ε' i) → bword ε k = bword ε' k
  | 0, _ => rfl
  | k + 1, h => by rw [bword_succ, bword_succ, bword_congr k (fun i hi => h i (by omega)), h k (by omega)]

/-- **Every matrix without negative entries and of determinant one is the word of a pattern**, by peeling off the last shear. -/
theorem pos_is_bword (n : ℕ) : ∀ M : M2, Pos M → M 0 0 + M 0 1 + M 1 0 + M 1 1 ≤ n → ∃ (ε : ℕ → Bool) (k : ℕ), bword ε k = M := by
  induction n with
  | zero => intro M h hn; have := Pos.a_pos h; have := h.b; have := h.c; have := h.d; push_cast at hn; omega
  | succ n ih =>
    intro M h hn
    have det := h.det
    have := Pos.a_pos h; have := Pos.d_pos h; have := h.b; have := h.c
    push_cast at hn
    by_cases h1 : M 0 0 ≤ M 0 1 ∧ M 1 0 ≤ M 1 1
    · let N : M2 := !![M 0 0, M 0 1 - M 0 0; M 1 0, M 1 1 - M 1 0]
      have hN : Pos N := ⟨h.a, sub_nonneg.2 h1.1, h.c, sub_nonneg.2 h1.2, by
        change M 0 0 * (M 1 1 - M 1 0) - (M 0 1 - M 0 0) * M 1 0 = 1; linear_combination det⟩
      have e : N * shT = M := by rw [mul_T]; ext i j; fin_cases i <;> fin_cases j <;> simp [N]
      obtain ⟨ε, k, hk⟩ := ih N hN (by change M 0 0 + (M 0 1 - M 0 0) + M 1 0 + (M 1 1 - M 1 0) ≤ n; omega)
      refine ⟨fun i => if i = k then true else ε i, k + 1, ?_⟩
      have hc : bword (fun i => if i = k then true else ε i) k = bword ε k :=
        bword_congr k fun i hi => if_neg (Nat.ne_of_lt hi)
      rw [bword_succ, hc, hk]
      show N * shear (if k = k then true else ε k) = M
      rw [if_pos rfl]; exact e
    by_cases h2 : M 0 1 ≤ M 0 0 ∧ M 1 1 ≤ M 1 0
    · let N : M2 := !![M 0 0 - M 0 1, M 0 1; M 1 0 - M 1 1, M 1 1]
      have hN : Pos N := ⟨sub_nonneg.2 h2.1, h.b, sub_nonneg.2 h2.2, h.d, by
        change (M 0 0 - M 0 1) * M 1 1 - M 0 1 * (M 1 0 - M 1 1) = 1; linear_combination det⟩
      have e : N * shR = M := by rw [mul_R]; ext i j; fin_cases i <;> fin_cases j <;> simp [N]
      obtain ⟨ε, k, hk⟩ := ih N hN (by change (M 0 0 - M 0 1) + M 0 1 + (M 1 0 - M 1 1) + M 1 1 ≤ n; omega)
      refine ⟨fun i => if i = k then false else ε i, k + 1, ?_⟩
      have hc : bword (fun i => if i = k then false else ε i) k = bword ε k :=
        bword_congr k fun i hi => if_neg (Nat.ne_of_lt hi)
      rw [bword_succ, hc, hk]
      show N * shear (if k = k then false else ε k) = M
      rw [if_pos rfl]; exact e
    · have key : (M 0 1 < M 0 0 ∧ M 1 0 < M 1 1) ∨ (M 0 0 < M 0 1 ∧ M 1 1 < M 1 0) := by omega
      rcases key with ⟨p, q⟩ | ⟨p, q⟩
      · have b0 : M 0 1 = 0 := by nlinarith
        have c0 : M 1 0 = 0 := by nlinarith
        have a1 : M 0 0 = 1 := by rw [c0, mul_zero, sub_zero] at det; exact Int.eq_one_of_mul_eq_one_right h.a det
        have d1 : M 1 1 = 1 := by rw [c0, a1] at det; linarith
        exact ⟨fun _ => true, 0, by rw [bword_zero]; ext i j; fin_cases i <;> fin_cases j <;> simp [a1, b0, c0, d1]⟩
      · exfalso; nlinarith

/-- **The closed orbits of the billiard are the Collatz patterns**: every matrix without negative entries and of determinant
one is the billiard word of exactly one pattern of its length (`bword_inj`). -/
theorem every_word_is_a_pattern {M : M2} (h : Pos M) : ∃ (ε : ℕ → Bool) (k : ℕ), bword ε k = M :=
  pos_is_bword _ M h (Int.self_le_toNat _)

/-- **Whether a pattern closes is a property of its billiard word.** -/
theorem cycle_iff_of_bword {ε ε' : ℕ → Bool} {K : ℕ} (e : bword ε K = bword ε' K) :
    (∃ N : ℕ, orbit N K = N ∧ ∀ i < K, (orbit N i % 2 = 1 ↔ ε i = true)) ↔
      ∃ N : ℕ, orbit N K = N ∧ ∀ i < K, (orbit N i % 2 = 1 ↔ ε' i = true) := by
  have h := bword_inj K e
  constructor
  · rintro ⟨N, hN, hp⟩; exact ⟨N, hN, fun i hi => by rw [← h i hi]; exact hp i hi⟩
  · rintro ⟨N, hN, hp⟩; exact ⟨N, hN, fun i hi => by rw [h i hi]; exact hp i hi⟩

/-- **The same-count pair on the billiard**: `1010` has the word `(5 3; 3 2)`, of trace `7`, and closes; `0110` has `(3 2; 4 3)`,
of trace `6`, and does not; both link the trefoil `0` times. -/
theorem test_words : bword pat1010 4 = !![5, 3; 3, 2] ∧ bword pat0110 4 = !![3, 2; 4, 3] ∧
    (bword pat1010 4).trace = 7 ∧ (bword pat0110 4).trace = 6 ∧
    2 * (patOdd pat1010 4 : ℤ) - 4 = 0 ∧ 2 * (patOdd pat0110 4 : ℤ) - 4 = 0 := by
  have e1 : bword pat1010 4 = !![5, 3; 3, 2] := by
    simp only [bword, shear, pat1010]
    ext i j; fin_cases i <;> fin_cases j <;> simp [shT, shR, Matrix.mul_apply, Fin.sum_univ_two]
  have e2 : bword pat0110 4 = !![3, 2; 4, 3] := by
    simp only [bword, shear, pat0110]
    ext i j; fin_cases i <;> fin_cases j <;> simp [shT, shR, Matrix.mul_apply, Fin.sum_univ_two]
  refine ⟨e1, e2, by rw [e1, Matrix.trace_fin_two]; simp, by rw [e2, Matrix.trace_fin_two]; simp, ?_, ?_⟩ <;>
    simp [test_counts.1, test_counts.2]

end RH.CollatzKnot
