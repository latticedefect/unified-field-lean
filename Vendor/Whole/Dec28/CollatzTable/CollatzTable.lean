import Mathlib.NumberTheory.DiophantineApproximation.Basic
import Vendor.Whole.Dec27.Collatz.OneRunSteiner
import Vendor.Whole.Dec27.Collatz.CycleGap
import Vendor.Whole.Dec27.Collatz.CycleCircle
import Vendor.Whole.Nov21.FifthsCircle.FifthsCircle
import Vendor.Whole.Dec24.GravityLaw.GaussErgodic.Eras
import Vendor.Whole.Dec24.GravityLaw.TwoDim.Area
import Vendor.Whole.Dec27.CMTorus.Stabilizers
import Vendor.Whole.Dec18.TurokCmHartnollMp.FriedmannBilliard

/-!
# Collatz on Hartnoll and Yang's table: the convergents of log₂ 3, the corners' 2 and 3, and the torus involution

Tom, 2026-12-28: "isn't there a big interactions with pi and 3:2 2:3 and collataz", "and the involution of the torus", "can
you join them prove them".

**What was there.** Steiner's and Simons's theorems (`RH.Collatz.steiner`, `RH.Collatz.tworun_simons`) close the cycles of one
and two runs with the convergents of `logRatio = log 3 / log 2`. The billiard's return map is the BKL map, whose eras start at
`era u = (fract u)⁻¹` and last `epochs u = ⌊u⌋` (`RH.GravityLaw.GaussErgodic.era_eq`, `epochs_eq`). Every cycle has
`(3n₀ + 1)(2^K − 3^m) ≤ m 2^K` (`RH.Collatz.cycle_gap`). The table has area `π/6`
(`RH.GravityLaw.TwoDim.lintegral_table_density`) and its corners `i` and `ρ` have stabilizers the automorphism groups of the
tori there, of orders 4 and 6 (`RH.CMTorus.HodgeLocus.card_aut_I`, `card_aut_ρ`). A cycle's composite is a boost about its
start (`RH.Collatz.composite_boost`), and the crossover `w ↦ −1/w`, the element `S` of the modular group, reverses boosts
(`RH.Collatz.crossover_reverses`).

**1. The convergents are the BKL history.**
* `logRatio_irrational`: `log 3 / log 2` is irrational, which is `RH.FifthsCircle.log_three_div_log_two_irrational`.
* **`convergent_era`**: for irrational `u > 1`, Mathlib's `(n + 1)`th convergent of `u` is `epochs u + 1/(n-th convergent of era u)`:
  the continued fraction of `u` is read off its BKL history, one era at a time, with the era lengths as its digits
  (`epochs_era_iterate`).

**2. Collatz cycles sit at those convergents.**
* **`cycle_approx`**: every cycle of `K` steps, `m` odd, with least element `n₀`, `3n₀ + 1 ≥ 2m`, approximates `log₂ 3` from
  below by `K/m`: `0 < K − m log₂ 3` and `(K − m log₂ 3) log 2 ≤ 2m/(3n₀ + 1)`.
* **`cycle_convergent`**: if `n₀ ≥ 2m²`, then `K/m` is a convergent of `log₂ 3` (Legendre, `Real.exists_rat_eq_convergent`),
  so by `convergent_era` a point of the BKL history of `log₂ 3`.
* **`one_run_convergent`**: a cycle of one run of `k ≥ 5` odd steps and `l` even ones puts `(k + l)/k` at a convergent of `log₂ 3`,
  with no bound on `n` (from `RH.Collatz.one_run_cycle_bits` and `RH.Collatz.bits_real`). Steiner's theorem is that walk along
  the history of `log₂ 3`: its `best_approx` checks run along exactly these convergents.

**3. The corners' 2 and 3 and π.**
* **`table_area_corners`**: the table's area is `π(1 − 2/|Aut E_i| − 2/|Aut E_ρ|) = π(1 − ½ − ⅓)`: the orders 2 and 3 of the
  corners' stabilizers in `PSL₂(ℤ)` (Gauss–Bonnet for the triangle with angles `π/2`, `π/3`, `0`, here as the integral).
  `area_eichler`: the same is `π(1 − H(4) − H(3))`, one minus Eichler's elliptic terms (`eichler_weights_aut`).
* `weyl_constant`: the area over `4π` is `1/24`, the constant of Weyl's law on the table (`RH.GravityLaw.WeylLaw.table_weyl_law`).

**4. The torus involution reverses a cycle.**
* `circle_wall_is_crossover`: the reflection in the table's wall `|z| = 1` is `S` after the reflection in the wall `x = 0`.
* **`circle_wall_reverses`**: it turns the boost by a real `Λ` into the boost by `−Λ`.
* **`cycle_reversed_by_wall`**: read about its start, a cycle's composite is the boost by `−Λ`, `Λ = K log 2 − m log 3`, and the
  wall turns it into the boost by `Λ`: the climb of the `+1`s into the descent of the bare steps. The same wall is Turok's
  duality `λ ↔ r` (`RH.FriedmannBilliard.pt_duality`).

**Triviality check.** `convergent_era` is Mathlib's recursion with `era_eq` and `epochs_eq`; what it adds is that the two
recursions are one. `cycle_approx` is the cycle gap with `log x ≤ x − 1`; `cycle_convergent` and `one_run_convergent` are
Legendre's theorem after it: not put in is that the rational numbers a cycle must produce are convergents, so that the search
for cycles is a search along one BKL history. `table_area_corners` is the area integral with the two counts; the arithmetic
`1 − ½ − ⅓ = ⅙` is not the content, the integral and the counts are. §4 is Möbius arithmetic.

**Not here.** That a long era of the history of `log₂ 3` is a deep climb into the cusp (the conjugacy `returnMap_conjugate` gives
the history; which era a climb is, is not stated); a lower bound on the eras of `log₂ 3`; cycles of three or more runs.
-/

set_option autoImplicit false

noncomputable section

namespace RH.CollatzTable

open Real Finset RH.Collatz RH.GravityLaw.GaussErgodic

/-! ## 1. The convergents are the BKL history -/

theorem logRatio_pos : 0 < logRatio := div_pos (log_pos (by norm_num)) (log_pos (by norm_num))

/-- `log 3 / log 2` is irrational: the circle of fifths never closes (`RH.FifthsCircle`). -/
theorem logRatio_irrational : Irrational logRatio := RH.FifthsCircle.log_three_div_log_two_irrational

/-- **The continued fraction is the BKL history**: for irrational `u > 1`, the `(n + 1)`th convergent of `u` is the length of
the first era plus the reciprocal of the `n`th convergent of the start of the next era. -/
theorem convergent_era {u : ℝ} (hu : 1 < u) (hi : Irrational u) (n : ℕ) :
    u.convergent (n + 1) = ((epochs u : ℤ) : ℚ) + ((era u).convergent n)⁻¹ := by
  rw [Real.convergent_succ, era_eq hu hi, epochs_eq hu.le, Int.natCast_floor_eq_floor (by linarith)]

/-! ## 2. Collatz cycles sit at the convergents -/

/-- **Every cycle approximates `log₂ 3` from below by `K/m`**: `0 < K − m log₂ 3` and `(K − m log₂ 3) log 2 ≤ 2m/(3n₀ + 1)`, for
a cycle of `K` steps, `m` of them odd, all of whose elements are at least `n₀`, when `3n₀ + 1 ≥ 2m`. -/
theorem cycle_approx {n K n₀ : ℕ} (hn : 0 < n) (hK0 : 0 < K) (hK : orbit n K = n) (h₀ : ∀ i ∈ range K, n₀ ≤ orbit n i)
    (hbig : 2 * (oddSteps n K).card ≤ 3 * n₀ + 1) :
    0 < (K : ℝ) - (oddSteps n K).card * logRatio ∧
      ((K : ℝ) - (oddSteps n K).card * logRatio) * log 2 ≤ 2 * (oddSteps n K).card / (3 * n₀ + 1) := by
  set m := (oddSteps n K).card with hm
  obtain ⟨hne, hlt⟩ := three_pow_lt_two_pow hn hK0 hK
  have hm1 : 1 ≤ m := Finset.card_pos.2 hne
  have hgap := cycle_gap hn hK h₀
  rw [← hm] at hgap hlt
  have h2 : 0 < log 2 := log_pos (by norm_num)
  set A : ℝ := 2 ^ K with hA
  set B : ℝ := 3 ^ m with hB
  have hApos : 0 < A := by positivity
  have hBpos : 0 < B := by positivity
  have hBA : B < A := by rw [hA, hB]; exact_mod_cast hlt
  have hgapR : ((3 * n₀ + 1 : ℕ) : ℝ) * (A - B) ≤ (m : ℝ) * A := by
    have := (Nat.cast_le (α := ℝ)).2 hgap
    rw [Nat.cast_mul, Nat.cast_sub hlt.le, Nat.cast_mul] at this
    push_cast at this ⊢
    rw [hA, hB]
    linarith
  have hbigR : (2 * m : ℝ) ≤ ((3 * n₀ + 1 : ℕ) : ℝ) := by exact_mod_cast hbig
  have hN : (0 : ℝ) < ((3 * n₀ + 1 : ℕ) : ℝ) := by positivity
  have hmR : (1 : ℝ) ≤ m := by exact_mod_cast hm1
  -- B ≥ A/2
  have hhalf : A ≤ 2 * B := by nlinarith
  -- the log form
  have hδ : ((K : ℝ) - m * logRatio) * log 2 = log (A / B) := by
    unfold logRatio
    rw [log_div hApos.ne' hBpos.ne', hA, hB, log_pow, log_pow]
    field_simp
  have hpos : 0 < log (A / B) := log_pos ((one_lt_div hBpos).2 hBA)
  have hle : log (A / B) ≤ A / B - 1 := log_le_sub_one_of_pos (div_pos hApos hBpos)
  constructor
  · have : 0 < ((K : ℝ) - m * logRatio) * log 2 := hδ ▸ hpos
    exact (pos_iff_pos_of_mul_pos this).2 h2 |>.trans_le' le_rfl |> fun h => by nlinarith [this]
  · rw [hδ]
    refine hle.trans ?_
    have hN' : (0 : ℝ) < 3 * n₀ + 1 := by positivity
    rw [div_sub_one hBpos.ne', div_le_div_iff₀ hBpos hN']
    push_cast at hgapR
    have hm0 : (0 : ℝ) ≤ m := by positivity
    have := mul_le_mul_of_nonneg_left hhalf hm0
    nlinarith

/-- `6k ≤ 2^k` from `k = 5` on. -/
theorem six_mul_le_two_pow {k : ℕ} (hk : 5 ≤ k) : 6 * k ≤ 2 ^ k := by
  induction k, hk using Nat.le_induction with
  | base => norm_num
  | succ k hk ih =>
    rw [pow_succ]
    have : 32 ≤ 2 ^ k := by
      calc 32 = 2 ^ 5 := by norm_num
        _ ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hk
    omega

/-- The denominator of `a/b` is at most `b`. -/
theorem den_div_le {a b : ℕ} (hb : 0 < b) : ((a : ℚ) / b).den ≤ b := by
  have h := Rat.den_dvd (a : ℤ) (b : ℤ)
  rw [Rat.divInt_eq_div] at h
  push_cast at h
  have h' : ((a : ℚ) / b).den ∣ b := by exact_mod_cast h
  exact Nat.le_of_dvd hb h'

/-- Legendre for `log₂ 3`: a rational `a/b` within `1/(2b²)` of `log₂ 3` is a convergent. -/
theorem legendre_logRatio {a b : ℕ} (hb : 0 < b) (h : |logRatio - (a : ℝ) / b| < 1 / (2 * (b : ℝ) ^ 2)) :
    ∃ j, ((a : ℚ) / b) = logRatio.convergent j := by
  apply Real.exists_rat_eq_convergent
  have hd := den_div_le (a := a) hb
  have hd0 : (0 : ℝ) < ((a : ℚ) / b).den := by exact_mod_cast Rat.den_pos _
  have hdb : (((a : ℚ) / b).den : ℝ) ≤ b := by exact_mod_cast hd
  have hcast : (((a : ℚ) / b : ℚ) : ℝ) = (a : ℝ) / b := by push_cast; ring
  rw [hcast]
  refine h.trans_le ?_
  apply one_div_le_one_div_of_le (by positivity)
  nlinarith

/-- **A cycle whose least element is at least `2m²` sits at a convergent of `log₂ 3`**: `K/m` is a convergent, read off the BKL
history of `log₂ 3` (`convergent_era`). -/
theorem cycle_convergent {n K n₀ : ℕ} (hn : 0 < n) (hK0 : 0 < K) (hK : orbit n K = n) (h₀ : ∀ i ∈ range K, n₀ ≤ orbit n i)
    (hbig : 2 * (oddSteps n K).card ^ 2 ≤ n₀) :
    ∃ j, ((K : ℚ) / (oddSteps n K).card) = logRatio.convergent j := by
  set m := (oddSteps n K).card with hm
  have hm1 : 1 ≤ m := Finset.card_pos.2 (three_pow_lt_two_pow hn hK0 hK).1
  have hbig' : 2 * m ≤ 3 * n₀ + 1 := by nlinarith
  obtain ⟨hp, hb⟩ := cycle_approx hn hK0 hK h₀ (by rw [← hm]; exact hbig')
  rw [← hm] at hp hb
  apply legendre_logRatio (by omega)
  have h2 : (0.6931471803 : ℝ) < log 2 := log_two_gt_d9
  have hmR : (1 : ℝ) ≤ m := by exact_mod_cast hm1
  have hn0 : (2 * (m : ℝ) ^ 2) ≤ n₀ := by exact_mod_cast hbig
  have hN : (0 : ℝ) < 3 * n₀ + 1 := by positivity
  -- |α − K/m| = (K − mα)/m
  have heq : logRatio - (K : ℝ) / m = -(((K : ℝ) - m * logRatio) / m) := by field_simp; ring
  rw [heq, abs_neg, abs_of_pos (div_pos hp (by linarith)), div_lt_div_iff₀ (by linarith) (by positivity)]
  -- (K − mα) · 2m² < m, from (K − mα) log 2 ≤ 2m/(3n₀ + 1) and n₀ ≥ 2m²
  have hb' : ((K : ℝ) - m * logRatio) * log 2 * (3 * n₀ + 1) ≤ 2 * m := by
    rw [le_div_iff₀ hN] at hb; linarith
  nlinarith [mul_pos hp (show (0 : ℝ) < 3 * n₀ + 1 by positivity)]

/-- **A cycle of one run of `k ≥ 5` odd steps puts `(k + l)/k` at a convergent of `log₂ 3`**, whatever its elements. -/
theorem one_run_convergent {k l : ℕ} (hk : 5 ≤ k) (hlt : 3 ^ k < 2 ^ (k + l))
    (hc : ∃ N : ℕ, orbit N (k + l) = N ∧ ∀ i < k + l, (orbit N i % 2 = 1 ↔ oneRun k i = true)) :
    ∃ j, (((k + l : ℕ) : ℚ) / k) = logRatio.convergent j := by
  have hb := one_run_cycle_bits hlt hc
  have h1 : 2 ^ (k + l) < 3 ^ k + 2 ^ l := by
    have : ((2 ^ (k + l) : ℕ) : ℤ) < ((3 ^ k + 2 ^ l : ℕ) : ℤ) := by push_cast; linarith
    exact_mod_cast this
  obtain ⟨hp, hs⟩ := bits_real (by omega) h1 hlt
  apply legendre_logRatio (by omega)
  have hkR : (5 : ℝ) ≤ k := by exact_mod_cast hk
  have h6 : (6 * k : ℝ) ≤ 2 ^ k := by exact_mod_cast six_mul_le_two_pow hk
  have heq : logRatio - ((k + l : ℕ) : ℝ) / k = -((((k + l : ℕ) : ℝ) - k * logRatio) / k) := by field_simp; ring
  rw [heq, abs_neg, abs_of_pos (div_pos hp (by linarith)), div_lt_div_iff₀ (by linarith) (by positivity)]
  have h2k : (0 : ℝ) < 2 ^ k := by positivity
  rw [lt_div_iff₀ h2k] at hs
  have h7 := mul_le_mul_of_nonneg_left h6 hp.le
  have h8 : (((k + l : ℕ) : ℝ) - k * logRatio) * (2 * k) < 1 := by nlinarith
  have hk0 : (0 : ℝ) < k := by linarith
  nlinarith [mul_lt_mul_of_pos_right h8 hk0]

/-! ## 3. The corners' 2 and 3 and π -/

open RH.CMTorus.HodgeLocus in
/-- **The table's area is `π(1 − 2/|Aut E_i| − 2/|Aut E_ρ|) = π(1 − ½ − ⅓)`**: the integral of `dx dy/y²` over the table, with
the orders of the corners' automorphism groups. -/
theorem table_area_corners :
    ∫⁻ q in RH.BilliardBound.table, (((1 / ‖q.2‖₊) ^ 2 : NNReal) : ENNReal) =
      ENNReal.ofReal (π * (1 - 2 / Nat.card (autSet Complex.I) - 2 / Nat.card (autSet (UpperHalfPlane.ρ : ℂ)))) ∧
      (1 : ℝ) - 2 / Nat.card (autSet Complex.I) - 2 / Nat.card (autSet (UpperHalfPlane.ρ : ℂ)) = 1 - 1 / 2 - 1 / 3 := by
  rw [RH.GravityLaw.TwoDim.lintegral_table_density, card_aut_I, card_aut_ρ]
  refine ⟨congrArg ENNReal.ofReal (by push_cast; ring), by push_cast; ring⟩

open RH.CMTorus.HodgeLocus in
/-- **The area is one minus Eichler's elliptic terms, times `π`**: `π(1 − H(4) − H(3))`. -/
theorem area_eichler :
    ∫⁻ q in RH.BilliardBound.table, (((1 / ‖q.2‖₊) ^ 2 : NNReal) : ENNReal) =
      ENNReal.ofReal (π * (1 - (RH.CMCorners.hurwitz167 4 : ℝ) - (RH.CMCorners.hurwitz167 3 : ℝ))) := by
  obtain ⟨h4, h3⟩ := eichler_weights_aut
  rw [RH.GravityLaw.TwoDim.lintegral_table_density, h4, h3, card_aut_I, card_aut_ρ]
  congr 1
  push_cast
  ring

/-- **Weyl's constant is the area over `4π`**: `(π/6)/(4π) = 1/24`, the constant of `table_weyl_law`, and `2π` times the area is
the Liouville mass `π²/3`. -/
theorem weyl_constant : (π / 6) / (4 * π) = 1 / 24 ∧ 2 * π * (π / 6) = π ^ 2 / 3 := by
  have hp : π ≠ 0 := pi_ne_zero
  constructor
  · field_simp; ring
  · ring

/-! ## 4. The torus involution reverses a cycle -/

open RH.Vesica RH.PenroseSky RH.HalfTurns

/-- **The wall `|z| = 1` is `S` after the wall `x = 0`**: `1/z̄ = −1/(−z̄)`. -/
theorem circle_wall_is_crossover (w : ℂ) : σUnit w = sky crossM (-(starRingEnd ℂ) w) := by
  rw [sky_crossM, σUnit]
  rcases eq_or_ne w 0 with rfl | hw
  · simp
  · have : (starRingEnd ℂ) w ≠ 0 := (map_ne_zero _).2 hw
    field_simp

/-- **The circle wall reverses a boost**: it turns the boost by a real `Λ` into the boost by `−Λ`. -/
theorem circle_wall_reverses (Λ : ℝ) (w : ℂ) : σUnit (sky (boost Λ) (σUnit w)) = sky (boost (-(Λ : ℂ))) w := by
  rw [boost_sky, boost_sky, σUnit, σUnit]
  have hc : (starRingEnd ℂ) (Complex.exp Λ) = Complex.exp Λ := by
    rw [← Complex.exp_conj, Complex.conj_ofReal]
  rcases eq_or_ne w 0 with rfl | hw
  · simp
  · have hw' : (starRingEnd ℂ) w ≠ 0 := (map_ne_zero _).2 hw
    have he := Complex.exp_ne_zero (Λ : ℂ)
    rw [map_mul, map_div₀, map_one, hc, Complex.conj_conj, Complex.exp_neg]
    field_simp

/-- **The torus involution reverses a Collatz cycle**: read about its start `n`, the composite of a cycle is the boost by `−Λ`,
`Λ = K log 2 − m log 3`, and the circle wall of the table, `S` after `x ↦ −x̄`, turns it into the boost by `Λ`. -/
theorem cycle_reversed_by_wall {n K : ℕ} (hK : orbit n K = n) (w : ℂ) :
    σUnit (composite n K (n + σUnit w) - n) = sky (boost (logForm K (oddSteps n K).card : ℂ)) w := by
  rw [composite_boost hK, add_sub_cancel_left, add_sub_cancel_left]
  have := circle_wall_reverses (-(logForm K (oddSteps n K).card)) w
  push_cast at this
  rw [neg_neg] at this
  exact this

end RH.CollatzTable
