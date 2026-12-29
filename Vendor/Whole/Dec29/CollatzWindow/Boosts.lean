import Vendor.Whole.Dec29.CollatzWindow.TwoThree
import Vendor.Whole.Dec25.PenroseSky.Sky

/-!
# The Collatz steps are Lorentz boosts: the word's corner is its null rotation, and the arrow of time is what a proof must use

Tom, 2026-12-29: "the levels of the cycle might be relatvisistic", "prove it".

**What was there.** Penrose's sky (`RH.PenroseSky`, §Dec25): an event is a Hermitian matrix, a matrix of determinant one moves it
keeping `t² − x² − y² − z²` (`move_det`), and moves the sky by the Möbius map `sky A w` (`sky_moebius`); `boost z` is the boost of
rapidity `Re z` along the axis through the sky points `0` and `∞`, `w ↦ e^z w` (`boost_sky`). The Collatz side: `patStep`, `patGap` (the
corner `S`), `patOdd`; `pattern_cycle_iff` (CycleLens: a cycle exactly when `2^K − 3^m ∣ S`); `heat_product` (§281: around a cycle
`2^K ∏ x_i = ∏ (3x_i + 1)` over the odd levels); `second_law_least` (§300); `patGap_le` and the million check (§314, §320).

**1. The steps are Lorentz maps fixing one light ray.** `nullRot b`, the null rotation `w ↦ w + b` (**`nullRot_sky`**,
**`nullRot_det`**). **`evenLorentz_sky`**: the even step is `boost (log ½)`, rapidity `−log 2` along the axis `(0, ∞)`.
**`oddLorentz_sky`**, **`oddLorentz_det`**: the odd step is `nullRot (−1) · boost (log 3/2) · nullRot 1`, determinant one, rapidity
`log 3/2` along the axis `(−1, ∞)`: `(3w + 1)/2 = (3/2)(w + 1) − 1`. **`patStep_sky`**: every step of every pattern is one of the two.
Both fix the light ray `∞`, which is the cusp (`oddLorentz_fixes_infinity`); their axes meet there and differ at the other end.

**2. Their commutator is a null rotation.** **`step_order`**: odd after even is even after odd plus `1/4`; **`step_commutator`**:
`O E O⁻¹ E⁻¹ = (w ↦ w + 1/4)`. Two boosts about different points of the sky do not commute, and what is left is a pure null rotation,
the translation of the little group of the light ray `∞`.

**3. The corner is the summed null rotation.** **`patGap_ge`**: `S ≥ 3^m − 2^m`, attained by the sorted word (all odd steps first,
**`sorted_gap`**). `nullTurn ε K = S − (3^m − 2^m)`, the null rotation the word carries beyond the sorted one. **`patGap_swap`**: moving
one odd letter one place later past an even letter at `j` adds exactly `2^j 3^a` to `S`, `a` the odd letters after it, and keeps `m`.
With `patGap_le` the null rotation lies between `0` (sorted) and `(2^{K−m} − 1)(3^m − 2^m)` (all odd steps last).

**4. A cycle is an integral null rotation.** **`cycle_iff_nullTurn`**: for `3^m < 2^K`, the pattern closes on a whole number exactly
when `2^K − 3^m ∣ W + 2^K − 2^m`, `W = nullTurn ε K`. The word composite is the boost of rapidity `−(K log 2 − m log 3)` about the loop
point `S/(2^K − 3^m)` (`pattern_conj_rat`); it is a boost about a whole number exactly when the null rotation is integral in this sense.

**5. The arrow of time.** The light cone is `2^K = 3^m`, which no word reaches. **`past_sheet_minus_five`**, **`past_sheet_minus_seventeen`**:
on the other sheet, `3^m > 2^K`, the charged patterns `110` (`K = 3`, `m = 2`) and `11110111000` (`K = 11`, `m = 7`) close on whole
numbers, the loops `−5 → −7 → −10 → −5` and the loop through `−17` (`D = −1`, `D = −139`, `S = 5`, `S = 2363 = 17 · 139`). So a charged
loop's null rotation can be integral: on the past sheet it is, and no argument blind to the sign of `K log 2 − m log 3` can prove the
charged twist. On the future sheet it is never integral up to 2965 odd steps (`chargedTwist_million`).

**6. The levels are relativistic.** **`cycle_rapidity`**: around a cycle, `K log 2 − m log 3 = Σ_odd log (1 + 1/(3x_i))`: each odd
level carries the extra rapidity `log (1 + 1/(3x))`, and the loop's rapidities close. **`cycle_levels`**:
`Σ_odd 1/(3x_i + 1) ≤ K log 2 − m log 3 ≤ Σ_odd 1/(3x_i)`. **`escape_deficit`**: an orbit that never reaches 1 has a point `x > 10^6`
from which, at every `k`, its winding is at least `k (2/log₂ 3 − 1 − C/x)`, `C = 2 log 2/(3 (log 3)²) = 0.38286…`: its distance from
the critical rate times its level is at most `C`, the law `γ²(1 − v) → ½` with the level as `γ²`.

**What it teaches.** In Lorentz terms the two Collatz steps are boosts along two axes that share the light ray `∞` (the cusp); a word
is a boost of rapidity `−Λ`, `Λ = K log 2 − m log 3`, about its loop point, and its corner `S` is the null rotation accumulated from
the commutators, one quantum `2^j 3^a` per exchange. A cycle is a closed loop whose null rotation is integral. The light cone `Λ = 0` is
never reached; cycles of positive numbers have `Λ > 0`, and the negative-integer cycles live on the sheet `Λ < 0`, where charged loops do
close. So the time orientation is the input any proof of the cycle half must use. The levels behave as `γ²`: a cycle's least level is of
order `1/Λ` (`least_bracket`), and an escape stays within `C/x` of the light cone at level `x`.

**Triviality check.** §1 and §2 are `2 × 2` matrix and affine computations; `patGap_ge`, `sorted_gap` and `patGap_swap` are inductions
on the word; `cycle_iff_nullTurn` is `pattern_cycle_iff` with `S + D = W + 2^K − 2^m`; the past-sheet loops are evaluations;
`cycle_rapidity` is the logarithm of `heat_product`; `escape_deficit` is `second_law_least` with `log (1 + t) ≤ t`. No range moves.
**Not here:** a proof that the null rotation of a charged loop on the future sheet is never integral (the charged twist above 2965 odd
steps); `NoDivergence`.
-/

set_option autoImplicit false

noncomputable section

namespace RH.CollatzWindow

open Finset Real RH.Collatz

/-! ## 1. The steps are Lorentz maps fixing one light ray -/

/-- The null rotation `w ↦ w + b` of the sky: it fixes the light ray `∞`. -/
def nullRot (b : ℂ) : Matrix (Fin 2) (Fin 2) ℂ := !![1, b; 0, 1]

theorem nullRot_det (b : ℂ) : (nullRot b).det = 1 := by
  rw [RH.PenroseSky.det2]; simp [nullRot]

theorem nullRot_sky (b w : ℂ) : RH.PenroseSky.sky (nullRot b) w = w + b := by
  simp [RH.PenroseSky.sky, nullRot]

/-- Maps fixing `∞` compose on the sky. -/
theorem sky_upper_mul {A B : Matrix (Fin 2) (Fin 2) ℂ} (hA : A 1 0 = 0) (hB : B 1 0 = 0) (hA1 : A 1 1 ≠ 0)
    (hB1 : B 1 1 ≠ 0) (w : ℂ) : RH.PenroseSky.sky (A * B) w = RH.PenroseSky.sky A (RH.PenroseSky.sky B w) := by
  simp only [RH.PenroseSky.sky, Matrix.mul_apply, Fin.sum_univ_two, hA, hB, zero_mul, mul_zero, add_zero, zero_add]
  field_simp
  ring

/-- **The even step**: `boost (log ½)`, rapidity `−log 2` along the axis `(0, ∞)`. -/
def evenLorentz : Matrix (Fin 2) (Fin 2) ℂ := RH.PenroseSky.boost ((Real.log (1 / 2) : ℝ) : ℂ)

theorem evenLorentz_det : evenLorentz.det = 1 := RH.PenroseSky.boost_det _

theorem evenLorentz_sky (w : ℂ) : RH.PenroseSky.sky evenLorentz w = w / 2 := by
  rw [evenLorentz, RH.PenroseSky.boost_sky, ← Complex.ofReal_exp, Real.exp_log (by norm_num)]
  push_cast; ring

/-- **The odd step**: the boost of rapidity `log 3/2` along the axis `(−1, ∞)`. -/
def oddLorentz : Matrix (Fin 2) (Fin 2) ℂ :=
  nullRot (-1) * RH.PenroseSky.boost ((Real.log (3 / 2) : ℝ) : ℂ) * nullRot 1

theorem oddLorentz_det : oddLorentz.det = 1 := by
  rw [oddLorentz, Matrix.det_mul, Matrix.det_mul, nullRot_det, nullRot_det, RH.PenroseSky.boost_det]; ring

theorem oddLorentz_sky (w : ℂ) : RH.PenroseSky.sky oddLorentz w = (3 * w + 1) / 2 := by
  have e : Complex.exp ((Real.log (3 / 2) : ℝ) : ℂ) = 3 / 2 := by
    rw [← Complex.ofReal_exp, Real.exp_log (by norm_num)]; push_cast; ring
  have hb10 : (RH.PenroseSky.boost ((Real.log (3 / 2) : ℝ) : ℂ)) 1 0 = 0 := by simp [RH.PenroseSky.boost]
  have hb11 : (RH.PenroseSky.boost ((Real.log (3 / 2) : ℝ) : ℂ)) 1 1 ≠ 0 := by
    simp [RH.PenroseSky.boost, Complex.exp_ne_zero]
  have hn10 : ∀ b : ℂ, (nullRot b) 1 0 = 0 := fun b => by simp [nullRot]
  have hn11 : ∀ b : ℂ, (nullRot b) 1 1 ≠ 0 := fun b => by simp [nullRot]
  have hp10 : (nullRot (-1) * RH.PenroseSky.boost ((Real.log (3 / 2) : ℝ) : ℂ)) 1 0 = 0 := by
    simp [Matrix.mul_apply, Fin.sum_univ_two, nullRot, RH.PenroseSky.boost]
  have hp11 : (nullRot (-1) * RH.PenroseSky.boost ((Real.log (3 / 2) : ℝ) : ℂ)) 1 1 ≠ 0 := by
    simp [Matrix.mul_apply, Fin.sum_univ_two, nullRot, RH.PenroseSky.boost, Complex.exp_ne_zero]
  rw [oddLorentz, sky_upper_mul hp10 (hn10 1) hp11 (hn11 1), sky_upper_mul (hn10 _) hb10 (hn11 _) hb11,
    nullRot_sky, RH.PenroseSky.boost_sky, nullRot_sky, e]
  ring

/-- Both steps fix the light ray `∞`, the cusp. -/
theorem oddLorentz_fixes_infinity : oddLorentz 1 0 = 0 ∧ evenLorentz 1 0 = 0 := by
  constructor
  · simp [oddLorentz, Matrix.mul_apply, Fin.sum_univ_two, nullRot, RH.PenroseSky.boost]
  · simp [evenLorentz, RH.PenroseSky.boost]

/-- The odd step fixes `−1`, the even step `0`: the other ends of their axes. -/
theorem axes_ends : RH.PenroseSky.sky oddLorentz (-1) = -1 ∧ RH.PenroseSky.sky evenLorentz 0 = 0 := by
  rw [oddLorentz_sky, evenLorentz_sky]; constructor <;> ring

/-- **Every step of every pattern is one of the two Lorentz maps.** -/
theorem patStep_sky (b : Bool) (x : ℚ) :
    ((patStep b x : ℚ) : ℂ) = RH.PenroseSky.sky (if b then oddLorentz else evenLorentz) (x : ℂ) := by
  cases b
  · simp only [Bool.false_eq_true, if_false, evenLorentz_sky, patStep]; push_cast; ring
  · simp only [if_true, oddLorentz_sky, patStep]; push_cast; ring

/-! ## 2. Their commutator is a null rotation -/

theorem patStep_true_boost (x : ℚ) : patStep true x = 3 / 2 * (x + 1) - 1 := by simp [patStep]; ring

theorem patStep_false_boost (x : ℚ) : patStep false x = 1 / 2 * x := by simp [patStep]; ring

/-- **Odd after even is even after odd plus `1/4`.** -/
theorem step_order (x : ℚ) : patStep true (patStep false x) = patStep false (patStep true x) + 1 / 4 := by
  simp [patStep]; ring

/-- **The commutator `O E O⁻¹ E⁻¹` is the null rotation by `1/4`.** -/
theorem step_commutator (x : ℚ) : patStep true (patStep false ((2 * (2 * x) - 1) / 3)) = x + 1 / 4 := by
  simp [patStep]; ring

/-! ## 3. The corner is the summed null rotation -/

theorem patOdd_mono' (ε : ℕ → Bool) {a b : ℕ} (h : a ≤ b) : patOdd ε a ≤ patOdd ε b := by
  unfold patOdd
  exact card_le_card (filter_subset_filter _ (range_subset_range.2 h))

/-- **The sorted word has the least corner**: `S ≥ 3^m − 2^m`. -/
theorem patGap_ge (ε : ℕ → Bool) : ∀ K, 3 ^ patOdd ε K - 2 ^ patOdd ε K ≤ patGap ε K
  | 0 => by simp [patOdd]
  | K + 1 => by
    have ih := patGap_ge ε K
    have hBA : 2 ^ patOdd ε K ≤ 3 ^ patOdd ε K := Nat.pow_le_pow_left (by norm_num) _
    have hpK : 2 ^ patOdd ε K ≤ 2 ^ K := Nat.pow_le_pow_right (by norm_num) (patOdd_le ε K)
    rw [patOdd_succ]
    by_cases h : ε K = true
    · simp only [h, if_true, patGap]
      rw [pow_succ, pow_succ]
      omega
    · simp only [h, if_false, patGap, Bool.false_eq_true, add_zero]
      exact ih

/-- The sorted word: `m` odd steps, then halvings. -/
def sortedPat (m : ℕ) : ℕ → Bool := fun i => decide (i < m)

theorem sorted_odd_gap (m : ℕ) : ∀ K, patOdd (sortedPat m) K = min K m ∧
    patGap (sortedPat m) K = 3 ^ min K m - 2 ^ min K m
  | 0 => by simp [patOdd, patGap]
  | K + 1 => by
    obtain ⟨h1, h2⟩ := sorted_odd_gap m K
    rw [patOdd_succ, h1]
    by_cases hK : K < m
    · have hs : sortedPat m K = true := by simp [sortedPat, hK]
      rw [show min (K + 1) m = K + 1 by omega, show min K m = K by omega] at *
      simp only [hs, if_true, patGap, h2]
      refine ⟨by simp, ?_⟩
      have hBA : 2 ^ K ≤ 3 ^ K := Nat.pow_le_pow_left (by norm_num) _
      rw [pow_succ, pow_succ]; omega
    · have hs : sortedPat m K = false := by simp [sortedPat, hK]
      rw [show min (K + 1) m = m by omega, show min K m = m by omega] at *
      simp only [hs, patGap, h2, Bool.false_eq_true, if_false, add_zero]
      exact ⟨by simp, by simp⟩

/-- **The sorted word attains the least corner**: `S = 3^m − 2^m` for `m ≤ K`. -/
theorem sorted_gap {m K : ℕ} (h : m ≤ K) : patOdd (sortedPat m) K = m ∧ patGap (sortedPat m) K = 3 ^ m - 2 ^ m := by
  have := sorted_odd_gap m K
  rwa [show min K m = m by omega] at this

/-- **The null rotation of a word** beyond the sorted one: `W = S − (3^m − 2^m)`. -/
def nullTurn (ε : ℕ → Bool) (K : ℕ) : ℕ := patGap ε K - (3 ^ patOdd ε K - 2 ^ patOdd ε K)

/-- Exchange the letters at `j` and `j + 1`. -/
def swapAt (ε : ℕ → Bool) (j : ℕ) : ℕ → Bool := fun i => if i = j then ε (j + 1) else if i = j + 1 then ε j else ε i

/-- **One exchange, one quantum**: moving an odd letter at `j` past the even letter at `j + 1` adds `2^j 3^a` to `S`, `a` the odd
letters after `j + 1`, and keeps `m`. -/
theorem patGap_swap (ε : ℕ → Bool) {j : ℕ} (h1 : ε j = true) (h2 : ε (j + 1) = false) :
    ∀ K, j + 2 ≤ K → patOdd (swapAt ε j) K = patOdd ε K ∧
      patGap (swapAt ε j) K = patGap ε K + 2 ^ j * 3 ^ (patOdd ε K - patOdd ε (j + 2))
  | 0, h => by omega
  | K + 1, h => by
    rcases Nat.lt_or_ge K (j + 2) with hK | hK
    · -- the base case `K + 1 = j + 2`
      obtain rfl : K = j + 1 := by omega
      have hlow : ∀ i < j, swapAt ε j i = ε i := fun i hi => by
        simp [swapAt, show i ≠ j by omega, show i ≠ j + 1 by omega]
      have hO := patOdd_congr hlow
      have hG := patGap_congr hlow
      have sj : swapAt ε j j = false := by simp [swapAt, h2]
      have sj1 : swapAt ε j (j + 1) = true := by simp [swapAt, h1]
      have o1 : patOdd (swapAt ε j) (j + 1 + 1) = patOdd ε j + 1 := by
        rw [patOdd_succ, patOdd_succ, sj, sj1, hO]; simp
      have o2 : patOdd ε (j + 1 + 1) = patOdd ε j + 1 := by
        rw [patOdd_succ, patOdd_succ, h1, h2]; simp
      have g1 : patGap (swapAt ε j) (j + 1 + 1) = 3 * patGap ε j + 2 ^ (j + 1) := by
        rw [patGap, patGap, sj, sj1, hG]; simp
      have g2 : patGap ε (j + 1 + 1) = 3 * patGap ε j + 2 ^ j := by
        rw [patGap, patGap, h1, h2]; simp
      refine ⟨by rw [o1, o2], ?_⟩
      rw [g1, g2, show j + 2 = j + 1 + 1 from rfl, Nat.sub_self, pow_zero, mul_one, pow_succ]
      ring
    · obtain ⟨ihO, ihG⟩ := patGap_swap ε h1 h2 K hK
      have sK : swapAt ε j K = ε K := by simp [swapAt, show K ≠ j by omega, show K ≠ j + 1 by omega]
      have hmono := patOdd_mono' ε hK
      rw [patOdd_succ, patOdd_succ, sK, ihO]
      refine ⟨rfl, ?_⟩
      by_cases he : ε K = true
      · simp only [patGap, sK, he, if_true, ihG]
        rw [show patOdd ε K + 1 - patOdd ε (j + 2) = (patOdd ε K - patOdd ε (j + 2)) + 1 by omega, pow_succ]
        ring
      · simp only [patGap, sK, he, Bool.false_eq_true, if_false, ihG, add_zero]

/-! ## 4. A cycle is an integral null rotation -/

/-- **A pattern closes on a whole number exactly when its null rotation is integral**: `2^K − 3^m ∣ W + 2^K − 2^m`. -/
theorem cycle_iff_nullTurn (ε : ℕ → Bool) {K : ℕ} (hlt : 3 ^ patOdd ε K < 2 ^ K) :
    (∃ N : ℕ, orbit N K = N ∧ ∀ i < K, (orbit N i % 2 = 1 ↔ ε i = true)) ↔
      ((2 : ℤ) ^ K - 3 ^ patOdd ε K) ∣ ((nullTurn ε K : ℕ) : ℤ) + 2 ^ K - 2 ^ patOdd ε K := by
  rw [pattern_cycle_iff ε hlt]
  have hge := patGap_ge ε K
  have hBA : 2 ^ patOdd ε K ≤ 3 ^ patOdd ε K := Nat.pow_le_pow_left (by norm_num) _
  have e : ((nullTurn ε K : ℕ) : ℤ) + 2 ^ K - 2 ^ patOdd ε K =
      (patGap ε K : ℤ) + ((2 : ℤ) ^ K - 3 ^ patOdd ε K) := by
    unfold nullTurn
    push_cast [Nat.cast_sub hge, Nat.cast_sub hBA]
    ring
  rw [e, dvd_add_self_right]

/-! ## 5. The arrow of time -/

/-- `110`: odd, odd, even. -/
def pat5 : ℕ → Bool := sortedPat 2

/-- `11110111000`. -/
def pat17 : ℕ → Bool := fun i => decide (i < 4 ∨ (5 ≤ i ∧ i < 8))

/-- **The loop `−5 → −7 → −10 → −5` on the past sheet**: a charged pattern (`K = 3 < 2m = 4`) with `2^K < 3^m` whose loop point is
the whole number `−5`. -/
theorem past_sheet_minus_five :
    patOdd pat5 3 = 2 ∧ patGap pat5 3 = 5 ∧ 3 < 2 * 2 ∧ (2 : ℤ) ^ 3 - 3 ^ 2 = -1 ∧
      patStep (pat5 0) (-5 : ℚ) = -7 ∧ patStep (pat5 1) (-7 : ℚ) = -10 ∧ patStep (pat5 2) (-10 : ℚ) = -5 := by
  refine ⟨by decide, by decide, by norm_num, by norm_num, ?_, ?_, ?_⟩ <;> norm_num [pat5, sortedPat, patStep]

/-- **The loop through `−17` on the past sheet**: `K = 11`, `m = 7`, `2^11 − 3^7 = −139`, `S = 2363 = 17 · 139`. -/
theorem past_sheet_minus_seventeen :
    patOdd pat17 11 = 7 ∧ patGap pat17 11 = 2363 ∧ 11 < 2 * 7 ∧ (2 : ℤ) ^ 11 - 3 ^ 7 = -139 ∧
      (2363 : ℤ) = 17 * 139 ∧ nullTurn pat17 11 = 304 := by
  have h1 : patOdd pat17 11 = 7 := by decide
  have h2 : patGap pat17 11 = 2363 := by decide
  refine ⟨h1, h2, by norm_num, by norm_num, by norm_num, ?_⟩
  unfold nullTurn; rw [h1, h2]; norm_num

/-- **On the past sheet a charged loop's null rotation can be integral**; on the future sheet it is not, up to 2965 odd steps. -/
theorem arrow_of_time :
    (∃ ε : ℕ → Bool, ∃ K : ℕ, 0 < patOdd ε K ∧ K < 2 * patOdd ε K ∧ 2 ^ K < 3 ^ patOdd ε K ∧
      ((2 : ℤ) ^ K - 3 ^ patOdd ε K) ∣ (patGap ε K : ℤ) ∧ patGap ε K ≠ 3 ^ patOdd ε K - 2 ^ K) ∧
    (∀ ε : ℕ → Bool, ∀ K : ℕ, 0 < patOdd ε K → patOdd ε K ≤ 2965 → 3 ^ patOdd ε K < 2 ^ K → K < 2 * patOdd ε K →
      ¬ ((2 : ℤ) ^ K - 3 ^ patOdd ε K) ∣ (patGap ε K : ℤ)) := by
  refine ⟨⟨pat17, 11, ?_⟩, fun ε K hm h2965 hlt hK => chargedTwist_million hm h2965 hlt hK⟩
  have h1 : patOdd pat17 11 = 7 := by decide
  have h2 : patGap pat17 11 = 2363 := by decide
  rw [h1, h2]
  refine ⟨by norm_num, by norm_num, by norm_num, ⟨-17, by norm_num⟩, by norm_num⟩

/-! ## 6. The levels are relativistic -/

/-- **The rapidity budget of a cycle**: `K log 2 − m log 3 = Σ_odd log (1 + 1/(3x_i))`. -/
theorem cycle_rapidity {n K : ℕ} (hn : 0 < n) (hK : orbit n K = n) :
    K * log 2 - (oddSteps n K).card * log 3 = ∑ i ∈ oddSteps n K, log (1 + 1 / (3 * (orbit n i : ℝ))) := by
  have hpos : ∀ i, (0 : ℝ) < orbit n i := fun i => by exact_mod_cast orbit_pos hn i
  have hprod : (2 : ℝ) ^ K * ∏ i ∈ oddSteps n K, (orbit n i : ℝ) = ∏ i ∈ oddSteps n K, (3 * (orbit n i : ℝ) + 1) := by
    exact_mod_cast heat_product hn hK
  have hl := congrArg Real.log hprod
  rw [Real.log_mul (by positivity) (prod_ne_zero_iff.2 fun i _ => (hpos i).ne'), Real.log_pow,
    Real.log_prod (fun i _ => (hpos i).ne'), Real.log_prod (fun i _ => by have := hpos i; positivity)] at hl
  have hterm : ∀ i ∈ oddSteps n K, log (1 + 1 / (3 * (orbit n i : ℝ))) =
      log (3 * (orbit n i : ℝ) + 1) - log 3 - log (orbit n i : ℝ) := by
    intro i _
    have hx := hpos i
    rw [show (1 : ℝ) + 1 / (3 * (orbit n i : ℝ)) = (3 * (orbit n i : ℝ) + 1) / (3 * (orbit n i : ℝ)) by field_simp,
      Real.log_div (by positivity) (by positivity), Real.log_mul (by norm_num) hx.ne']
    ring
  rw [sum_congr rfl hterm, sum_sub_distrib, sum_sub_distrib, sum_const, nsmul_eq_mul]
  linarith

/-- **Each odd level carries rapidity between `1/(3x + 1)` and `1/(3x)`**. -/
theorem cycle_levels {n K : ℕ} (hn : 0 < n) (hK : orbit n K = n) :
    ∑ i ∈ oddSteps n K, 1 / (3 * (orbit n i : ℝ) + 1) ≤ K * log 2 - (oddSteps n K).card * log 3 ∧
      K * log 2 - (oddSteps n K).card * log 3 ≤ ∑ i ∈ oddSteps n K, 1 / (3 * (orbit n i : ℝ)) := by
  rw [cycle_rapidity hn hK]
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

/-- **An escape rides within `C/x` of the light cone at level `x`**: an orbit that never reaches 1 has a point `x > 10^6` from which,
at every `k`, the winding `2c_k − k` is at least `k (2 log 2/log 3 − 1 − C/x)`, `C = 2 log 2/(3 (log 3)²)`. -/
theorem escape_deficit {n : ℕ} (hn : 0 < n) (h1 : ∀ k, orbit n k ≠ 1) :
    ∃ x, 1000001 ≤ x ∧ (∃ i, orbit n i = x) ∧ ∀ k : ℕ,
      (k : ℝ) * (2 * log 2 / log 3 - 1 - 2 * log 2 / (3 * log 3 ^ 2 * x)) ≤ 2 * (oddSteps x k).card - k := by
  obtain ⟨i, -, -, hmin⟩ := least_not_drops hn h1
  have hx : 1000001 ≤ orbit n i := escape_avoids_million hn h1 i
  have hlaw := second_law_least (n := orbit n i) (by omega) (fun j => by rw [← orbit_add_steps]; exact hmin (i + j))
  refine ⟨orbit n i, hx, ⟨i, rfl⟩, fun k => le_trans ?_ (winding_of_second_law (by omega) (hlaw k))⟩
  set x : ℝ := (orbit n i : ℝ) with hxdef
  have hx0 : (0 : ℝ) < x := by rw [hxdef]; exact_mod_cast (show 0 < orbit n i by omega)
  have ha : 0 < log (3 : ℝ) := log_pos (by norm_num)
  have h2 : 0 < log (2 : ℝ) := log_pos (by norm_num)
  set e : ℝ := 1 / (3 * x) with hedef
  have he : 0 < e := by positivity
  -- `log (3 + 1/x) = log 3 + log (1 + e) ≤ log 3 + e`
  have hlog : log (3 + 1 / x) ≤ log 3 + e := by
    have : (3 : ℝ) + 1 / x = 3 * (1 + e) := by rw [hedef]; field_simp; try ring
    rw [this, Real.log_mul (by norm_num) (by positivity)]
    have := Real.log_le_sub_one_of_pos (x := 1 + e) (by positivity)
    linarith
  have hL : 0 < log (3 + 1 / x) := log_pos (by have h0 : 0 < 1 / x := (by positivity); linarith)
  have step1 : 2 * log 2 / (log 3 + e) ≤ 2 * log 2 / log (3 + 1 / x) :=
    div_le_div_of_nonneg_left (by positivity) hL hlog
  have step2 : 2 * log 2 / log 3 - 2 * log 2 / (3 * log 3 ^ 2 * x) ≤ 2 * log 2 / (log 3 + e) := by
    have key : 2 * log 2 / (log 3 + e) - (2 * log 2 / log 3 - 2 * log 2 / (3 * log 3 ^ 2 * x)) =
        2 * log 2 * e ^ 2 / (log 3 ^ 2 * (log 3 + e)) := by
      rw [hedef]; field_simp; ring
    have : 0 ≤ 2 * log 2 * e ^ 2 / (log 3 ^ 2 * (log 3 + e)) := by positivity
    linarith
  have hk : (0 : ℝ) ≤ k := by positivity
  nlinarith

end RH.CollatzWindow
