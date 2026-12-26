import Vendor.Whole.Dec25.HoleComplexTime.PenroseMean
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Algebra.BigOperators.Fin

/-!
# Penrose's impossible staircase is the horizon of a spinning hole, and Escher's Print Gallery is its complex period

Tom, 2026-12-25: "proving penroses wacky ideas", "Push, keep chasing".

**Penrose.** *On the cohomology of impossible figures* (1991): in a drawing of an impossible figure, like his tribar, each piece is possible, and each joint says how much farther one piece is than the next.
The pieces make one solid thing exactly when the distances can be chosen to agree at all the joints. What stops them is a class in `H¹(annulus, ℝ₊)`.

* **`possible_iff`**: pieces around a loop, with the ratios `d i` in any commutative group: they fit together exactly when the product of the ratios around the loop is one. **`same_class_iff`**: two figures
  are the same up to the choice of distances exactly when their products agree. So the class is one element of the group. `tribar`, `staircase`: a triangle with one joint out of step, and a closed staircase
  that rises at every step, are impossible.
* **The horizon.** Light leaves a spinning hole on the spiral `e^{(κ + iΩ)s}`, which after each turn is itself, larger by `e^{2πκ/Ω}` (`ray_turn`). **`hole_staircase`**: cut one turn into `n` steps
  and call the end the beginning: the figure is impossible exactly when `κ ≠ 0`. **`kerr_impossible`**: below full spin it is Penrose's staircase, and `full_spin_possible`: at full spin, at temperature zero,
  it closes. The heat of the hole is the class of the figure. `every_staircase_is_a_hole`: every class above one is that of a Kerr hole.
* **Escher's Print Gallery** (1956) is a picture that is itself after each turn, smaller by `256`; B. de Smit and H. Lenstra (*Notices of the AMS* 50, 2003) found that the finished picture is also itself under
  the multiplication by `γ = exp(2πi log S/(2πi + log S))`, `S = 256`. **`escher_is_period`**: for the staircase of a hole `γ = e^{κP}`, with `P = 2πi/(κ + iΩ)` the one complex period of the hole
  (`ray_shift_iff`). `escher_straightens`: the factor `2πi/(2πi + log S)` that closes the picture is `iΩ/(κ + iΩ)`.
* `escher_size`: `|γ| = e^{2πκΩ/(κ² + Ω²)}`. **`escher_size_le`, `escher_size_eq_iff`**: it is at most `e^π`, and equal to it exactly when heat and spin have the same rate; for Kerr,
  `kerr_escher_max`, exactly when `M² = 2a²`.
* **`print_gallery`**: Escher's `256` is the class of the Kerr hole with `a/M = 2π/√(4π² + log² 256)`, between `0.749` and `0.751` of full spin.

**Triviality check.** `possible_iff` is `H¹` of a circle, and `hole_staircase` is `e^{2πκ/Ω} = 1 ↔ κ = 0`. `escher_is_period` is one line of algebra once `S = e^{2πκ/Ω}`; what is not put in is that the
number de Smit and Lenstra found in the picture and the period of the light at a horizon are the same expression, and that the bound `e^π` is reached at the hole the other files single out.

What is not here: an annulus and Čech cohomology, for which the loop of pieces stands; figures with more than one loop; that Escher drew it so, which is de Smit and Lenstra's reading.
-/

set_option autoImplicit false

noncomputable section

namespace RH.PenroseFigures

open RH.HoleComplexTime RH.KerrComplexTime
open scoped Real

/-! ## 1. Figures around a loop -/

section Loop

variable {G : Type*} [CommGroup G] {n : ℕ}

/-- `n + 1` pieces around a loop; `d i` is the ratio of the distances at the joint of the pieces `i` and `i + 1`. The figure is possible if the distances can be chosen to agree. -/
def Possible (d : Fin (n + 1) → G) : Prop := ∃ s : Fin (n + 1) → G, ∀ i, s (i + 1) = s i * d i

/-- **The pieces fit together exactly when the product around the loop is one.** -/
theorem possible_iff (d : Fin (n + 1) → G) : Possible d ↔ ∏ i, d i = 1 := by
  constructor
  · rintro ⟨s, hs⟩
    have h1 : ∏ i, s (i + 1) = ∏ i, s i := Equiv.prod_comp (Equiv.addRight (1 : Fin (n + 1))) s
    rw [Finset.prod_congr rfl fun i _ => hs i, Finset.prod_mul_distrib] at h1
    exact mul_eq_left.1 h1
  · intro h
    refine ⟨fun i => Fin.partialProd d i.castSucc, fun i => ?_⟩
    refine Fin.lastCases ?_ (fun j => ?_) i
    · have e : Fin.partialProd d (Fin.last n).castSucc * d (Fin.last n) = 1 := by
        rw [← Fin.partialProd_succ, Fin.succ_last, ← h, Fin.prod_univ_succ]
        simp [Fin.partialProd, List.take_of_length_le, List.prod_ofFn]
      show Fin.partialProd d (Fin.last n + 1).castSucc = _
      rw [Fin.last_add_one, Fin.castSucc_zero, Fin.partialProd_zero, e]
    · show Fin.partialProd d (j.castSucc + 1).castSucc = _
      rw [Fin.coeSucc_eq_succ, ← Fin.partialProd_succ, Fin.succ_castSucc]

/-- **The class of a figure is its product**: two figures differ by a choice of the distances exactly when their products agree. -/
theorem same_class_iff (d d' : Fin (n + 1) → G) : (∃ s : Fin (n + 1) → G, ∀ i, d' i = d i * (s (i + 1) / s i)) ↔ ∏ i, d i = ∏ i, d' i := by
  have h := possible_iff fun i => d' i / d i
  have e : (∃ s : Fin (n + 1) → G, ∀ i, d' i = d i * (s (i + 1) / s i)) ↔ Possible fun i => d' i / d i := by
    refine exists_congr fun s => forall_congr' fun i => ?_
    constructor
    · intro k
      show s (i + 1) = s i * (d' i / d i)
      rw [k, mul_div_cancel_left, mul_div_cancel]
    · intro k
      have k' : s (i + 1) = s i * (d' i / d i) := k
      rw [k', mul_div_cancel_left, mul_div_cancel]
  rw [e, h, Finset.prod_div_distrib, div_eq_one, eq_comm]

/-- **The tribar**: three bars with one joint out of step. -/
theorem tribar {r : G} (hr : r ≠ 1) : ¬Possible (![1, 1, r] : Fin 3 → G) := by
  rw [possible_iff]
  simpa [Fin.prod_univ_three] using hr

end Loop

/-- **The staircase**: a closed flight of steps that rises at every step. -/
theorem staircase {n : ℕ} {h : Fin (n + 1) → ℝ} (hh : ∀ i, 0 < h i) : ¬∃ z : Fin (n + 1) → ℝ, ∀ i, z (i + 1) = z i + h i := by
  rintro ⟨z, hz⟩
  have h1 : ∑ i, z (i + 1) = ∑ i, z i := Equiv.sum_comp (Equiv.addRight (1 : Fin (n + 1))) z
  rw [Finset.sum_congr rfl fun i _ => hz i, Finset.sum_add_distrib] at h1
  have h2 : 0 < ∑ i, h i := Finset.sum_pos (fun i _ => hh i) Finset.univ_nonempty
  linarith

/-! ## 2. The horizon -/

/-- The factor `e^{2πκ/Ω}` by which the spiral grows in one turn, as a positive number. -/
def turnFactor (k w : ℝ) : ℝˣ := Units.mk0 (Real.exp (2 * π * k / w)) (Real.exp_pos _).ne'

/-- One turn of the spiral cut into `n + 1` equal steps, with the end taken for the beginning: each piece is larger than the one before by the same factor. -/
def spiralFigure (n : ℕ) (k w : ℝ) : Fin (n + 1) → ℝˣ := fun _ => Units.mk0 (Real.exp (2 * π * k / w / (n + 1))) (Real.exp_pos _).ne'

/-- Its class is the growth in one turn. -/
theorem spiral_class (n : ℕ) (k w : ℝ) : ∏ i, spiralFigure n k w i = turnFactor k w := by
  have hn : ((n : ℝ) + 1) ≠ 0 := by positivity
  ext
  simp only [spiralFigure, turnFactor, Finset.prod_const, Finset.card_univ, Fintype.card_fin, Units.val_pow_eq_pow_val, Units.val_mk0]
  rw [← Real.exp_nat_mul]
  congr 1
  push_cast
  field_simp

/-- It is the factor of `ray_turn`: the spiral of light after one turn. -/
theorem ray_after_turn {k w : ℝ} (hw : w ≠ 0) (ρ : ℝ) (t : ℂ) : ray k w ρ (t + (2 * π / w : ℝ)) = ((turnFactor k w : ℝ) : ℂ) * ray k w ρ t := ray_turn hw ρ t

/-- **The horizon's spiral is an impossible staircase exactly when the hole is hot.** -/
theorem hole_staircase (n : ℕ) {k w : ℝ} (hw : w ≠ 0) : Possible (spiralFigure n k w) ↔ k = 0 := by
  have hpi := Real.pi_ne_zero
  rw [possible_iff, spiral_class, Units.ext_iff, turnFactor, Units.val_mk0, Units.val_one, Real.exp_eq_one_iff, div_eq_zero_iff, or_iff_left hw, mul_eq_zero,
    or_iff_right (by positivity)]

variable {M a : ℝ}

theorem omp_pos'' (M : ℝ) (ha : 0 < a) : 0 < omp M a := by unfold omp; positivity

theorem kp_pos'' (h : a < M) (ha : 0 < a) : 0 < kp M a := by
  have h1 := rp_gt_rm h ha
  have h2 := rp_pos'' h ha
  unfold kp
  exact div_pos (by linarith) (by positivity)

/-- **Below full spin the horizon is Penrose's staircase.** -/
theorem kerr_impossible (n : ℕ) (h : a < M) (ha : 0 < a) : ¬Possible (spiralFigure n (kp M a) (omp M a)) := fun H =>
  (kp_pos'' h ha).ne' ((hole_staircase n (omp_pos'' M ha).ne').1 H)

/-- **At full spin, at temperature zero, it closes.** -/
theorem full_spin_possible (n : ℕ) (ha : 0 < a) : Possible (spiralFigure n (kp a a) (omp a a)) := by
  rw [hole_staircase n (omp_pos'' a ha).ne']
  unfold kp rp rm RH.KerrComplexTime.D
  simp

/-- Every class above one is that of a Kerr hole. -/
theorem every_staircase_is_a_hole {S : ℝ} (hS : 1 < S) : ∃ M a : ℝ, 0 < a ∧ a < M ∧ (turnFactor (kp M a) (omp M a) : ℝ) = S := every_step_occurs hS

/-! ## 3. Escher's Print Gallery -/

/-- De Smit and Lenstra's multiplier of a picture that is itself, `S` times larger, after each turn: `exp(2πi log S/(2πi + log S))`. -/
def escher (S : ℝ) : ℂ := Complex.exp (2 * π * Complex.I * Real.log S / (2 * π * Complex.I + Real.log S))

theorem log_turn (k w : ℝ) : Real.log (turnFactor k w : ℝ) = 2 * π * k / w := by rw [turnFactor, Units.val_mk0, Real.log_exp]

theorem denominator {k w : ℝ} (hw : w ≠ 0) : 2 * π * Complex.I + (Real.log (turnFactor k w : ℝ) : ℂ) = 2 * π / w * (k + Complex.I * w) := by
  have hw' : (w : ℂ) ≠ 0 := by exact_mod_cast hw
  rw [log_turn]
  push_cast
  field_simp
  ring

/-- **Escher's multiplier is `e^{κP}`, with `P = 2πi/(κ + iΩ)` the complex period of the hole.** -/
theorem escher_is_period {k w : ℝ} (hk : k ≠ 0) (hw : w ≠ 0) :
    escher (turnFactor k w : ℝ) = Complex.exp (k * (2 * π * Complex.I / (k + Complex.I * w))) := by
  have hw' : (w : ℂ) ≠ 0 := by exact_mod_cast hw
  have hr := rate_ne (w := w) hk
  have hpi : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  rw [escher, denominator hw, log_turn]
  congr 1
  push_cast
  field_simp

/-- The factor that closes the picture, `2πi/(2πi + log S)`, is `iΩ/(κ + iΩ)`. -/
theorem escher_straightens {k w : ℝ} (hk : k ≠ 0) (hw : w ≠ 0) :
    2 * π * Complex.I / (2 * π * Complex.I + (Real.log (turnFactor k w : ℝ) : ℂ)) = Complex.I * w / (k + Complex.I * w) := by
  have hw' : (w : ℂ) ≠ 0 := by exact_mod_cast hw
  have hr := rate_ne (w := w) hk
  have hpi : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  rw [denominator hw]
  field_simp

theorem period_split {k w : ℝ} (hk : k ≠ 0) :
    (k : ℂ) * (2 * π * Complex.I / (k + Complex.I * w)) = ((2 * π * (k * w) / (k ^ 2 + w ^ 2) : ℝ) : ℂ) + ((2 * π * k ^ 2 / (k ^ 2 + w ^ 2) : ℝ) : ℂ) * Complex.I := by
  have hr := rate_ne (w := w) hk
  have hs : ((k : ℂ) ^ 2 + (w : ℂ) ^ 2) ≠ 0 := by
    have : (0 : ℝ) < k ^ 2 + w ^ 2 := by positivity
    exact_mod_cast this.ne'
  push_cast
  field_simp
  linear_combination (-(k : ℂ) ^ 2 * w) * Complex.I_sq

/-- `|γ| = e^{2πκΩ/(κ² + Ω²)}`. -/
theorem escher_size {k w : ℝ} (hk : k ≠ 0) (hw : w ≠ 0) : ‖escher (turnFactor k w : ℝ)‖ = Real.exp (2 * π * (k * w) / (k ^ 2 + w ^ 2)) := by
  rw [escher_is_period hk hw, period_split hk, Complex.norm_exp, Complex.add_re, Complex.ofReal_re, Complex.re_ofReal_mul, Complex.I_re, mul_zero, add_zero]

/-- **It is at most `e^π`.** -/
theorem escher_size_le {k w : ℝ} (hk : 0 < k) (hw : 0 < w) : ‖escher (turnFactor k w : ℝ)‖ ≤ Real.exp π := by
  have hpi := Real.pi_pos
  rw [escher_size hk.ne' hw.ne']
  refine Real.exp_le_exp.2 ((div_le_iff₀ (by positivity)).2 ?_)
  nlinarith [mul_nonneg hpi.le (sq_nonneg (k - w))]

/-- **It is `e^π` exactly when heat and spin have the same rate.** -/
theorem escher_size_eq_iff {k w : ℝ} (hk : 0 < k) (hw : 0 < w) : ‖escher (turnFactor k w : ℝ)‖ = Real.exp π ↔ w = k := by
  have hpi := Real.pi_pos
  rw [escher_size hk.ne' hw.ne', Real.exp_eq_exp, div_eq_iff (by positivity)]
  constructor
  · intro h
    have : π * (w - k) ^ 2 = 0 := by linear_combination -h
    have h2 := (mul_eq_zero.1 this).resolve_left hpi.ne'
    linarith [pow_eq_zero_iff two_ne_zero |>.1 h2]
  · rintro rfl
    ring

/-- For Kerr: exactly when `M² = 2a²`, the hole at the time `1`. -/
theorem kerr_escher_max (h : a < M) (ha : 0 < a) : ‖escher (turnFactor (kp M a) (omp M a) : ℝ)‖ = Real.exp π ↔ M ^ 2 = 2 * a ^ 2 := by
  rw [escher_size_eq_iff (kp_pos'' h ha) (omp_pos'' M ha), ← equal_rates_iff h ha, div_eq_one_iff_eq (kp_pos'' h ha).ne']

/-- **Escher's `256` is the staircase of a hole at three quarters of full spin**: a Kerr hole has the class `256` exactly when `a/M = 2π/√(4π² + log² 256)`, which is between `0.749` and `0.751`. -/
theorem print_gallery (h : a < M) (ha : 0 < a) :
    ((turnFactor (kp M a) (omp M a) : ℝ) = 256 ↔ a / M = 2 * π / √(4 * π ^ 2 + Real.log 256 ^ 2)) ∧
      0.749 < 2 * π / √(4 * π ^ 2 + Real.log 256 ^ 2) ∧ 2 * π / √(4 * π ^ 2 + Real.log 256 ^ 2) < 0.751 := by
  have hM := ha.trans h
  have hpi := Real.pi_pos
  have hL : 0 < Real.log 256 := Real.log_pos (by norm_num)
  have hD := D_pos h ha.le
  have hD2 := D_sq h.le ha.le
  have hR : 0 < √(4 * π ^ 2 + Real.log 256 ^ 2) := Real.sqrt_pos.2 (by positivity)
  have hR2 : √(4 * π ^ 2 + Real.log 256 ^ 2) ^ 2 = 4 * π ^ 2 + Real.log 256 ^ 2 := Real.sq_sqrt (by positivity)
  have hratio : kp M a / omp M a = RH.KerrComplexTime.D M a / a := by
    have e := (kerr_ratio h ha).1
    rw [← inv_div, e, inv_div]
    rfl
  refine ⟨?_, ?_, ?_⟩
  · have e1 : (turnFactor (kp M a) (omp M a) : ℝ) = 256 ↔ 2 * π * RH.KerrComplexTime.D M a = Real.log 256 * a := by
      rw [turnFactor, Units.val_mk0, mul_div_assoc, hratio, ← Real.log_exp (2 * π * (RH.KerrComplexTime.D M a / a)), ← mul_div_assoc, ← div_eq_iff ha.ne']
      constructor
      · intro k
        rw [Real.log_exp] at k
        rw [← k, Real.log_exp]
      · intro k
        rw [Real.log_exp, k, Real.exp_log (by norm_num)]
    rw [e1, div_eq_div_iff hM.ne' hR.ne']
    have p1 : 0 < 2 * π * RH.KerrComplexTime.D M a := by positivity
    have p2 : 0 < Real.log 256 * a := by positivity
    have q1 : 0 < a * √(4 * π ^ 2 + Real.log 256 ^ 2) := by positivity
    have q2 : 0 < 2 * π * M := by positivity
    rw [← pow_left_inj₀ p1.le p2.le two_ne_zero, ← pow_left_inj₀ q1.le q2.le two_ne_zero, mul_pow, mul_pow a, hR2, hD2]
    constructor <;> intro k <;> linear_combination -k
  · have l1 : Real.log 256 = 8 * Real.log 2 := by
      rw [show (256 : ℝ) = 2 ^ 8 by norm_num, Real.log_pow]
      norm_num
    have b1 := Real.log_two_lt_d9
    have b2 := Real.pi_gt_d6
    rw [lt_div_iff₀ hR]
    refine lt_of_pow_lt_pow_left₀ 2 (by positivity) ?_
    rw [mul_pow, hR2, l1]
    nlinarith [Real.log_pos one_lt_two]
  · have l1 : Real.log 256 = 8 * Real.log 2 := by
      rw [show (256 : ℝ) = 2 ^ 8 by norm_num, Real.log_pow]
      norm_num
    have b1 := Real.log_two_gt_d9
    have b2 := Real.pi_lt_d6
    rw [div_lt_iff₀ hR]
    refine lt_of_pow_lt_pow_left₀ 2 (by positivity) ?_
    rw [mul_pow (0.751 : ℝ), hR2, l1]
    nlinarith [Real.log_pos one_lt_two]

end RH.PenroseFigures

#print axioms RH.PenroseFigures.possible_iff
#print axioms RH.PenroseFigures.same_class_iff
#print axioms RH.PenroseFigures.tribar
#print axioms RH.PenroseFigures.staircase
#print axioms RH.PenroseFigures.spiral_class
#print axioms RH.PenroseFigures.hole_staircase
#print axioms RH.PenroseFigures.kerr_impossible
#print axioms RH.PenroseFigures.full_spin_possible
#print axioms RH.PenroseFigures.every_staircase_is_a_hole
#print axioms RH.PenroseFigures.escher_is_period
#print axioms RH.PenroseFigures.escher_straightens
#print axioms RH.PenroseFigures.escher_size
#print axioms RH.PenroseFigures.escher_size_le
#print axioms RH.PenroseFigures.escher_size_eq_iff
#print axioms RH.PenroseFigures.kerr_escher_max
#print axioms RH.PenroseFigures.print_gallery
