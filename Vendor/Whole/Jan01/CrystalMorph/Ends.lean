import Vendor.Whole.Jan01.CrystalStep.Numbers
import Vendor.Whole.Nov17.YmGapNewer.WickAngle

/-!
# The crystal along the colour morph: its steps are Wick half-turns, the held colour lifts the centre, and the end is SU(2)'s flux

Tom, 2027-01-01: "its mophed from su2 to su3", "its not centered anymore", "prove it all" (`dag/plans/2027-01-01_crystal_morph_lean_todo.md`).
`RH.CrystalStep` is the smallest `SU(3)` crystal with flux; `RH.ColourMorph` holds one colour with strength `κ`, from `SU(3)` at `κ = 0` to `SU(2)`
as `κ → ∞`. Here is what is exact about that path.

**1. The steps are half-turns of the Wick ladder.** A mode of the crystal joined to its neighbours with strength `s` (`Modes.lean`'s `sS`,
`GaussChain.lean`'s chain) moves by `stepOf s` per step, the root of `f + 1/f = 8/s` (`stepOf_add_inv`). That is `tan` of half the Wick turn
`WickAngle.wickAngle q` of the rung `q = (4 + s)/(4 − s)`, whose sine is `s/4` (`stepOf_eq_tan`, `sin_rung`). So `rr`, one step forward and back,
is `tan²` of the half-turn (`rr_wick`): the slow colours of `SU(3)` are the rung `q = 3`, `tan² 15°` (`slow_is_strong_rung`), and `3 − 2√2` is the
rung `q = 2` (`su2_step`).

**2. The held colour lifts the centre.** On the links of the flux the held colour `φ` sees `Σ_i Re φ†(ω^{s_i} W_i)φ` (`overlap`). On the flux
itself it reaches `1 + √3` (`overlap_flux`); on every vacuum of the other two centre phases it is at most `√5` (`overlap_other_phases`), because
`|φ†Cφ|² + |φ†Sφ|² ≤ |φ|⁴` (`clock_shift_bound`). So at first order in `κ` the phase of the flux is below the other two (`centre_lift`).

**3. The end of the morph.** On links that fix the held colour, `diag(P, 1)`, a face whose flux is a nontrivial element of the centre costs
`5/2 + (2 + tr P)/2`, half of an `SU(2)` face with the flux `−1` (`end_face_flux`); a face without flux costs `2 − tr P` (`end_face_plain`). The two
faces `(0,1)`, `(2,3)` have no flux (`zz_plain`).

**4. The held colour's own mode.** With the links at the flux its hopping matrix `Σ_i W_i` has the eigenvalues `1 + √3`, `−2`, `1 − √3`
(`hop_top`, `hop_mid`, `hop_low`). Along the eigenvector of `−2`, the cost of two layers is exactly `4 − (1 + √3) cos a cos b + 2 sin a sin b`
(`held_pair`): to second order `GaussChain`'s chain with strength `4(√3 − 1)`, whose step has `f + 1/f = 1 + √3` (`held_step`).

**Not here.** The `SU(2)` end's own step (`SU2End.lean`). The path between the ends (numerics, `dag/plans/2027-01-01_crystal_colour_morph.md`).
-/

set_option autoImplicit false

noncomputable section

namespace RH.CrystalMorph

open Real Matrix RH.CrystalStep RH.WallFlux

/-! ## 1. The steps are half-turns of the Wick ladder -/

/-- The step of a mode joined with strength `s`: the root in `(0, 1)` of `f + 1/f = 8/s`. -/
def stepOf (s : ℝ) : ℝ := 4 / s - √(16 / s ^ 2 - 1)

/-- The rung of the Wick ladder whose turn has the sine `s/4`. -/
def rung (s : ℝ) : ℝ := (4 + s) / (4 - s)

theorem rung_pos {s : ℝ} (hs0 : 0 < s) (hs : s < 4) : 0 < rung s := div_pos (by linarith) (by linarith)

/-- **The turn of the rung has the sine `s/4`.** -/
theorem sin_rung {s : ℝ} (hs0 : 0 < s) (hs : s < 4) : sin (WickAngle.wickAngle (rung s)) = s / 4 := by
  rw [WickAngle.sin_wickAngle (rung_pos hs0 hs), rung]
  have h : (4 - s) ≠ 0 := by linarith
  rw [div_sub_one h, div_add_one h, div_div_div_cancel_right₀ h]
  ring

theorem tan_half_of {θ : ℝ} (h1 : -(π / 2) < θ) (h2 : θ < π / 2) : tan (θ / 2) = sin θ / (1 + cos θ) := by
  have hc : 0 < cos (θ / 2) := cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  have h2θ : 2 * (θ / 2) = θ := by ring
  have e1 : sin θ = 2 * sin (θ / 2) * cos (θ / 2) := by
    have := sin_two_mul (θ / 2); rw [h2θ] at this; exact this
  have e2 : cos θ = 2 * cos (θ / 2) ^ 2 - 1 := by
    have := cos_sq (θ / 2); rw [h2θ] at this; linarith
  rw [tan_eq_sin_div_cos, e1, e2, show (1 : ℝ) + (2 * cos (θ / 2) ^ 2 - 1) = 2 * cos (θ / 2) ^ 2 by ring,
    div_eq_div_iff hc.ne' (by positivity)]
  ring

/-- **Half the Wick turn of a dilation by `√q`**: `tan = (√q − 1)/(√q + 1)`. -/
theorem tan_wick {q : ℝ} (hq : 0 < q) : tan (WickAngle.wickAngle q / 2) = (√q - 1) / (√q + 1) := by
  have hm : WickAngle.wickAngle q ∈ Set.Ioo (-(π / 2)) (π / 2) := WickAngle.gd_mem _
  rw [tan_half_of hm.1 hm.2, WickAngle.sin_wickAngle hq, WickAngle.cos_wickAngle hq]
  have h2 : √q ^ 2 = q := sq_sqrt hq.le
  have hs0 := Real.sqrt_nonneg q
  have hq1 : q + 1 ≠ 0 := by linarith
  have hden : q + 1 + 2 * √q ≠ 0 := ne_of_gt (by linarith)
  rw [one_add_div hq1, div_div_div_cancel_right₀ hq1, div_eq_div_iff hden (ne_of_gt (by linarith))]
  linear_combination (-2) * h2

theorem stepOf_eq {s : ℝ} (hs0 : 0 < s) (hs : s < 4) : stepOf s = (√(rung s) - 1) / (√(rung s) + 1) := by
  have hsne : s ≠ 0 := hs0.ne'
  have ha : √(4 + s) ^ 2 = 4 + s := sq_sqrt (by linarith)
  have hb : √(4 - s) ^ 2 = 4 - s := sq_sqrt (by linarith)
  have ha0 : 0 < √(4 + s) := sqrt_pos.2 (by linarith)
  have hb0 : 0 < √(4 - s) := sqrt_pos.2 (by linarith)
  have hr : √(rung s) = √(4 + s) / √(4 - s) := by rw [rung, sqrt_div (by linarith)]
  have hq : √(16 / s ^ 2 - 1) = √(4 + s) * √(4 - s) / s := by
    rw [show 16 / s ^ 2 - 1 = (√(4 + s) * √(4 - s) / s) ^ 2 by rw [div_pow, mul_pow, ha, hb]; field_simp; ring]
    exact sqrt_sq (div_nonneg (mul_nonneg ha0.le hb0.le) hs0.le)
  rw [stepOf, hq, hr, div_sub_one hb0.ne', div_add_one hb0.ne', div_div_div_cancel_right₀ hb0.ne', div_sub_div_same,
    div_eq_div_iff hsne (add_pos ha0 hb0).ne']
  linear_combination (-√(4 - s)) * ha + (-√(4 + s)) * hb

/-- **The step of a mode is `tan` of half the Wick turn of its rung.** -/
theorem stepOf_eq_tan {s : ℝ} (hs0 : 0 < s) (hs : s < 4) : stepOf s = tan (WickAngle.wickAngle (rung s) / 2) := by
  rw [tan_wick (rung_pos hs0 hs), stepOf_eq hs0 hs]

/-- **`f + 1/f = 8/s`.** -/
theorem stepOf_add_inv {s : ℝ} (hs0 : 0 < s) (hs : s < 4) : stepOf s + 1 / stepOf s = 8 / s := by
  have hsne : s ≠ 0 := hs0.ne'
  have hnn : 0 ≤ 16 / s ^ 2 - 1 := by
    rw [sub_nonneg, le_div_iff₀ (by positivity)]; nlinarith
  have hw : √(16 / s ^ 2 - 1) ^ 2 = 16 / s ^ 2 - 1 := sq_sqrt hnn
  have hprod : stepOf s * (4 / s + √(16 / s ^ 2 - 1)) = 1 := by
    unfold stepOf
    have e : (4 / s - √(16 / s ^ 2 - 1)) * (4 / s + √(16 / s ^ 2 - 1)) = (4 / s) ^ 2 - √(16 / s ^ 2 - 1) ^ 2 := by ring
    rw [e, hw, div_pow]; ring
  have hinv : 1 / stepOf s = 4 / s + √(16 / s ^ 2 - 1) := by
    rw [eq_comm, eq_div_iff (left_ne_zero_of_mul_eq_one hprod), mul_comm, hprod]
  rw [hinv, stepOf]; ring

theorem stepOf_one : stepOf 1 = 4 - √15 := by norm_num [stepOf]
theorem stepOf_two : stepOf 2 = 2 - √3 := by norm_num [stepOf]

theorem sqrt_eight : √8 = 2 * √2 := by
  rw [show (8 : ℝ) = 2 ^ 2 * 2 by norm_num, sqrt_mul (by norm_num), sqrt_sq (by norm_num)]

/-- **`3 − 2√2` is the step of strength `4/3`.** -/
theorem stepOf_su2 : stepOf (4 / 3) = 3 - 2 * √2 := by
  rw [stepOf, show (4 : ℝ) / (4 / 3) = 3 by norm_num, show (16 : ℝ) / (4 / 3) ^ 2 - 1 = 8 by norm_num, sqrt_eight]

theorem rung_one : rung 1 = 5 / 3 := by norm_num [rung]
theorem rung_two : rung 2 = 3 := by norm_num [rung]
theorem rung_su2 : rung (4 / 3) = 2 := by norm_num [rung]

/-- `rr`, one step forward and back, is the square of the step. -/
theorem rr_eq (c : Fin 4) : rr c = stepOf (sS c) ^ 2 := by
  fin_cases c
  · show rr 0 = stepOf (sS 0) ^ 2
    rw [show rr 0 = 31 - 8 * √15 from rfl, show sS 0 = 1 from rfl, stepOf_one, rr_fast]
  · show rr 1 = stepOf (sS 1) ^ 2
    rw [show rr 1 = 31 - 8 * √15 from rfl, show sS 1 = 1 from rfl, stepOf_one, rr_fast]
  · show rr 2 = stepOf (sS 2) ^ 2
    rw [show rr 2 = 7 - 4 * √3 from rfl, show sS 2 = 2 from rfl, stepOf_two, rr_slow]
  · show rr 3 = stepOf (sS 3) ^ 2
    rw [show rr 3 = 7 - 4 * √3 from rfl, show sS 3 = 2 from rfl, stepOf_two, rr_slow]

/-- **One step forward and back is `tan²` of half the Wick turn of the colour's rung.** -/
theorem rr_wick (c : Fin 4) : rr c = tan (WickAngle.wickAngle (rung (sS c)) / 2) ^ 2 := by
  rw [rr_eq, stepOf_eq_tan (sS_mem c).1 (sS_mem c).2]

/-- **The slow colours of `SU(3)` are the rung `q = 3`**, the strong step's turn of `30°`: `rr = tan² 15°`. -/
theorem slow_is_strong_rung : rr 2 = tan (π / 12) ^ 2 ∧ rung (sS 2) = 3 := by
  have h : rung (sS 2) = 3 := by rw [show sS 2 = 2 from rfl, rung_two]
  refine ⟨?_, h⟩
  rw [rr_wick, h, WickAngle.wickAngle_three, show π / 6 / 2 = π / 12 by ring]

/-- **`3 − 2√2` is the rung `q = 2`**, the magic angle's. -/
theorem su2_step : stepOf (4 / 3) = 3 - 2 * √2 ∧ rung (4 / 3) = 2 ∧ 3 - 2 * √2 = tan (WickAngle.wickAngle 2 / 2) := by
  refine ⟨stepOf_su2, rung_su2, ?_⟩
  rw [← stepOf_su2, stepOf_eq_tan (by norm_num) (by norm_num), rung_su2]

/-! ## 2. The held colour lifts the centre -/

theorem om_re : om.re = -1 / 2 := by
  have hs := om_sum
  have hst := om_star
  have e : om + star om = -1 := by rw [hst]; linear_combination hs
  have := congrArg Complex.re e
  simp at this
  linarith

theorem om_sq_re : (om ^ 2).re = -1 / 2 := by rw [← om_star]; simpa using om_re

theorem norm_om : ‖om‖ = 1 := by
  have h := congrArg norm om_cube
  rw [norm_pow, norm_one] at h
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) (by norm_num)).1 h

theorem om_pow_mod (k : ℕ) : om ^ k = om ^ (k % 3) := by
  conv_lhs => rw [← Nat.mod_add_div k 3, pow_add, pow_mul, om_cube, one_pow, mul_one]

/-- The held colour's overlap with the four links of the flux turned by the centre, `ω^{s_i} W_i`. -/
def overlap (s : Fin 4 → ℕ) (φ : Fin 3 → ℂ) : ℝ := ∑ i, (star φ ⬝ᵥ ((om ^ s i) • Wm i) *ᵥ φ).re

/-- `φ† C φ`. -/
def uC (φ : Fin 3 → ℂ) : ℂ := star φ ⬝ᵥ clock *ᵥ φ
/-- `φ† S φ`. -/
def vS (φ : Fin 3 → ℂ) : ℂ := star φ ⬝ᵥ shift *ᵥ φ

theorem dot_conjT (M : M3) (φ : Fin 3 → ℂ) : star φ ⬝ᵥ Mᴴ *ᵥ φ = star (star φ ⬝ᵥ M *ᵥ φ) := by
  simp only [dotProduct, mulVec, Fin.sum_univ_three, conjTranspose_apply, Pi.star_apply, star_add, star_mul', star_star]
  ring

theorem uC_eq' (φ : Fin 3 → ℂ) : uC φ = star (φ 0) * φ 0 + om * (star (φ 1) * φ 1) + om ^ 2 * (star (φ 2) * φ 2) := by
  have hm : HeckeGauge.centreSU3 = om := rfl
  simp [uC, dotProduct, mulVec, Fin.sum_univ_three, clock]
  try rw [hm]
  ring

theorem uC_eq (φ : Fin 3 → ℂ) : uC φ = (‖φ 0‖ ^ 2 : ℝ) + om * (‖φ 1‖ ^ 2 : ℝ) + om ^ 2 * (‖φ 2‖ ^ 2 : ℝ) := by
  have e : ∀ z : ℂ, star z * z = ((‖z‖ ^ 2 : ℝ) : ℂ) := fun z => by rw [Complex.star_def, Complex.conj_mul']; push_cast; rfl
  rw [uC_eq', e, e, e]

theorem vS_eq (φ : Fin 3 → ℂ) : vS φ = star (φ 0) * φ 2 + star (φ 1) * φ 0 + star (φ 2) * φ 1 := by
  simp [vS, dotProduct, mulVec, Fin.sum_univ_three, shift]

theorem re_mul_star (a z : ℂ) : (a * star z).re = (star a * z).re := by
  simp [Complex.mul_re]

/-- The overlap is the clock's and the shift's expectations, with the coefficients `ω^{s₀} + ω̄^{s₁}` and `ω^{s₂} + ω̄^{s₃}`. -/
theorem overlap_eq (s : Fin 4 → ℕ) (φ : Fin 3 → ℂ) :
    overlap s φ = ((om ^ s 0 + star (om ^ s 1)) * uC φ).re + ((om ^ s 2 + star (om ^ s 3)) * vS φ).re := by
  unfold overlap
  rw [Fin.sum_univ_four]
  simp only [smul_mulVec, dotProduct_smul, smul_eq_mul]
  rw [show Wm 0 = clock from rfl, show Wm 1 = clockᴴ from rfl, show Wm 2 = shift from rfl, show Wm 3 = shiftᴴ from rfl,
    dot_conjT, dot_conjT]
  simp only [add_mul, Complex.add_re]
  rw [re_mul_star (om ^ s 1), re_mul_star (om ^ s 3)]
  simp only [uC, vS]
  ring

/-- **`|φ†Cφ|² + |φ†Sφ|² ≤ |φ|⁴`.** -/
theorem clock_shift_bound (φ : Fin 3 → ℂ) : ‖uC φ‖ ^ 2 + ‖vS φ‖ ^ 2 ≤ (∑ k, ‖φ k‖ ^ 2) ^ 2 := by
  have hn : om.re * om.re + om.im * om.im = 1 := by
    rw [← Complex.normSq_apply, Complex.normSq_eq_norm_sq, norm_om]; norm_num
  have hi : om.im * om.im = 3 / 4 := by rw [om_re] at hn; linarith
  have h3 : (om ^ 2).im = -om.im := by rw [← om_star]; simp
  have hu : ‖uC φ‖ ^ 2 = (‖φ 0‖ ^ 2) ^ 2 + (‖φ 1‖ ^ 2) ^ 2 + (‖φ 2‖ ^ 2) ^ 2 - ‖φ 0‖ ^ 2 * ‖φ 1‖ ^ 2 - ‖φ 1‖ ^ 2 * ‖φ 2‖ ^ 2 -
      ‖φ 0‖ ^ 2 * ‖φ 2‖ ^ 2 := by
    rw [uC_eq, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, om_re, om_sq_re, h3,
      mul_zero, sub_zero, zero_add]
    linear_combination (‖φ 1‖ ^ 2 - ‖φ 2‖ ^ 2) ^ 2 * hi
  have hv : ‖vS φ‖ ≤ ‖φ 0‖ * ‖φ 2‖ + ‖φ 1‖ * ‖φ 0‖ + ‖φ 2‖ * ‖φ 1‖ := by
    rw [vS_eq]
    refine (norm_add₃_le).trans (le_of_eq ?_)
    simp only [norm_mul, norm_star]
  have hv2 : ‖vS φ‖ ^ 2 ≤ (‖φ 0‖ * ‖φ 2‖ + ‖φ 1‖ * ‖φ 0‖ + ‖φ 2‖ * ‖φ 1‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hv 2
  rw [Fin.sum_univ_three]
  have hx0 := norm_nonneg (φ 0)
  have hy0 := norm_nonneg (φ 1)
  have hz0 := norm_nonneg (φ 2)
  generalize ‖φ 0‖ = x at *
  generalize ‖φ 1‖ = y at *
  generalize ‖φ 2‖ = z at *
  nlinarith [sq_nonneg (x * y - y * z), sq_nonneg (y * z - z * x), sq_nonneg (z * x - x * y)]

/-- `‖ω^a + ω̄^b‖ = 2` when `a + b ≡ 0 (mod 3)`, and `1` otherwise. -/
theorem norm_coef (a b : ℕ) : ‖om ^ a + star (om ^ b)‖ = if (a + b) % 3 = 0 then 2 else 1 := by
  have hst : star (om ^ b) = om ^ (2 * b) := by rw [star_pow, om_star, ← pow_mul]
  have h3b : om ^ (3 * b) = 1 := by rw [pow_mul, om_cube, one_pow]
  have e : om ^ a + om ^ (2 * b) = om ^ (2 * b) * (1 + om ^ (a + b)) := by
    rw [mul_add, mul_one, ← pow_add, show 2 * b + (a + b) = a + 3 * b by ring, pow_add, h3b, mul_one, add_comm]
  rw [hst, e, norm_mul, norm_pow, norm_om, one_pow, one_mul, om_pow_mod (a + b)]
  have hs := om_sum
  have hlt : (a + b) % 3 < 3 := Nat.mod_lt _ (by norm_num)
  rcases (by omega : (a + b) % 3 = 0 ∨ (a + b) % 3 = 1 ∨ (a + b) % 3 = 2) with h | h | h <;> rw [h]
  · norm_num
  · rw [if_neg (by norm_num), pow_one, show 1 + om = -(om ^ 2) by linear_combination hs, norm_neg, norm_pow, norm_om, one_pow]
  · rw [if_neg (by norm_num), show 1 + om ^ 2 = -om by linear_combination hs, norm_neg, norm_om]

theorem norm_coef_le (a b : ℕ) : ‖om ^ a + star (om ^ b)‖ ≤ 2 := by
  rw [norm_coef]; split_ifs <;> norm_num

/-- **On every vacuum of the other two centre phases the held colour's overlap is at most `√5 |φ|²`.** -/
theorem overlap_other_phases (s : Fin 4 → ℕ) (hph : (s 0 + s 1) % 3 ≠ (s 2 + s 3) % 3) (φ : Fin 3 → ℂ) :
    overlap s φ ≤ √5 * ∑ k, ‖φ k‖ ^ 2 := by
  set A := om ^ s 0 + star (om ^ s 1) with hA
  set B := om ^ s 2 + star (om ^ s 3) with hB
  set P := ∑ k, ‖φ k‖ ^ 2 with hP
  have hP0 : 0 ≤ P := Finset.sum_nonneg fun _ _ => by positivity
  have hAB : ‖A‖ ^ 2 + ‖B‖ ^ 2 ≤ 5 := by
    have h1 := norm_coef (s 0) (s 1)
    have h2 := norm_coef (s 2) (s 3)
    rw [← hA] at h1; rw [← hB] at h2
    rw [h1, h2]
    split_ifs with ha hb hb <;> first | (exfalso; exact hph (ha.trans hb.symm)) | norm_num
  have hY : overlap s φ ≤ ‖A‖ * ‖uC φ‖ + ‖B‖ * ‖vS φ‖ := by
    rw [overlap_eq, ← hA, ← hB]
    have e1 := Complex.re_le_norm (A * uC φ)
    have e2 := Complex.re_le_norm (B * vS φ)
    rw [norm_mul] at e1 e2
    linarith
  have hY0 : 0 ≤ ‖A‖ * ‖uC φ‖ + ‖B‖ * ‖vS φ‖ := by positivity
  have hcs := clock_shift_bound φ
  rw [← hP] at hcs
  have hsq : (‖A‖ * ‖uC φ‖ + ‖B‖ * ‖vS φ‖) ^ 2 ≤ 5 * P ^ 2 := by
    nlinarith [sq_nonneg (‖A‖ * ‖vS φ‖ - ‖B‖ * ‖uC φ‖), norm_nonneg A, norm_nonneg B, norm_nonneg (uC φ), norm_nonneg (vS φ)]
  have h5 : ‖A‖ * ‖uC φ‖ + ‖B‖ * ‖vS φ‖ ≤ √(5 * P ^ 2) := (Real.le_sqrt hY0 (by positivity)).2 hsq
  rw [Real.sqrt_mul (by norm_num), Real.sqrt_sq hP0] at h5
  linarith

/-- The held colour on the flux itself: `(1, r, r)` with `r = (√3 − 1)/2`. -/
def heldTop : Fin 3 → ℂ := ![1, (((√3 - 1) / 2 : ℝ) : ℂ), (((√3 - 1) / 2 : ℝ) : ℂ)]

/-- **On the flux itself the held colour's overlap reaches `(1 + √3) |φ|²`.** -/
theorem overlap_flux : overlap (fun _ => 0) heldTop = (1 + √3) * ∑ k, ‖heldTop k‖ ^ 2 := by
  have h3 := sq3
  have hr0 : 0 ≤ (√3 - 1) / 2 := by
    have : (1 : ℝ) ≤ √3 := by rw [show (1 : ℝ) = √1 by simp]; exact Real.sqrt_le_sqrt (by norm_num)
    linarith
  have hn : ‖((((√3 - 1) / 2 : ℝ)) : ℂ)‖ = (√3 - 1) / 2 := by rw [Complex.norm_real, Real.norm_of_nonneg hr0]
  have h0 : heldTop 0 = 1 := rfl
  have h1 : heldTop 1 = (((√3 - 1) / 2 : ℝ) : ℂ) := rfl
  have h2 : heldTop 2 = (((√3 - 1) / 2 : ℝ) : ℂ) := rfl
  rw [overlap_eq, uC_eq, vS_eq, Fin.sum_univ_three, h0, h1, h2, hn, norm_one]
  simp only [pow_zero, star_one, one_mul, mul_one, Complex.star_def, Complex.conj_ofReal]
  simp only [Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im, Complex.one_re, Complex.one_im, Complex.ofReal_re,
    Complex.ofReal_im, om_re, om_sq_re, mul_zero, zero_mul, sub_zero, add_zero, zero_add]
  linear_combination (-(√3 - 1) / 2) * h3

/-- **The held colour lifts the centre at first order**: the phase of the flux reaches `1 + √3`, the other two at most `√5 < 1 + √3`. -/
theorem centre_lift : overlap (fun _ => 0) heldTop = (1 + √3) * ∑ k, ‖heldTop k‖ ^ 2 ∧
    (∀ s : Fin 4 → ℕ, (s 0 + s 1) % 3 ≠ (s 2 + s 3) % 3 → ∀ φ, overlap s φ ≤ √5 * ∑ k, ‖φ k‖ ^ 2) ∧ √5 < 1 + √3 := by
  refine ⟨overlap_flux, fun s hs φ => overlap_other_phases s hs φ, ?_⟩
  have h3 := sq3
  have h5 : √5 ^ 2 = 5 := sq_sqrt (by norm_num)
  have h30 : 0 ≤ √3 := Real.sqrt_nonneg 3
  have h50 : 0 ≤ √5 := Real.sqrt_nonneg 5
  nlinarith [sq_nonneg (√3 - 1)]

/-! ## 3. The end of the morph -/

/-- A link that fixes the held colour, the third: `diag(P, 1)`. -/
def emb (P : Matrix (Fin 2) (Fin 2) ℂ) : M3 := !![P 0 0, P 0 1, 0; P 1 0, P 1 1, 0; 0, 0, 1]

theorem emb_mul (P Q : Matrix (Fin 2) (Fin 2) ℂ) : emb P * emb Q = emb (P * Q) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [emb, Matrix.mul_apply, Fin.sum_univ_three, Fin.sum_univ_two]

theorem trace_emb (P : Matrix (Fin 2) (Fin 2) ℂ) : trace (emb P) = trace P + 1 := by
  simp [emb, Matrix.trace, Fin.sum_univ_three, Fin.sum_univ_two]

/-- The held colour costs nothing on such a link. -/
theorem held_emb (P : Matrix (Fin 2) (Fin 2) ℂ) : emb P 2 2 = 1 := by simp [emb]

theorem re_om_pow {k : ℕ} (hk : k % 3 ≠ 0) : (om ^ k).re = -1 / 2 := by
  rw [om_pow_mod k]
  have hlt : k % 3 < 3 := Nat.mod_lt _ (by norm_num)
  interval_cases h : k % 3
  · exact absurd rfl hk
  · rw [pow_one, om_re]
  · exact om_sq_re

/-- **At the end of the morph a face with flux is half an `SU(2)` face with the flux `−1`**: `5/2 + (2 + tr P)/2`. -/
theorem end_face_flux (P : Matrix (Fin 2) (Fin 2) ℂ) (hP : (trace P).im = 0) {k : ℕ} (hk : k % 3 ≠ 0) :
    3 - (trace (om ^ k • emb P)).re = 5 / 2 + (2 + (trace P).re) / 2 := by
  rw [trace_smul, trace_emb, smul_eq_mul, Complex.mul_re, re_om_pow hk, Complex.add_im, hP, Complex.one_im, add_zero, mul_zero,
    sub_zero, Complex.add_re, Complex.one_re]
  ring

/-- **A face without flux is an `SU(2)` face**: `2 − tr P`. -/
theorem end_face_plain (P : Matrix (Fin 2) (Fin 2) ℂ) : 3 - (trace (emb P)).re = 2 - (trace P).re := by
  rw [trace_emb, Complex.add_re, Complex.one_re]; ring

/-- The faces `(0,1)` and `(2,3)` carry no flux. -/
theorem zz_plain : zz 0 1 = 1 ∧ zz 2 3 = 1 := by
  constructor <;> simp [zz, W]

/-! ## 4. The held colour's own mode -/

/-- The held colour's hopping matrix on the links of the flux, `Σ_i W_i`. -/
def hopM : M3 := clock + clockᴴ + shift + shiftᴴ

theorem hopM_eq : hopM = !![2, 1, 1; 1, -1, 1; 1, 1, -1] := by
  have hs := om_sum
  have hst := om_star
  have h4 : om ^ 4 = om := by rw [show 4 = 3 + 1 by rfl, pow_add, om_cube, one_mul, pow_one]
  have h4' : (om ^ 2) ^ 2 = om := by rw [← pow_mul]; exact h4
  have hsC : 1 + HeckeGauge.centreSU3 + om ^ 2 = 0 := om_sum
  have hsC2 : 1 + om + HeckeGauge.centreSU3 ^ 2 = 0 := om_sum
  ext i j
  fin_cases i <;> fin_cases j <;> simp [hopM, clock, shift, Matrix.conjTranspose_apply, hst, star_pow] <;>
    first | linear_combination hsC | linear_combination hsC2 + h4' | linear_combination hs | linear_combination hs + h4' | norm_num

/-- `(1 + √3)` on `(1, r, r)`. -/
theorem hop_top : hopM *ᵥ heldTop = ((1 + √3 : ℝ) : ℂ) • heldTop := by
  have h3 := sq3
  rw [hopM_eq]
  ext k
  fin_cases k <;> simp [heldTop, mulVec, dotProduct, Fin.sum_univ_three] <;> ring_nf <;>
    (have h3c : ((√3 : ℝ) : ℂ) ^ 2 = 3 := by exact_mod_cast h3) <;> linear_combination (-1 / 2 : ℂ) * h3c

/-- The transverse direction `(0, 1, −1)`. -/
def heldMid : Fin 3 → ℂ := ![0, 1, -1]

/-- `−2` on `(0, 1, −1)`. -/
theorem hop_mid : hopM *ᵥ heldMid = (-2 : ℂ) • heldMid := by
  rw [hopM_eq]
  ext k
  fin_cases k <;> simp [heldMid, mulVec, dotProduct, Fin.sum_univ_three] <;> ring

/-- `(1 − √3)` on `(1, r', r')`, `r' = −(1 + √3)/2`. -/
def heldLow : Fin 3 → ℂ := ![1, ((-(1 + √3) / 2 : ℝ) : ℂ), ((-(1 + √3) / 2 : ℝ) : ℂ)]

theorem hop_low : hopM *ᵥ heldLow = ((1 - √3 : ℝ) : ℂ) • heldLow := by
  have h3 := sq3
  rw [hopM_eq]
  ext k
  fin_cases k <;> simp [heldLow, mulVec, dotProduct, Fin.sum_univ_three] <;> ring_nf <;>
    (have h3c : ((√3 : ℝ) : ℂ) ^ 2 = 3 := by exact_mod_cast h3) <;> linear_combination (-1 / 2 : ℂ) * h3c

/-- The hopping matrix has real entries: on real held colours it is this matrix. -/
def hopR : Matrix (Fin 3) (Fin 3) ℝ := !![2, 1, 1; 1, -1, 1; 1, 1, -1]

theorem hopM_real : hopM = hopR.map ((↑) : ℝ → ℂ) := by
  rw [hopM_eq]; ext i j; fin_cases i <;> fin_cases j <;> simp [hopR]

/-- The top and the transverse direction, as real vectors. -/
def topR : Fin 3 → ℝ := ![1, (√3 - 1) / 2, (√3 - 1) / 2]
def midR : Fin 3 → ℝ := ![0, 1, -1]

/-- **The cost of two layers on the plane of the top and the transverse direction.** With `|topR|² = 3 − √3`, `|midR|² = 2`. -/
theorem held_pair_raw (α β γ δ : ℝ) :
    (α • topR + β • midR) ⬝ᵥ hopR *ᵥ (γ • topR + δ • midR) = (1 + √3) * (3 - √3) * (α * γ) - 4 * (β * δ) := by
  have h3 := sq3
  simp [hopR, topR, midR, dotProduct, mulVec, Fin.sum_univ_three]
  linear_combination (α * γ) * h3

/-- The held colour turned by `a` from the top towards `(0, 1, −1)`, a unit vector. -/
def heldAt (a : ℝ) : Fin 3 → ℝ := (Real.cos a / √(3 - √3)) • topR + (Real.sin a / √2) • midR

/-- **The cost of two layers along the held colour's mode**: `4 − (1 + √3) cos a cos b + 2 sin a sin b`, exactly. -/
theorem held_pair (a b : ℝ) :
    4 - heldAt a ⬝ᵥ hopR *ᵥ heldAt b = 4 - (1 + √3) * (Real.cos a * Real.cos b) + 2 * (Real.sin a * Real.sin b) := by
  have h3 := sq3
  have hpos : 0 < 3 - √3 := by nlinarith [Real.sqrt_nonneg 3]
  have hq : √(3 - √3) ^ 2 = 3 - √3 := sq_sqrt hpos.le
  have hq0 : √(3 - √3) ≠ 0 := (Real.sqrt_pos.2 hpos).ne'
  have h2 : √2 ^ 2 = 2 := sq_sqrt (by norm_num)
  have h20 : √2 ≠ 0 := by positivity
  have hne : 3 - √3 ≠ 0 := hpos.ne'
  unfold heldAt
  rw [held_pair_raw]
  have e1 : Real.cos a / √(3 - √3) * (Real.cos b / √(3 - √3)) = Real.cos a * Real.cos b / (3 - √3) := by
    rw [div_mul_div_comm, ← pow_two, hq]
  have e2 : Real.sin a / √2 * (Real.sin b / √2) = Real.sin a * Real.sin b / 2 := by
    rw [div_mul_div_comm, ← pow_two, h2]
  rw [e1, e2]
  field_simp
  ring

/-- **The held colour's step**: the chain of the cost above has strength `4(√3 − 1)`, and its step has `f + 1/f = 1 + √3`. -/
theorem held_step : stepOf (4 * (√3 - 1)) + 1 / stepOf (4 * (√3 - 1)) = 1 + √3 ∧ 0 < 4 * (√3 - 1) ∧ 4 * (√3 - 1) < 4 := by
  have h3 := sq3
  have h1 : 1 < √3 := by
    rw [show (1 : ℝ) = √1 by simp]; exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have h2 : √3 < 2 := by
    rw [show (2 : ℝ) = √4 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]; exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hs0 : 0 < 4 * (√3 - 1) := by linarith
  have hs4 : 4 * (√3 - 1) < 4 := by linarith
  refine ⟨?_, hs0, hs4⟩
  rw [stepOf_add_inv hs0 hs4]
  have hne : √3 - 1 ≠ 0 := by linarith
  rw [div_eq_iff (by positivity)]
  nlinarith [h3]

end RH.CrystalMorph
