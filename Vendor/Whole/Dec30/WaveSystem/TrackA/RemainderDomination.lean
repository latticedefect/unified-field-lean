import Vendor.Whole.Dec30.WaveSystem.TrackA.ThetaSplit

/-!
# Track A, 2: the remainder theta is dominated by the remainder at a lower height, with an exponential gain

**Tree hits used by name.** `RH.Paths.Scattering.latExp`, `norm_cexp_latExp` (the size of a mode is
`e^{−π t y m²} e^{−π (y/t) k²}`, whatever `x`), `summable_gauss` (`EisensteinTheta.lean`); `rTheta_eq`, `rSeries`, `pt`
(`TrackA/ThetaSplit.lean`).

**Here.** The off-axis modes `m k ≠ 0` of the Poisson-summed lattice theta have size
`e^{−π y (t m² + k²/t)}`, and `t m² + k²/t ≥ 2` when `m, k ≠ 0`. So raising the height from `y₁` to `y` multiplies every
mode by at most `e^{−2π (y − y₁)}`:
* `rTermR y t p`: the size of the mode `p = (m, k)` (zero on the axes); `rSeries_pt_zero`: at `x = 0` the series is this real
  sum; `norm_rSeries_le`: in general it is at most this sum.
* `rTermR_le`: `rTermR y t p ≤ e^{−2π(y − y₁)} rTermR y₁ t p` for `0 < y₁ ≤ y`.
* **`norm_rTheta_le_of_le`**: `‖rTheta z t‖ ≤ √(y/y₁) e^{−2π(y − y₁)} ‖rTheta (y₁ i) t‖` for `y₁ ≤ y = Im z`.
* `norm_rTheta_le`: `‖rTheta z t‖ ≤ ‖rTheta (iy) t‖`, uniformly in `x` (the case `y₁ = y`);
  `norm_rTheta_le_cusp`: `‖rTheta z t‖ ≤ √y e^{−2π(y − 1)} ‖rTheta i t‖` for `y ≥ 1` (the case `y₁ = 1`).

**What it teaches.** The `x`-dependence of the lattice theta lives only in the off-axis modes, and those are exactly the modes
that die exponentially in the cusp: the constant term is all that survives high up.

**What is not here.** The average of the remainder over `x` (`RemainderModes`), its Mellin transform (`ThetaPairs`).
-/

set_option autoImplicit false

noncomputable section

namespace RH.WaveSystem.TrackA

open Complex Real Filter Topology MeasureTheory Set RH.Paths.Scattering
open UpperHalfPlane hiding I

/-- The size of the off-axis mode `p = (m, k)` at height `y`: `e^{−π t y m²} e^{−π (y/t) k²}`, zero on the axes. -/
def rTermR (y t : ℝ) (p : ℤ × ℤ) : ℝ :=
  if p.1 * p.2 = 0 then 0 else rexp (-π * (t * y) * (p.1 : ℝ) ^ 2) * rexp (-π * (y / t) * (p.2 : ℝ) ^ 2)

theorem rTermR_nonneg (y t : ℝ) (p : ℤ × ℤ) : 0 ≤ rTermR y t p := by
  unfold rTermR
  split_ifs
  · exact le_rfl
  · positivity

theorem summable_rTermR {y t : ℝ} (hy : 0 < y) (ht : 0 < t) : Summable (rTermR y t) := by
  refine Summable.of_nonneg_of_le (rTermR_nonneg y t) (fun p => ?_)
    ((summable_gauss (mul_pos ht hy)).mul_of_nonneg (summable_gauss (div_pos hy ht))
      (fun _ => (Real.exp_pos _).le) (fun _ => (Real.exp_pos _).le))
  unfold rTermR
  split_ifs
  · positivity
  · exact le_rfl

theorem norm_rTerm_le (z : ℍ) (t : ℝ) (p : ℤ × ℤ) :
    ‖(if p.1 * p.2 = 0 then (0 : ℂ) else cexp (latExp z t p.1 p.2))‖ ≤ rTermR z.im t p := by
  unfold rTermR
  split_ifs
  · simp
  · rw [norm_cexp_latExp]

theorem norm_rSeries_le (z : ℍ) {t : ℝ} (ht : 0 < t) : ‖rSeries z t‖ ≤ ∑' p : ℤ × ℤ, rTermR z.im t p := by
  have hb := summable_rTermR z.im_pos ht
  unfold rSeries
  exact (norm_tsum_le_tsum_norm (Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (norm_rTerm_le z t) hb)).trans
    (Summable.tsum_le_tsum (norm_rTerm_le z t)
      (Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (norm_rTerm_le z t) hb) hb)

/-- At `x = 0` the modes are real and positive. -/
theorem cexp_latExp_pt_zero {y : ℝ} (hy : 0 < y) (t : ℝ) (m k : ℤ) :
    cexp (latExp (pt hy 0) t m k) =
      ((rexp (-π * (t * y) * (m : ℝ) ^ 2) * rexp (-π * (y / t) * (k : ℝ) ^ 2) : ℝ) : ℂ) := by
  unfold latExp
  simp only [pt_re, pt_im, zero_mul, Complex.ofReal_zero, mul_zero, add_zero]
  rw [← Complex.ofReal_exp, ← Real.exp_add]
  congr 2
  ring

theorem rSeries_pt_zero {y : ℝ} (hy : 0 < y) (t : ℝ) :
    rSeries (pt hy 0) t = ((∑' p : ℤ × ℤ, rTermR y t p : ℝ) : ℂ) := by
  unfold rSeries
  rw [Complex.ofReal_tsum]
  refine tsum_congr fun p => ?_
  unfold rTermR
  split_ifs
  · simp
  · rw [cexp_latExp_pt_zero]

theorem norm_rTheta_pt_zero {y : ℝ} (hy : 0 < y) {t : ℝ} (ht : 0 < t) :
    ‖rTheta (pt hy 0) t‖ = (Real.sqrt (t / y))⁻¹ * ∑' p : ℤ × ℤ, rTermR y t p := by
  rw [rTheta_eq _ ht, rSeries_pt_zero, pt_im, ← Complex.ofReal_mul, Complex.norm_real,
    Real.norm_of_nonneg (mul_nonneg (inv_nonneg.2 (Real.sqrt_nonneg _)) (tsum_nonneg (rTermR_nonneg y t)))]

/-- `t m² + k²/t ≥ 2` for nonzero integers `m, k` and `t > 0`. -/
theorem two_le_mode {t : ℝ} (ht : 0 < t) {m k : ℤ} (hm : m ≠ 0) (hk : k ≠ 0) :
    2 ≤ t * (m : ℝ) ^ 2 + (k : ℝ) ^ 2 / t := by
  have hm1 : (1 : ℝ) ≤ (m : ℝ) ^ 2 := by
    have h := Int.one_le_abs hm
    have h' : (1 : ℝ) ≤ |(m : ℝ)| := by exact_mod_cast h
    nlinarith [sq_abs (m : ℝ)]
  have hk1 : (1 : ℝ) ≤ (k : ℝ) ^ 2 := by
    have h := Int.one_le_abs hk
    have h' : (1 : ℝ) ≤ |(k : ℝ)| := by exact_mod_cast h
    nlinarith [sq_abs (k : ℝ)]
  rw [show t * (m : ℝ) ^ 2 + (k : ℝ) ^ 2 / t = (t ^ 2 * (m : ℝ) ^ 2 + (k : ℝ) ^ 2) / t by field_simp, le_div_iff₀ ht]
  nlinarith [sq_nonneg (t - 1), mul_le_mul_of_nonneg_left hm1 (sq_nonneg t)]

/-- **Raising the height gains `e^{−2π(y − y₁)}` on every off-axis mode.** -/
theorem rTermR_le {y₁ y t : ℝ} (hle : y₁ ≤ y) (ht : 0 < t) (p : ℤ × ℤ) :
    rTermR y t p ≤ rexp (-(2 * π) * (y - y₁)) * rTermR y₁ t p := by
  unfold rTermR
  split_ifs with h
  · simp
  · have hm : p.1 ≠ 0 := fun h0 => h (by rw [h0, zero_mul])
    have hk : p.2 ≠ 0 := fun h0 => h (by rw [h0, mul_zero])
    have h2 := two_le_mode ht hm hk
    rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
    apply Real.exp_le_exp.2
    have hA : (p.2 : ℝ) ^ 2 / t * y = y / t * (p.2 : ℝ) ^ 2 := by ring
    have hA1 : (p.2 : ℝ) ^ 2 / t * y₁ = y₁ / t * (p.2 : ℝ) ^ 2 := by ring
    have key : 0 ≤ π * (y - y₁) * (t * (p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2 / t - 2) :=
      mul_nonneg (mul_nonneg Real.pi_pos.le (by linarith)) (by linarith)
    have e : -(2 * π) * (y - y₁) + (-π * (t * y₁) * (p.1 : ℝ) ^ 2 + -π * (y₁ / t) * (p.2 : ℝ) ^ 2) -
        (-π * (t * y) * (p.1 : ℝ) ^ 2 + -π * (y / t) * (p.2 : ℝ) ^ 2) =
        π * (y - y₁) * (t * (p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2 / t - 2) := by
      field_simp
      ring
    linarith

/-- `√(t/y)⁻¹ = √(y/y₁) √(t/y₁)⁻¹`. -/
theorem inv_sqrt_div_eq {y₁ y t : ℝ} (hy₁ : 0 < y₁) (hy : 0 < y) (ht : 0 < t) :
    (Real.sqrt (t / y))⁻¹ = Real.sqrt (y / y₁) * (Real.sqrt (t / y₁))⁻¹ := by
  rw [← Real.sqrt_inv, ← Real.sqrt_inv, ← Real.sqrt_mul (div_nonneg hy.le hy₁.le)]
  congr 1
  field_simp

/-- **Domination with gain**: for `0 < y₁ ≤ y = Im z`, `‖rTheta z t‖ ≤ √(y/y₁) e^{−2π(y − y₁)} ‖rTheta (y₁ i) t‖`. -/
theorem norm_rTheta_le_of_le (z : ℍ) {y₁ : ℝ} (hy₁ : 0 < y₁) (hle : y₁ ≤ z.im) {t : ℝ} (ht : 0 < t) :
    ‖rTheta z t‖ ≤ Real.sqrt (z.im / y₁) * rexp (-(2 * π) * (z.im - y₁)) * ‖rTheta (pt hy₁ 0) t‖ := by
  have hy := z.im_pos
  rw [norm_rTheta_pt_zero hy₁ ht, rTheta_eq z ht, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (inv_nonneg.2 (Real.sqrt_nonneg _))]
  have hs1 : ∑' p : ℤ × ℤ, rTermR z.im t p ≤ rexp (-(2 * π) * (z.im - y₁)) * ∑' p : ℤ × ℤ, rTermR y₁ t p := by
    rw [← tsum_mul_left]
    exact Summable.tsum_le_tsum (rTermR_le hle ht) (summable_rTermR hy ht) ((summable_rTermR hy₁ ht).mul_left _)
  calc (Real.sqrt (t / z.im))⁻¹ * ‖rSeries z t‖
      ≤ (Real.sqrt (t / z.im))⁻¹ * ∑' p : ℤ × ℤ, rTermR z.im t p :=
        mul_le_mul_of_nonneg_left (norm_rSeries_le z ht) (inv_nonneg.2 (Real.sqrt_nonneg _))
    _ ≤ (Real.sqrt (t / z.im))⁻¹ * (rexp (-(2 * π) * (z.im - y₁)) * ∑' p : ℤ × ℤ, rTermR y₁ t p) :=
        mul_le_mul_of_nonneg_left hs1 (inv_nonneg.2 (Real.sqrt_nonneg _))
    _ = _ := by
        rw [inv_sqrt_div_eq hy₁ hy ht]
        ring

/-- **Uniform in `x`**: `‖rTheta z t‖ ≤ ‖rTheta (iy) t‖`. -/
theorem norm_rTheta_le (z : ℍ) {t : ℝ} (ht : 0 < t) : ‖rTheta z t‖ ≤ ‖rTheta (pt z.im_pos 0) t‖ := by
  have h := norm_rTheta_le_of_le z z.im_pos le_rfl ht
  rwa [div_self z.im_pos.ne', Real.sqrt_one, sub_self, mul_zero, Real.exp_zero, one_mul, one_mul] at h

/-- **In the cusp**: `‖rTheta z t‖ ≤ √y e^{−2π(y − 1)} ‖rTheta i t‖` for `y = Im z ≥ 1`. -/
theorem norm_rTheta_le_cusp (z : ℍ) (h1 : 1 ≤ z.im) {t : ℝ} (ht : 0 < t) :
    ‖rTheta z t‖ ≤ Real.sqrt z.im * rexp (-(2 * π) * (z.im - 1)) * ‖rTheta (pt one_pos 0) t‖ := by
  have h := norm_rTheta_le_of_le z one_pos h1 ht
  rwa [div_one] at h

end RH.WaveSystem.TrackA
