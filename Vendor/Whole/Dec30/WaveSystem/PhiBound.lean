import Vendor.Whole.Dec30.WaveSystem.TrackC2.Realisation

/-!
# Maass–Selberg bounds the scattering function: `|φ(σ + it)| ≤ 1 + (2σ − 1)/|t|`

Layer 2c of the wave system (`dag/plans/2026-12-30_wave_system.md`), its first input.

**Tree hits used by name.**
* `RH.WaveSystem.TrackC2.maassSelbergRealisation` (`TrackC2/Realisation.lean`): `MaassSelbergRealisation T` for `T ≥ 1`, by
  the truncated Eisenstein series.
* `RH.EisensteinRung.msKernel_self_re_nonneg_vendored`, `msKernel_diag_vendored` (`Vendor/Nov07/EisensteinRung.lean`): the
  diagonal `msKernel T s s` has nonnegative real part (it is `‖Λ^T E(·, s)‖²`), and its coordinate form
  `(T^{2σ−1} − |φ|² T^{1−2σ})/(2σ − 1) + (φ̄ T^{2it} − φ T^{−2it})/(2it)`.
* `RH.Paths.Scattering.phi_conj_vendored` (`Vendor/Nov01/Scattering.lean`): `φ(s̄) = conj φ(s)`.
* `RH.WaveSystem.TrackC2.phi_eq` (`TrackC2/MSKernel.lean`): the two names of `φ` agree by `rfl`.

**Here.** At height `T = 1` the truncated energy is `(1 − |φ|²)/(2σ − 1) − Im φ / t ≥ 0`, so `|φ|² ≤ 1 + (2σ − 1)|φ|/|t|`:
* **`norm_phi_le`**: `‖φ(s)‖ ≤ 1 + (2 Re s − 1)/|Im s|` for every `s` with `Re s > ½`, `Im s ≠ 0`;
* **`norm_phi_le_two_mul`**: hence `‖φ(s)‖ ≤ 2σ₀` on `½ < Re s ≤ σ₀`, `|Im s| ≥ 1`.

**What it teaches.** The scattering coefficient of the space of lattices is held near the unit circle by positivity of the
truncated energy alone: off the line its size exceeds `1` by at most `(2σ − 1)/|t|`, and as `σ → ½` the bound becomes the
unitarity `|φ(½ + it)| = 1`. No estimate of `1/ζ` on `Re s = 1` is used. This is the bound that lets the contour of the
pseudo-Eisenstein inner product move from `Re s > 1` to the critical line (layer 2c).

**What is not here.** Bounds for `|Im s| < 1` (there `φ` is continuous off its pole at `s = 1`, which suffices on compacts).
-/

set_option autoImplicit false

noncomputable section

namespace RH.WaveSystem

open Complex
open scoped ComplexConjugate

/-- `x² ≤ 1 + a x` with `x, a ≥ 0` gives `x ≤ 1 + a`. -/
theorem le_one_add_of_sq_le {x a : ℝ} (hx : 0 ≤ x) (ha : 0 ≤ a) (h : x ^ 2 ≤ 1 + a * x) : x ≤ 1 + a := by
  nlinarith

/-- `(conj p − p)/(2 r i) = −Im p / r`. -/
theorem conj_sub_div {p : ℂ} {r : ℝ} (hr : r ≠ 0) : (conj p - p) / (2 * r * I) = ((-(p.im / r) : ℝ) : ℂ) := by
  have hr' : (r : ℂ) ≠ 0 := ofReal_ne_zero.mpr hr
  have h2 : (2 * r * I : ℂ) ≠ 0 := mul_ne_zero (mul_ne_zero two_ne_zero hr') I_ne_zero
  rw [div_eq_iff h2]
  apply Complex.ext <;> simp
  field_simp
  ring

/-- **The bound in the upper half of the region**, from Maass–Selberg at height `1`. -/
theorem norm_phi_le_of_im_pos {s : ℂ} (hs : 1 / 2 < s.re) (hs' : 0 < s.im) :
    ‖RH.Paths.Scattering.phi s‖ ≤ 1 + (2 * s.re - 1) / s.im := by
  have hMS := RH.EisensteinRung.msKernel_self_re_nonneg_vendored
    (RH.WaveSystem.TrackC2.maassSelbergRealisation 1 le_rfl) hs hs'
  have hdiag := RH.EisensteinRung.msKernel_diag_vendored 1 s.re s.im one_pos
  rw [Complex.re_add_im s] at hdiag
  rw [hdiag] at hMS
  set p := RH.TriangleGeometric.Scattering.phi s with hp
  have hpe : p = RH.Paths.Scattering.phi s := RH.WaveSystem.TrackC2.phi_eq s
  simp only [Real.one_rpow, ofReal_one, one_cpow, mul_one] at hMS
  rw [conj_sub_div hs'.ne', add_re, ofReal_re, ofReal_re] at hMS
  have h2σ : 0 < 2 * s.re - 1 := by linarith
  have hnorm : Complex.normSq p = ‖p‖ ^ 2 := Complex.normSq_eq_norm_sq p
  have him : -‖p‖ ≤ p.im := by
    have := Complex.abs_im_le_norm p
    linarith [neg_abs_le p.im]
  -- `(1 − ‖p‖²)/(2σ − 1) − Im p / t ≥ 0`
  have hkey : ‖p‖ ^ 2 ≤ 1 + (2 * s.re - 1) / s.im * ‖p‖ := by
    rw [hnorm] at hMS
    have h1 : (1 - ‖p‖ ^ 2) / (2 * s.re - 1) ≥ p.im / s.im := by linarith
    rw [ge_iff_le, le_div_iff₀ h2σ] at h1
    have h3 : p.im / s.im * (2 * s.re - 1) ≥ -‖p‖ / s.im * (2 * s.re - 1) := by
      apply mul_le_mul_of_nonneg_right _ h2σ.le
      exact div_le_div_of_nonneg_right him hs'.le
    have h4 : -‖p‖ / s.im * (2 * s.re - 1) = -((2 * s.re - 1) / s.im * ‖p‖) := by ring
    linarith
  rw [← hpe]
  exact le_one_add_of_sq_le (norm_nonneg _) (div_nonneg h2σ.le hs'.le) hkey

/-- **Maass–Selberg bounds the scattering function**: `‖φ(s)‖ ≤ 1 + (2 Re s − 1)/|Im s|` for `Re s > ½`, `Im s ≠ 0`. -/
theorem norm_phi_le {s : ℂ} (hs : 1 / 2 < s.re) (ht : s.im ≠ 0) :
    ‖RH.Paths.Scattering.phi s‖ ≤ 1 + (2 * s.re - 1) / |s.im| := by
  rcases lt_or_gt_of_ne ht with hneg | hpos
  · have hc := norm_phi_le_of_im_pos (s := conj s) (by simpa using hs) (by simpa using hneg)
    rw [RH.Paths.Scattering.phi_conj_vendored, norm_conj] at hc
    simpa [abs_of_neg hneg] using hc
  · simpa [abs_of_pos hpos] using norm_phi_le_of_im_pos hs hpos

/-- **Uniformly in strips**: `‖φ(s)‖ ≤ 2σ₀` on `½ < Re s ≤ σ₀`, `|Im s| ≥ 1`. -/
theorem norm_phi_le_two_mul {σ₀ : ℝ} {s : ℂ} (hs : 1 / 2 < s.re) (hs0 : s.re ≤ σ₀) (ht : 1 ≤ |s.im|) :
    ‖RH.Paths.Scattering.phi s‖ ≤ 2 * σ₀ := by
  have hne : s.im ≠ 0 := fun h => by rw [h, abs_zero] at ht; linarith
  refine (norm_phi_le hs hne).trans ?_
  have h2σ : 0 ≤ 2 * s.re - 1 := by linarith
  have : (2 * s.re - 1) / |s.im| ≤ 2 * s.re - 1 := div_le_self h2σ ht
  linarith

end RH.WaveSystem
