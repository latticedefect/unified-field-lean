import Vendor.Nov01.Scattering
import Vendor.Whole.Dec22.YangMillsTheta.AreaTransform

/-!
# The Yang–Mills torus's area transform and the modular surface's scattering matrix

* `gamma_zeta_eq_pi_completed`: for `Re s > ½`, `Γ(s) ζ(2s) = π^s Λ(2s)`. The left side is the area transform of the
  continuum SU(2) torus (`mellin_ymTorus`); `Λ(2s)` is the denominator of the scattering matrix
  `φ(s) = Λ(2s − 1)/Λ(2s)` of `SL₂(ℤ)\ℍ` (`RH.Paths.Scattering.phi`).
* `ymRenorm_zero_iff_resonance`: in the strip `0 < Re s < ½` the area transform of the renormalised torus vanishes at `s`
  exactly when `s` is a pole of `φ`, a resonance of the modular surface.

Why it is here: it joins `RH.YangMillsTheta.riemannHypothesis_iff_ymTorus` to `RH.Paths.Scattering.rh_iff_resonances_quarter`.
The two doors read the same zero set, `ζ(2s) = 0` in the strip, once as the gauge theory's area transform and once as
the scattering resonances of the surface whose half is Hartnoll–Yang's billiard table (`RH.BilliardBound.table`).
-/

set_option autoImplicit false

namespace RH.YangMillsTheta

/-- **`Γ(s) ζ(2s) = π^s Λ(2s)`** for `Re s > ½`: the area transform of the Yang–Mills torus is `π^s` times the denominator
of the modular surface's scattering matrix. -/
theorem gamma_zeta_eq_pi_completed {s : ℂ} (h0 : 1 / 2 < s.re) :
    Complex.Gamma s * riemannZeta (2 * s) = (Real.pi : ℂ) ^ s * completedRiemannZeta (2 * s) := by
  have hs0 : s ≠ 0 := fun h => by rw [h] at h0; simp at h0; linarith
  have hG : Complex.Gamma s ≠ 0 := Complex.Gamma_ne_zero_of_re_pos (by linarith)
  have hpi : (Real.pi : ℂ) ^ (-s) * (Real.pi : ℂ) ^ s = 1 := by
    rw [← Complex.cpow_add _ _ (Complex.ofReal_ne_zero.2 Real.pi_ne_zero)]; simp
  have hpi0 : (Real.pi : ℂ) ^ (-s) ≠ 0 := by
    intro h; rw [h, zero_mul] at hpi; exact zero_ne_one hpi
  rw [riemannZeta_def_of_ne_zero (mul_ne_zero two_ne_zero hs0), Complex.Gammaℝ_def,
    show -(2 * s) / 2 = -s by ring, show 2 * s / 2 = s by ring]
  field_simp
  linear_combination (-completedRiemannZeta (2 * s)) * hpi

/-- **The torus's zeros are the surface's resonances**: for `0 < Re s < ½`, the area transform of the renormalised continuum
SU(2) torus vanishes at `s` iff `s` is a pole of the scattering matrix `φ(s) = Λ(2s − 1)/Λ(2s)`. -/
theorem ymRenorm_zero_iff_resonance {s : ℂ} (h0 : 0 < s.re) (h1 : s.re < 1 / 2) :
    mellin (fun t => (ymRenorm t : ℂ)) s = 0 ↔ RH.Paths.Scattering.IsPole RH.Paths.Scattering.phi s := by
  rw [mellin_ymRenorm h0 h1, RH.Paths.Scattering.isPole_phi_iff_vendored h0 h1, mul_eq_zero,
    or_iff_right (Complex.Gamma_ne_zero_of_re_pos h0)]

end RH.YangMillsTheta
