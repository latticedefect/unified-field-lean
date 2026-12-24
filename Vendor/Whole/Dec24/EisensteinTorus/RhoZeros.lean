import Vendor.Whole.Dec24.EisensteinTorus.TorusEisenstein
import Vendor.Whole.Dec24.FieldLines.EisensteinGoldenLines

/-!
# The zeros of the Eisenstein series at `ρ` are on `Re s = ½`

* `eisStar_rho_ne_zero`: `E*(ρ, s) ≠ 0` for `Re s > ½`, `s ≠ 1`, from `L(η₀) ≠ 0` there
  (`RH.FieldLines.Eisenstein.leta0_ne_zero`, the GRH root at modulus 3).
* `eisStar_rho_ne_zero_openai`: the same from OpenAI's ERH at `ℚ(ζ₃)` (`RH.FieldLines.Eisenstein.leta0_ne_zero_openai`).
* `eisStar_rho_zero_re`: every zero of `E*(ρ, ·)` off `s = 0, 1` has `Re s = ½`, with the functional equation
  `RH.Paths.Scattering.eisStar_one_sub`.

On the proof path: `E*(ρ, s)` is the SU(3) torus's transform plus its edge (`su3Torus_eq_eisStar`), and these are the zeros
of its continuation; they are the zeros of `L(η₀)` right of `½` (`eisStar_rho_ne_zero_iff`).
-/

set_option autoImplicit false

noncomputable section

namespace RH.EisensteinTorus

open RH.Paths.Scattering

/-- **`E*(ρ, s)` has no zero right of `½`**: `E*(ρ, s) ≠ 0` for `Re s > ½`, `s ≠ 1`, from the GRH root at modulus 3. -/
theorem eisStar_rho_ne_zero (s : ℂ) (hs : 1 / 2 < s.re) (h1 : s ≠ 1) : eisStar rho s ≠ 0 :=
  eisStar_rho_ne_zero_iff.2 RH.FieldLines.Eisenstein.leta0_ne_zero s hs h1

/-- `E*(ρ, s) ≠ 0` for `Re s > ½`, `s ≠ 1`, from OpenAI's ERH at `ℚ(ζ₃)`. -/
theorem eisStar_rho_ne_zero_openai (s : ℂ) (hs : 1 / 2 < s.re) (h1 : s ≠ 1) : eisStar rho s ≠ 0 :=
  eisStar_rho_ne_zero_iff.2 RH.FieldLines.Eisenstein.leta0_ne_zero_openai s hs h1

/-- **The zeros of `E*(ρ, ·)` are on the critical line**: if `E*(ρ, s) = 0` with `s ≠ 0, 1`, then `Re s = ½`. -/
theorem eisStar_rho_zero_re {s : ℂ} (h0 : s ≠ 0) (h1 : s ≠ 1) (hz : eisStar rho s = 0) : s.re = 1 / 2 := by
  rcases lt_trichotomy s.re (1 / 2) with h | h | h
  · have hre : 1 / 2 < (1 - s).re := by
      simp only [Complex.sub_re, Complex.one_re]
      linarith
    have hne : 1 - s ≠ 1 := fun e => h0 (by linear_combination -e)
    exact absurd (by rw [eisStar_one_sub]; exact hz) (eisStar_rho_ne_zero (1 - s) hre hne)
  · exact h
  · exact absurd hz (eisStar_rho_ne_zero s h h1)

end RH.EisensteinTorus
