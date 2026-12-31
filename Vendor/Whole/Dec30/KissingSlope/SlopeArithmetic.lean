import Vendor.Whole.Dec30.KissingSlope.E8Slope
import Vendor.Whole.Nov22.HeckeTouch.LatticeStates
import Vendor.Whole.Dec14.ZetaLadder.ZetaLadder

/-!
# The slope of the magic function is zeta arithmetic

Tom, 2026-12-30: "so what is the surprising unlock, you should be able to connect everything", then "what about the flux
and other stuff we've have". The kissing law (`kissing_law_profile`) turns the first nonzero coefficient of a theta series
into the slope of the magic function at its first zero; the tree's `RH.ZetaLadder` already writes those coefficients as
values of `ζ` at negative odd integers. This file joins the two.

* **`e8_slope_zeta`**: on `E₈` the slope in `u = ‖x‖²` is `g_u′(2) = −ζ(−3)` (`gRadial_slope` with
  `RH.ZetaLadder.riemannZeta_neg_odd_values`). **`e8_kissing_zeta`**: the 240 contacts number `2/ζ(−3)`, the `q¹`
  coefficient of `E₄` (`RH.ZetaLadder.two_forty`).
* **`leech_kissing_zeta`**: Leech's kissing number is `r_Λ(2) = (2/ζ(−11)) · (σ₁₁(2) − τ(2))`, structurally: the theta
  series of the port's Leech lattice is `Θ_Λ` (`RH.PlaneJoins.lattice_count` with `rR_leech_one`), whose coefficients are
  `(65520/691)(σ₁₁(n) − τ(n))` (`RH.LeechLock.leech_coeff`), and `65520/691 = 2/ζ(−11)` (`RH.ZetaLadder.leech_two_ladder`,
  which also has the gap `1 + 2¹¹ − τ(2) = 3 · 691`). **`leech_slope_zeta`**: `f′(2) = −12 / ((2/ζ(−11))(σ₁₁(2) − τ(2)))`
  (`leech_euler`); **`leech_slope_zeta_u`**: `f′(2)/4 = −ζ(−11)/1382 = −1/65520`, a unit fraction because the gap is
  `3 · 691` (Ramanujan's congruence `τ(n) ≡ σ₁₁(n) mod 691` at `n = 2`). In `u = ‖x‖²` the quotient `f′(2)/4` is the slope
  at `u = 4` by the chain rule, which is not stated here.
* **`rungTemp_twentyfour_sigma`**: `32 · rungTemp 24 = σ₁₁(2)`, a match of two numbers (both `2049`). `rungTemp D` is the
  tree's rung temperature `2^{D/4} + 2^{1−D/4}` (`RH.HorizonWindow`), which `RH.LatticeStates.state_temperature` reads as
  the temperature of the rung-24 hole; that `σ₁₁(2)` is the `T₂` eigenvalue of the Eisenstein vector, and `τ(2)` that of
  `Δ` (`RH.HeckeTau.hecke_eigen`), are the classical readings behind the match.

`τ(2) = −24` is also read off the magic function (`RH.KissingSlope.tau_two_from_magic`).
-/

set_option autoImplicit false

noncomputable section

namespace RH.KissingSlope

open SPPort.MagicFunction.g.CohnElkies

local notation "ℝ⁸" => EuclideanSpace ℝ (Fin 8)

/-- **The E₈ slope is `−ζ(−3)`**: `g_u′(2) = −ζ(−3)` in the variable `u = ‖x‖²` (`gRadial_slope`, the kissing law on
`E₈`, with `ζ(−3) = 1/120` from `RH.ZetaLadder.riemannZeta_neg_odd_values`). -/
theorem e8_slope_zeta : deriv gRadial 2 = -riemannZeta (-3) := by
  rw [gRadial_slope, RH.ZetaLadder.riemannZeta_neg_odd_values.2.1]
  norm_num

/-- **The E₈ kissing number is `2/ζ(−3)`**, the `q¹` coefficient of `E₄` (`RH.ZetaLadder.two_forty`). -/
theorem e8_kissing_zeta : ({v : ℝ⁸ | v ∈ SPPort.E8Lattice ∧ ‖v‖ = Real.sqrt 2}.ncard : ℂ) = 2 / riemannZeta (-3) := by
  rw [RH.PackingJoins.e8Lattice_norm_sqrt_two_ncard, ← RH.ZetaLadder.two_forty.2.1, RH.ZetaLadder.two_forty.1]
  norm_num

/-- `σ₁₁(2) = 1 + 2¹¹ = 2049`. -/
theorem sigma_eleven_two : (ArithmeticFunction.sigma 11 2 : ℂ) = 1 + 2 ^ 11 := by
  rw [ArithmeticFunction.sigma_apply, Nat.Prime.divisors Nat.prime_two, Finset.sum_pair (by norm_num)]
  norm_num

/-- **Leech's kissing number in zeta form**: `r_Λ(2) = (2/ζ(−11)) · (σ₁₁(2) − τ(2))`, from the theta series of the port's
Leech lattice (`RH.PlaneJoins.lattice_count`, `rR_leech_one`, `RH.LeechLock.leech_coeff`) and `65520/691 = 2/ζ(−11)`
(`RH.ZetaLadder.leech_two_ladder`). -/
theorem leech_kissing_zeta :
    (RH.PlaneJoins.rR SPPort.SpherePacking.Dim24.LeechLattice 2 : ℂ) =
      2 / riemannZeta (-11) * ((ArithmeticFunction.sigma 11 2 : ℂ) - RH.LeechLock.tau 2) := by
  have h := RH.PlaneJoins.lattice_count (L := SPPort.SpherePacking.Dim24.LeechLattice)
    SPPort.SpherePacking.Dim24.leech_evenNormSq SPPort.SpherePacking.Dim24.leech_unimodular 2
  rw [RH.PlaneJoins.rR_leech_one, RH.LeechLock.leech_coeff (by norm_num)] at h
  rw [h, RH.ZetaLadder.leech_two_ladder.2.2.1]
  push_cast
  ring

/-- **The Leech slope in zeta form**: `f′(2) = −12 / ((2/ζ(−11)) · (σ₁₁(2) − τ(2)))` (`leech_euler`). -/
theorem leech_slope_zeta : deriv SPPort.SpherePacking.Dim24.fRadial 2 =
    -12 / (2 / riemannZeta (-11) * ((ArithmeticFunction.sigma 11 2 : ℂ) - RH.LeechLock.tau 2)) := by
  rw [← leech_kissing_zeta]
  have h := leech_euler
  have hN : (RH.PlaneJoins.rR SPPort.SpherePacking.Dim24.LeechLattice 2 : ℂ) ≠ 0 := by
    rw [show RH.PlaneJoins.rR SPPort.SpherePacking.Dim24.LeechLattice 2 = 196560 from RH.ThroatNodes.leech_shells.2.2]
    norm_num
  rw [eq_div_iff hN]
  linear_combination h / 2

/-- **`f′(2)/4 = −ζ(−11)/1382 = −1/65520`**: with the gap `σ₁₁(2) − τ(2) = 3 · 691` the Leech slope quotient is a unit
fraction (`slope_from_kissing`, `ζ(−11) = 691/32760`). In `u = ‖x‖²` this quotient is the slope at `u = 4` (chain rule,
not stated here). -/
theorem leech_slope_zeta_u : deriv SPPort.SpherePacking.Dim24.fRadial 2 / 4 = -riemannZeta (-11) / 1382 := by
  rw [slope_from_kissing, RH.ZetaLadder.riemannZeta_neg_odd_values.2.2.2.2.2.1]
  norm_num

/-- **`32 · rungTemp 24 = σ₁₁(2)`**: both are `2049`. A match of two numbers: `rungTemp` is the tree's rung temperature
(`RH.HorizonWindow.rungTemp`, `RH.LatticeStates.state_temperature`), `σ₁₁(2)` the divisor sum in Leech's count. -/
theorem rungTemp_twentyfour_sigma : 32 * (RH.HorizonWindow.rungTemp 24 : ℂ) = (ArithmeticFunction.sigma 11 2 : ℂ) := by
  rw [sigma_eleven_two, RH.LatticeStates.state_temperature.2.2.1]
  push_cast
  norm_num

end RH.KissingSlope
