import Vendor.Whole.Jan01.EchoRay.EchoRay
import Vendor.Whole.Jan01.LightVortex.ReturnFactor

/-!
# IslandJoins.EchoFactor: an echo of length `log p` ends after one Euler factor of `p`

`RH.EchoRay` (2027-01-01, from OpenAI's *Vacuum gravitational collapse III*) has a ray along which one period `L` multiplies the affine time by
`e^(−kL)`, so the time still to run is one period over `1 − e^(−kL)` (`finite_length`). `RH.LightVortex.ReturnFactor` has a blow-up that repeats
with the factor of one prime, `(1 − e^(−log p))^s = (1 − p^(−s))` (`prime_factor`). The audit of 2027-01-01 found `EchoRay` joined to nothing.

* **`echo_euler_factor`**: with the period `log p`, the time still to run is the time of one period times the Euler factor `(1 − p^(−k))⁻¹`.
* **`echo_is_prime`**: so the ray's whole remaining length, the limit of `finite_length`, is one period times the Euler factor of `p` at `s = k`.
-/

set_option autoImplicit false

noncomputable section

namespace RH.IslandJoins

open Real Filter Topology

/-- **The time still to run on an echo of length `log p` is one period times the Euler factor of `p` at `s = k`.** -/
theorem echo_euler_factor (v : ℝ → ℝ) {p : ℕ} (hp : 0 < p) (k τ : ℝ) :
    RH.EchoRay.remaining v k (Real.log p) τ = RH.EchoRay.period v (Real.log p) τ * (1 - (p : ℝ) ^ (-k))⁻¹ := by
  rw [RH.EchoRay.remaining, div_eq_mul_inv, ← RH.LightVortex.prime_factor hp k, RH.LightVortex.factor_form]

/-- **An echo of length `log p` ends after one Euler factor of `p`.** -/
theorem echo_is_prime {v : ℝ → ℝ} {p : ℕ} (hp : 1 < p) {k : ℝ} (h : RH.EchoRay.Echo k (Real.log p) v) (hc : Continuous v)
    (hk : 0 < k) (τ : ℝ) :
    Tendsto (fun N : ℕ => ∫ u in τ..τ + N * Real.log p, v u) atTop
      (𝓝 (RH.EchoRay.period v (Real.log p) τ * (1 - (p : ℝ) ^ (-k))⁻¹)) := by
  rw [← echo_euler_factor v (by omega) k τ]
  exact RH.EchoRay.finite_length h hc hk (Real.log_pos (by exact_mod_cast hp)) τ

end RH.IslandJoins
