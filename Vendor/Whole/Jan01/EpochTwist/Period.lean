import Vendor.Whole.Dec28.RadiationEntropy.Lemniscate

/-!
# The real period of the Schwarzschild epoch is `2√2` times the flat aeon's length

Mined from OpenAI's release of 31 December 2026, paper XV ("Leading terms and arithmetic volumes for abelian varieties"),
table (5.1) and §§5.2–5.3. There `Ω = 2∫₁^∞ dx/√(x³ − x) = 4∫₀¹ (1 − t⁴)^(−1/2) dt` is the real period of the Schwarzschild
epoch `E : y² = x³ − x` (both real components), `Ω/√21` that of its twist `E₂₁`, and `L(E/ℚ, 1) = Ω/8 · #Ш(E/ℚ)`.
OpenAI's BSD port computes the same period, `(E d).period = Γ(¼)²/√(2π)/√d`
(`OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.CM23.period_beta`); that cone is not imported here.

Proved here (real-number identities with the tree's definitions):
* `omega_eq_two_sqrt_two_ellK`: `Γ(¼)²/√(2π) = 2√2 · ellK`, with the tree's `RH.TwistedTime.ellK`, the flat aeon's conformal
  length `∫₀^∞ da/√(1 + a⁴)` (`RH.RadiationEntropy.flat_length`, `ellK_eq`);
* `omega_eq_two_tunnell`: `Γ(¼)²/√(2π) = 2 · Γ(¼)²/√(8π)`. The right factor is, word for word, the body of the tree's
  `RH.CongruentNumber.tunnellPeriod` (`Vendor/Whole/Dec25/CongruentNumbers/Tunnell.lean:78`), Tunnell's `β`. That module is
  not imported: its import `FiveModEight` currently logs a build failure, so it is restated, not named;
* `central_value_eq`: so XV's `Ω/8` is `ellK/(2√2)` and `β/4`, the value of Tunnell's formula at `n = 1`.

What it teaches: the Schwarzschild epoch's real period is the flat aeon's conformal length times `2√2`, so the central value
`L(E, 1) = Ω/8` that XV computes (with `#Ш = 1`) is `ellK/(2√2) ≈ 0.6555`, a length of the aeon.

Not proved here: that `Ω` is the period integral of the curve (that is OpenAI's `period_beta`, in the port), the value
`L(E, 1) = Ω/8`, and `#Ш(E/ℚ) = 1`.
-/

set_option autoImplicit false

noncomputable section

namespace RH.EpochTwist

open Real

/-- The real period of `y² = x³ − x`, both components: `Γ(¼)²/√(2π)` (XV's `Ω`, OpenAI's `period_beta` at `d = 1`). -/
def epochPeriod : ℝ := Real.Gamma (1 / 4) ^ 2 / √(2 * π)

/-- **`Ω = 2√2 · ellK`**: the epoch's period is `2√2` times the flat aeon's conformal length. -/
theorem omega_eq_two_sqrt_two_ellK : epochPeriod = 2 * √2 * RH.TwistedTime.ellK := by
  rw [RH.RadiationEntropy.ellK_eq, epochPeriod]
  have h2 : √2 * √2 = (2 : ℝ) := Real.mul_self_sqrt (by norm_num)
  have hpi : 0 < √π := Real.sqrt_pos.2 pi_pos
  have h2p : 0 < √2 := Real.sqrt_pos.2 (by norm_num)
  rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
  field_simp
  linear_combination (-2 : ℝ) * h2

/-- **`Ω = 2 · Γ(¼)²/√(8π)`**, twice the body of the tree's `tunnellPeriod` (Tunnell's `β`). -/
theorem omega_eq_two_tunnell : epochPeriod = 2 * (Real.Gamma (1 / 4) ^ 2 / √(8 * π)) := by
  rw [epochPeriod]
  have h8 : √(8 * π) = 2 * √(2 * π) := by
    rw [show (8 : ℝ) * π = 2 ^ 2 * (2 * π) by ring, Real.sqrt_mul (by positivity), Real.sqrt_sq (by norm_num)]
  have hp : 0 < √(2 * π) := Real.sqrt_pos.2 (by positivity)
  rw [h8]
  field_simp

/-- **XV's central value `Ω/8` is `ellK/(2√2)` and `β/4`.** -/
theorem central_value_eq :
    epochPeriod / 8 = RH.TwistedTime.ellK / (2 * √2) ∧
      epochPeriod / 8 = (Real.Gamma (1 / 4) ^ 2 / √(8 * π)) / 4 := by
  have h2p : 0 < √2 := Real.sqrt_pos.2 (by norm_num)
  have h2 : √2 * √2 = (2 : ℝ) := Real.mul_self_sqrt (by norm_num)
  refine ⟨?_, ?_⟩
  · rw [omega_eq_two_sqrt_two_ellK]
    field_simp
    linear_combination (4 * RH.TwistedTime.ellK) * h2
  · rw [omega_eq_two_tunnell]
    ring

end RH.EpochTwist

end

#print axioms RH.EpochTwist.omega_eq_two_sqrt_two_ellK
#print axioms RH.EpochTwist.omega_eq_two_tunnell
#print axioms RH.EpochTwist.central_value_eq
