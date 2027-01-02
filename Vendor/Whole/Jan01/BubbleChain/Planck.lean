import Vendor.Whole.Jan01.BubbleChain.Running
import Vendor.Whole.Dec28.RadiationEntropy.ModeSums

/-!
# The zeta value of each power of the logarithm is Planck's integral in that many dimensions

Tom, 2027-01-02: "keep going, wire and connect more".

**The same integral.** Planck's number is `1/(eˣ − 1) = e^{−x}/(1 − e^{−x})` (`planck_eq`): the geometric series the bubble chain
sums in `zeta_integral_eta` is the Bose occupation of the tree's heat gas (`RH.GravityLaw.RootIILimit.Heat.planck`). So:
* **`planck_moment`**: `∫₀^∞ xᵏ/(eˣ − 1) dx = k! ζ(k + 1)` for every `k ≥ 1`, Planck's integral in `k` dimensions.
* **`log_is_planck`**: `∫₀¹ (−log u)ᵏ/(1 − u) du = ∫₀^∞ xᵏ/(eˣ − 1) dx`. The one place a zeta value enters the bubble chain,
  `rmoment_zeta`, is this integral: `ζ(k + 1)` comes with the `k`-th power of the logarithm exactly as it comes with a gas of
  photons in `k` dimensions.
* **`gas_energy_dim`**: a gas of modes at the temperature `T` with `W^{k−1}` modes at the frequency `W` has the energy
  `∫₀^∞ Wᵏ/(e^{W/T} − 1) dW = k! ζ(k + 1) T^{k+1}`.

**The tree's cases.** `gas_energy_one_is_zeta`: at `k = 1` this is the tree's `gas_energy_one`, `π²/6`, the heat of the gas on a
circle (`HeatGas.lean`). `heat_three_is_zeta`: at `k = 3` it is the tree's `integral_sq_heat`, `π⁴/15`, the heat of the
radiation on a three-sphere and Stefan and Boltzmann's constant (`RadiationEntropy/ModeSums.lean`). Both are recovered from
`zeta_integral_eta` with no further work, and agree with them.

`moment_is_tree`: the chain's `moment` is the tree's `RH.RadiationEntropy.integral_pow_exp`.

**What it is not.** A statement that the bubble graphs are a gas: the two integrals are the same function, and that is all that is
claimed.
-/

set_option autoImplicit false

noncomputable section

namespace RH.BubbleChain

open Real Set MeasureTheory Filter Topology
open scoped Nat

/-- **Planck's number is the geometric series of the chain**: `1/(eˣ − 1) = e^{−x}/(1 − e^{−x})`. -/
theorem planck_eq {x : ℝ} (hx : 0 < x) : RH.GravityLaw.RootIILimit.Heat.planck x = exp (-x) / (1 - exp (-x)) := by
  have h1 : exp (-x) < 1 := exp_lt_one_iff.2 (by linarith)
  have h2 : 1 - exp (-x) ≠ 0 := by linarith
  have h3 : exp x - 1 ≠ 0 := (sub_pos.2 (one_lt_exp_iff.2 hx)).ne'
  rw [RH.GravityLaw.RootIILimit.Heat.planck, exp_neg]
  have := (exp_pos x).ne'
  field_simp

/-- **Planck's integral in `k` dimensions**: `∫₀^∞ xᵏ/(eˣ − 1) dx = k! ζ(k + 1)`. -/
theorem planck_moment {k : ℕ} (hk : 1 ≤ k) :
    ∫ x in Ioi (0 : ℝ), x ^ k * RH.GravityLaw.RootIILimit.Heat.planck x = k ! * zr (k + 1) := by
  rw [← zeta_integral_eta hk]
  refine setIntegral_congr_fun measurableSet_Ioi fun x hx => ?_
  rw [planck_eq hx, mul_div_assoc]

/-- **The bubble chain's zeta integral is Planck's.** -/
theorem log_is_planck {k : ℕ} (hk : 1 ≤ k) :
    ∫ u in Ioo (0 : ℝ) 1, (-log u) ^ k / (1 - u) = ∫ x in Ioi (0 : ℝ), x ^ k * RH.GravityLaw.RootIILimit.Heat.planck x := by
  rw [zeta_integral hk, planck_moment hk]

/-- **The energy of a gas of modes in `k` dimensions**: `∫₀^∞ Wᵏ/(e^{W/T} − 1) dW = k! ζ(k + 1) T^{k+1}`. -/
theorem gas_energy_dim {k : ℕ} (hk : 1 ≤ k) {T : ℝ} (hT : 0 < T) :
    ∫ W in Ioi (0 : ℝ), W ^ k * RH.GravityLaw.RootIILimit.Heat.planck (W / T) = k ! * zr (k + 1) * T ^ (k + 1) := by
  have h := integral_comp_mul_left_Ioi (fun x => x ^ k * RH.GravityLaw.RootIILimit.Heat.planck x) 0 (inv_pos.2 hT)
  rw [mul_zero, inv_inv, smul_eq_mul, planck_moment hk] at h
  have e : ∀ W, W ^ k * RH.GravityLaw.RootIILimit.Heat.planck (W / T) =
      T ^ k * ((T⁻¹ * W) ^ k * RH.GravityLaw.RootIILimit.Heat.planck (T⁻¹ * W)) := fun W => by
    rw [show T⁻¹ * W = W / T by field_simp, div_pow]
    have : T ^ k ≠ 0 := pow_ne_zero _ hT.ne'
    field_simp
  simp only [e]
  rw [integral_const_mul, h]
  ring

/-- **The tree's heat of the gas on a circle is `ζ(2)`** (`gas_energy_one`, `π²/6`), recovered from the chain's integral. -/
theorem gas_energy_one_is_zeta :
    ∫ x in Ioi (0 : ℝ), x * RH.GravityLaw.RootIILimit.Heat.planck x = zr 2 ∧
      zr 2 = ∫ x in Ioi (0 : ℝ), x * RH.GravityLaw.RootIILimit.Heat.planck x := by
  have h := planck_moment (k := 1) le_rfl
  simp only [pow_one, Nat.factorial_one, Nat.cast_one, one_mul] at h
  refine ⟨h, ?_⟩
  rw [RH.GravityLaw.RootIILimit.Heat.gas_energy_one, zr_two]

/-- **The tree's heat of the radiation on a three-sphere is `6 ζ(4)`** (`integral_sq_heat`, `π⁴/15`, Stefan and Boltzmann's
constant), recovered from the chain's integral. -/
theorem heat_three_is_zeta :
    ∫ x in Ioi (0 : ℝ), x ^ 2 * RH.GravityLaw.RootIILimit.Planck.heatF x = 6 * zr 4 ∧
      6 * zr 4 = ∫ x in Ioi (0 : ℝ), x ^ 2 * RH.GravityLaw.RootIILimit.Planck.heatF x := by
  have h := planck_moment (k := 3) (by norm_num)
  have e : (∫ x in Ioi (0 : ℝ), x ^ 2 * RH.GravityLaw.RootIILimit.Planck.heatF x) =
      ∫ x in Ioi (0 : ℝ), x ^ 3 * RH.GravityLaw.RootIILimit.Heat.planck x := by
    refine setIntegral_congr_fun measurableSet_Ioi fun x _ => ?_
    simp only [RH.GravityLaw.RootIILimit.Planck.heatF, RH.GravityLaw.RootIILimit.Planck.bose,
      RH.GravityLaw.RootIILimit.Heat.planck]
    ring
  have h6 : (3 ! : ℝ) = 6 := by norm_num [Nat.factorial]
  rw [h6] at h
  refine ⟨e.trans h, ?_⟩
  rw [RH.RadiationEntropy.integral_sq_heat.2, zr_four]
  ring

/-- **The chain's `moment` is the tree's `integral_pow_exp`** (`RadiationEntropy/ModeSums.lean`), at the rate `n + 1`. -/
theorem moment_is_tree (k n : ℕ) :
    ∫ η in Ioi (0 : ℝ), η ^ k * exp (-(((n : ℝ) + 1) * η)) = k ! / ((n : ℝ) + 1) ^ (k + 1) :=
  (RH.RadiationEntropy.integral_pow_exp k n).2

end RH.BubbleChain

end
