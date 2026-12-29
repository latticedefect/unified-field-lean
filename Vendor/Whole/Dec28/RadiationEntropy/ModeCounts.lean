import Vendor.Whole.Dec28.RadiationEntropy.RadiationEntropy
import Vendor.Whole.Dec28.RadiationEntropy.LightHands
import Vendor.Whole.Dec28.RadiationEntropy.WeylCount

/-!
# The gas of `SphereGas.lean` is the gas of the modes of the field equations

Tom, 2026-12-28: "Prove the mode counts for light and fermions".

`SphereGas.lean` takes a gas with `g n² − c` bosonic modes at the frequency `n` and `f (ν² − ¼)` fermionic ones at the half-integer `ν`. Here these numbers are the ranks of the spaces of solutions:

* **`gasEntropy_modes`**, `gasEnergy_modes`: for `s` scalar fields, `p` fields of light and `w` Weyl fermions the entropy and the energy are the sums over the harmonics (`Har l`), the solutions of Maxwell's equations
  (`lightModes l`) and those of Weyl's (`weylPos l`, `weylNeg l`), with `g = s + 2p`, `c = 2p`, `f = 2w`.
* **`stefan_boltzmann_modes`**: so for these fields `S/(V T³) → (2π²/45)(s + 2p + ⅞ · 2w)`.
* `standard_model`: `4` scalars, `12` fields of light and `45` Weyl fermions give `427/4 = 106.75`; with three right-handed neutrinos `112`.
-/

set_option autoImplicit false

noncomputable section

namespace RH.RadiationEntropy

open Filter Topology RH.TwistedTime
open RH.GravityLaw.RootIILimit.Planck RH.GravityLaw.RootIILimit.Heat

theorem har_count_real (l : ℕ) : (Module.finrank ℝ (Har l) : ℝ) = ((l : ℝ) + 1) ^ 2 := by rw [modes_count]; push_cast; ring

/-- `2(n² − 1)` as a real number. -/
theorem light_count_real (l : ℕ) : (Module.finrank ℝ (lightModes l) : ℝ) = 2 * (((l : ℝ) + 1) ^ 2 - 1) := by
  rw [light_count, Nat.cast_mul, Nat.cast_sub (Nat.one_le_pow _ _ (Nat.succ_pos l))]; push_cast; ring

variable {κ T : ℝ}

/-- The sum over the half-integers with `f (ν² − ¼)` modes is the sum over the solutions of Weyl's equation. -/
theorem weyl_sum {A : ℝ} {Φ : ℝ → ℝ} (H : Good A Φ) {h : ℝ} (hh : 0 < h) (w : ℝ) :
    modeSum Φ (2 * w) (2 * w / 4) (1 / 2) h = ∑' l : ℕ, w * ((Module.finrank ℂ (weylPos l) + Module.finrank ℂ (weylNeg l) : ℕ) : ℝ) * Φ (h * ((l : ℝ) + 3 / 2)) := by
  rw [modeSum, (summable_mode H (by norm_num : (0 : ℝ) < 1 / 2) hh (2 * w) (2 * w / 4)).tsum_eq_zero_add]
  rw [show (2 * w * (((0 : ℕ) : ℝ) + 1 / 2) ^ 2 - 2 * w / 4) = 0 by push_cast; ring, zero_mul, zero_add]
  refine tsum_congr fun l => ?_
  rw [fermion_count, show (((l + 1 : ℕ) : ℝ) + 1 / 2) = (l : ℝ) + 3 / 2 by push_cast; ring]
  ring

/-- **The entropy of the radiation is the entropy of the modes of its field equations.** -/
theorem gasEntropy_modes (s p w : ℝ) (hκ : 0 < κ) (hT : 0 < T) : gasEntropy (s + 2 * p) (2 * p) (2 * w) κ T =
    ∑' l : ℕ, (s * Module.finrank ℝ (Har l) + p * Module.finrank ℝ (lightModes l)) * entF (√κ * ((l : ℝ) + 1) / T) +
    ∑' l : ℕ, w * ((Module.finrank ℂ (weylPos l) + Module.finrank ℂ (weylNeg l) : ℕ) : ℝ) * Real.binEntropy (fermi (√κ * ((l : ℝ) + 3 / 2) / T)) := by
  have hs := Real.sqrt_pos.2 hκ
  rw [gasEntropy, weyl_sum good_ent.fermi (div_pos hs hT)]
  congr 1
  · rw [modeSum]
    refine tsum_congr fun l => ?_
    rw [har_count_real, light_count_real, show √κ / T * ((l : ℝ) + 1) = √κ * ((l : ℝ) + 1) / T by ring]; ring
  · refine tsum_congr fun l => ?_
    rw [ent_fermi (by positivity), fermiOf, show √κ / T * ((l : ℝ) + 3 / 2) = √κ * ((l : ℝ) + 3 / 2) / T by ring]

/-- **And its energy is theirs**, each mode of frequency `ω` with Planck's number of quanta. -/
theorem gasEnergy_modes (s p w : ℝ) (hκ : 0 < κ) (hT : 0 < T) : gasEnergy (s + 2 * p) (2 * p) (2 * w) κ T =
    ∑' l : ℕ, (s * Module.finrank ℝ (Har l) + p * Module.finrank ℝ (lightModes l)) * (√κ * ((l : ℝ) + 1) * bose (√κ * ((l : ℝ) + 1) / T)) +
    ∑' l : ℕ, w * ((Module.finrank ℂ (weylPos l) + Module.finrank ℂ (weylNeg l) : ℕ) : ℝ) * (√κ * ((l : ℝ) + 3 / 2) * fermi (√κ * ((l : ℝ) + 3 / 2) / T)) := by
  have hs := Real.sqrt_pos.2 hκ
  rw [gasEnergy, weyl_sum good_heat.fermi (div_pos hs hT), mul_add, modeSum, ← tsum_mul_left, ← tsum_mul_left]
  congr 1 <;> refine tsum_congr fun l => ?_
  · rw [har_count_real, light_count_real, heatF, show √κ / T * ((l : ℝ) + 1) = √κ * ((l : ℝ) + 1) / T by ring]; field_simp; ring
  · rw [fermiOf, ← heat_fermi (by positivity), show √κ / T * ((l : ℝ) + 3 / 2) = √κ * ((l : ℝ) + 3 / 2) / T by ring]; field_simp

/-- **Stefan and Boltzmann's law, from the solutions of the field equations**: `2` for each field of light and `⅞ · 2` for each Weyl fermion are the leading terms of their ranks. -/
theorem stefan_boltzmann_modes (s p w : ℝ) (hκ : 0 < κ) :
    Tendsto (fun T => (∑' l : ℕ, (s * Module.finrank ℝ (Har l) + p * Module.finrank ℝ (lightModes l)) * entF (√κ * ((l : ℝ) + 1) / T) +
      ∑' l : ℕ, w * ((Module.finrank ℂ (weylPos l) + Module.finrank ℂ (weylNeg l) : ℕ) : ℝ) * Real.binEntropy (fermi (√κ * ((l : ℝ) + 3 / 2) / T))) / (sphereVolume κ * T ^ 3))
      atTop (𝓝 (2 * Real.pi ^ 2 / 45 * (s + 2 * p + 7 / 8 * (2 * w)))) := by
  refine (stefan_boltzmann_hot (s + 2 * p) (2 * p) (2 * w) hκ).1.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with T hT
  rw [gasEntropy_modes s p w hκ hT]

/-- The kinds of radiation of the standard model, all of them hot: `106.75`, and `112` with three right-handed neutrinos. -/
theorem standard_model : (4 + 2 * 12 + 7 / 8 * (2 * 45) : ℝ) = 427 / 4 ∧ (4 + 2 * 12 + 7 / 8 * (2 * 48) : ℝ) = 112 := by norm_num

end RH.RadiationEntropy
