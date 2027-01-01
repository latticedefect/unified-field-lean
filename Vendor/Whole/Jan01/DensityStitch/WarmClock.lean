import Vendor.Whole.Dec31.LatticeWork.Clock
import Vendor.Whole.Dec31.ThermalFlow.Levels

/-!
# The warm state of the primon gas is read off gravity's clock

Tom, 2027-01-01: "what ever happeend to my density functional theorm clock and codes".

**What the tree had**, used by name. `RH.LatticeWork.gas_weight_is_cone`: the weight of the state `m` of the primon gas is the narrowing of the light cone of the Gowdy metric in the time of its energy, to the power `β`. `RH.ThermalFlow.primes_kms`: for `β > 1` the gas has exactly
one state in heat balance with its own clock. `ThermalFlow/Levels.lean` named the first in words and did not use it.

* **`warm_is_cone`**: in every state of the gas in heat balance with its clock at `β > 1`, the weight of the level `m` is that narrowing of gravity's cone, over `ζ(β)`, whichever two times the cone is taken between.

**What it teaches.** The state that the gas's own motion allows has for its weights the closing of gravity's light cone.

**What it is not.** The gas and the gravitational wave stay two systems: they share the step `log n`, and no map between their states is given.
-/

set_option autoImplicit false

noncomputable section

namespace RH.DensityStitch

open RH.ThermalFlow RH.GravityLaw.Root

/-- **The warm state of the primon gas has gravity's cone for its weights.** -/
theorem warm_is_cone {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] {e : HilbertBasis ℕ ℂ H} {U : ℝ → H ≃ₗᵢ[ℂ] H}
    (hU : Clock e logE U) {β : ℝ} (hβ : 1 < β) {φ : (H →L[ℂ] H) →ₗ[ℂ] ℂ} (hφ : NState e φ) (hK : Kms U β φ) {τ σ : ℝ} (h : τ ≠ σ) (m : ℕ) :
    φ (jump e m m) =
      (((GowdyField.cone (τ + Real.log ((m : ℝ) + 1)) (σ + Real.log ((m : ℝ) + 1)) / GowdyField.cone τ σ) ^ β : ℝ) : ℂ) / riemannZeta β := by
  have h0 : 0 < β := one_pos.trans hβ
  obtain ⟨hZ, rfl⟩ := (kms_iff hU h0 hφ).1 hK
  rw [therm_jump, RH.LatticeWork.gas_weight_is_cone β m h, ← ((primes_kms hU h0).2 hβ).2, ← wt_logE]
  push_cast; rfl

end RH.DensityStitch
