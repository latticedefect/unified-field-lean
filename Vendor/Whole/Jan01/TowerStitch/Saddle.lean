import Vendor.Whole.Jan01.TowerStitch.AlphaTower
import Vendor.Whole.Jan01.Pauli.Twin
import Vendor.Whole.Dec26.LightCoupling.OneUnit

/-!
# The saddle of the α equation, with its last term the Hecke tower

Tom, 2027-01-01: "did you link to the saddle?", "Join the saddle".

**What the tree had**, used by name. The α equation is the least place of one free energy, `free bare b = b − (bare − 15) log b − Σ log(b − λ)` (`RH.OneUnit.coupling_is_minimum`), and the place where the slope of chapter 10's action with its added fields vanishes (`RH.Pauli.full_deriv`). With the rule for the last term, `bare = 137 + δ`, it has the one solution `137.0359991494…` (`RH.CuspDressing.cusp_coupling`, `between`). `δ` is the Hecke tower at 2 of the fourteen cusp modes at 167, read with the weight `1/240` (`RH.TowerStitch.delta_is_tower`, join 947).

* `towerDelta`: `(1/240) ∏_k S_k⁻²`, `S_k = Σ_m (1/240)ᵐ √2ᵐ χ_m(θ_k)`. **`bare_is_tower`**: the bare value of the rule is `137 + towerDelta`.
* **`saddle_is_tower`**: there is exactly one coupling in the window `(137.035999084, 137.035999177)` whose dressing is `137 + towerDelta`; it is the one minimum above `3` of `free (137 + towerDelta)`, and there the slope of chapter 10's action with `c = 137 + towerDelta` vanishes.

**What it teaches.** One number of the network enters the α equation twice: the fifteen modes' hops in the free energy, and, in its last term, the same modes' Hecke tower at 2. The saddle is where the two balance.

**Triviality check.** `delta_is_tower` put into `cusp_coupling`, `coupling_is_minimum` and `full_deriv`. It does not make the weight `1/240`, the square or the left-out photon less put in.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace RH.TowerStitch

open Real Filter Topology RH.DensityShtuka RH.BoostRotation

/-- **The last term as the tower**: `(1/240) ∏_k S_k⁻²` over the fourteen cusp modes at 167. -/
def towerDelta : ℝ := 1 / 240 * ∏ k : Cusp F167, (∑' m : ℕ, (1 / 240 : ℝ) ^ m * (√2 ^ m * su2Char m (modeAngle F167 k)))⁻¹ ^ 2

/-- **The rule's bare value is `137` plus the tower.** -/
theorem bare_is_tower : RH.CuspDressing.bareRule = 137 + towerDelta := by
  rw [RH.CuspDressing.bareRule, (delta_is_tower).1, towerDelta]

/-- **The saddle, with the tower for its last term.** -/
theorem saddle_is_tower :
    ∃! β : ℝ, RH.DressedLight.Dressed (137 + towerDelta) β ∧ 137.035999084 < β ∧ β < 137.035999177 ∧
      (∀ b, 3 < b → b ≠ β → RH.OneUnit.free (137 + towerDelta) β < RH.OneUnit.free (137 + towerDelta) b) ∧
      deriv (RH.Pauli.fullAction (137 + towerDelta)) β = 0 := by
  rw [← bare_is_tower]
  obtain ⟨β, ⟨hβ, -, -⟩, -⟩ := RH.CuspDressing.cusp_coupling
  have hw := RH.CuspDressing.between hβ
  have h15 : (15 : ℝ) ≤ RH.CuspDressing.bareRule := by
    rw [RH.CuspDressing.bareRule]
    have : (0 : ℝ) ≤ (RH.CuspDressing.deltaRule : ℝ) := by rw [RH.CuspDressing.rule_value]; push_cast; positivity
    linarith
  refine ⟨β, ⟨hβ, hw.1, hw.2, fun b hb hne => RH.OneUnit.coupling_is_minimum h15 hβ hb hne, ?_⟩, fun γ hγ => ?_⟩
  · have hd := RH.Pauli.full_deriv hβ.1 RH.CuspDressing.bareRule
    have z0 : β ≠ 0 := by linarith [hβ.1]
    have h0 : β - RH.CuspDressing.bareRule - RH.DressedLight.steps β = 0 := by linarith [hβ.2]
    rw [h0] at hd
    exact (mul_eq_zero.1 hd).resolve_left z0
  · exact RH.DressedLight.dressed_unique hγ.1 hβ

end RH.TowerStitch
