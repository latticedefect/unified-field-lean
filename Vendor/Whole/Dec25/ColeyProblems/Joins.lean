import Vendor.Whole.Dec25.ColeyProblems.Families
import Vendor.Whole.Dec25.SpectralWeight.SlabRatio
import Vendor.Whole.Dec25.ToricCode.CentreArea
import Vendor.Whole.Dec23.RotorGap.TorusGap
import Vendor.Whole.Dec24.GravityLaw.GaussErgodic

/-!
# The mass gap with confinement, and Simon's BS5 and BS2(B), from the searches of the tree

* `gap_and_area_law` (M2, AL15): for every `SU(N)`, `N ≥ 2`, at couplings with `576(1 − e^{−2β}) ≤ ½`, the time-transfer operator of
  4D Wilson theory has a gap uniform in the volume (`RH.SpectralWeight.uniformGap_fourteenth`; the range `β ≤ 1/14` contains this one,
  `le_fourteenth_of_area`), and Wilson loops on OpenAI's lattice obey the area law (`RH.ToricCode.wilson_area_strong_su`).
* `bs5_rotors` (Simon's BS5): two-dimensional classical rotors with three or more components (the Heisenberg and `O(N)` models) at
  zero field have exponentially decaying correlations at every coupling, uniformly in the side of the torus (`RH.RotorGap.rotorGap2D`).
* `bs2B_gauss` (Simon's BS2(B)): approach to equilibrium for the Gauss map of the Kasner epochs: the law of `gaussMap^[n]` started from
  Lebesgue measure is within `(5/6)ⁿ log 2` of Gauss's measure on every measurable set (`gauss_kuzmin`).

Triviality check: `gap_and_area_law` is a conjunction on one range; its content is that the area law's range lies inside the gap's
(`le_fourteenth_of_area`). `bs5_rotors` and `bs2B_gauss` restate the tree's theorems under Simon's names.
-/

set_option autoImplicit false

noncomputable section

namespace RH.ColeyProblems

open Real Filter Set MeasureTheory

/-! ## M2 and AL15: the gap and the area law on one range -/

theorem le_fourteenth_of_area {β : ℝ} (hβ : 0 ≤ β) (h : (RH.ToricCode.sheetBase : ℝ) * (1 - Real.exp (-(2 * β))) ≤ 1 / 2) :
    β ≤ 1 / 14 := by
  by_contra hlt
  have hlt := not_le.1 hlt
  have hs : (RH.ToricCode.sheetBase : ℝ) = 576 := by norm_num [RH.ToricCode.sheetBase]
  rw [hs] at h
  have h1 : 1 + 2 * β ≤ Real.exp (2 * β) := by linarith [Real.add_one_le_exp (2 * β)]
  have h2 : Real.exp (-(2 * β)) = (Real.exp (2 * β))⁻¹ := Real.exp_neg _
  have hpos : 0 < Real.exp (2 * β) := Real.exp_pos _
  have h3 : Real.exp (-(2 * β)) ≤ 7 / 8 := by
    rw [h2, inv_le_comm₀ hpos (by norm_num)]
    linarith
  linarith

open YangMills (Axis timeAxis wilsonLaw) in
open YangMills.WilsonDoubling (coreHaar rect) in
open RH.OpenaiLawBridge in
/-- **The mass gap and confinement together, for every `SU(N)`, `N ≥ 2`, on one range of strong couplings.** -/
theorem gap_and_area_law (n : ℕ) (hn : 1 ≤ n) {β : ℝ} (hβ : 0 ≤ β)
    (h : (RH.ToricCode.sheetBase : ℝ) * (1 - Real.exp (-(2 * β))) ≤ 1 / 2) :
    RH.TransferOperator.UniformGap (n + 1) β ∧
    ∀ {l : ℕ+} {L : ℕ}, l.val = 2 * L → ∀ {i : Axis}, i ≠ timeAxis → ∀ p q' R T : ℕ, 2 ^ p * R = l.val → 2 ^ q' * T = l.val →
      1 ≤ q' → ‖∫ U, rect U 0 i timeAxis R T ∂wilsonLaw (suGroup n) l β (coreHaar (suGroup n))‖ ≤
        (((n : ℝ) + 1) ^ 2 + 1) * (2 * ((RH.ToricCode.sheetBase : ℝ) * (1 - Real.exp (-(2 * β))))) ^ (R * T) :=
  ⟨RH.SpectralWeight.uniformGap_fourteenth (n + 1) hβ (le_fourteenth_of_area hβ h),
    fun hL _ hi p q' R T hR hT hq' => RH.ToricCode.wilson_area_strong_su n hn hL hβ h hi p q' R T hR hT hq'⟩

/-! ## BS5 and BS2(B) -/

/-- **Two-dimensional rotors with three or more components have exponential decay at every coupling** (Simon's BS5 for the classical
Heisenberg and `O(N)` models in two dimensions). -/
theorem bs5_rotors (k : ℕ) : RH.RotorGap.RotorGap2D (k + 1) := RH.RotorGap.rotorGap2D k

open RH.GravityLaw.GaussErgodic RH.BilliardBound in
/-- **Approach to equilibrium for the Gauss map** (Simon's BS2(B) for the map of the Kasner epochs). -/
theorem bs2B_gauss {S : Set ℝ} (hS : MeasurableSet S) (n : ℕ) :
    |(volume.restrict (Ioc (0 : ℝ) 1)).real (gaussMap^[n] ⁻¹' S) - gaussMeasure.real S| ≤ (5 / 6) ^ n * Real.log 2 :=
  gauss_kuzmin hS n

end RH.ColeyProblems
