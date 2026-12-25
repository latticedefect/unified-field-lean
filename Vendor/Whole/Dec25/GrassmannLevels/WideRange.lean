/-
  Vendor/Whole/Dec25/GrassmannLevels/WideRange.lean

  Areas and minors of the 4D Wilson transfer operator on the range `0 ≤ β ≤ 1/14`, one rate at every volume.

  A join, nothing else. `RatioJoin.hasRatio_area_minor` turns a spectral ratio into the contraction of the Gram
  determinant of every pair and a bound on every 2×2 minor of the kernel (ym_gap PLAN §G, step G3).
  `RH.SpectralWeight.uniformGap_fourteenth` (`Vendor/Whole/Dec25/SpectralWeight/SlabRatio.lean`, 2026-12-25: ym_gap's
  Dobrushin sweep carried to this pin and run on the tree's transfer kernel) gives the ratio for every `SU(N)` at
  `0 ≤ β ≤ 1/14`, uniform in the volume. Before it the range here was `β ≤ 1/160` (`transfer_area_minor`).
-/

import Vendor.Whole.Dec25.GrassmannLevels.RatioJoin
import Vendor.Whole.Dec25.SpectralWeight.SlabRatio

set_option autoImplicit false

noncomputable section

namespace RH.GrassmannLevels

open RH.TransferOperator
open RH.GrassmannLevels.GramForm

/-- **Areas and minors of the 4D transfer operator for `0 ≤ β ≤ 1/14`, one rate at every volume.** There are
`δ > 0` and a side `L₀` such that at every side `L ≥ L₀` the transfer operator has a vacuum and a top eigenvalue for
which every Gram determinant contracts by `e^{−2δ}` and every 2×2 minor of the kernel is bounded by that times the two
squared areas. -/
theorem transfer_area_minor_fourteenth (N : ℕ) {β : ℝ} (hβ : 0 ≤ β) (h : β ≤ 1 / 14) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ L₀ : ℕ, ∀ (L : ℕ) [NeZero L], L₀ ≤ L →
      ∃ (lam : ℝ), ∃ Ω, 0 < lam ∧ ‖Ω‖ = 1 ∧ transfer N L β Ω = lam • Ω ∧
        (∀ u v, gramDet ℝ (lam⁻¹ • transfer N L β u) (lam⁻¹ • transfer N L β v)
          ≤ Real.exp (-δ) ^ 2 * gramDet ℝ u v) ∧
        ∀ u v u' v', ‖crossGram ℝ u v (lam⁻¹ • transfer N L β u') (lam⁻¹ • transfer N L β v')‖ ^ 2
          ≤ Real.exp (-δ) ^ 2 * (gramDet ℝ u v * gramDet ℝ u' v') := by
  obtain ⟨δ, hδ, L₀, hL⟩ := RH.SpectralWeight.uniformGap_fourteenth N hβ h
  refine ⟨δ, hδ, L₀, fun L _ hLL => ?_⟩
  exact hasRatio_area_minor (transfer_symm N L β) (hL L hLL) (Real.exp_pos _).le
    (Real.exp_le_one_iff.mpr (by linarith))

end RH.GrassmannLevels

#print axioms RH.GrassmannLevels.transfer_area_minor_fourteenth
