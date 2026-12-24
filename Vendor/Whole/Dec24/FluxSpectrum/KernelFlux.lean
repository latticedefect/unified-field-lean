import Vendor.Whole.Dec24.FluxSpectrum.CharProduct
import Vendor.Whole.Dec23.TransferOperator.SliceKernel

/-!
# One step of the SU(2) transfer operator in fluxes

`RH.TransferOperator.linkKernel β U V` integrates the time links `W` between two slices of `(ℤ/L)⁴` against
`exp(−β timeAction U W V)`, the Wilson action of the `3 L³` time plaquettes `timePlaquette U W V x i`.

* `exp_timeAction`: for `SU(2)`, `exp(−β timeAction) = e^{−β · 3 L³} ∏_{x, i} w_β(timePlaquette U W V x i)`, since
  `plaq 2 g = 1 − ½ Re tr g`.
* **`linkKernel_flux`**: for `β > 0`, `linkKernel β U V / (e^{−β} Z_β)^{3 L³}` is the absolutely convergent sum over fluxes
  `k : SliceSite L × Fin 3 → ℕ` through the time plaquettes of `∏ (k + 1) κ_k(β)` times `∫ ∏ χ_k(timePlaquette) dW`.
* `transferKernel_flux`: the same for `transferKernel 2 L β (U, V)`, with the two half slice weights as a factor.

Why it is here: `RH.CubeGlue.flux_sum` writes the whole partition function in fluxes through the faces; the transfer operator
of `RH.TransferOperator` writes it as `∑ λ_i^L`. This puts one time step of the transfer operator in the flux language, so the
strong-coupling expansion acts on the kernel of `RH.TransferOperator.transfer`, whose spectral gap is the lattice mass gap
(`RH.TransferOperator.UniformGap`).
-/

set_option autoImplicit false

noncomputable section

namespace RH.FluxSpectrum

open MeasureTheory StatementsV3 YMCentre.Toy2D RH.YangMillsTheta
open YMCentre.Compactified (halfReTr)

variable {L : ℕ} [NeZero L]

omit [NeZero L] in
theorem continuous_timePlaquette (U V : RH.TransferOperator.SliceConfig 2 L) (p : RH.TransferOperator.SliceSite L × Fin 3) :
    Continuous fun W : RH.TransferOperator.SliceGauge 2 L => RH.TransferOperator.timePlaquette U W V p.1 p.2 := by
  unfold RH.TransferOperator.timePlaquette; fun_prop

/-- **The time action in Wilson weights.** For `SU(2)`, `exp(−β timeAction U W V)` is `e^{−β}` to the number `3 L³` of time
plaquettes times the product of `plaqWeight β` over them. It is `RH.CubeGlue.wilson_weight` for one time step. -/
theorem exp_timeAction (β : ℝ) (U : RH.TransferOperator.SliceConfig 2 L) (W : RH.TransferOperator.SliceGauge 2 L)
    (V : RH.TransferOperator.SliceConfig 2 L) :
    Real.exp (-(β * RH.TransferOperator.timeAction U W V))
      = Real.exp (-β) ^ (Fintype.card (RH.TransferOperator.SliceSite L) * 3)
        * ∏ p : RH.TransferOperator.SliceSite L × Fin 3, plaqWeight β (RH.TransferOperator.timePlaquette U W V p.1 p.2) := by
  have h1 : RH.TransferOperator.timeAction U W V
      = ∑ p : RH.TransferOperator.SliceSite L × Fin 3, (1 - halfReTr (RH.TransferOperator.timePlaquette U W V p.1 p.2)) := by
    rw [RH.TransferOperator.timeAction, Fintype.sum_prod_type]
    simp [RH.TransferOperator.plaq, halfReTr]
  unfold plaqWeight
  rw [h1, ← Real.exp_sum, ← Real.exp_nat_mul, ← Real.exp_add]
  congr 1
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Finset.mul_sum, Fintype.card_prod,
    Fintype.card_fin]
  push_cast
  ring

/-- **One step of the transfer operator in fluxes.** For `SU(2)` and `β > 0`, `linkKernel β U V / (e^{−β} Z_β)^{3 L³}` is the
absolutely convergent sum over all fluxes `k` through the time plaquettes between the slices `U` and `V` of
`∏ (k_p + 1) κ_{k_p}(β)` times the integral over the time links of `∏ χ_{k_p}(timePlaquette U W V p)`. It joins
`RH.TransferOperator.linkKernel` with the flux expansion of `RH.CubeGlue.flux_sum`. -/
theorem linkKernel_flux {β : ℝ} (hβ : 0 < β) (U V : RH.TransferOperator.SliceConfig 2 L) :
    HasSum (fun k : RH.TransferOperator.SliceSite L × Fin 3 → ℕ => (∏ p, ((k p : ℝ) + 1) * kappa β (k p)) *
        ∫ W, ∏ p, chiK (k p) (RH.TransferOperator.timePlaquette U W V p.1 p.2) ∂(RH.TransferOperator.gaugeHaar 2 L))
      (RH.TransferOperator.linkKernel β U V / (Real.exp (-β) * Zβ β) ^ (Fintype.card (RH.TransferOperator.SliceSite L) * 3)) := by
  have h := plaqWeight_prod_integral (μ := RH.TransferOperator.gaugeHaar 2 L) hβ (continuous_timePlaquette U V)
  rw [Fintype.card_prod, Fintype.card_fin] at h
  have hK : RH.TransferOperator.linkKernel β U V = Real.exp (-β) ^ (Fintype.card (RH.TransferOperator.SliceSite L) * 3)
      * ∫ W, ∏ p : RH.TransferOperator.SliceSite L × Fin 3, plaqWeight β (RH.TransferOperator.timePlaquette U W V p.1 p.2)
        ∂(RH.TransferOperator.gaugeHaar 2 L) := by
    rw [RH.TransferOperator.linkKernel, ← integral_const_mul]
    exact integral_congr_ae (ae_of_all _ fun W => exp_timeAction β U W V)
  have hne : Real.exp (-β) ^ (Fintype.card (RH.TransferOperator.SliceSite L) * 3) ≠ 0 := pow_ne_zero _ (Real.exp_pos _).ne'
  rw [hK, mul_pow, mul_div_mul_left _ _ hne]
  exact h

/-- **The transfer kernel in fluxes.** For `SU(2)` and `β > 0`, `transferKernel 2 L β (U, V) / (e^{−β} Z_β)^{3 L³}` is the flux sum
of `linkKernel_flux` times the two half weights `exp(−β sliceAction / 2)` of the slices. It is the kernel of
`RH.TransferOperator.transfer`, whose eigenvalues give the partition function, in the flux language of `RH.CubeGlue.flux_sum`. -/
theorem transferKernel_flux {β : ℝ} (hβ : 0 < β) (U V : RH.TransferOperator.SliceConfig 2 L) :
    HasSum (fun k : RH.TransferOperator.SliceSite L × Fin 3 → ℕ =>
        Real.exp (-(β / 2 * RH.TransferOperator.sliceAction U)) * Real.exp (-(β / 2 * RH.TransferOperator.sliceAction V)) *
        ((∏ p, ((k p : ℝ) + 1) * kappa β (k p)) *
          ∫ W, ∏ p, chiK (k p) (RH.TransferOperator.timePlaquette U W V p.1 p.2) ∂(RH.TransferOperator.gaugeHaar 2 L)))
      (RH.TransferOperator.transferKernel 2 L β (U, V) / (Real.exp (-β) * Zβ β) ^ (Fintype.card (RH.TransferOperator.SliceSite L) * 3)) := by
  have h := (linkKernel_flux hβ U V).mul_left
    (Real.exp (-(β / 2 * RH.TransferOperator.sliceAction U)) * Real.exp (-(β / 2 * RH.TransferOperator.sliceAction V)))
  have e : ∀ a b K C : ℝ, a * K * b / C = a * b * (K / C) := fun a b K C => by ring
  rw [RH.TransferOperator.transferKernel_apply, e]
  exact h

end RH.FluxSpectrum
