import Vendor.Whole.Dec31.PrimonGas.PrimeSum
import Theorems.Thm_RH_DeepRH_stages_tendsto_of_primeSum
import Theorems.Thm_RH_DeepRH_tail_tendstoLocallyUniformlyOn
import Vendor.Whole.Nov21.DrhChallenge.DRHDoors

/-!
# Deep: the record's deep Riemann hypothesis for `ζ`, proved

`RH.DRHDoors.DeepRHZeta`: the partial Euler products `∏_{p<N}(1 − p^{−s})`, corrected by `exp ∫₁ᴺ t^{−s}(1 − 1/t)/log t dt`,
converge locally uniformly on `Re s > ½`. The record had the door `DeepRHZeta → RH` (`riemannHypothesis_of_deepRHZeta`); this is
the other direction, from the tree's RH through von Koch's bound (`PrimeSum`) and the record's assembly
(`RH.DeepRH.stages_tendsto_of_primeSum`, `tail_tendstoLocallyUniformlyOn`).
-/

set_option autoImplicit false

noncomputable section

open Complex Filter Topology

namespace RH.PrimonGas

/-- **Deep RH for `ζ`, right of the line.** -/
theorem deepRHZeta : RH.DRHDoors.DeepRHZeta := by
  obtain ⟨D, hD⟩ := primeSum_sub_EN_tendsto
  exact ⟨_, RH.DeepRH.stages_tendsto_of_primeSum RH.DeepRH.EN EN_continuousOn D hD _
    RH.DeepRH.tail_tendstoLocallyUniformlyOn⟩

end RH.PrimonGas
