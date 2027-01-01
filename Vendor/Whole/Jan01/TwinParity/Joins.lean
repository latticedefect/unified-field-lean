import Vendor.Whole.Jan01.TwinParity.Close
import Vendor.Whole.Dec30.FreyChain.Chain
import Vendor.Whole.Dec31.SpinningTop.TwinRule

/-!
# What `TwinParityZ` gives the tree's readings of it

The tree has restated the parity input twice. On the twin Frey curves `E_n : y² = x(x − n)(x + 2)` (join 542,
`RH.FreyChain.twinParityZ_iff_ranks`, with the local root numbers `TwinFreySign`), and on the epochs of the closed universe at
`u = n/2` (joins 623 and after, `RH.SpinningTop.twinParityZ_iff_epochs`, `twinParityZ_iff_rank_parity`, with `EpochRootSign`).
With `TwinParityZ` proved (`twinParityZ`), each reading becomes a theorem on its own named local input.
-/

set_option autoImplicit false

noncomputable section

namespace RH.TwinParity

open Filter Finset Topology

/-- **The twin Frey curves have even rank as often as odd**, in the signed sense: the signs `−(−2/n)(−1)^rank E_n(ℚ)` average to `0`. -/
theorem frey_ranks_average (h : OAI.TwoPointCorrelations.LiouvilleLogSaving) (hT : RH.FreyChain.TwinFreySign) :
    Tendsto (fun x : ℕ => (∑ m ∈ Finset.range x, (RH.FreyChain.freyRankSign m : ℝ)) / x) atTop (𝓝 0) :=
  (RH.FreyChain.twinParityZ_iff_ranks hT).1 (twinParityZ h)

/-- **Near the bang of the closed universe the epochs at `u = n/2` have even rank as often as odd.** -/
theorem epoch_ranks_average (h : OAI.TwoPointCorrelations.LiouvilleLogSaving) (hE : RH.SpinningTop.EpochRootSign) :
    Tendsto (fun x : ℕ => (∑ m ∈ Finset.range x,
      ((if Even m ∧ 0 < m ∧ Squarefree (m ^ 2 - 1) then
        (-1 : ℤ) ^ Module.finrank ℤ (RH.SpinningTop.epochCurve ((((m - 1 : ℕ) : ℤ) : ℚ) / ((2 : ℤ) : ℚ))).toAffine.Point
        else 0 : ℤ) : ℝ)) / x) atTop (𝓝 0) :=
  (RH.SpinningTop.twinParityZ_iff_rank_parity hE).1 (twinParityZ h)

#print axioms RH.TwinParity.frey_ranks_average
#print axioms RH.TwinParity.epoch_ranks_average

end RH.TwinParity
