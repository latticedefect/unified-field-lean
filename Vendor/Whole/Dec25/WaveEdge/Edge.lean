import Vendor.Whole.Dec25.WaveEdge.EdgeJoin
import Vendor.Whole.Dec25.WaveEdge.RealPoint

/-!
# The edge of the strip: the open input `WaveEdge` of Root I, proved

`RH.GravityLaw.Root.WaveEdge` (`Root/OpenInputs.lean`) asks that the completed `L`-function `Λ` of every odd Hecke wave has
no zero on `Re w = 3/2`. `waveEdge` proves it with no hypothesis.

What was in the tree, used here by name: `waveEdge_iff_real` (`EdgeJoin.lean`), which reduces `WaveEdge` to `Λ(3/2) ≠ 0`
through `lambda_ne_zero_edge_of_im_ne` (`OffReal.lean`); `lambda_three_halves_ne_zero` (`RealPoint.lean`) is that number.

What is not here: nothing; the statement is `WaveEdge` as defined in `OpenInputs.lean`.

On the proof path: the open input `WaveEdge` of `RH.GravityLaw.Root.OpenInputs`, closed.
-/

set_option autoImplicit false

namespace RH.GravityLaw.Root

/-- **No zero of `Λ` on the edge of the strip, for every odd Hecke wave.** -/
theorem waveEdge : WaveEdge :=
  waveEdge_iff_real.2 fun _ _ _ h => WaveRamanujan.lambda_three_halves_ne_zero h

end RH.GravityLaw.Root
