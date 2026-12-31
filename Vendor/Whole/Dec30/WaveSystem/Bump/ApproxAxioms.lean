import Vendor.Whole.Dec30.WaveSystem.Bump.Approx

/-!
# Axioms of the approximate identity

`RH.WaveSystem.Bump.approx_identity` (`Bump/Approx.lean`): for `f ∈ H` not zero there are `0 < ε ≤ 1` and `g ∈ H` with
`∫_tile (op (PhiB (bε ε)) (EE g)) · conj f ≠ 0`. Expected: `propext`, `Classical.choice`, `Quot.sound`.
-/

#print axioms RH.WaveSystem.Bump.approx_identity
