import Vendor.Whole.Dec24.PackingJoins.LeechKissing
import Vendor.Whole.Dec24.PackingJoins.LeechCertificate

/-!
# The kissing number in dimension 24 is 196560, the `q²` coefficient of the Leech theta series

What the Lean states:

* **`kissingNumber_twentyFour`**: `SpherePacking.kissingNumber 24 = 196560`. The lower bound is `leech_kissing` (the
  196560 shortest vectors of the tree's Leech lattice, `RH.LeechLattice.leechMin_ncard`, scaled to the unit sphere, are a
  spherical code at `1/2`); the upper bound is `kissingNumber_twentyFour_le` (the Delsarte certificate
  `(t + 1)(t + 1/2)²(t + 1/4)² t² (t − 1/4)²(t − 1/2)` through the tree's dual-certificate step).
* `kissingNumber_twentyFour_eq_leechMin`: the kissing number in dimension 24 is the number of shortest vectors of the
  tree's Leech lattice `√8 Λ` (`RH.LeechLattice.leechMin`, counted through the Golay code).
* `theta_coeff_two_eq_kissingNumber`: the `q²` coefficient of the tree's Leech theta series `RH.LeechLock.ThetaLeech`
  (`= E₁₂ − (65520/691)Δ = E₄³ − 720Δ`) is the kissing number in dimension 24, as a natural number.

Which objects it joins, and why this is on the path: OpenAI's kissing number (`SpherePacking.kissingNumber`, from
openai/ten-proofs `MetricCodes.lean`), the tree's Leech lattice built from the Golay code (`RH.LeechLattice`, with
`leechMin_ncard`), and the Leech theta series (`RH.LeechLock.ThetaLeech`, `RH.DeltaStep.latExt_one_eq_leech`) are one
number. With `RH.PackingJoins.kissingNumber_eight` it is the second dimension where the positivity certificate and the
theta coefficient of a lattice meet exactly.
-/

open ModularForm UpperHalfPlane MatrixGroups EisensteinSeries

namespace RH.PackingJoins

/-- The kissing number in dimension 24 is 196560. -/
theorem kissingNumber_twentyFour : SpherePacking.kissingNumber 24 = 196560 :=
  le_antisymm kissingNumber_twentyFour_le leech_kissing

/-- The kissing number in dimension 24 is the number of shortest vectors of the tree's Leech lattice. -/
theorem kissingNumber_twentyFour_eq_leechMin :
    SpherePacking.kissingNumber 24 = (RH.LeechLattice.leechMin.ncard : ℕ∞) := by
  rw [kissingNumber_twentyFour, RH.LeechLattice.leechMin_ncard]
  rfl

/-- The `q²` coefficient of the tree's Leech theta series is the kissing number in dimension 24 (as a natural number). -/
theorem theta_coeff_two_eq_kissingNumber :
    (qExpansion 1 RH.LeechLock.ThetaLeech).coeff 2 = ((SpherePacking.kissingNumber 24).toNat : ℂ) := by
  rw [← leechMin_ncard_eq_theta_coeff, kissingNumber_twentyFour_eq_leechMin, ENat.toNat_natCast]

end RH.PackingJoins
