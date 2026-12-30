import Vendor.Whole.Dec29.DimensionVelocity.Fourteen

/-!
# The class vector of `|y|² Re(x·u₁₄)¹⁴`

Computed by the kernel: the monomials of `Q14` (`Fourteen.lean`) of one parity, times `|y|²`, by classes of degree 16 (`coefsP`, folding over the
1716 kept terms and the eight of `|y|²`).
-/

set_option autoImplicit false

namespace RH.DimensionVelocity

open Finset RH.GluedGenus RH.E8Anisotropy RH.LisiTriality

/-- The class vector of `|y|² Re(x·u₁₄)¹⁴`, read off the 1716 monomials of `Q14` of one parity. -/
theorem K14_coefs : coefsL (pmulL (Q14.filter fun t => goodB t.2) S1L) = [-16380, 1375920, -4575480, -22047480, -4084080, 144864720, -176576400, 1981980, 144144000, 117117000, -664864200, 2789186400, -307747440, -2093691600, 1412611200, -302702400, 5448643200, 1891890000, 756756000, -22702680000, 12713500800, 2724321600, 0, 0, 0, 0, 0, 0] := by
  rw [← coefsP_eq]
  decide +kernel


end RH.DimensionVelocity
