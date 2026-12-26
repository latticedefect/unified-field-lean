import Vendor.Whole.Dec26.DiracTwistor.DiracTable

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace RH.DiracTwistor

open Matrix

variable {M a r s c S D R Q i : ℂ}
variable (hS0 : S ≠ 0) (hD0 : D ≠ 0) (hs0 : s ≠ 0) (hR0 : R ≠ 0) (hQ0 : Q ≠ 0) (hi : i ^ 2 = -1) (hR : R = r - i * a * c) (hQ : Q = r + i * a * c)
    (hS : S = R * Q) (hS' : S = r ^ 2 + a ^ 2 - a ^ 2 * s ^ 2) (hD : D = r ^ 2 - 2 * M * r + a ^ 2) (hc : c ^ 2 = 1 - s ^ 2)
include hS0 hD0 hs0 hR0 hQ0 hi hR hQ hS hS' hD hc

theorem alg_w1 : ∀ B C : Fin 4, omC M a r s c S D R Q i 1 B C = wC M a r s c S D R Q i 1 B C := by
  refine all4 ?_ ?_ ?_ ?_ <;> refine all4 ?_ ?_ ?_ ?_ <;> cfin

end RH.DiracTwistor
