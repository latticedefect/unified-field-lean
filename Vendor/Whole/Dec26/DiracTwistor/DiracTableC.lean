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

set_option maxHeartbeats 1600000 in
theorem alg_w30 : ∀ C : Fin 4, omC M a r s c S D R Q i 3 0 C = wC M a r s c S D R Q i 3 0 C := by
  refine all4 ?_ ?_ ?_ ?_ <;> cfin

set_option maxHeartbeats 1600000 in
theorem alg_w31 : ∀ C : Fin 4, omC M a r s c S D R Q i 3 1 C = wC M a r s c S D R Q i 3 1 C := by
  refine all4 ?_ ?_ ?_ ?_ <;> cfin

set_option maxHeartbeats 1600000 in
theorem alg_w32 : ∀ C : Fin 4, omC M a r s c S D R Q i 3 2 C = wC M a r s c S D R Q i 3 2 C := by
  refine all4 ?_ ?_ ?_ ?_ <;> cfin

set_option maxHeartbeats 1600000 in
theorem alg_w33 : ∀ C : Fin 4, omC M a r s c S D R Q i 3 3 C = wC M a r s c S D R Q i 3 3 C := by
  refine all4 ?_ ?_ ?_ ?_ <;> cfin

theorem alg_w3 : ∀ B C : Fin 4, omC M a r s c S D R Q i 3 B C = wC M a r s c S D R Q i 3 B C :=
  all4 (alg_w30 hS0 hD0 hs0 hR0 hQ0 hi hR hQ hS hS' hD hc) (alg_w31 hS0 hD0 hs0 hR0 hQ0 hi hR hQ hS hS' hD hc) (alg_w32 hS0 hD0 hs0 hR0 hQ0 hi hR hQ hS hS' hD hc)
    (alg_w33 hS0 hD0 hs0 hR0 hQ0 hi hR hQ hS hS' hD hc)

end RH.DiracTwistor
