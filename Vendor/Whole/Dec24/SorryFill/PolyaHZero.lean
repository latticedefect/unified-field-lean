import Vendor.Whole.Nov01.Doors.Door3.Door3
import Theorems.Thm_RH_Thesis_Polya_H_zero

/-!
# Door 3's `H_zero`: Pólya's `H₀ = Ξ / 4`

`RH.Door3.H_zero` (`Vendor/Whole/Nov01/Doors/Door3/Door3.lean`, left as `sorry`) is Pólya's identity: the de Bruijn–Newman
flow at time `0` is a quarter of Riemann's `Ξ(z) = ξ(½ + iz)`. Door 3's `H`, `Φ`, `xiLine` are verbatim copies of the
thesis's `RH.Thesis.Polya.H`, `RH.Thesis.Polya.Phi`, `RH.Thesis.Polya.xiLine`, and the thesis proves the identity:
`RH.Thesis.Polya.H_zero` (`Theorems/Thm_RH_Thesis_Polya_H_zero.lean`, proved in `Vendor.Nov01.Polya`). This module is the
join. It does not use RH: Pólya's identity is a theta-function computation.
-/

set_option autoImplicit false

namespace RH.SorryFill.Door3

/-- **Pólya's identity (`RH.Door3.H_zero`).** `H 0 z = Ξ(z) / 4` for every complex `z`: `RH.Thesis.Polya.H_zero` on
Door 3's verbatim copies of `H` and `xiLine`. Not RH. -/
theorem H_zero (z : ℂ) : RH.Door3.H 0 z = (1 / 4 : ℂ) * RH.Door3.xiLine z :=
  RH.Thesis.Polya.H_zero z

example : type_of% @RH.Door3.H_zero := @H_zero

end RH.SorryFill.Door3

#print axioms RH.SorryFill.Door3.H_zero
