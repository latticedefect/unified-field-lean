import Vendor.Whole.Jan01.ChowlaMany.Legendre
import Vendor.Whole.Dec30.TwinPrime.QuarticTwinFrey

/-!
# The twin Frey family is the three-point correlation in degree two

Tom, 2027-01-01: "tripple".

The tree's twin Frey curves `E_n : y² = x(x − n)(x + 2)` (`RH.TwinPrime.TwinFrey`, join 542), with
`tf(n) = Σ_x χ(x(x − n)(x + 2)) = −a(E_n)`, the curves on which the degree-4 twin count lives (`QuarticTwinFrey.lean`), are the
three-point cubic of `RH.ChowlaMany.tripleQuad_eq` at the shifts `0, n/4, −1/2`: their roots `0, n, −2` are `4β`. So

`Σ_f μ(f) μ(f + n/4) μ(f − 1/2) = q tf(n)` over the monic quadratics (`tripleQuad_twinFrey`).

The two-point twin sum in degree 4 and the three-point sum in degree 2 read the same family of elliptic curves.
-/

set_option autoImplicit false

noncomputable section

namespace RH.ChowlaMany

variable {F : Type} [Field F] [Fintype F] [DecidableEq F]

/-- **The twin Frey family is the three-point sum**: at the shifts `0, n/4, −1/2`, the degree-2 correlation is `q tf(n)`. -/
theorem tripleQuad_twinFrey (hF : ringChar F ≠ 2) (n : F) :
    ((tripleQuad 0 (n / 4) (-(1 / 2)) : ℤ) : ℂ) = Fintype.card F * RH.TwinPrime.TwinFrey.tf n := by
  have h2 : (2 : F) ≠ 0 := Ring.two_ne_zero hF
  have h4 : (4 : F) ≠ 0 := by rw [show (4 : F) = 2 ^ 2 by norm_num]; exact pow_ne_zero 2 h2
  rw [tripleQuad_eq hF, RH.TwinPrime.TwinFrey.tf]
  push_cast
  congr 1
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [RH.TwinPrime.Octic.qc_apply]
  congr 2
  field_simp
  ring

end RH.ChowlaMany

#print axioms RH.ChowlaMany.tripleQuad_twinFrey
