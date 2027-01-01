import Vendor.Whole.Dec24.NiemeierClasses.GolayCode

/-!
# No theta series of rank 24 is a Hecke eigenform

new-physics `fresh_start` 47:35, 197 (the Leech theta series "a Hecke eigenform"); the second reading, item 10.

For `Θ = Σ r(n) qⁿ` of weight 12 and level one, `T₂` has coefficients `b(n) = r(2n) + 2¹¹ r(n/2)`. An eigenform with `r(0) = 1`
has eigenvalue `b(0)/r(0) = 1 + 2¹¹ = 2049`, and then `b(1) = r(2) = 2049 r(1)`. With the tree's
`RH.NiemeierClasses.rL_shell_two24` (`r(2) + 24 r(1) = 196560` for every even unimodular lattice in `ℚ²⁴`) that asks for
`2073 r(1) = 196560`, which has no integer solution (**`not_eigen_rank24`**). In ranks 8 and 16 weight 4 and 8 have no cusp
form, and every theta series is the Eisenstein series, an eigenform.
-/

set_option autoImplicit false

namespace RH.ThetaNotEigen

open RH.NiemeierClasses RH.PlaneJoins

/-- **The `T₂` eigenvalue relation fails in rank 24**: no even unimodular lattice of `ℚ²⁴` has `r(2) = (1 + 2¹¹) r(1)`. -/
theorem not_eigen_rank24 {A : AddSubgroup (Fin 24 → ℚ)} (hB : GoodLatN A) : rL A 2 ≠ (1 + 2 ^ 11) * rL A 1 := by
  have h := rL_shell_two24 hB
  intro he
  rw [he] at h
  omega

end RH.ThetaNotEigen
