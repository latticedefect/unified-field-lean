import Vendor.Whole.Dec24.GravityLaw.Horizon.AreaLaw

/-!
# The area of Kerr's outer horizon, read off the metric

`horizonArea M a t`: the integral over the sphere of the root of the determinant of the metric that `kerrBL M a` induces on
`r = r₊`, `t` constant. `horizonArea_eq`: it is the tree's `RH.FabricEntropy.area M a = 4π(r₊² + a²)`
(`RH.GravityLaw.Horizon.area_eq_integral_kerrBL`). Kept in a file of its own, with only the imports of that lemma, so that the
definition and the lemma are elaborated with the same instances.
-/

set_option autoImplicit false

noncomputable section

namespace RH.ColeyProblems

open Real Matrix Set MeasureTheory RH.QueensKerr RH.KerrComplexTime RH.FabricEntropy RH.GravityLaw.Horizon

/-- The area of Kerr's outer horizon at the time `t`, from the metric. -/
def horizonArea (M a t : ℝ) : ℝ :=
  ∫ φ in (0 : ℝ)..2 * π, ∫ θ in (0 : ℝ)..π, √(((kerrBL M a ![t, rp M a, θ, φ]).submatrix ![2, 3] ![2, 3]).det)

theorem horizonArea_eq {M a : ℝ} (ha : 0 ≤ a) (h : a ≤ M) (hM : 0 < M) (t : ℝ) : horizonArea M a t = area M a :=
  area_eq_integral_kerrBL ha h hM t

end RH.ColeyProblems
