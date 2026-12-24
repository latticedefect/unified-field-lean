import Vendor.Whole.Dec24.GravityLaw.Defs
import OAI.Geometry.IsometricImmersion.Metric

/-!
# In dimension 2 the definitions are OpenAI's

`RH.GravityLaw.{coordPartial, inverseMetric, christoffel, riemann}` at `n = 2` are, by `rfl`, the definitions of
`OAI.SmoothLocal.Geometry`, and the Ricci tensor of a 2-dimensional metric is written out in their Riemann tensor.

On the proof path: every theorem on OpenAI's definitions (their warped metric, `LadderGap`'s curvature of the half-plane)
is a theorem about `RH.GravityLaw`'s Christoffel symbols and Riemann tensor at `n = 2`.
-/

set_option autoImplicit false

noncomputable section

namespace RH.GravityLaw

open OAI.SmoothLocal

theorem coordPartial_two (i : Fin 2) (f : Coord 2 → ℝ) (p : Coord 2) :
    coordPartial i f p = Geometry.coordPartial i f p := rfl

theorem inverseMetric_two (g : MetricField 2) (p : Coord 2) :
    inverseMetric g p = Geometry.inverseMetric g p := rfl

theorem christoffel_two (g : MetricField 2) (k i j : Fin 2) (p : Coord 2) :
    christoffel g k i j p = Geometry.christoffel g k i j p := rfl

theorem riemann_two (g : MetricField 2) (l k i j : Fin 2) (p : Coord 2) :
    riemann g l k i j p = Geometry.riemann g l k i j p := rfl

/-- The Ricci tensor of a 2-dimensional metric, in OpenAI's Riemann tensor. -/
theorem ricci_two (g : MetricField 2) (k j : Fin 2) (p : Coord 2) :
    ricci g k j p = Geometry.riemann g 0 k 0 j p + Geometry.riemann g 1 k 1 j p := by
  simp [ricci, Fin.sum_univ_two, riemann_two]

end RH.GravityLaw
