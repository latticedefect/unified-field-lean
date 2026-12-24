import Vendor.Whole.Dec24.GravityLaw.KerrVacuum.Jet
import Vendor.Whole.Dec24.GravityLaw.KerrVacuum.Tables
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.LinearCombination

/-!
# The relations of the Kerr chart

`Rel` bundles `S = r² + a²c²`, `D = r² + a² - h`, `v = 1 - c²` with `S, D, v ≠ 0`; `Jets` says that functions `S, D, v, h, h1` on the
chart have these values and the partials that follow from them. The tactic `kfin` proves an identity of rational functions from
`Rel`: it clears the denominators `S, D, v`, replaces the three names by their values and compares polynomials.

On the proof path: every table entry of the Kerr curvature is checked by `kfin`.
-/

set_option autoImplicit false

noncomputable section

namespace RH.GravityLaw.KerrVacuum

/-- The relations between the numbers of the tables, on the domain. -/
structure Rel (a r c S D v h : ℝ) : Prop where
  hS : S = r ^ 2 + a ^ 2 * c ^ 2
  hD : D = r ^ 2 + a ^ 2 - h
  hv : v = 1 - c ^ 2
  S0 : S ≠ 0
  D0 : D ≠ 0
  v0 : v ≠ 0

/-- The functions of the tables on the chart, with their partials at `p`. -/
structure Jets (a h2 : ℝ) (S D v h h1 : Coord 4 → ℝ) (p : Coord 4) : Prop where
  rel : Rel a (p 1) (p 2) (S p) (D p) (v p) (h p)
  S : Jet S p (2 * p 1) (2 * a ^ 2 * p 2)
  D : Jet D p (2 * p 1 - h1 p) 0
  v : Jet v p 0 (-(2 * p 2))
  h : Jet h p (h1 p) 0
  h1 : Jet h1 p h2 0

namespace Jets
variable {a h2 : ℝ} {S D v h h1 : Coord 4 → ℝ} {p : Coord 4}
theorem S0 (J : Jets a h2 S D v h h1 p) : S p ≠ 0 := J.rel.S0
theorem D0 (J : Jets a h2 S D v h h1 p) : D p ≠ 0 := J.rel.D0
theorem v0 (J : Jets a h2 S D v h h1 p) : v p ≠ 0 := J.rel.v0
end Jets

/-- Identities of rational functions with denominators `S, D, v`, from `Rel`. -/
macro "kfin " R:term : tactic => `(tactic| (
  have hS := Rel.hS $R
  have hD := Rel.hD $R
  have hv := Rel.hv $R
  have S0 := Rel.S0 $R
  have D0 := Rel.D0 $R
  have v0 := Rel.v0 $R
  first
    | (ring; done)
    | (field_simp; done)
    | (field_simp; ring; done)
    | (field_simp; simp only [hS, hD, hv]; ring)))

end RH.GravityLaw.KerrVacuum
