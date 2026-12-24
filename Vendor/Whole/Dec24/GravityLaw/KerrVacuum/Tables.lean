import Vendor.Whole.Dec24.GravityLaw.KerrVacuum.Attr
import Mathlib.Data.Matrix.Mul
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Data.Real.Basic

/-!
# The tables of the Kerr ansatz

The metric, its inverse, the first partials of the metric, the Christoffel symbols and their partials, the Riemann and Ricci
tensors of the Kerr ansatz, as functions of the numbers `a, r, c`, `S = r² + a²c²`, `D = r² + a² - h`, `v = 1 - c²` and the values
`h, h1, h2` of the radial function and its two derivatives.

On the proof path: `KerrVacuum` proves that the tensors defined from the metric are equal to these tables.
-/

set_option autoImplicit false
set_option linter.unusedVariables false

noncomputable section

namespace RH.GravityLaw.KerrVacuum

/-- The metric `g_{ij}`, `(t, r, c, φ)`. -/
@[kerr_tab] def gT (a r c S D v h : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
    !![-1 + h / S, 0, 0, -(a * h * v) / S;
      0, S / D, 0, 0;
      0, 0, S / v, 0;
      -(a * h * v) / S, 0, 0, v * (r ^ 2 + a ^ 2 + a ^ 2 * h * v / S)]

/-- The inverse metric `g^{ij}`. -/
@[kerr_tab] def giT (a r c S D v h : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
    !![-((r ^ 2 + a ^ 2) ^ 2 - a ^ 2 * D * v) / (S * D), 0, 0, -(a * h) / (S * D);
      0, D / S, 0, 0;
      0, 0, v / S, 0;
      -(a * h) / (S * D), 0, 0, (D - a ^ 2 * v) / (S * D * v)]

/-! The longer entries of the tables, each a function of the same numbers. -/

@[kerr_tab] def ent1 (a r c S D v h h1 h2 : ℝ) : ℝ :=
  -((h1 * S ^ 2 + 2 * r * (r ^ 2 + a ^ 2) * h - h1 * (r ^ 2 + a ^ 2) * S - 2 * r * S ^ 2 - 2 * r * S * h) * v / S ^ 2)

@[kerr_tab] def ent2 (a r c S D v h h1 h2 : ℝ) : ℝ :=
  -(2 * c * ((r ^ 2 + a ^ 2) ^ 3 + S ^ 2 * D - (r ^ 2 + a ^ 2) ^ 2 * D) / S ^ 2)

@[kerr_tab] def ent3 (a r c S D v h h1 h2 : ℝ) : ℝ :=
  a * (h1 * (r ^ 2 + a ^ 2) * S - 2 * r * (r ^ 2 + a ^ 2) * h - 2 * r * S * h) * v / (2 * D * S ^ 2)

@[kerr_tab] def ent4 (a r c S D v h h1 h2 : ℝ) : ℝ :=
  D * (h1 * S ^ 2 + 2 * r * (r ^ 2 + a ^ 2) * h - h1 * (r ^ 2 + a ^ 2) * S - 2 * r * S ^ 2 - 2 * r * S * h) * v / (2 * S ^ 3)

@[kerr_tab] def ent5 (a r c S D v h h1 h2 : ℝ) : ℝ :=
  c * ((r ^ 2 + a ^ 2) ^ 3 + S ^ 2 * D - (r ^ 2 + a ^ 2) ^ 2 * D) * v / S ^ 3

@[kerr_tab] def ent6 (a r c S D v h h1 h2 : ℝ) : ℝ :=
  -((h1 * S ^ 2 + 2 * r * (r ^ 2 + a ^ 2) * h - h1 * (r ^ 2 + a ^ 2) * S - 2 * r * S ^ 2) / (2 * D * S ^ 2))

@[kerr_tab] def ent7 (a r c S D v h h1 h2 : ℝ) : ℝ :=
  -((h2 * (r ^ 2 + a ^ 2) ^ 2 * S ^ 2 + h1 ^ 2 * (r ^ 2 + a ^ 2) * S ^ 2 + 2 * h1 * (r ^ 2 + a ^ 2) * r * S * h + 8 * (r ^ 2 + a ^ 2) ^ 2 * r ^ 2 * h + 2 * (r ^ 2 + a ^ 2) * S * h ^ 2 + 4 * r ^ 2 * S * h ^ 2 - h2 * (r ^ 2 + a ^ 2) * S ^ 2 * h - 4 * h1 * (r ^ 2 + a ^ 2) ^ 2 * r * S - 2 * h1 * r * S ^ 2 * h - 2 * (r ^ 2 + a ^ 2) ^ 2 * S * h - 8 * (r ^ 2 + a ^ 2) * r ^ 2 * h ^ 2) / (2 * D ^ 2 * S ^ 3))

@[kerr_tab] def ent8 (a r c S D v h h1 h2 : ℝ) : ℝ :=
  a * (h2 * (r ^ 2 + a ^ 2) ^ 2 * S ^ 2 + h1 ^ 2 * (r ^ 2 + a ^ 2) * S ^ 2 + 2 * h1 * (r ^ 2 + a ^ 2) * r * S * h + 8 * (r ^ 2 + a ^ 2) ^ 2 * r ^ 2 * h + 4 * (r ^ 2 + a ^ 2) * r ^ 2 * S * h + 2 * (r ^ 2 + a ^ 2) * S * h ^ 2 + 4 * r ^ 2 * S ^ 2 * h + 2 * S ^ 2 * h ^ 2 - h2 * (r ^ 2 + a ^ 2) * S ^ 2 * h - 4 * h1 * (r ^ 2 + a ^ 2) ^ 2 * r * S - 2 * h1 * (r ^ 2 + a ^ 2) * r * S ^ 2 - 2 * h1 * r * S ^ 2 * h - 2 * (r ^ 2 + a ^ 2) ^ 2 * S * h - 8 * (r ^ 2 + a ^ 2) * r ^ 2 * h ^ 2 - 2 * (r ^ 2 + a ^ 2) * S ^ 2 * h) * v / (2 * D ^ 2 * S ^ 3)

@[kerr_tab] def ent9 (a r c S D v h h1 h2 : ℝ) : ℝ :=
  (h1 ^ 2 * S ^ 2 + 6 * h1 * D * r * S + 2 * D * S * h + 4 * r ^ 2 * S * h - h2 * D * S ^ 2 - 2 * h1 * r * S ^ 2 - 2 * h1 * r * S * h - 12 * D * r ^ 2 * h) / (2 * S ^ 4)

@[kerr_tab] def ent10 (a r c S D v h h1 h2 : ℝ) : ℝ :=
  -(a * (h1 ^ 2 * S ^ 2 + 6 * h1 * D * r * S + 2 * D * S * h + 4 * r ^ 2 * S * h - h2 * D * S ^ 2 - 2 * h1 * r * S ^ 2 - 2 * h1 * r * S * h - 12 * D * r ^ 2 * h) * v / (2 * S ^ 4))

@[kerr_tab] def ent11 (a r c S D v h h1 h2 : ℝ) : ℝ :=
  (h2 * S ^ 2 * D + h1 ^ 2 * S ^ 2 + 4 * r ^ 2 * S ^ 2 + 2 * S * D ^ 2 - 4 * h1 * r * S ^ 2 - 4 * r ^ 2 * D ^ 2 - 2 * S ^ 2 * D) / (2 * D ^ 2 * S ^ 2)

@[kerr_tab] def ent12 (a r c S D v h h1 h2 : ℝ) : ℝ :=
  -((2 * r ^ 2 * S + S * D - h1 * r * S - 2 * r ^ 2 * D) / (S ^ 2 * v))

@[kerr_tab] def ent13 (a r c S D v h h1 h2 : ℝ) : ℝ :=
  (h2 * S ^ 3 * D + h1 ^ 2 * (r ^ 2 + a ^ 2) * S ^ 2 + 8 * h1 * (r ^ 2 + a ^ 2) * r * S * D + 4 * h1 * r * S ^ 3 + 4 * (r ^ 2 + a ^ 2) ^ 2 * r ^ 2 * S + 2 * (r ^ 2 + a ^ 2) ^ 2 * S * D + 8 * (r ^ 2 + a ^ 2) * r ^ 2 * S * D + 12 * (r ^ 2 + a ^ 2) * r ^ 2 * D ^ 2 + 8 * r ^ 2 * S ^ 2 * D + 2 * S ^ 2 * D ^ 2 - h2 * (r ^ 2 + a ^ 2) * S ^ 2 * D - h1 ^ 2 * S ^ 3 - 2 * h1 * (r ^ 2 + a ^ 2) ^ 2 * r * S - 8 * h1 * r * S ^ 2 * D - 12 * (r ^ 2 + a ^ 2) ^ 2 * r ^ 2 * D - 4 * (r ^ 2 + a ^ 2) * r ^ 2 * S ^ 2 - 2 * (r ^ 2 + a ^ 2) * S ^ 2 * D - 2 * (r ^ 2 + a ^ 2) * S * D ^ 2 - 4 * r ^ 2 * S ^ 3 - 12 * r ^ 2 * S * D ^ 2 - 2 * S ^ 3 * D) * v / (2 * S ^ 4)

@[kerr_tab] def ent14 (a r c S D v h h1 h2 : ℝ) : ℝ :=
  -(c * a * (h1 * (r ^ 2 + a ^ 2) * S + 2 * r * S * h - 6 * r * (r ^ 2 + a ^ 2) * h) * v / S ^ 4)

@[kerr_tab] def ent15 (a r c S D v h h1 h2 : ℝ) : ℝ :=
  c * a ^ 2 * (2 * r * S + 2 * r * D - h1 * S) * v / (D ^ 2 * S ^ 2)

@[kerr_tab] def ent16 (a r c S D v h h1 h2 : ℝ) : ℝ :=
  -(c * a ^ 2 * (6 * r * (r ^ 2 + a ^ 2) * h + 2 * r * S ^ 2 + 2 * r * S * h - h1 * (r ^ 2 + a ^ 2) * S - h1 * S ^ 2) * v ^ 2 / S ^ 4)

@[kerr_tab] def ent17 (a r c S D v h h1 h2 : ℝ) : ℝ :=
  -(a * (h2 * D * S ^ 2 + h1 ^ 2 * S ^ 2 + 8 * D * r ^ 2 * h + 4 * r ^ 2 * S * h - 4 * h1 * D * r * S - 2 * h1 * r * S ^ 2 - 2 * h1 * r * S * h - 2 * D * S * h) / (2 * D ^ 2 * S ^ 3))

@[kerr_tab] def ent18 (a r c S D v h h1 h2 : ℝ) : ℝ :=
  (h2 * (r ^ 2 + a ^ 2) ^ 2 * S ^ 2 + h2 * S ^ 3 * h + h1 ^ 2 * (r ^ 2 + a ^ 2) * S ^ 2 + 2 * h1 * (r ^ 2 + a ^ 2) * r * S * h + 4 * h1 * r * S ^ 3 + 8 * (r ^ 2 + a ^ 2) ^ 2 * r ^ 2 * h + 2 * (r ^ 2 + a ^ 2) * S ^ 3 + 2 * (r ^ 2 + a ^ 2) * S * h ^ 2 + 4 * r ^ 2 * S * h ^ 2 - h2 * (r ^ 2 + a ^ 2) * S ^ 3 - h2 * (r ^ 2 + a ^ 2) * S ^ 2 * h - h1 ^ 2 * S ^ 3 - 4 * h1 * (r ^ 2 + a ^ 2) ^ 2 * r * S - 2 * h1 * r * S ^ 2 * h - 2 * (r ^ 2 + a ^ 2) ^ 2 * S * h - 8 * (r ^ 2 + a ^ 2) * r ^ 2 * h ^ 2 - 4 * r ^ 2 * S ^ 3 - 2 * S ^ 3 * h) / (2 * D ^ 2 * S ^ 3)

@[kerr_tab] def ent19 (a r c S D v h h1 h2 : ℝ) : ℝ :=
  c * a ^ 2 * (r ^ 2 + a ^ 2) * (h1 * S - 4 * r * h) / (D * S ^ 3)

@[kerr_tab] def ent20 (a r c S D v h h1 h2 : ℝ) : ℝ :=
  -(c * a * (r ^ 2 + a ^ 2) ^ 2 * (h1 * S - 4 * r * h) / (D * S ^ 3))

@[kerr_tab] def ent21 (a r c S D v h h1 h2 : ℝ) : ℝ :=
  -(h * a ^ 3 * (c ^ 2 * S + S - 4 * c ^ 2 * (r ^ 2 + a ^ 2)) / S ^ 3)

@[kerr_tab] def ent22 (a r c S D v h h1 h2 : ℝ) : ℝ :=
  c * a * D * (h1 * S ^ 2 + 6 * r * (r ^ 2 + a ^ 2) * h - 2 * h1 * (r ^ 2 + a ^ 2) * S - 4 * r * S * h) / S ^ 4

@[kerr_tab] def ent23 (a r c S D v h h1 h2 : ℝ) : ℝ :=
  -(2 * c * D * (h1 * (r ^ 2 + a ^ 2) * S ^ 2 + 3 * r * (r ^ 2 + a ^ 2) ^ 2 * h + r * S ^ 2 * h - h1 * (r ^ 2 + a ^ 2) ^ 2 * S - r * (r ^ 2 + a ^ 2) * S ^ 2 - 4 * r * (r ^ 2 + a ^ 2) * S * h) / S ^ 4)

@[kerr_tab] def ent24 (a r c S D v h h1 h2 : ℝ) : ℝ :=
  h * a ^ 2 * (3 * c ^ 2 * S + S - 6 * c ^ 2 * (r ^ 2 + a ^ 2)) / S ^ 4

@[kerr_tab] def ent25 (a r c S D v h h1 h2 : ℝ) : ℝ :=
  -(h * a * (r ^ 2 + a ^ 2) * (3 * c ^ 2 * S + S - 6 * c ^ 2 * (r ^ 2 + a ^ 2)) / S ^ 4)

@[kerr_tab] def ent26 (a r c S D v h h1 h2 : ℝ) : ℝ :=
  a ^ 2 * (2 * c ^ 2 * (r ^ 2 + a ^ 2) + c ^ 2 * S - S) / (D * S ^ 2)

@[kerr_tab] def ent27 (a r c S D v h h1 h2 : ℝ) : ℝ :=
  (r ^ 2 + a ^ 2) * (3 * c ^ 2 * S + S - 2 * c ^ 2 * (r ^ 2 + a ^ 2)) / (S ^ 2 * v ^ 2)

@[kerr_tab] def ent28 (a r c S D v h h1 h2 : ℝ) : ℝ :=
  -((3 * c ^ 2 * D * (r ^ 2 + a ^ 2) ^ 2 * S + 2 * c ^ 2 * D * (r ^ 2 + a ^ 2) * S ^ 2 + c ^ 2 * D * S ^ 3 + 6 * c ^ 2 * (r ^ 2 + a ^ 2) ^ 4 + D * (r ^ 2 + a ^ 2) ^ 2 * S - 6 * c ^ 2 * D * (r ^ 2 + a ^ 2) ^ 3 - 3 * c ^ 2 * (r ^ 2 + a ^ 2) ^ 3 * S - D * S ^ 3 - (r ^ 2 + a ^ 2) ^ 3 * S) / S ^ 4)

@[kerr_tab] def ent29 (a r c S D v h h1 h2 : ℝ) : ℝ :=
  h * a * (5 * c ^ 2 * S + S - 4 * c ^ 2 * (r ^ 2 + a ^ 2)) / (S ^ 3 * v ^ 2)

@[kerr_tab] def ent30 (a r c S D v h h1 h2 : ℝ) : ℝ :=
  -(c * a ^ 2 * (r ^ 2 + a ^ 2) * (h1 * S - 4 * r * h) / (D * S ^ 3))

@[kerr_tab] def ent31 (a r c S D v h h1 h2 : ℝ) : ℝ :=
  (4 * c ^ 2 * (r ^ 2 + a ^ 2) ^ 2 * h + 3 * c ^ 2 * S ^ 2 * h + S ^ 2 * h - 7 * c ^ 2 * (r ^ 2 + a ^ 2) * S * h - c ^ 2 * S ^ 3 - (r ^ 2 + a ^ 2) * S * h - S ^ 3) / (S ^ 3 * v ^ 2)

@[kerr_tab] def ent32 (a r c S D v h h1 h2 : ℝ) : ℝ :=
  -((h2 * D * S + 2 * h1 * r * S + 4 * D * h + 2 * h ^ 2 - 4 * h1 * D * r - 2 * h1 * r * h - 2 * S * h) / (2 * S ^ 3))

@[kerr_tab] def ent33 (a r c S D v h h1 h2 : ℝ) : ℝ :=
  -(a * (2 * h1 * (r ^ 2 + a ^ 2) * r + 2 * h1 * r * D + 2 * D ^ 2 - h2 * S * D - 2 * (r ^ 2 + a ^ 2) ^ 2) * v / (2 * S ^ 3))

@[kerr_tab] def ent34 (a r c S D v h h1 h2 : ℝ) : ℝ :=
  -((h2 * (r ^ 2 + a ^ 2) * S * D + 2 * h1 * r * S * D + 2 * (r ^ 2 + a ^ 2) ^ 3 + 2 * S * D ^ 2 - h2 * S ^ 2 * D - 2 * h1 * (r ^ 2 + a ^ 2) ^ 2 * r - 2 * h1 * (r ^ 2 + a ^ 2) * r * D - 2 * (r ^ 2 + a ^ 2) * S * D - 2 * (r ^ 2 + a ^ 2) * D ^ 2) * v / (2 * S ^ 3))

@[kerr_tab] def ent35 (a r c S D v h h1 h2 : ℝ) : ℝ :=
  (h2 * (r ^ 2 + a ^ 2) * S ^ 2 + h1 * r * S ^ 2 + 12 * (r ^ 2 + a ^ 2) * r ^ 2 * h + 2 * S ^ 2 * h - 5 * h1 * (r ^ 2 + a ^ 2) * r * S - 4 * (r ^ 2 + a ^ 2) * S * h - 4 * r ^ 2 * S * h) / (2 * D * S ^ 3)

@[kerr_tab] def ent36 (a r c S D v h h1 h2 : ℝ) : ℝ :=
  -(c * a ^ 2 * (r ^ 2 + a ^ 2 + 2 * D) * (h1 * S - 4 * r * h) / (2 * D * S ^ 3))

@[kerr_tab] def ent37 (a r c S D v h h1 h2 : ℝ) : ℝ :=
  -((5 * h1 * D * r * S + h1 * r * S * h + 4 * D * S * h + 4 * r ^ 2 * S * h + 2 * S * h ^ 2 - h2 * D * S ^ 2 - h1 * r * S ^ 2 - 12 * D * r ^ 2 * h - 4 * r ^ 2 * h ^ 2 - 2 * S ^ 2 * h) / (2 * S ^ 4))

@[kerr_tab] def ent38 (a r c S D v h h1 h2 : ℝ) : ℝ :=
  a * (5 * h1 * D * r * S + h1 * r * S * h + 4 * D * S * h + 2 * S * h ^ 2 - h2 * D * S ^ 2 - 12 * D * r ^ 2 * h - 4 * r ^ 2 * h ^ 2) * v / (2 * S ^ 4)

@[kerr_tab] def ent39 (a r c S D v h h1 h2 : ℝ) : ℝ :=
  c * a * (3 * (r ^ 2 + a ^ 2) - S) * (h1 * S - 4 * r * h) * v / (2 * S ^ 4)

@[kerr_tab] def ent40 (a r c S D v h h1 h2 : ℝ) : ℝ :=
  -(a * (5 * h1 * r * S + 4 * S * h - h2 * S ^ 2 - 12 * r ^ 2 * h) / (2 * D * S ^ 3))

@[kerr_tab] def ent41 (a r c S D v h h1 h2 : ℝ) : ℝ :=
  c * a * (S - (r ^ 2 + a ^ 2) - 2 * D) * (h1 * S - 4 * r * h) / (2 * D * S ^ 3 * v)

@[kerr_tab] def ent42 (a r c S D v h h1 h2 : ℝ) : ℝ :=
  -(c * a ^ 2 * (2 * (r ^ 2 + a ^ 2) + D) * (h1 * S - 4 * r * h) / (2 * D * S ^ 3))

@[kerr_tab] def ent43 (a r c S D v h h1 h2 : ℝ) : ℝ :=
  -((12 * (r ^ 2 + a ^ 2) * r ^ 2 * h + 6 * S ^ 2 * h - h1 * (r ^ 2 + a ^ 2) * r * S - 8 * (r ^ 2 + a ^ 2) * S * h - 8 * r ^ 2 * S * h) / (2 * S ^ 3 * v))

@[kerr_tab] def ent44 (a r c S D v h h1 h2 : ℝ) : ℝ :=
  c * a * D * (3 * (r ^ 2 + a ^ 2) - 2 * S) * (h1 * S - 4 * r * h) / (2 * S ^ 4)

@[kerr_tab] def ent45 (a r c S D v h h1 h2 : ℝ) : ℝ :=
  (h1 * D * r * S + 8 * D * S * h + 8 * r ^ 2 * S * h + 6 * S * h ^ 2 - 12 * D * r ^ 2 * h - 8 * r ^ 2 * h ^ 2 - 6 * S ^ 2 * h) / (2 * S ^ 4)

@[kerr_tab] def ent46 (a r c S D v h h1 h2 : ℝ) : ℝ :=
  -(a * (h1 * D * r * S + 8 * D * S * h + 6 * S * h ^ 2 - 12 * D * r ^ 2 * h - 8 * r ^ 2 * h ^ 2) * v / (2 * S ^ 4))

@[kerr_tab] def ent47 (a r c S D v h h1 h2 : ℝ) : ℝ :=
  c * a * (2 * S - 2 * (r ^ 2 + a ^ 2) - D) * (h1 * S - 4 * r * h) / (2 * D * S ^ 3 * v)

@[kerr_tab] def ent48 (a r c S D v h h1 h2 : ℝ) : ℝ :=
  a * (h1 * r * S + 8 * S * h - 12 * r ^ 2 * h) / (2 * S ^ 3 * v)

@[kerr_tab] def ent49 (a r c S D v h h1 h2 : ℝ) : ℝ :=
  -(h * a * (h1 * r * S + 2 * S * h - 4 * r ^ 2 * h) * v / (2 * S ^ 4))

@[kerr_tab] def ent50 (a r c S D v h h1 h2 : ℝ) : ℝ :=
  ((r ^ 2 + a ^ 2) ^ 2 + S * D - (r ^ 2 + a ^ 2) * D) * (h1 * r * S + 2 * S * h - 4 * r ^ 2 * h) * v / (2 * S ^ 4)

@[kerr_tab] def ent51 (a r c S D v h h1 h2 : ℝ) : ℝ :=
  (S - h) * (h1 * r * S + 2 * S * h - 4 * r ^ 2 * h) / (2 * S ^ 4)

@[kerr_tab] def ent52 (a r c S D v h h1 h2 : ℝ) : ℝ :=
  h * a * (h1 * r * S + 2 * S * h - 4 * r ^ 2 * h) * v / (2 * S ^ 4)

@[kerr_tab] def ent53 (a r c S D v h h1 h2 : ℝ) : ℝ :=
  c * a * (h1 * S - 4 * r * h) * ((r ^ 2 + a ^ 2) ^ 2 + S * D - (r ^ 2 + a ^ 2) * D) / (2 * D * S ^ 3)

@[kerr_tab] def ent54 (a r c S D v h h1 h2 : ℝ) : ℝ :=
  -((h1 * r * S + 2 * S * h - 4 * r ^ 2 * h) / (2 * D * S ^ 2))

@[kerr_tab] def ent55 (a r c S D v h h1 h2 : ℝ) : ℝ :=
  c * a * (S - h) * (h1 * S - 4 * r * h) / (2 * D * S ^ 3 * v)

@[kerr_tab] def ent56 (a r c S D v h h1 h2 : ℝ) : ℝ :=
  -(a * (r ^ 2 + a ^ 2) * (5 * h1 * r * S + 4 * S * h - h2 * S ^ 2 - 12 * r ^ 2 * h) * v / (2 * D * S ^ 3))

@[kerr_tab] def ent57 (a r c S D v h h1 h2 : ℝ) : ℝ :=
  c * a * (h1 * S - 4 * r * h) * (2 * S * D - (r ^ 2 + a ^ 2) ^ 2 - 2 * (r ^ 2 + a ^ 2) * D) / (2 * D * S ^ 3)

@[kerr_tab] def ent58 (a r c S D v h h1 h2 : ℝ) : ℝ :=
  -(a * (5 * h1 * D * r * S + h1 * r * S * h + 4 * D * S * h + 2 * S * h ^ 2 - h2 * D * S ^ 2 - 12 * D * r ^ 2 * h - 4 * r ^ 2 * h ^ 2) * v / (2 * S ^ 4))

@[kerr_tab] def ent59 (a r c S D v h h1 h2 : ℝ) : ℝ :=
  (h2 * S ^ 3 * D + h1 * (r ^ 2 + a ^ 2) ^ 2 * r * S + 4 * h1 * (r ^ 2 + a ^ 2) * r * S * D + 2 * (r ^ 2 + a ^ 2) ^ 3 * S + 8 * (r ^ 2 + a ^ 2) * r ^ 2 * S * D + 8 * (r ^ 2 + a ^ 2) * r ^ 2 * D ^ 2 + 2 * S ^ 2 * D ^ 2 - h2 * (r ^ 2 + a ^ 2) * S ^ 2 * D - 4 * h1 * r * S ^ 2 * D - 4 * (r ^ 2 + a ^ 2) ^ 3 * r ^ 2 - 4 * (r ^ 2 + a ^ 2) ^ 2 * r ^ 2 * D - 2 * (r ^ 2 + a ^ 2) * S ^ 2 * D - 2 * (r ^ 2 + a ^ 2) * S * D ^ 2 - 8 * r ^ 2 * S * D ^ 2) * v / (2 * S ^ 4)

@[kerr_tab] def ent60 (a r c S D v h h1 h2 : ℝ) : ℝ :=
  -(c * a * (3 * (r ^ 2 + a ^ 2) - 2 * S) * (h1 * S - 4 * r * h) * v / (2 * S ^ 4))

@[kerr_tab] def ent61 (a r c S D v h h1 h2 : ℝ) : ℝ :=
  3 * c * a ^ 2 * (r ^ 2 + a ^ 2) * (h1 * S - 4 * r * h) * v ^ 2 / (2 * S ^ 4)

@[kerr_tab] def ent62 (a r c S D v h h1 h2 : ℝ) : ℝ :=
  (h2 * (r ^ 2 + a ^ 2) * S ^ 2 + 4 * h1 * r * S ^ 2 + 12 * (r ^ 2 + a ^ 2) * r ^ 2 * h + 2 * S ^ 2 * h - h2 * S ^ 3 - 5 * h1 * (r ^ 2 + a ^ 2) * r * S - 4 * (r ^ 2 + a ^ 2) * S * h - 8 * r ^ 2 * S * h) / (2 * D * S ^ 3)

@[kerr_tab] def ent63 (a r c S D v h h1 h2 : ℝ) : ℝ :=
  c * a * (h1 * S - 4 * r * h) * (S * D - 2 * (r ^ 2 + a ^ 2) ^ 2 - (r ^ 2 + a ^ 2) * D) / (2 * D * S ^ 3)

@[kerr_tab] def ent64 (a r c S D v h h1 h2 : ℝ) : ℝ :=
  a * (r ^ 2 + a ^ 2) * (h1 * r * S + 8 * S * h - 12 * r ^ 2 * h) / (2 * S ^ 3)

@[kerr_tab] def ent65 (a r c S D v h h1 h2 : ℝ) : ℝ :=
  -(c * a * D * (3 * (r ^ 2 + a ^ 2) - S) * (h1 * S - 4 * r * h) / (2 * S ^ 4))

@[kerr_tab] def ent66 (a r c S D v h h1 h2 : ℝ) : ℝ :=
  3 * c * a ^ 2 * D * (r ^ 2 + a ^ 2) * (h1 * S - 4 * r * h) * v / (2 * S ^ 4)

@[kerr_tab] def ent67 (a r c S D v h h1 h2 : ℝ) : ℝ :=
  a * (h1 * D * r * S + 8 * D * S * h + 6 * S * h ^ 2 - 12 * D * r ^ 2 * h - 8 * r ^ 2 * h ^ 2) * v / (2 * S ^ 4)

@[kerr_tab] def ent68 (a r c S D v h h1 h2 : ℝ) : ℝ :=
  -((h1 * D ^ 2 * r * S + h1 * D * r * S * h + 8 * D ^ 2 * S * h + 4 * D * r ^ 2 * S * h + 14 * D * S * h ^ 2 + 6 * S * h ^ 3 - h1 * D * r * S ^ 2 - 12 * D ^ 2 * r ^ 2 * h - 20 * D * r ^ 2 * h ^ 2 - 2 * D * S ^ 2 * h - 8 * r ^ 2 * h ^ 3) * v / (2 * S ^ 4))

@[kerr_tab] def ent69 (a r c S D v h h1 h2 : ℝ) : ℝ :=
  -((h1 * r * S ^ 2 + 12 * (r ^ 2 + a ^ 2) * r ^ 2 * h + 2 * S ^ 2 * h - h1 * (r ^ 2 + a ^ 2) * r * S - 8 * (r ^ 2 + a ^ 2) * S * h - 4 * r ^ 2 * S * h) / (2 * S ^ 3 * v))

/-- `∂_r g_{ij}`. -/
@[kerr_tab] def gTr (a r c S D v h h1 : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
    !![(h1 * S - 2 * r * h) / S ^ 2, 0, 0, -(a * (h1 * S - 2 * r * h) * v / S ^ 2);
      0, -((2 * r * S - h1 * S - 2 * r * D) / D ^ 2), 0, 0;
      0, 0, 2 * r / v, 0;
      -(a * (h1 * S - 2 * r * h) * v / S ^ 2), 0, 0, ent1 a r c S D v h h1 0]

/-- `∂_c g_{ij}`. -/
@[kerr_tab] def gTc (a r c S D v h : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
    !![-(2 * h * c * a ^ 2 / S ^ 2), 0, 0, 2 * h * c * a * (r ^ 2 + a ^ 2) / S ^ 2;
      0, 2 * c * a ^ 2 / D, 0, 0;
      0, 0, 2 * c * (r ^ 2 + a ^ 2) / v ^ 2, 0;
      2 * h * c * a * (r ^ 2 + a ^ 2) / S ^ 2, 0, 0, ent2 a r c S D v h 0 0]

/-- The Christoffel symbols `Γ^l_{ij}`, at `l i j`. -/
@[kerr_tab] def Gm (a r c S D v h h1 : ℝ) : Fin 4 → Matrix (Fin 4) (Fin 4) ℝ :=
  ![
    !![0, -((r ^ 2 + a ^ 2) * (h1 * S - 2 * r * h) / (2 * D * S ^ 2)), h * c * a ^ 2 / S ^ 2, 0;
      -((r ^ 2 + a ^ 2) * (h1 * S - 2 * r * h) / (2 * D * S ^ 2)), 0, 0, ent3 a r c S D v h h1 0;
      h * c * a ^ 2 / S ^ 2, 0, 0, -(h * c * a ^ 3 * v / S ^ 2);
      0, ent3 a r c S D v h h1 0, -(h * c * a ^ 3 * v / S ^ 2), 0],
    !![-(D * (h1 * S - 2 * r * h) / (2 * S ^ 3)), 0, 0, a * D * (h1 * S - 2 * r * h) * v / (2 * S ^ 3);
      0, -((2 * r * S - h1 * S - 2 * r * D) / (2 * D * S)), c * a ^ 2 / S, 0;
      0, c * a ^ 2 / S, -(r * D / (S * v)), 0;
      a * D * (h1 * S - 2 * r * h) * v / (2 * S ^ 3), 0, 0, ent4 a r c S D v h h1 0],
    !![h * c * a ^ 2 * v / S ^ 3, 0, 0, -(h * c * a * (r ^ 2 + a ^ 2) * v / S ^ 3);
      0, -(c * a ^ 2 * v / (D * S)), r / S, 0;
      0, r / S, c * (r ^ 2 + a ^ 2) / (S * v), 0;
      -(h * c * a * (r ^ 2 + a ^ 2) * v / S ^ 3), 0, 0, ent5 a r c S D v h h1 0],
    !![0, -(a * (h1 * S - 2 * r * h) / (2 * D * S ^ 2)), h * c * a / (S ^ 2 * v), 0;
      -(a * (h1 * S - 2 * r * h) / (2 * D * S ^ 2)), 0, 0, ent6 a r c S D v h h1 0;
      h * c * a / (S ^ 2 * v), 0, 0, -(c * ((r ^ 2 + a ^ 2) * h + S ^ 2 - S * h) / (S ^ 2 * v));
      0, ent6 a r c S D v h h1 0, -(c * ((r ^ 2 + a ^ 2) * h + S ^ 2 - S * h) / (S ^ 2 * v)), 0]]

/-- `∂_r Γ^l_{ij}`. -/
@[kerr_tab] def Gmr (a r c S D v h h1 h2 : ℝ) : Fin 4 → Matrix (Fin 4) (Fin 4) ℝ :=
  ![
    !![0, ent7 a r c S D v h h1 h2, c * a ^ 2 * (h1 * S - 4 * r * h) / S ^ 3, 0;
      ent7 a r c S D v h h1 h2, 0, 0, ent8 a r c S D v h h1 h2;
      c * a ^ 2 * (h1 * S - 4 * r * h) / S ^ 3, 0, 0, -(c * a ^ 3 * (h1 * S - 4 * r * h) * v / S ^ 3);
      0, ent8 a r c S D v h h1 h2, -(c * a ^ 3 * (h1 * S - 4 * r * h) * v / S ^ 3), 0],
    !![ent9 a r c S D v h h1 h2, 0, 0, ent10 a r c S D v h h1 h2;
      0, ent11 a r c S D v h h1 h2, -(2 * c * r * a ^ 2 / S ^ 2), 0;
      0, -(2 * c * r * a ^ 2 / S ^ 2), ent12 a r c S D v h h1 h2, 0;
      ent10 a r c S D v h h1 h2, 0, 0, ent13 a r c S D v h h1 h2],
    !![c * a ^ 2 * (h1 * S - 6 * r * h) * v / S ^ 4, 0, 0, ent14 a r c S D v h h1 h2;
      0, ent15 a r c S D v h h1 h2, -((r - c * a) * (c * a + r) / S ^ 2), 0;
      0, -((r - c * a) * (c * a + r) / S ^ 2), -(2 * c * r * a ^ 2 / S ^ 2), 0;
      ent14 a r c S D v h h1 h2, 0, 0, ent16 a r c S D v h h1 h2],
    !![0, ent17 a r c S D v h h1 h2, c * a * (h1 * S - 4 * r * h) / (S ^ 3 * v), 0;
      ent17 a r c S D v h h1 h2, 0, 0, ent18 a r c S D v h h1 h2;
      c * a * (h1 * S - 4 * r * h) / (S ^ 3 * v), 0, 0, -(c * a ^ 2 * (h1 * S - 4 * r * h) / S ^ 3);
      0, ent18 a r c S D v h h1 h2, -(c * a ^ 2 * (h1 * S - 4 * r * h) / S ^ 3), 0]]

/-- `∂_c Γ^l_{ij}`. -/
@[kerr_tab] def Gmc (a r c S D v h h1 : ℝ) : Fin 4 → Matrix (Fin 4) (Fin 4) ℝ :=
  ![
    !![0, ent19 a r c S D v h h1 0, -(h * a ^ 2 * (3 * S - 4 * r ^ 2) / S ^ 3), 0;
      ent19 a r c S D v h h1 0, 0, 0, ent20 a r c S D v h h1 0;
      -(h * a ^ 2 * (3 * S - 4 * r ^ 2) / S ^ 3), 0, 0, ent21 a r c S D v h h1 0;
      0, ent20 a r c S D v h h1 0, ent21 a r c S D v h h1 0, 0],
    !![2 * c * a ^ 2 * D * (h1 * S - 3 * r * h) / S ^ 4, 0, 0, ent22 a r c S D v h h1 0;
      0, -(2 * c * r * a ^ 2 / S ^ 2), a ^ 2 * (r - c * a) * (c * a + r) / S ^ 2, 0;
      0, a ^ 2 * (r - c * a) * (c * a + r) / S ^ 2, 2 * c * r * D * (r ^ 2 + a ^ 2 - 2 * S) / (S ^ 2 * v ^ 2), 0;
      ent22 a r c S D v h h1 0, 0, 0, ent23 a r c S D v h h1 0],
    !![ent24 a r c S D v h h1 0, 0, 0, ent25 a r c S D v h h1 0;
      0, ent26 a r c S D v h h1 0, -(2 * c * r * a ^ 2 / S ^ 2), 0;
      0, -(2 * c * r * a ^ 2 / S ^ 2), ent27 a r c S D v h h1 0, 0;
      ent25 a r c S D v h h1 0, 0, 0, ent28 a r c S D v h h1 0],
    !![0, c * a ^ 3 * (h1 * S - 4 * r * h) / (D * S ^ 3), ent29 a r c S D v h h1 0, 0;
      c * a ^ 3 * (h1 * S - 4 * r * h) / (D * S ^ 3), 0, 0, ent30 a r c S D v h h1 0;
      ent29 a r c S D v h h1 0, 0, 0, ent31 a r c S D v h h1 0;
      0, ent30 a r c S D v h h1 0, ent31 a r c S D v h h1 0, 0]]

/-- The Ricci tensor `R_{kj}`. -/
@[kerr_tab] def RicT (a r c S D v h h1 h2 : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
    !![ent32 a r c S D v h h1 h2, 0, 0, ent33 a r c S D v h h1 h2;
      0, (h2 * S + 2 * h - 2 * h1 * r) / (2 * D * S), 0, 0;
      0, 0, -((h - h1 * r) / (S * v)), 0;
      ent33 a r c S D v h h1 h2, 0, 0, ent34 a r c S D v h h1 h2]

/-- The Riemann components `R^l_{k01}`, at `l k`. -/
@[kerr_tab] def R01 (a r c S D v h h1 h2 : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
    !![0, ent35 a r c S D v h h1 h2, ent36 a r c S D v h h1 h2, 0;
      ent37 a r c S D v h h1 h2, 0, 0, ent38 a r c S D v h h1 h2;
      -(3 * c * a ^ 2 * (h1 * S - 4 * r * h) * v / (2 * S ^ 4)), 0, 0, ent39 a r c S D v h h1 h2;
      0, ent40 a r c S D v h h1 h2, ent41 a r c S D v h h1 h2, 0]

/-- The Riemann components `R^l_{k02}`, at `l k`. -/
@[kerr_tab] def R02 (a r c S D v h h1 h2 : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
    !![0, ent42 a r c S D v h h1 h2, ent43 a r c S D v h h1 h2, 0;
      -(3 * c * a ^ 2 * D * (h1 * S - 4 * r * h) / (2 * S ^ 4)), 0, 0, ent44 a r c S D v h h1 h2;
      ent45 a r c S D v h h1 h2, 0, 0, ent46 a r c S D v h h1 h2;
      0, ent47 a r c S D v h h1 h2, ent48 a r c S D v h h1 h2, 0]

/-- The Riemann components `R^l_{k03}`, at `l k`. -/
@[kerr_tab] def R03 (a r c S D v h h1 h2 : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
    !![ent49 a r c S D v h h1 h2, 0, 0, ent50 a r c S D v h h1 h2;
      0, 0, -(c * a * D * (h1 * S - 4 * r * h) / (2 * S ^ 3)), 0;
      0, c * a * (h1 * S - 4 * r * h) * v / (2 * S ^ 3), 0, 0;
      ent51 a r c S D v h h1 h2, 0, 0, ent52 a r c S D v h h1 h2]

/-- The Riemann components `R^l_{k12}`, at `l k`. -/
@[kerr_tab] def R12 (a r c S D v h h1 h2 : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
    !![-(h * c * a ^ 2 * (h1 * S - 4 * r * h) / (2 * D * S ^ 3)), 0, 0, ent53 a r c S D v h h1 h2;
      0, 0, (h1 * r * S + 2 * S * h - 4 * r ^ 2 * h) / (2 * S ^ 2 * v), 0;
      0, ent54 a r c S D v h h1 h2, 0, 0;
      ent55 a r c S D v h h1 h2, 0, 0, h * c * a ^ 2 * (h1 * S - 4 * r * h) / (2 * D * S ^ 3)]

/-- The Riemann components `R^l_{k13}`, at `l k`. -/
@[kerr_tab] def R13 (a r c S D v h h1 h2 : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
    !![0, ent56 a r c S D v h h1 h2, ent57 a r c S D v h h1 h2, 0;
      ent58 a r c S D v h h1 h2, 0, 0, ent59 a r c S D v h h1 h2;
      ent60 a r c S D v h h1 h2, 0, 0, ent61 a r c S D v h h1 h2;
      0, ent62 a r c S D v h h1 h2, ent36 a r c S D v h h1 h2, 0]

/-- The Riemann components `R^l_{k23}`, at `l k`. -/
@[kerr_tab] def R23 (a r c S D v h h1 h2 : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
    !![0, ent63 a r c S D v h h1 h2, ent64 a r c S D v h h1 h2, 0;
      ent65 a r c S D v h h1 h2, 0, 0, ent66 a r c S D v h h1 h2;
      ent67 a r c S D v h h1 h2, 0, 0, ent68 a r c S D v h h1 h2;
      0, ent42 a r c S D v h h1 h2, ent69 a r c S D v h h1 h2, 0]

/-- The Riemann tensor `R^l_{kij}`, at `i j l k`. -/
def RmT (a r c S D v h h1 h2 : ℝ) : Fin 4 → Fin 4 → Matrix (Fin 4) (Fin 4) ℝ :=
  ![
    ![0, R01 a r c S D v h h1 h2, R02 a r c S D v h h1 h2, R03 a r c S D v h h1 h2],
    ![-R01 a r c S D v h h1 h2, 0, R12 a r c S D v h h1 h2, R13 a r c S D v h h1 h2],
    ![-R02 a r c S D v h h1 h2, -R12 a r c S D v h h1 h2, 0, R23 a r c S D v h h1 h2],
    ![-R03 a r c S D v h h1 h2, -R13 a r c S D v h h1 h2, -R23 a r c S D v h h1 h2, 0]]

end RH.GravityLaw.KerrVacuum
