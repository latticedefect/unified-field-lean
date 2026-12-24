import Vendor.Whole.Dec24.GravityLaw.KerrVacuum.Rel

/-!
# The partials of the metric table

Each entry of the metric table `gT` of the Kerr ansatz, as a function on the chart, has the partials of the tables `gTr` and `gTc`.

On the proof path: these partials enter the Christoffel symbols of the Kerr ansatz.
-/

set_option autoImplicit false
set_option linter.unusedVariables false

noncomputable section

namespace RH.GravityLaw.KerrVacuum

variable {a h2 : ℝ} {S D v h h1 : Coord 4 → ℝ} {p : Coord 4}

theorem jet_g00 (J : Jets a h2 S D v h h1 p) : Jet (fun q => (-1) + h q / S q) p
    ((h1 p * S p - 2 * p 1 * h p) / S p ^ 2)
    (-(2 * h p * p 2 * a ^ 2 / S p ^ 2)) :=
  Jet.congr ((Jet.const 1 p).neg.add (J.h.div J.S (by have := J.S0; have := J.D0; have := J.v0; positivity)))
    (by kfin J.rel) (by kfin J.rel)

theorem jet_g11 (J : Jets a h2 S D v h h1 p) : Jet (fun q => S q / D q) p
    (-((2 * p 1 * S p - h1 p * S p - 2 * p 1 * D p) / D p ^ 2))
    (2 * p 2 * a ^ 2 / D p) :=
  Jet.congr (J.S.div J.D (by have := J.S0; have := J.D0; have := J.v0; positivity))
    (by kfin J.rel) (by kfin J.rel)

theorem jet_g22 (J : Jets a h2 S D v h h1 p) : Jet (fun q => S q / v q) p
    (2 * p 1 / v p)
    (2 * p 2 * (p 1 ^ 2 + a ^ 2) / v p ^ 2) :=
  Jet.congr (J.S.div J.v (by have := J.S0; have := J.D0; have := J.v0; positivity))
    (by kfin J.rel) (by kfin J.rel)

theorem jet_g03 (J : Jets a h2 S D v h h1 p) : Jet (fun q => (-(a * h q * v q)) / S q) p
    (-(a * (h1 p * S p - 2 * p 1 * h p) * v p / S p ^ 2))
    (2 * h p * p 2 * a * (p 1 ^ 2 + a ^ 2) / S p ^ 2) :=
  Jet.congr ((((Jet.const a p).mul J.h).mul J.v).neg.div J.S (by have := J.S0; have := J.D0; have := J.v0; positivity))
    (by kfin J.rel) (by kfin J.rel)

theorem jet_g33 (J : Jets a h2 S D v h h1 p) : Jet (fun q => v q * (q 1 ^ 2 + a ^ 2 + a ^ 2 * h q * v q / S q)) p
    (-((h1 p * S p ^ 2 + 2 * p 1 * (p 1 ^ 2 + a ^ 2) * h p - h1 p * (p 1 ^ 2 + a ^ 2) * S p - 2 * p 1 * S p ^ 2 - 2 * p 1 * S p * h p) * v p / S p ^ 2))
    (-(2 * p 2 * ((p 1 ^ 2 + a ^ 2) ^ 3 + S p ^ 2 * D p - (p 1 ^ 2 + a ^ 2) ^ 2 * D p) / S p ^ 2)) :=
  Jet.congr (J.v.mul (((Jet.r p).pow2.add (Jet.const a p).pow2).add ((((Jet.const a p).pow2.mul J.h).mul J.v).div J.S (by have := J.S0; have := J.D0; have := J.v0; positivity))))
    (by kfin J.rel) (by kfin J.rel)

/-- **The partials of every component of the metric table.** -/
theorem jet_gT (J : Jets a h2 S D v h h1 p) (i j : Fin 4) :
    Jet (fun q => gT a (q 1) (q 2) (S q) (D q) (v q) (h q) i j) p
      (gTr a (p 1) (p 2) (S p) (D p) (v p) (h p) (h1 p) i j)
      (gTc a (p 1) (p 2) (S p) (D p) (v p) (h p) i j) := by
  fin_cases i <;> fin_cases j
  exacts [jet_g00 J, Jet.const 0 p, Jet.const 0 p, jet_g03 J,
    Jet.const 0 p, jet_g11 J, Jet.const 0 p, Jet.const 0 p,
    Jet.const 0 p, Jet.const 0 p, jet_g22 J, Jet.const 0 p,
    jet_g03 J, Jet.const 0 p, Jet.const 0 p, jet_g33 J]

end RH.GravityLaw.KerrVacuum
