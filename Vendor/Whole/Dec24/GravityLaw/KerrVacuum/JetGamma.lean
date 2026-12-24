import Vendor.Whole.Dec24.GravityLaw.KerrVacuum.Rel

/-!
# The partials of the Christoffel table

Each entry of the Christoffel table `Gm` of the Kerr ansatz, as a function on the chart, has the partials of the tables `Gmr` and `Gmc`.

On the proof path: these partials enter the Riemann tensor of the Kerr ansatz.
-/

set_option autoImplicit false
set_option linter.unusedVariables false

noncomputable section

namespace RH.GravityLaw.KerrVacuum

variable {a h2 : ℝ} {S D v h h1 : Coord 4 → ℝ} {p : Coord 4}

theorem jet_001 (J : Jets a h2 S D v h h1 p) : Jet (fun q => -((q 1 ^ 2 + a ^ 2) * (h1 q * S q - 2 * q 1 * h q) / (2 * D q * S q ^ 2))) p
    (-((h2 * (p 1 ^ 2 + a ^ 2) ^ 2 * S p ^ 2 + h1 p ^ 2 * (p 1 ^ 2 + a ^ 2) * S p ^ 2 + 2 * h1 p * (p 1 ^ 2 + a ^ 2) * p 1 * S p * h p + 8 * (p 1 ^ 2 + a ^ 2) ^ 2 * p 1 ^ 2 * h p + 2 * (p 1 ^ 2 + a ^ 2) * S p * h p ^ 2 + 4 * p 1 ^ 2 * S p * h p ^ 2 - h2 * (p 1 ^ 2 + a ^ 2) * S p ^ 2 * h p - 4 * h1 p * (p 1 ^ 2 + a ^ 2) ^ 2 * p 1 * S p - 2 * h1 p * p 1 * S p ^ 2 * h p - 2 * (p 1 ^ 2 + a ^ 2) ^ 2 * S p * h p - 8 * (p 1 ^ 2 + a ^ 2) * p 1 ^ 2 * h p ^ 2) / (2 * D p ^ 2 * S p ^ 3)))
    (p 2 * a ^ 2 * (p 1 ^ 2 + a ^ 2) * (h1 p * S p - 4 * p 1 * h p) / (D p * S p ^ 3)) :=
  Jet.congr ((((Jet.r p).pow2.add (Jet.const a p).pow2).mul ((J.h1.mul J.S).sub (((Jet.const 2 p).mul (Jet.r p)).mul J.h))).div (((Jet.const 2 p).mul J.D).mul J.S.pow2) (by have := J.S0; have := J.D0; have := J.v0; positivity)).neg
    (by kfin J.rel) (by kfin J.rel)

theorem jet_002 (J : Jets a h2 S D v h h1 p) : Jet (fun q => h q * q 2 * a ^ 2 / S q ^ 2) p
    (p 2 * a ^ 2 * (h1 p * S p - 4 * p 1 * h p) / S p ^ 3)
    (-(h p * a ^ 2 * (3 * S p - 4 * p 1 ^ 2) / S p ^ 3)) :=
  Jet.congr (((J.h.mul (Jet.c p)).mul (Jet.const a p).pow2).div J.S.pow2 (by have := J.S0; have := J.D0; have := J.v0; positivity))
    (by kfin J.rel) (by kfin J.rel)

theorem jet_013 (J : Jets a h2 S D v h h1 p) : Jet (fun q => a * (h1 q * (q 1 ^ 2 + a ^ 2) * S q - 2 * q 1 * (q 1 ^ 2 + a ^ 2) * h q - 2 * q 1 * S q * h q) * v q / (2 * D q * S q ^ 2)) p
    (a * (h2 * (p 1 ^ 2 + a ^ 2) ^ 2 * S p ^ 2 + h1 p ^ 2 * (p 1 ^ 2 + a ^ 2) * S p ^ 2 + 2 * h1 p * (p 1 ^ 2 + a ^ 2) * p 1 * S p * h p + 8 * (p 1 ^ 2 + a ^ 2) ^ 2 * p 1 ^ 2 * h p + 4 * (p 1 ^ 2 + a ^ 2) * p 1 ^ 2 * S p * h p + 2 * (p 1 ^ 2 + a ^ 2) * S p * h p ^ 2 + 4 * p 1 ^ 2 * S p ^ 2 * h p + 2 * S p ^ 2 * h p ^ 2 - h2 * (p 1 ^ 2 + a ^ 2) * S p ^ 2 * h p - 4 * h1 p * (p 1 ^ 2 + a ^ 2) ^ 2 * p 1 * S p - 2 * h1 p * (p 1 ^ 2 + a ^ 2) * p 1 * S p ^ 2 - 2 * h1 p * p 1 * S p ^ 2 * h p - 2 * (p 1 ^ 2 + a ^ 2) ^ 2 * S p * h p - 8 * (p 1 ^ 2 + a ^ 2) * p 1 ^ 2 * h p ^ 2 - 2 * (p 1 ^ 2 + a ^ 2) * S p ^ 2 * h p) * v p / (2 * D p ^ 2 * S p ^ 3))
    (-(p 2 * a * (p 1 ^ 2 + a ^ 2) ^ 2 * (h1 p * S p - 4 * p 1 * h p) / (D p * S p ^ 3))) :=
  Jet.congr ((((Jet.const a p).mul ((((J.h1.mul ((Jet.r p).pow2.add (Jet.const a p).pow2)).mul J.S).sub ((((Jet.const 2 p).mul (Jet.r p)).mul ((Jet.r p).pow2.add (Jet.const a p).pow2)).mul J.h)).sub ((((Jet.const 2 p).mul (Jet.r p)).mul J.S).mul J.h))).mul J.v).div (((Jet.const 2 p).mul J.D).mul J.S.pow2) (by have := J.S0; have := J.D0; have := J.v0; positivity))
    (by kfin J.rel) (by kfin J.rel)

theorem jet_023 (J : Jets a h2 S D v h h1 p) : Jet (fun q => -(h q * q 2 * a ^ 3 * v q / S q ^ 2)) p
    (-(p 2 * a ^ 3 * (h1 p * S p - 4 * p 1 * h p) * v p / S p ^ 3))
    (-(h p * a ^ 3 * (p 2 ^ 2 * S p + S p - 4 * p 2 ^ 2 * (p 1 ^ 2 + a ^ 2)) / S p ^ 3)) :=
  Jet.congr ((((J.h.mul (Jet.c p)).mul (Jet.const a p).pow3).mul J.v).div J.S.pow2 (by have := J.S0; have := J.D0; have := J.v0; positivity)).neg
    (by kfin J.rel) (by kfin J.rel)

theorem jet_100 (J : Jets a h2 S D v h h1 p) : Jet (fun q => -(D q * (h1 q * S q - 2 * q 1 * h q) / (2 * S q ^ 3))) p
    ((h1 p ^ 2 * S p ^ 2 + 6 * h1 p * D p * p 1 * S p + 2 * D p * S p * h p + 4 * p 1 ^ 2 * S p * h p - h2 * D p * S p ^ 2 - 2 * h1 p * p 1 * S p ^ 2 - 2 * h1 p * p 1 * S p * h p - 12 * D p * p 1 ^ 2 * h p) / (2 * S p ^ 4))
    (2 * p 2 * a ^ 2 * D p * (h1 p * S p - 3 * p 1 * h p) / S p ^ 4) :=
  Jet.congr ((J.D.mul ((J.h1.mul J.S).sub (((Jet.const 2 p).mul (Jet.r p)).mul J.h))).div ((Jet.const 2 p).mul J.S.pow3) (by have := J.S0; have := J.D0; have := J.v0; positivity)).neg
    (by kfin J.rel) (by kfin J.rel)

theorem jet_103 (J : Jets a h2 S D v h h1 p) : Jet (fun q => a * D q * (h1 q * S q - 2 * q 1 * h q) * v q / (2 * S q ^ 3)) p
    (-(a * (h1 p ^ 2 * S p ^ 2 + 6 * h1 p * D p * p 1 * S p + 2 * D p * S p * h p + 4 * p 1 ^ 2 * S p * h p - h2 * D p * S p ^ 2 - 2 * h1 p * p 1 * S p ^ 2 - 2 * h1 p * p 1 * S p * h p - 12 * D p * p 1 ^ 2 * h p) * v p / (2 * S p ^ 4)))
    (p 2 * a * D p * (h1 p * S p ^ 2 + 6 * p 1 * (p 1 ^ 2 + a ^ 2) * h p - 2 * h1 p * (p 1 ^ 2 + a ^ 2) * S p - 4 * p 1 * S p * h p) / S p ^ 4) :=
  Jet.congr (((((Jet.const a p).mul J.D).mul ((J.h1.mul J.S).sub (((Jet.const 2 p).mul (Jet.r p)).mul J.h))).mul J.v).div ((Jet.const 2 p).mul J.S.pow3) (by have := J.S0; have := J.D0; have := J.v0; positivity))
    (by kfin J.rel) (by kfin J.rel)

theorem jet_111 (J : Jets a h2 S D v h h1 p) : Jet (fun q => -((2 * q 1 * S q - h1 q * S q - 2 * q 1 * D q) / (2 * D q * S q))) p
    ((h2 * S p ^ 2 * D p + h1 p ^ 2 * S p ^ 2 + 4 * p 1 ^ 2 * S p ^ 2 + 2 * S p * D p ^ 2 - 4 * h1 p * p 1 * S p ^ 2 - 4 * p 1 ^ 2 * D p ^ 2 - 2 * S p ^ 2 * D p) / (2 * D p ^ 2 * S p ^ 2))
    (-(2 * p 2 * p 1 * a ^ 2 / S p ^ 2)) :=
  Jet.congr ((((((Jet.const 2 p).mul (Jet.r p)).mul J.S).sub (J.h1.mul J.S)).sub (((Jet.const 2 p).mul (Jet.r p)).mul J.D)).div (((Jet.const 2 p).mul J.D).mul J.S) (by have := J.S0; have := J.D0; have := J.v0; positivity)).neg
    (by kfin J.rel) (by kfin J.rel)

theorem jet_112 (J : Jets a h2 S D v h h1 p) : Jet (fun q => q 2 * a ^ 2 / S q) p
    (-(2 * p 2 * p 1 * a ^ 2 / S p ^ 2))
    (a ^ 2 * (p 1 - p 2 * a) * (p 2 * a + p 1) / S p ^ 2) :=
  Jet.congr (((Jet.c p).mul (Jet.const a p).pow2).div J.S (by have := J.S0; have := J.D0; have := J.v0; positivity))
    (by kfin J.rel) (by kfin J.rel)

theorem jet_122 (J : Jets a h2 S D v h h1 p) : Jet (fun q => -(q 1 * D q / (S q * v q))) p
    (-((2 * p 1 ^ 2 * S p + S p * D p - h1 p * p 1 * S p - 2 * p 1 ^ 2 * D p) / (S p ^ 2 * v p)))
    (2 * p 2 * p 1 * D p * (p 1 ^ 2 + a ^ 2 - 2 * S p) / (S p ^ 2 * v p ^ 2)) :=
  Jet.congr (((Jet.r p).mul J.D).div (J.S.mul J.v) (by have := J.S0; have := J.D0; have := J.v0; positivity)).neg
    (by kfin J.rel) (by kfin J.rel)

theorem jet_133 (J : Jets a h2 S D v h h1 p) : Jet (fun q => D q * (h1 q * S q ^ 2 + 2 * q 1 * (q 1 ^ 2 + a ^ 2) * h q - h1 q * (q 1 ^ 2 + a ^ 2) * S q - 2 * q 1 * S q ^ 2 - 2 * q 1 * S q * h q) * v q / (2 * S q ^ 3)) p
    ((h2 * S p ^ 3 * D p + h1 p ^ 2 * (p 1 ^ 2 + a ^ 2) * S p ^ 2 + 8 * h1 p * (p 1 ^ 2 + a ^ 2) * p 1 * S p * D p + 4 * h1 p * p 1 * S p ^ 3 + 4 * (p 1 ^ 2 + a ^ 2) ^ 2 * p 1 ^ 2 * S p + 2 * (p 1 ^ 2 + a ^ 2) ^ 2 * S p * D p + 8 * (p 1 ^ 2 + a ^ 2) * p 1 ^ 2 * S p * D p + 12 * (p 1 ^ 2 + a ^ 2) * p 1 ^ 2 * D p ^ 2 + 8 * p 1 ^ 2 * S p ^ 2 * D p + 2 * S p ^ 2 * D p ^ 2 - h2 * (p 1 ^ 2 + a ^ 2) * S p ^ 2 * D p - h1 p ^ 2 * S p ^ 3 - 2 * h1 p * (p 1 ^ 2 + a ^ 2) ^ 2 * p 1 * S p - 8 * h1 p * p 1 * S p ^ 2 * D p - 12 * (p 1 ^ 2 + a ^ 2) ^ 2 * p 1 ^ 2 * D p - 4 * (p 1 ^ 2 + a ^ 2) * p 1 ^ 2 * S p ^ 2 - 2 * (p 1 ^ 2 + a ^ 2) * S p ^ 2 * D p - 2 * (p 1 ^ 2 + a ^ 2) * S p * D p ^ 2 - 4 * p 1 ^ 2 * S p ^ 3 - 12 * p 1 ^ 2 * S p * D p ^ 2 - 2 * S p ^ 3 * D p) * v p / (2 * S p ^ 4))
    (-(2 * p 2 * D p * (h1 p * (p 1 ^ 2 + a ^ 2) * S p ^ 2 + 3 * p 1 * (p 1 ^ 2 + a ^ 2) ^ 2 * h p + p 1 * S p ^ 2 * h p - h1 p * (p 1 ^ 2 + a ^ 2) ^ 2 * S p - p 1 * (p 1 ^ 2 + a ^ 2) * S p ^ 2 - 4 * p 1 * (p 1 ^ 2 + a ^ 2) * S p * h p) / S p ^ 4)) :=
  Jet.congr (((J.D.mul (((((J.h1.mul J.S.pow2).add ((((Jet.const 2 p).mul (Jet.r p)).mul ((Jet.r p).pow2.add (Jet.const a p).pow2)).mul J.h)).sub ((J.h1.mul ((Jet.r p).pow2.add (Jet.const a p).pow2)).mul J.S)).sub (((Jet.const 2 p).mul (Jet.r p)).mul J.S.pow2)).sub ((((Jet.const 2 p).mul (Jet.r p)).mul J.S).mul J.h))).mul J.v).div ((Jet.const 2 p).mul J.S.pow3) (by have := J.S0; have := J.D0; have := J.v0; positivity))
    (by kfin J.rel) (by kfin J.rel)

theorem jet_200 (J : Jets a h2 S D v h h1 p) : Jet (fun q => h q * q 2 * a ^ 2 * v q / S q ^ 3) p
    (p 2 * a ^ 2 * (h1 p * S p - 6 * p 1 * h p) * v p / S p ^ 4)
    (h p * a ^ 2 * (3 * p 2 ^ 2 * S p + S p - 6 * p 2 ^ 2 * (p 1 ^ 2 + a ^ 2)) / S p ^ 4) :=
  Jet.congr ((((J.h.mul (Jet.c p)).mul (Jet.const a p).pow2).mul J.v).div J.S.pow3 (by have := J.S0; have := J.D0; have := J.v0; positivity))
    (by kfin J.rel) (by kfin J.rel)

theorem jet_203 (J : Jets a h2 S D v h h1 p) : Jet (fun q => -(h q * q 2 * a * (q 1 ^ 2 + a ^ 2) * v q / S q ^ 3)) p
    (-(p 2 * a * (h1 p * (p 1 ^ 2 + a ^ 2) * S p + 2 * p 1 * S p * h p - 6 * p 1 * (p 1 ^ 2 + a ^ 2) * h p) * v p / S p ^ 4))
    (-(h p * a * (p 1 ^ 2 + a ^ 2) * (3 * p 2 ^ 2 * S p + S p - 6 * p 2 ^ 2 * (p 1 ^ 2 + a ^ 2)) / S p ^ 4)) :=
  Jet.congr (((((J.h.mul (Jet.c p)).mul (Jet.const a p)).mul ((Jet.r p).pow2.add (Jet.const a p).pow2)).mul J.v).div J.S.pow3 (by have := J.S0; have := J.D0; have := J.v0; positivity)).neg
    (by kfin J.rel) (by kfin J.rel)

theorem jet_211 (J : Jets a h2 S D v h h1 p) : Jet (fun q => -(q 2 * a ^ 2 * v q / (D q * S q))) p
    (p 2 * a ^ 2 * (2 * p 1 * S p + 2 * p 1 * D p - h1 p * S p) * v p / (D p ^ 2 * S p ^ 2))
    (a ^ 2 * (2 * p 2 ^ 2 * (p 1 ^ 2 + a ^ 2) + p 2 ^ 2 * S p - S p) / (D p * S p ^ 2)) :=
  Jet.congr ((((Jet.c p).mul (Jet.const a p).pow2).mul J.v).div (J.D.mul J.S) (by have := J.S0; have := J.D0; have := J.v0; positivity)).neg
    (by kfin J.rel) (by kfin J.rel)

theorem jet_212 (J : Jets a h2 S D v h h1 p) : Jet (fun q => q 1 / S q) p
    (-((p 1 - p 2 * a) * (p 2 * a + p 1) / S p ^ 2))
    (-(2 * p 2 * p 1 * a ^ 2 / S p ^ 2)) :=
  Jet.congr ((Jet.r p).div J.S (by have := J.S0; have := J.D0; have := J.v0; positivity))
    (by kfin J.rel) (by kfin J.rel)

theorem jet_222 (J : Jets a h2 S D v h h1 p) : Jet (fun q => q 2 * (q 1 ^ 2 + a ^ 2) / (S q * v q)) p
    (-(2 * p 2 * p 1 * a ^ 2 / S p ^ 2))
    ((p 1 ^ 2 + a ^ 2) * (3 * p 2 ^ 2 * S p + S p - 2 * p 2 ^ 2 * (p 1 ^ 2 + a ^ 2)) / (S p ^ 2 * v p ^ 2)) :=
  Jet.congr (((Jet.c p).mul ((Jet.r p).pow2.add (Jet.const a p).pow2)).div (J.S.mul J.v) (by have := J.S0; have := J.D0; have := J.v0; positivity))
    (by kfin J.rel) (by kfin J.rel)

theorem jet_233 (J : Jets a h2 S D v h h1 p) : Jet (fun q => q 2 * ((q 1 ^ 2 + a ^ 2) ^ 3 + S q ^ 2 * D q - (q 1 ^ 2 + a ^ 2) ^ 2 * D q) * v q / S q ^ 3) p
    (-(p 2 * a ^ 2 * (6 * p 1 * (p 1 ^ 2 + a ^ 2) * h p + 2 * p 1 * S p ^ 2 + 2 * p 1 * S p * h p - h1 p * (p 1 ^ 2 + a ^ 2) * S p - h1 p * S p ^ 2) * v p ^ 2 / S p ^ 4))
    (-((3 * p 2 ^ 2 * D p * (p 1 ^ 2 + a ^ 2) ^ 2 * S p + 2 * p 2 ^ 2 * D p * (p 1 ^ 2 + a ^ 2) * S p ^ 2 + p 2 ^ 2 * D p * S p ^ 3 + 6 * p 2 ^ 2 * (p 1 ^ 2 + a ^ 2) ^ 4 + D p * (p 1 ^ 2 + a ^ 2) ^ 2 * S p - 6 * p 2 ^ 2 * D p * (p 1 ^ 2 + a ^ 2) ^ 3 - 3 * p 2 ^ 2 * (p 1 ^ 2 + a ^ 2) ^ 3 * S p - D p * S p ^ 3 - (p 1 ^ 2 + a ^ 2) ^ 3 * S p) / S p ^ 4)) :=
  Jet.congr ((((Jet.c p).mul ((((Jet.r p).pow2.add (Jet.const a p).pow2).pow3.add (J.S.pow2.mul J.D)).sub (((Jet.r p).pow2.add (Jet.const a p).pow2).pow2.mul J.D))).mul J.v).div J.S.pow3 (by have := J.S0; have := J.D0; have := J.v0; positivity))
    (by kfin J.rel) (by kfin J.rel)

theorem jet_301 (J : Jets a h2 S D v h h1 p) : Jet (fun q => -(a * (h1 q * S q - 2 * q 1 * h q) / (2 * D q * S q ^ 2))) p
    (-(a * (h2 * D p * S p ^ 2 + h1 p ^ 2 * S p ^ 2 + 8 * D p * p 1 ^ 2 * h p + 4 * p 1 ^ 2 * S p * h p - 4 * h1 p * D p * p 1 * S p - 2 * h1 p * p 1 * S p ^ 2 - 2 * h1 p * p 1 * S p * h p - 2 * D p * S p * h p) / (2 * D p ^ 2 * S p ^ 3)))
    (p 2 * a ^ 3 * (h1 p * S p - 4 * p 1 * h p) / (D p * S p ^ 3)) :=
  Jet.congr (((Jet.const a p).mul ((J.h1.mul J.S).sub (((Jet.const 2 p).mul (Jet.r p)).mul J.h))).div (((Jet.const 2 p).mul J.D).mul J.S.pow2) (by have := J.S0; have := J.D0; have := J.v0; positivity)).neg
    (by kfin J.rel) (by kfin J.rel)

theorem jet_302 (J : Jets a h2 S D v h h1 p) : Jet (fun q => h q * q 2 * a / (S q ^ 2 * v q)) p
    (p 2 * a * (h1 p * S p - 4 * p 1 * h p) / (S p ^ 3 * v p))
    (h p * a * (5 * p 2 ^ 2 * S p + S p - 4 * p 2 ^ 2 * (p 1 ^ 2 + a ^ 2)) / (S p ^ 3 * v p ^ 2)) :=
  Jet.congr (((J.h.mul (Jet.c p)).mul (Jet.const a p)).div (J.S.pow2.mul J.v) (by have := J.S0; have := J.D0; have := J.v0; positivity))
    (by kfin J.rel) (by kfin J.rel)

theorem jet_313 (J : Jets a h2 S D v h h1 p) : Jet (fun q => -((h1 q * S q ^ 2 + 2 * q 1 * (q 1 ^ 2 + a ^ 2) * h q - h1 q * (q 1 ^ 2 + a ^ 2) * S q - 2 * q 1 * S q ^ 2) / (2 * D q * S q ^ 2))) p
    ((h2 * (p 1 ^ 2 + a ^ 2) ^ 2 * S p ^ 2 + h2 * S p ^ 3 * h p + h1 p ^ 2 * (p 1 ^ 2 + a ^ 2) * S p ^ 2 + 2 * h1 p * (p 1 ^ 2 + a ^ 2) * p 1 * S p * h p + 4 * h1 p * p 1 * S p ^ 3 + 8 * (p 1 ^ 2 + a ^ 2) ^ 2 * p 1 ^ 2 * h p + 2 * (p 1 ^ 2 + a ^ 2) * S p ^ 3 + 2 * (p 1 ^ 2 + a ^ 2) * S p * h p ^ 2 + 4 * p 1 ^ 2 * S p * h p ^ 2 - h2 * (p 1 ^ 2 + a ^ 2) * S p ^ 3 - h2 * (p 1 ^ 2 + a ^ 2) * S p ^ 2 * h p - h1 p ^ 2 * S p ^ 3 - 4 * h1 p * (p 1 ^ 2 + a ^ 2) ^ 2 * p 1 * S p - 2 * h1 p * p 1 * S p ^ 2 * h p - 2 * (p 1 ^ 2 + a ^ 2) ^ 2 * S p * h p - 8 * (p 1 ^ 2 + a ^ 2) * p 1 ^ 2 * h p ^ 2 - 4 * p 1 ^ 2 * S p ^ 3 - 2 * S p ^ 3 * h p) / (2 * D p ^ 2 * S p ^ 3))
    (-(p 2 * a ^ 2 * (p 1 ^ 2 + a ^ 2) * (h1 p * S p - 4 * p 1 * h p) / (D p * S p ^ 3))) :=
  Jet.congr (((((J.h1.mul J.S.pow2).add ((((Jet.const 2 p).mul (Jet.r p)).mul ((Jet.r p).pow2.add (Jet.const a p).pow2)).mul J.h)).sub ((J.h1.mul ((Jet.r p).pow2.add (Jet.const a p).pow2)).mul J.S)).sub (((Jet.const 2 p).mul (Jet.r p)).mul J.S.pow2)).div (((Jet.const 2 p).mul J.D).mul J.S.pow2) (by have := J.S0; have := J.D0; have := J.v0; positivity)).neg
    (by kfin J.rel) (by kfin J.rel)

theorem jet_323 (J : Jets a h2 S D v h h1 p) : Jet (fun q => -(q 2 * ((q 1 ^ 2 + a ^ 2) * h q + S q ^ 2 - S q * h q) / (S q ^ 2 * v q))) p
    (-(p 2 * a ^ 2 * (h1 p * S p - 4 * p 1 * h p) / S p ^ 3))
    ((4 * p 2 ^ 2 * (p 1 ^ 2 + a ^ 2) ^ 2 * h p + 3 * p 2 ^ 2 * S p ^ 2 * h p + S p ^ 2 * h p - 7 * p 2 ^ 2 * (p 1 ^ 2 + a ^ 2) * S p * h p - p 2 ^ 2 * S p ^ 3 - (p 1 ^ 2 + a ^ 2) * S p * h p - S p ^ 3) / (S p ^ 3 * v p ^ 2)) :=
  Jet.congr (((Jet.c p).mul (((((Jet.r p).pow2.add (Jet.const a p).pow2).mul J.h).add J.S.pow2).sub (J.S.mul J.h))).div (J.S.pow2.mul J.v) (by have := J.S0; have := J.D0; have := J.v0; positivity)).neg
    (by kfin J.rel) (by kfin J.rel)

/-- **The partials of every Christoffel symbol of the table.** -/
theorem jet_Gm (J : Jets a h2 S D v h h1 p) (l i j : Fin 4) :
    Jet (fun q => Gm a (q 1) (q 2) (S q) (D q) (v q) (h q) (h1 q) l i j) p
      (Gmr a (p 1) (p 2) (S p) (D p) (v p) (h p) (h1 p) h2 l i j)
      (Gmc a (p 1) (p 2) (S p) (D p) (v p) (h p) (h1 p) l i j) := by
  fin_cases l <;> fin_cases i <;> fin_cases j
  exacts [Jet.const 0 p, jet_001 J, jet_002 J, Jet.const 0 p,
    jet_001 J, Jet.const 0 p, Jet.const 0 p, jet_013 J,
    jet_002 J, Jet.const 0 p, Jet.const 0 p, jet_023 J,
    Jet.const 0 p, jet_013 J, jet_023 J, Jet.const 0 p,
    jet_100 J, Jet.const 0 p, Jet.const 0 p, jet_103 J,
    Jet.const 0 p, jet_111 J, jet_112 J, Jet.const 0 p,
    Jet.const 0 p, jet_112 J, jet_122 J, Jet.const 0 p,
    jet_103 J, Jet.const 0 p, Jet.const 0 p, jet_133 J,
    jet_200 J, Jet.const 0 p, Jet.const 0 p, jet_203 J,
    Jet.const 0 p, jet_211 J, jet_212 J, Jet.const 0 p,
    Jet.const 0 p, jet_212 J, jet_222 J, Jet.const 0 p,
    jet_203 J, Jet.const 0 p, Jet.const 0 p, jet_233 J,
    Jet.const 0 p, jet_301 J, jet_302 J, Jet.const 0 p,
    jet_301 J, Jet.const 0 p, Jet.const 0 p, jet_313 J,
    jet_302 J, Jet.const 0 p, Jet.const 0 p, jet_323 J,
    Jet.const 0 p, jet_313 J, jet_323 J, Jet.const 0 p]

end RH.GravityLaw.KerrVacuum
