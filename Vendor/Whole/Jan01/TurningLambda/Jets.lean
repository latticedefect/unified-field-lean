import Vendor.Whole.Jan01.TurningLambda.Curvature
import Mathlib.Analysis.Calculus.ContDiff.Deriv

/-!
# The derivatives of the connection

Each entry of the tables `w0 … w3`, read as a function of the point, has the derivatives of the tables `tdw`. Written by the script that wrote the tables.
-/

set_option autoImplicit false
set_option linter.unusedVariables false

noncomputable section

namespace RH.TurningLambda

open RH.GravityLaw RH.GravityLaw.KerrVacuum Matrix

/-- The letters as functions of the point, with their derivatives at `q`. -/
structure Jets (a Q2 P2 : ℝ) (S Q P Q1 P1 : Coord 4 → ℝ) (q : Coord 4) : Prop where
  rel : Rel a (q 1) (q 2) (S q) (Q q) (P q)
  S : Jet S q (2 * q 1) (2 * a ^ 2 * q 2)
  Q : Jet Q q (Q1 q) 0
  P : Jet P q 0 (P1 q)
  Q1 : Jet Q1 q Q2 0
  P1 : Jet P1 q 0 P2

variable {a Q2 P2 : ℝ} {S Q P Q1 P1 : Coord 4 → ℝ} {q : Coord 4}

theorem Jets.S0 (J : Jets a Q2 P2 S Q P Q1 P1 q) : S q ≠ 0 := J.rel.S0
theorem Jets.Q0 (J : Jets a Q2 P2 S Q P Q1 P1 q) : Q q ≠ 0 := J.rel.Q0
theorem Jets.P0 (J : Jets a Q2 P2 S Q P Q1 P1 q) : P q ≠ 0 := J.rel.P0

theorem jw0_03 (J : Jets a Q2 P2 S Q P Q1 P1 q) : Jet (fun q => ((Q q * (((S q * Q1 q) - ((2 * q 1) * Q q)) + (((2 * (a ^ 2)) * q 1) * P q))) / (2 * (S q ^ 3)))) q ((((Q1 q * (((S q * Q1 q) - ((2 * q 1) * Q q)) + (((2 * (a ^ 2)) * q 1) * P q))) + (Q q * (((((2 * q 1) * Q1 q) + (S q * Q2)) - (((2 * 1) * Q q) + ((2 * q 1) * Q1 q))) + (((2 * (a ^ 2)) * 1) * P q)))) * (2 * (S q ^ 3)) - (Q q * (((S q * Q1 q) - ((2 * q 1) * Q q)) + (((2 * (a ^ 2)) * q 1) * P q))) * (2 * (3 * S q ^ 2 * (2 * q 1)))) / (2 * (S q ^ 3)) ^ 2) (((Q q * (((2 * a ^ 2 * q 2) * Q1 q) + (((2 * (a ^ 2)) * q 1) * P1 q))) * (2 * (S q ^ 3)) - (Q q * (((S q * Q1 q) - ((2 * q 1) * Q q)) + (((2 * (a ^ 2)) * q 1) * P q))) * (2 * (3 * S q ^ 2 * (2 * a ^ 2 * q 2)))) / (2 * (S q ^ 3)) ^ 2) :=
  Jet.congr ((J.Q.mul (((J.S.mul J.Q1).sub (((Jet.const 2 q).mul (Jet.r q)).mul J.Q)).add ((((Jet.const 2 q).mul (Jet.const a q).pow2).mul (Jet.r q)).mul J.P))).div ((Jet.const 2 q).mul J.S.pow3) (by have := J.S0; have := J.Q0; have := J.P0; positivity)) (by ring1) (by ring1)

theorem jw0_30 (J : Jets a Q2 P2 S Q P Q1 P1 q) : Jet (fun q => ((((S q * Q1 q) - ((2 * q 1) * Q q)) + (((2 * (a ^ 2)) * q 1) * P q)) / ((2 * S q) * Q q))) q (((((((2 * q 1) * Q1 q) + (S q * Q2)) - (((2 * 1) * Q q) + ((2 * q 1) * Q1 q))) + (((2 * (a ^ 2)) * 1) * P q)) * ((2 * S q) * Q q) - (((S q * Q1 q) - ((2 * q 1) * Q q)) + (((2 * (a ^ 2)) * q 1) * P q)) * (((2 * (2 * q 1)) * Q q) + ((2 * S q) * Q1 q))) / ((2 * S q) * Q q) ^ 2) (((((2 * a ^ 2 * q 2) * Q1 q) + (((2 * (a ^ 2)) * q 1) * P1 q)) * ((2 * S q) * Q q) - (((S q * Q1 q) - ((2 * q 1) * Q q)) + (((2 * (a ^ 2)) * q 1) * P q)) * ((2 * (2 * a ^ 2 * q 2)) * Q q)) / ((2 * S q) * Q q) ^ 2) :=
  Jet.congr ((((J.S.mul J.Q1).sub (((Jet.const 2 q).mul (Jet.r q)).mul J.Q)).add ((((Jet.const 2 q).mul (Jet.const a q).pow2).mul (Jet.r q)).mul J.P)).div (((Jet.const 2 q).mul J.S).mul J.Q) (by have := J.S0; have := J.Q0; have := J.P0; positivity)) (by ring1) (by ring1)

theorem jw0_12 (J : Jets a Q2 P2 S Q P Q1 P1 q) : Jet (fun q => (-(((a * P q) * (((S q * P1 q) - (((2 * (a ^ 2)) * q 2) * P q)) + ((2 * q 2) * Q q))) / (2 * (S q ^ 3))))) q (-((((a * P q) * (((2 * q 1) * P1 q) + ((2 * q 2) * Q1 q))) * (2 * (S q ^ 3)) - ((a * P q) * (((S q * P1 q) - (((2 * (a ^ 2)) * q 2) * P q)) + ((2 * q 2) * Q q))) * (2 * (3 * S q ^ 2 * (2 * q 1)))) / (2 * (S q ^ 3)) ^ 2)) (-(((((a * P1 q) * (((S q * P1 q) - (((2 * (a ^ 2)) * q 2) * P q)) + ((2 * q 2) * Q q))) + ((a * P q) * (((((2 * a ^ 2 * q 2) * P1 q) + (S q * P2)) - ((((2 * (a ^ 2)) * 1) * P q) + (((2 * (a ^ 2)) * q 2) * P1 q))) + ((2 * 1) * Q q)))) * (2 * (S q ^ 3)) - ((a * P q) * (((S q * P1 q) - (((2 * (a ^ 2)) * q 2) * P q)) + ((2 * q 2) * Q q))) * (2 * (3 * S q ^ 2 * (2 * a ^ 2 * q 2)))) / (2 * (S q ^ 3)) ^ 2)) :=
  Jet.congr ((((Jet.const a q).mul J.P).mul (((J.S.mul J.P1).sub ((((Jet.const 2 q).mul (Jet.const a q).pow2).mul (Jet.c q)).mul J.P)).add (((Jet.const 2 q).mul (Jet.c q)).mul J.Q))).div ((Jet.const 2 q).mul J.S.pow3) (by have := J.S0; have := J.Q0; have := J.P0; positivity)).neg (by ring1) (by ring1)

theorem jw0_21 (J : Jets a Q2 P2 S Q P Q1 P1 q) : Jet (fun q => ((a * (((S q * P1 q) - (((2 * (a ^ 2)) * q 2) * P q)) + ((2 * q 2) * Q q))) / ((2 * S q) * P q))) q (((a * (((2 * q 1) * P1 q) + ((2 * q 2) * Q1 q))) * ((2 * S q) * P q) - (a * (((S q * P1 q) - (((2 * (a ^ 2)) * q 2) * P q)) + ((2 * q 2) * Q q))) * ((2 * (2 * q 1)) * P q)) / ((2 * S q) * P q) ^ 2) (((a * (((((2 * a ^ 2 * q 2) * P1 q) + (S q * P2)) - ((((2 * (a ^ 2)) * 1) * P q) + (((2 * (a ^ 2)) * q 2) * P1 q))) + ((2 * 1) * Q q))) * ((2 * S q) * P q) - (a * (((S q * P1 q) - (((2 * (a ^ 2)) * q 2) * P q)) + ((2 * q 2) * Q q))) * (((2 * (2 * a ^ 2 * q 2)) * P q) + ((2 * S q) * P1 q))) / ((2 * S q) * P q) ^ 2) :=
  Jet.congr (((Jet.const a q).mul (((J.S.mul J.P1).sub ((((Jet.const 2 q).mul (Jet.const a q).pow2).mul (Jet.c q)).mul J.P)).add (((Jet.const 2 q).mul (Jet.c q)).mul J.Q))).div (((Jet.const 2 q).mul J.S).mul J.P) (by have := J.S0; have := J.Q0; have := J.P0; positivity)) (by ring1) (by ring1)

theorem jw1_00 (J : Jets a Q2 P2 S Q P Q1 P1 q) : Jet (fun q => (-(((S q * Q1 q) - ((2 * q 1) * Q q)) / ((2 * S q) * Q q)))) q (-((((((2 * q 1) * Q1 q) + (S q * Q2)) - (((2 * 1) * Q q) + ((2 * q 1) * Q1 q))) * ((2 * S q) * Q q) - ((S q * Q1 q) - ((2 * q 1) * Q q)) * (((2 * (2 * q 1)) * Q q) + ((2 * S q) * Q1 q))) / ((2 * S q) * Q q) ^ 2)) (-((((2 * a ^ 2 * q 2) * Q1 q) * ((2 * S q) * Q q) - ((S q * Q1 q) - ((2 * q 1) * Q q)) * ((2 * (2 * a ^ 2 * q 2)) * Q q)) / ((2 * S q) * Q q) ^ 2)) :=
  Jet.congr (((J.S.mul J.Q1).sub (((Jet.const 2 q).mul (Jet.r q)).mul J.Q)).div (((Jet.const 2 q).mul J.S).mul J.Q) (by have := J.S0; have := J.Q0; have := J.P0; positivity)).neg (by ring1) (by ring1)

theorem jw1_01 (J : Jets a Q2 P2 S Q P Q1 P1 q) : Jet (fun q => (((a ^ 2) * q 2) / S q)) q ((-(((a ^ 2) * q 2) * (2 * q 1))) / S q ^ 2) ((((a ^ 2) * 1) * S q - ((a ^ 2) * q 2) * (2 * a ^ 2 * q 2)) / S q ^ 2) :=
  Jet.congr (((Jet.const a q).pow2.mul (Jet.c q)).div J.S (by have := J.S0; have := J.Q0; have := J.P0; positivity)) (by ring1) (by ring1)

theorem jw1_10 (J : Jets a Q2 P2 S Q P Q1 P1 q) : Jet (fun q => (-((((a ^ 2) * q 2) * P q) / (S q * Q q)))) q (-((-((((a ^ 2) * q 2) * P q) * (((2 * q 1) * Q q) + (S q * Q1 q)))) / (S q * Q q) ^ 2)) (-((((((a ^ 2) * 1) * P q) + (((a ^ 2) * q 2) * P1 q)) * (S q * Q q) - (((a ^ 2) * q 2) * P q) * ((2 * a ^ 2 * q 2) * Q q)) / (S q * Q q) ^ 2)) :=
  Jet.congr ((((Jet.const a q).pow2.mul (Jet.c q)).mul J.P).div (J.S.mul J.Q) (by have := J.S0; have := J.Q0; have := J.P0; positivity)).neg (by ring1) (by ring1)

theorem jw1_11 (J : Jets a Q2 P2 S Q P Q1 P1 q) : Jet (fun q => (q 1 / S q)) q ((1 * S q - q 1 * (2 * q 1)) / S q ^ 2) ((-(q 1 * (2 * a ^ 2 * q 2))) / S q ^ 2) :=
  Jet.congr ((Jet.r q).div J.S (by have := J.S0; have := J.Q0; have := J.P0; positivity)) (by ring1) (by ring1)

theorem jw1_22 (J : Jets a Q2 P2 S Q P Q1 P1 q) : Jet (fun q => (-(q 1 / S q))) q (-((1 * S q - q 1 * (2 * q 1)) / S q ^ 2)) (-((-(q 1 * (2 * a ^ 2 * q 2))) / S q ^ 2)) :=
  Jet.congr ((Jet.r q).div J.S (by have := J.S0; have := J.Q0; have := J.P0; positivity)).neg (by ring1) (by ring1)

theorem jw1_23 (J : Jets a Q2 P2 S Q P Q1 P1 q) : Jet (fun q => ((a * q 1) / S q)) q (((a * 1) * S q - (a * q 1) * (2 * q 1)) / S q ^ 2) ((-((a * q 1) * (2 * a ^ 2 * q 2))) / S q ^ 2) :=
  Jet.congr (((Jet.const a q).mul (Jet.r q)).div J.S (by have := J.S0; have := J.Q0; have := J.P0; positivity)) (by ring1) (by ring1)

theorem jw1_32 (J : Jets a Q2 P2 S Q P Q1 P1 q) : Jet (fun q => (((a * q 1) * P q) / (S q * Q q))) q ((((a * 1) * P q) * (S q * Q q) - ((a * q 1) * P q) * (((2 * q 1) * Q q) + (S q * Q1 q))) / (S q * Q q) ^ 2) ((((a * q 1) * P1 q) * (S q * Q q) - ((a * q 1) * P q) * ((2 * a ^ 2 * q 2) * Q q)) / (S q * Q q) ^ 2) :=
  Jet.congr ((((Jet.const a q).mul (Jet.r q)).mul J.P).div (J.S.mul J.Q) (by have := J.S0; have := J.Q0; have := J.P0; positivity)) (by ring1) (by ring1)

theorem jw1_33 (J : Jets a Q2 P2 S Q P Q1 P1 q) : Jet (fun q => (((S q * Q1 q) - ((2 * q 1) * Q q)) / ((2 * S q) * Q q))) q ((((((2 * q 1) * Q1 q) + (S q * Q2)) - (((2 * 1) * Q q) + ((2 * q 1) * Q1 q))) * ((2 * S q) * Q q) - ((S q * Q1 q) - ((2 * q 1) * Q q)) * (((2 * (2 * q 1)) * Q q) + ((2 * S q) * Q1 q))) / ((2 * S q) * Q q) ^ 2) ((((2 * a ^ 2 * q 2) * Q1 q) * ((2 * S q) * Q q) - ((S q * Q1 q) - ((2 * q 1) * Q q)) * ((2 * (2 * a ^ 2 * q 2)) * Q q)) / ((2 * S q) * Q q) ^ 2) :=
  Jet.congr (((J.S.mul J.Q1).sub (((Jet.const 2 q).mul (Jet.r q)).mul J.Q)).div (((Jet.const 2 q).mul J.S).mul J.Q) (by have := J.S0; have := J.Q0; have := J.P0; positivity)) (by ring1) (by ring1)

theorem jw2_00 (J : Jets a Q2 P2 S Q P Q1 P1 q) : Jet (fun q => (((a ^ 2) * q 2) / S q)) q ((-(((a ^ 2) * q 2) * (2 * q 1))) / S q ^ 2) ((((a ^ 2) * 1) * S q - ((a ^ 2) * q 2) * (2 * a ^ 2 * q 2)) / S q ^ 2) :=
  Jet.congr (((Jet.const a q).pow2.mul (Jet.c q)).div J.S (by have := J.S0; have := J.Q0; have := J.P0; positivity)) (by ring1) (by ring1)

theorem jw2_01 (J : Jets a Q2 P2 S Q P Q1 P1 q) : Jet (fun q => (-((q 1 * Q q) / (S q * P q)))) q (-((((1 * Q q) + (q 1 * Q1 q)) * (S q * P q) - (q 1 * Q q) * ((2 * q 1) * P q)) / (S q * P q) ^ 2)) (-((-((q 1 * Q q) * (((2 * a ^ 2 * q 2) * P q) + (S q * P1 q)))) / (S q * P q) ^ 2)) :=
  Jet.congr (((Jet.r q).mul J.Q).div (J.S.mul J.P) (by have := J.S0; have := J.Q0; have := J.P0; positivity)).neg (by ring1) (by ring1)

theorem jw2_10 (J : Jets a Q2 P2 S Q P Q1 P1 q) : Jet (fun q => (q 1 / S q)) q ((1 * S q - q 1 * (2 * q 1)) / S q ^ 2) ((-(q 1 * (2 * a ^ 2 * q 2))) / S q ^ 2) :=
  Jet.congr ((Jet.r q).div J.S (by have := J.S0; have := J.Q0; have := J.P0; positivity)) (by ring1) (by ring1)

theorem jw2_11 (J : Jets a Q2 P2 S Q P Q1 P1 q) : Jet (fun q => (-(((S q * P1 q) - (((2 * (a ^ 2)) * q 2) * P q)) / ((2 * S q) * P q)))) q (-((((2 * q 1) * P1 q) * ((2 * S q) * P q) - ((S q * P1 q) - (((2 * (a ^ 2)) * q 2) * P q)) * ((2 * (2 * q 1)) * P q)) / ((2 * S q) * P q) ^ 2)) (-((((((2 * a ^ 2 * q 2) * P1 q) + (S q * P2)) - ((((2 * (a ^ 2)) * 1) * P q) + (((2 * (a ^ 2)) * q 2) * P1 q))) * ((2 * S q) * P q) - ((S q * P1 q) - (((2 * (a ^ 2)) * q 2) * P q)) * (((2 * (2 * a ^ 2 * q 2)) * P q) + ((2 * S q) * P1 q))) / ((2 * S q) * P q) ^ 2)) :=
  Jet.congr (((J.S.mul J.P1).sub ((((Jet.const 2 q).mul (Jet.const a q).pow2).mul (Jet.c q)).mul J.P)).div (((Jet.const 2 q).mul J.S).mul J.P) (by have := J.S0; have := J.Q0; have := J.P0; positivity)).neg (by ring1) (by ring1)

theorem jw2_22 (J : Jets a Q2 P2 S Q P Q1 P1 q) : Jet (fun q => (((S q * P1 q) - (((2 * (a ^ 2)) * q 2) * P q)) / ((2 * S q) * P q))) q ((((2 * q 1) * P1 q) * ((2 * S q) * P q) - ((S q * P1 q) - (((2 * (a ^ 2)) * q 2) * P q)) * ((2 * (2 * q 1)) * P q)) / ((2 * S q) * P q) ^ 2) ((((((2 * a ^ 2 * q 2) * P1 q) + (S q * P2)) - ((((2 * (a ^ 2)) * 1) * P q) + (((2 * (a ^ 2)) * q 2) * P1 q))) * ((2 * S q) * P q) - ((S q * P1 q) - (((2 * (a ^ 2)) * q 2) * P q)) * (((2 * (2 * a ^ 2 * q 2)) * P q) + ((2 * S q) * P1 q))) / ((2 * S q) * P q) ^ 2) :=
  Jet.congr (((J.S.mul J.P1).sub ((((Jet.const 2 q).mul (Jet.const a q).pow2).mul (Jet.c q)).mul J.P)).div (((Jet.const 2 q).mul J.S).mul J.P) (by have := J.S0; have := J.Q0; have := J.P0; positivity)) (by ring1) (by ring1)

theorem jw2_23 (J : Jets a Q2 P2 S Q P Q1 P1 q) : Jet (fun q => (((a * q 2) * Q q) / (S q * P q))) q ((((a * q 2) * Q1 q) * (S q * P q) - ((a * q 2) * Q q) * ((2 * q 1) * P q)) / (S q * P q) ^ 2) ((((a * 1) * Q q) * (S q * P q) - ((a * q 2) * Q q) * (((2 * a ^ 2 * q 2) * P q) + (S q * P1 q))) / (S q * P q) ^ 2) :=
  Jet.congr ((((Jet.const a q).mul (Jet.c q)).mul J.Q).div (J.S.mul J.P) (by have := J.S0; have := J.Q0; have := J.P0; positivity)) (by ring1) (by ring1)

theorem jw2_32 (J : Jets a Q2 P2 S Q P Q1 P1 q) : Jet (fun q => ((a * q 2) / S q)) q ((-((a * q 2) * (2 * q 1))) / S q ^ 2) (((a * 1) * S q - (a * q 2) * (2 * a ^ 2 * q 2)) / S q ^ 2) :=
  Jet.congr (((Jet.const a q).mul (Jet.c q)).div J.S (by have := J.S0; have := J.Q0; have := J.P0; positivity)) (by ring1) (by ring1)

theorem jw2_33 (J : Jets a Q2 P2 S Q P Q1 P1 q) : Jet (fun q => (-(((a ^ 2) * q 2) / S q))) q (-((-(((a ^ 2) * q 2) * (2 * q 1))) / S q ^ 2)) (-((((a ^ 2) * 1) * S q - ((a ^ 2) * q 2) * (2 * a ^ 2 * q 2)) / S q ^ 2)) :=
  Jet.congr (((Jet.const a q).pow2.mul (Jet.c q)).div J.S (by have := J.S0; have := J.Q0; have := J.P0; positivity)).neg (by ring1) (by ring1)

theorem jw3_02 (J : Jets a Q2 P2 S Q P Q1 P1 q) : Jet (fun q => (((q 1 * P q) * Q q) / (S q ^ 2))) q (((((1 * P q) * Q q) + ((q 1 * P q) * Q1 q)) * (S q ^ 2) - ((q 1 * P q) * Q q) * (2 * S q * (2 * q 1))) / (S q ^ 2) ^ 2) ((((q 1 * P1 q) * Q q) * (S q ^ 2) - ((q 1 * P q) * Q q) * (2 * S q * (2 * a ^ 2 * q 2))) / (S q ^ 2) ^ 2) :=
  Jet.congr ((((Jet.r q).mul J.P).mul J.Q).div J.S.pow2 (by have := J.S0; have := J.Q0; have := J.P0; positivity)) (by ring1) (by ring1)

theorem jw3_03 (J : Jets a Q2 P2 S Q P Q1 P1 q) : Jet (fun q => (-(((a * Q q) * ((((2 * ((q 1 ^ 2) + (a ^ 2))) * q 1) * P q) + ((1 - (q 2 ^ 2)) * ((S q * Q1 q) - ((2 * q 1) * Q q))))) / (2 * (S q ^ 3))))) q (-(((((a * Q1 q) * ((((2 * ((q 1 ^ 2) + (a ^ 2))) * q 1) * P q) + ((1 - (q 2 ^ 2)) * ((S q * Q1 q) - ((2 * q 1) * Q q))))) + ((a * Q q) * (((((2 * (2 * q 1 * 1)) * q 1) + ((2 * ((q 1 ^ 2) + (a ^ 2))) * 1)) * P q) + ((1 - (q 2 ^ 2)) * ((((2 * q 1) * Q1 q) + (S q * Q2)) - (((2 * 1) * Q q) + ((2 * q 1) * Q1 q))))))) * (2 * (S q ^ 3)) - ((a * Q q) * ((((2 * ((q 1 ^ 2) + (a ^ 2))) * q 1) * P q) + ((1 - (q 2 ^ 2)) * ((S q * Q1 q) - ((2 * q 1) * Q q))))) * (2 * (3 * S q ^ 2 * (2 * q 1)))) / (2 * (S q ^ 3)) ^ 2)) (-((((a * Q q) * ((((2 * ((q 1 ^ 2) + (a ^ 2))) * q 1) * P1 q) + (((-(2 * q 2 * 1)) * ((S q * Q1 q) - ((2 * q 1) * Q q))) + ((1 - (q 2 ^ 2)) * ((2 * a ^ 2 * q 2) * Q1 q))))) * (2 * (S q ^ 3)) - ((a * Q q) * ((((2 * ((q 1 ^ 2) + (a ^ 2))) * q 1) * P q) + ((1 - (q 2 ^ 2)) * ((S q * Q1 q) - ((2 * q 1) * Q q))))) * (2 * (3 * S q ^ 2 * (2 * a ^ 2 * q 2)))) / (2 * (S q ^ 3)) ^ 2)) :=
  Jet.congr ((((Jet.const a q).mul J.Q).mul (((((Jet.const 2 q).mul ((Jet.r q).pow2.add (Jet.const a q).pow2)).mul (Jet.r q)).mul J.P).add (((Jet.const 1 q).sub (Jet.c q).pow2).mul ((J.S.mul J.Q1).sub (((Jet.const 2 q).mul (Jet.r q)).mul J.Q))))).div ((Jet.const 2 q).mul J.S.pow3) (by have := J.S0; have := J.Q0; have := J.P0; positivity)).neg (by ring1) (by ring1)

theorem jw3_12 (J : Jets a Q2 P2 S Q P Q1 P1 q) : Jet (fun q => ((P q * ((((q 1 ^ 2) + (a ^ 2)) * ((S q * P1 q) - (((2 * (a ^ 2)) * q 2) * P q))) + ((((2 * (a ^ 2)) * (1 - (q 2 ^ 2))) * q 2) * Q q))) / (2 * (S q ^ 3)))) q (((P q * ((((2 * q 1 * 1) * ((S q * P1 q) - (((2 * (a ^ 2)) * q 2) * P q))) + (((q 1 ^ 2) + (a ^ 2)) * ((2 * q 1) * P1 q))) + ((((2 * (a ^ 2)) * (1 - (q 2 ^ 2))) * q 2) * Q1 q))) * (2 * (S q ^ 3)) - (P q * ((((q 1 ^ 2) + (a ^ 2)) * ((S q * P1 q) - (((2 * (a ^ 2)) * q 2) * P q))) + ((((2 * (a ^ 2)) * (1 - (q 2 ^ 2))) * q 2) * Q q))) * (2 * (3 * S q ^ 2 * (2 * q 1)))) / (2 * (S q ^ 3)) ^ 2) ((((P1 q * ((((q 1 ^ 2) + (a ^ 2)) * ((S q * P1 q) - (((2 * (a ^ 2)) * q 2) * P q))) + ((((2 * (a ^ 2)) * (1 - (q 2 ^ 2))) * q 2) * Q q))) + (P q * ((((q 1 ^ 2) + (a ^ 2)) * ((((2 * a ^ 2 * q 2) * P1 q) + (S q * P2)) - ((((2 * (a ^ 2)) * 1) * P q) + (((2 * (a ^ 2)) * q 2) * P1 q)))) + (((((2 * (a ^ 2)) * (-(2 * q 2 * 1))) * q 2) + (((2 * (a ^ 2)) * (1 - (q 2 ^ 2))) * 1)) * Q q)))) * (2 * (S q ^ 3)) - (P q * ((((q 1 ^ 2) + (a ^ 2)) * ((S q * P1 q) - (((2 * (a ^ 2)) * q 2) * P q))) + ((((2 * (a ^ 2)) * (1 - (q 2 ^ 2))) * q 2) * Q q))) * (2 * (3 * S q ^ 2 * (2 * a ^ 2 * q 2)))) / (2 * (S q ^ 3)) ^ 2) :=
  Jet.congr ((J.P.mul ((((Jet.r q).pow2.add (Jet.const a q).pow2).mul ((J.S.mul J.P1).sub ((((Jet.const 2 q).mul (Jet.const a q).pow2).mul (Jet.c q)).mul J.P))).add (((((Jet.const 2 q).mul (Jet.const a q).pow2).mul ((Jet.const 1 q).sub (Jet.c q).pow2)).mul (Jet.c q)).mul J.Q))).div ((Jet.const 2 q).mul J.S.pow3) (by have := J.S0; have := J.Q0; have := J.P0; positivity)) (by ring1) (by ring1)

theorem jw3_13 (J : Jets a Q2 P2 S Q P Q1 P1 q) : Jet (fun q => ((((a * q 2) * P q) * Q q) / (S q ^ 2))) q (((((a * q 2) * P q) * Q1 q) * (S q ^ 2) - (((a * q 2) * P q) * Q q) * (2 * S q * (2 * q 1))) / (S q ^ 2) ^ 2) ((((((a * 1) * P q) + ((a * q 2) * P1 q)) * Q q) * (S q ^ 2) - (((a * q 2) * P q) * Q q) * (2 * S q * (2 * a ^ 2 * q 2))) / (S q ^ 2) ^ 2) :=
  Jet.congr (((((Jet.const a q).mul (Jet.c q)).mul J.P).mul J.Q).div J.S.pow2 (by have := J.S0; have := J.Q0; have := J.P0; positivity)) (by ring1) (by ring1)

theorem jw3_20 (J : Jets a Q2 P2 S Q P Q1 P1 q) : Jet (fun q => (-q 1)) q (-1) 0 :=
  Jet.congr (Jet.r q).neg (by ring1) (by ring1)

theorem jw3_21 (J : Jets a Q2 P2 S Q P Q1 P1 q) : Jet (fun q => (-(((((q 1 ^ 2) + (a ^ 2)) * ((S q * P1 q) - (((2 * (a ^ 2)) * q 2) * P q))) + ((((2 * (a ^ 2)) * (1 - (q 2 ^ 2))) * q 2) * Q q)) / ((2 * S q) * P q)))) q (-((((((2 * q 1 * 1) * ((S q * P1 q) - (((2 * (a ^ 2)) * q 2) * P q))) + (((q 1 ^ 2) + (a ^ 2)) * ((2 * q 1) * P1 q))) + ((((2 * (a ^ 2)) * (1 - (q 2 ^ 2))) * q 2) * Q1 q)) * ((2 * S q) * P q) - ((((q 1 ^ 2) + (a ^ 2)) * ((S q * P1 q) - (((2 * (a ^ 2)) * q 2) * P q))) + ((((2 * (a ^ 2)) * (1 - (q 2 ^ 2))) * q 2) * Q q)) * ((2 * (2 * q 1)) * P q)) / ((2 * S q) * P q) ^ 2)) (-((((((q 1 ^ 2) + (a ^ 2)) * ((((2 * a ^ 2 * q 2) * P1 q) + (S q * P2)) - ((((2 * (a ^ 2)) * 1) * P q) + (((2 * (a ^ 2)) * q 2) * P1 q)))) + (((((2 * (a ^ 2)) * (-(2 * q 2 * 1))) * q 2) + (((2 * (a ^ 2)) * (1 - (q 2 ^ 2))) * 1)) * Q q)) * ((2 * S q) * P q) - ((((q 1 ^ 2) + (a ^ 2)) * ((S q * P1 q) - (((2 * (a ^ 2)) * q 2) * P q))) + ((((2 * (a ^ 2)) * (1 - (q 2 ^ 2))) * q 2) * Q q)) * (((2 * (2 * a ^ 2 * q 2)) * P q) + ((2 * S q) * P1 q))) / ((2 * S q) * P q) ^ 2)) :=
  Jet.congr (((((Jet.r q).pow2.add (Jet.const a q).pow2).mul ((J.S.mul J.P1).sub ((((Jet.const 2 q).mul (Jet.const a q).pow2).mul (Jet.c q)).mul J.P))).add (((((Jet.const 2 q).mul (Jet.const a q).pow2).mul ((Jet.const 1 q).sub (Jet.c q).pow2)).mul (Jet.c q)).mul J.Q)).div (((Jet.const 2 q).mul J.S).mul J.P) (by have := J.S0; have := J.Q0; have := J.P0; positivity)).neg (by ring1) (by ring1)

theorem jw3_30 (J : Jets a Q2 P2 S Q P Q1 P1 q) : Jet (fun q => (-((a * ((((2 * ((q 1 ^ 2) + (a ^ 2))) * q 1) * P q) + ((1 - (q 2 ^ 2)) * ((S q * Q1 q) - ((2 * q 1) * Q q))))) / ((2 * S q) * Q q)))) q (-(((a * (((((2 * (2 * q 1 * 1)) * q 1) + ((2 * ((q 1 ^ 2) + (a ^ 2))) * 1)) * P q) + ((1 - (q 2 ^ 2)) * ((((2 * q 1) * Q1 q) + (S q * Q2)) - (((2 * 1) * Q q) + ((2 * q 1) * Q1 q)))))) * ((2 * S q) * Q q) - (a * ((((2 * ((q 1 ^ 2) + (a ^ 2))) * q 1) * P q) + ((1 - (q 2 ^ 2)) * ((S q * Q1 q) - ((2 * q 1) * Q q))))) * (((2 * (2 * q 1)) * Q q) + ((2 * S q) * Q1 q))) / ((2 * S q) * Q q) ^ 2)) (-(((a * ((((2 * ((q 1 ^ 2) + (a ^ 2))) * q 1) * P1 q) + (((-(2 * q 2 * 1)) * ((S q * Q1 q) - ((2 * q 1) * Q q))) + ((1 - (q 2 ^ 2)) * ((2 * a ^ 2 * q 2) * Q1 q))))) * ((2 * S q) * Q q) - (a * ((((2 * ((q 1 ^ 2) + (a ^ 2))) * q 1) * P q) + ((1 - (q 2 ^ 2)) * ((S q * Q1 q) - ((2 * q 1) * Q q))))) * ((2 * (2 * a ^ 2 * q 2)) * Q q)) / ((2 * S q) * Q q) ^ 2)) :=
  Jet.congr (((Jet.const a q).mul (((((Jet.const 2 q).mul ((Jet.r q).pow2.add (Jet.const a q).pow2)).mul (Jet.r q)).mul J.P).add (((Jet.const 1 q).sub (Jet.c q).pow2).mul ((J.S.mul J.Q1).sub (((Jet.const 2 q).mul (Jet.r q)).mul J.Q))))).div (((Jet.const 2 q).mul J.S).mul J.Q) (by have := J.S0; have := J.Q0; have := J.P0; positivity)).neg (by ring1) (by ring1)

theorem jw3_31 (J : Jets a Q2 P2 S Q P Q1 P1 q) : Jet (fun q => (a * q 2)) q 0 (a * 1) :=
  Jet.congr ((Jet.const a q).mul (Jet.c q)) (by ring1) (by ring1)

theorem jw0 (J : Jets a Q2 P2 S Q P Q1 P1 q) (x y : Fin 4) : Jet (fun q => w0 a (q 1) (q 2) (S q) (Q q) (P q) (Q1 q) (P1 q) x y) q (w0r a (q 1) (q 2) (S q) (Q q) (P q) (Q1 q) (P1 q) Q2 P2 x y) (w0c a (q 1) (q 2) (S q) (Q q) (P q) (Q1 q) (P1 q) Q2 P2 x y) := by
  fin_cases x <;> fin_cases y
  exacts [Jet.const 0 q, Jet.const 0 q, Jet.const 0 q, jw0_03 J, Jet.const 0 q, Jet.const 0 q, jw0_12 J, Jet.const 0 q, Jet.const 0 q, jw0_21 J, Jet.const 0 q, Jet.const 0 q, jw0_30 J, Jet.const 0 q, Jet.const 0 q, Jet.const 0 q]

theorem jw1 (J : Jets a Q2 P2 S Q P Q1 P1 q) (x y : Fin 4) : Jet (fun q => w1 a (q 1) (q 2) (S q) (Q q) (P q) (Q1 q) (P1 q) x y) q (w1r a (q 1) (q 2) (S q) (Q q) (P q) (Q1 q) (P1 q) Q2 P2 x y) (w1c a (q 1) (q 2) (S q) (Q q) (P q) (Q1 q) (P1 q) Q2 P2 x y) := by
  fin_cases x <;> fin_cases y
  exacts [jw1_00 J, jw1_01 J, Jet.const 0 q, Jet.const 0 q, jw1_10 J, jw1_11 J, Jet.const 0 q, Jet.const 0 q, Jet.const 0 q, Jet.const 0 q, jw1_22 J, jw1_23 J, Jet.const 0 q, Jet.const 0 q, jw1_32 J, jw1_33 J]

theorem jw2 (J : Jets a Q2 P2 S Q P Q1 P1 q) (x y : Fin 4) : Jet (fun q => w2 a (q 1) (q 2) (S q) (Q q) (P q) (Q1 q) (P1 q) x y) q (w2r a (q 1) (q 2) (S q) (Q q) (P q) (Q1 q) (P1 q) Q2 P2 x y) (w2c a (q 1) (q 2) (S q) (Q q) (P q) (Q1 q) (P1 q) Q2 P2 x y) := by
  fin_cases x <;> fin_cases y
  exacts [jw2_00 J, jw2_01 J, Jet.const 0 q, Jet.const 0 q, jw2_10 J, jw2_11 J, Jet.const 0 q, Jet.const 0 q, Jet.const 0 q, Jet.const 0 q, jw2_22 J, jw2_23 J, Jet.const 0 q, Jet.const 0 q, jw2_32 J, jw2_33 J]

theorem jw3 (J : Jets a Q2 P2 S Q P Q1 P1 q) (x y : Fin 4) : Jet (fun q => w3 a (q 1) (q 2) (S q) (Q q) (P q) (Q1 q) (P1 q) x y) q (w3r a (q 1) (q 2) (S q) (Q q) (P q) (Q1 q) (P1 q) Q2 P2 x y) (w3c a (q 1) (q 2) (S q) (Q q) (P q) (Q1 q) (P1 q) Q2 P2 x y) := by
  fin_cases x <;> fin_cases y
  exacts [Jet.const 0 q, Jet.const 0 q, jw3_02 J, jw3_03 J, Jet.const 0 q, Jet.const 0 q, jw3_12 J, jw3_13 J, jw3_20 J, jw3_21 J, Jet.const 0 q, Jet.const 0 q, jw3_30 J, jw3_31 J, Jet.const 0 q, Jet.const 0 q]

end RH.TurningLambda
