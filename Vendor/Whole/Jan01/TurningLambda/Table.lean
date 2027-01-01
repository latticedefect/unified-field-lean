import Vendor.Whole.Dec26.DiracTwistor.FrameCurvature
import Vendor.Whole.Dec24.GravityLaw.KerrVacuum.AlgGamma

/-!
# A turning metric with two free functions: the frame and its connection

**In plain words.** Take the turning hole and leave two things in it free: a function `Q` of the radius and a function `P` of `c = cos θ`. The frame is `dr`, `dc`, `a dt − (r² + a²) dφ`, `dt − a (1 − c²) dφ`, and the metric in it is `S/Q`, `S/P`, `P/S`, `−Q/S`
with `S = r² + a² c²`. Here are the tables of the frame, of its connection (`tw`) and of the derivatives of that (`tdw`), and the proofs that the connection has no torsion and keeps the metric.

The plan, and the theorem that gives a curvature from a frame (`RH.DiracTwistor.riemM_frame`), are those of the tree's hole with two hands (`Dec26/DiracTwistor/TwoHands.lean`), whose two functions are fixed. The tables were written by a script; every entry is proved.
-/

set_option autoImplicit false
set_option linter.unusedVariables false

noncomputable section

namespace RH.TurningLambda

open RH.GravityLaw RH.GravityLaw.KerrVacuum Matrix

/-- What the letters are. -/
structure Rel (a r c S Q P : ℝ) : Prop where
  hS : S = r ^ 2 + a ^ 2 * c ^ 2
  S0 : S ≠ 0
  Q0 : Q ≠ 0
  P0 : P ≠ 0

/-- Identities between the tables. -/
macro "lfin " R:term : tactic => `(tactic| (
  have hS := Rel.hS $R
  have S0 := Rel.S0 $R
  have Q0 := Rel.Q0 $R
  have P0 := Rel.P0 $R
  first
    | (ring1; done)
    | (field_simp; done)
    | (field_simp; ring1; done)
    | (field_simp; simp only [hS]; ring1)))

/-- The coframe. -/
def tE (a r c : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  !![0, 1, 0, 0; 0, 0, 1, 0; a, 0, 0, -(r ^ 2 + a ^ 2); 1, 0, 0, -(a * (1 - c ^ 2))]

/-- Its inverse. -/
def tEi (a r c S : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  !![0, 0, -(a * (1 - c ^ 2)) / S, (r ^ 2 + a ^ 2) / S; 1, 0, 0, 0; 0, 1, 0, 0; 0, 0, -1 / S, a / S]

/-- Its derivative. -/
def tdE (a r c : ℝ) : Fin 4 → Matrix (Fin 4) (Fin 4) ℝ :=
  ![0, !![0, 0, 0, 0; 0, 0, 0, 0; 0, 0, 0, -(2 * r); 0, 0, 0, 0], !![0, 0, 0, 0; 0, 0, 0, 0; 0, 0, 0, 0; 0, 0, 0, 2 * a * c], 0]

/-- The metric in the frame. -/
def tD (S Q P : ℝ) : Matrix (Fin 4) (Fin 4) ℝ := !![S / Q, 0, 0, 0; 0, S / P, 0, 0; 0, 0, P / S, 0; 0, 0, 0, -Q / S]

/-- Its derivative. -/
def tdD (a r c S Q P Q1 P1 : ℝ) : Fin 4 → Matrix (Fin 4) (Fin 4) ℝ :=
  ![0, !![(2 * r * Q - S * Q1) / Q ^ 2, 0, 0, 0; 0, 2 * r / P, 0, 0; 0, 0, -(P * (2 * r)) / S ^ 2, 0; 0, 0, 0, (-Q1 * S - -Q * (2 * r)) / S ^ 2],
    !![2 * a ^ 2 * c / Q, 0, 0, 0; 0, (2 * a ^ 2 * c * P - S * P1) / P ^ 2, 0, 0; 0, 0, (P1 * S - P * (2 * a ^ 2 * c)) / S ^ 2, 0; 0, 0, 0, Q * (2 * a ^ 2 * c) / S ^ 2], 0]

/-- The connection along the coordinate `0`. -/
def w0 (a r c S Q P Q1 P1 : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  !![0, 0, 0, ((Q * (((S * Q1) - ((2 * r) * Q)) + (((2 * (a ^ 2)) * r) * P))) / (2 * (S ^ 3))); 0, 0, (-(((a * P) * (((S * P1) - (((2 * (a ^ 2)) * c) * P)) + ((2 * c) * Q))) / (2 * (S ^ 3)))), 0; 0, ((a * (((S * P1) - (((2 * (a ^ 2)) * c) * P)) + ((2 * c) * Q))) / ((2 * S) * P)), 0, 0; ((((S * Q1) - ((2 * r) * Q)) + (((2 * (a ^ 2)) * r) * P)) / ((2 * S) * Q)), 0, 0, 0]

/-- The connection along the coordinate `1`. -/
def w1 (a r c S Q P Q1 P1 : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  !![(-(((S * Q1) - ((2 * r) * Q)) / ((2 * S) * Q))), (((a ^ 2) * c) / S), 0, 0; (-((((a ^ 2) * c) * P) / (S * Q))), (r / S), 0, 0; 0, 0, (-(r / S)), ((a * r) / S); 0, 0, (((a * r) * P) / (S * Q)), (((S * Q1) - ((2 * r) * Q)) / ((2 * S) * Q))]

/-- The connection along the coordinate `2`. -/
def w2 (a r c S Q P Q1 P1 : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  !![(((a ^ 2) * c) / S), (-((r * Q) / (S * P))), 0, 0; (r / S), (-(((S * P1) - (((2 * (a ^ 2)) * c) * P)) / ((2 * S) * P))), 0, 0; 0, 0, (((S * P1) - (((2 * (a ^ 2)) * c) * P)) / ((2 * S) * P)), (((a * c) * Q) / (S * P)); 0, 0, ((a * c) / S), (-(((a ^ 2) * c) / S))]

/-- The connection along the coordinate `3`. -/
def w3 (a r c S Q P Q1 P1 : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  !![0, 0, (((r * P) * Q) / (S ^ 2)), (-(((a * Q) * ((((2 * ((r ^ 2) + (a ^ 2))) * r) * P) + ((1 - (c ^ 2)) * ((S * Q1) - ((2 * r) * Q))))) / (2 * (S ^ 3)))); 0, 0, ((P * ((((r ^ 2) + (a ^ 2)) * ((S * P1) - (((2 * (a ^ 2)) * c) * P))) + ((((2 * (a ^ 2)) * (1 - (c ^ 2))) * c) * Q))) / (2 * (S ^ 3))), ((((a * c) * P) * Q) / (S ^ 2)); (-r), (-(((((r ^ 2) + (a ^ 2)) * ((S * P1) - (((2 * (a ^ 2)) * c) * P))) + ((((2 * (a ^ 2)) * (1 - (c ^ 2))) * c) * Q)) / ((2 * S) * P))), 0, 0; (-((a * ((((2 * ((r ^ 2) + (a ^ 2))) * r) * P) + ((1 - (c ^ 2)) * ((S * Q1) - ((2 * r) * Q))))) / ((2 * S) * Q))), (a * c), 0, 0]

/-- The connection. -/
def tw (a r c S Q P Q1 P1 : ℝ) : Fin 4 → Matrix (Fin 4) (Fin 4) ℝ := ![w0 a r c S Q P Q1 P1, w1 a r c S Q P Q1 P1, w2 a r c S Q P Q1 P1, w3 a r c S Q P Q1 P1]

/-- The derivative of `w0` along `r`. -/
def w0r (a r c S Q P Q1 P1 Q2 P2 : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  !![0, 0, 0, ((((Q1 * (((S * Q1) - ((2 * r) * Q)) + (((2 * (a ^ 2)) * r) * P))) + (Q * (((((2 * r) * Q1) + (S * Q2)) - (((2 * 1) * Q) + ((2 * r) * Q1))) + (((2 * (a ^ 2)) * 1) * P)))) * (2 * (S ^ 3)) - (Q * (((S * Q1) - ((2 * r) * Q)) + (((2 * (a ^ 2)) * r) * P))) * (2 * (3 * S ^ 2 * (2 * r)))) / (2 * (S ^ 3)) ^ 2); 0, 0, (-((((a * P) * (((2 * r) * P1) + ((2 * c) * Q1))) * (2 * (S ^ 3)) - ((a * P) * (((S * P1) - (((2 * (a ^ 2)) * c) * P)) + ((2 * c) * Q))) * (2 * (3 * S ^ 2 * (2 * r)))) / (2 * (S ^ 3)) ^ 2)), 0; 0, (((a * (((2 * r) * P1) + ((2 * c) * Q1))) * ((2 * S) * P) - (a * (((S * P1) - (((2 * (a ^ 2)) * c) * P)) + ((2 * c) * Q))) * ((2 * (2 * r)) * P)) / ((2 * S) * P) ^ 2), 0, 0; (((((((2 * r) * Q1) + (S * Q2)) - (((2 * 1) * Q) + ((2 * r) * Q1))) + (((2 * (a ^ 2)) * 1) * P)) * ((2 * S) * Q) - (((S * Q1) - ((2 * r) * Q)) + (((2 * (a ^ 2)) * r) * P)) * (((2 * (2 * r)) * Q) + ((2 * S) * Q1))) / ((2 * S) * Q) ^ 2), 0, 0, 0]

/-- The derivative of `w0` along `c`. -/
def w0c (a r c S Q P Q1 P1 Q2 P2 : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  !![0, 0, 0, (((Q * (((2 * a ^ 2 * c) * Q1) + (((2 * (a ^ 2)) * r) * P1))) * (2 * (S ^ 3)) - (Q * (((S * Q1) - ((2 * r) * Q)) + (((2 * (a ^ 2)) * r) * P))) * (2 * (3 * S ^ 2 * (2 * a ^ 2 * c)))) / (2 * (S ^ 3)) ^ 2); 0, 0, (-(((((a * P1) * (((S * P1) - (((2 * (a ^ 2)) * c) * P)) + ((2 * c) * Q))) + ((a * P) * (((((2 * a ^ 2 * c) * P1) + (S * P2)) - ((((2 * (a ^ 2)) * 1) * P) + (((2 * (a ^ 2)) * c) * P1))) + ((2 * 1) * Q)))) * (2 * (S ^ 3)) - ((a * P) * (((S * P1) - (((2 * (a ^ 2)) * c) * P)) + ((2 * c) * Q))) * (2 * (3 * S ^ 2 * (2 * a ^ 2 * c)))) / (2 * (S ^ 3)) ^ 2)), 0; 0, (((a * (((((2 * a ^ 2 * c) * P1) + (S * P2)) - ((((2 * (a ^ 2)) * 1) * P) + (((2 * (a ^ 2)) * c) * P1))) + ((2 * 1) * Q))) * ((2 * S) * P) - (a * (((S * P1) - (((2 * (a ^ 2)) * c) * P)) + ((2 * c) * Q))) * (((2 * (2 * a ^ 2 * c)) * P) + ((2 * S) * P1))) / ((2 * S) * P) ^ 2), 0, 0; (((((2 * a ^ 2 * c) * Q1) + (((2 * (a ^ 2)) * r) * P1)) * ((2 * S) * Q) - (((S * Q1) - ((2 * r) * Q)) + (((2 * (a ^ 2)) * r) * P)) * ((2 * (2 * a ^ 2 * c)) * Q)) / ((2 * S) * Q) ^ 2), 0, 0, 0]

/-- The derivative of `w1` along `r`. -/
def w1r (a r c S Q P Q1 P1 Q2 P2 : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  !![(-((((((2 * r) * Q1) + (S * Q2)) - (((2 * 1) * Q) + ((2 * r) * Q1))) * ((2 * S) * Q) - ((S * Q1) - ((2 * r) * Q)) * (((2 * (2 * r)) * Q) + ((2 * S) * Q1))) / ((2 * S) * Q) ^ 2)), ((-(((a ^ 2) * c) * (2 * r))) / S ^ 2), 0, 0; (-((-((((a ^ 2) * c) * P) * (((2 * r) * Q) + (S * Q1)))) / (S * Q) ^ 2)), ((1 * S - r * (2 * r)) / S ^ 2), 0, 0; 0, 0, (-((1 * S - r * (2 * r)) / S ^ 2)), (((a * 1) * S - (a * r) * (2 * r)) / S ^ 2); 0, 0, ((((a * 1) * P) * (S * Q) - ((a * r) * P) * (((2 * r) * Q) + (S * Q1))) / (S * Q) ^ 2), ((((((2 * r) * Q1) + (S * Q2)) - (((2 * 1) * Q) + ((2 * r) * Q1))) * ((2 * S) * Q) - ((S * Q1) - ((2 * r) * Q)) * (((2 * (2 * r)) * Q) + ((2 * S) * Q1))) / ((2 * S) * Q) ^ 2)]

/-- The derivative of `w1` along `c`. -/
def w1c (a r c S Q P Q1 P1 Q2 P2 : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  !![(-((((2 * a ^ 2 * c) * Q1) * ((2 * S) * Q) - ((S * Q1) - ((2 * r) * Q)) * ((2 * (2 * a ^ 2 * c)) * Q)) / ((2 * S) * Q) ^ 2)), ((((a ^ 2) * 1) * S - ((a ^ 2) * c) * (2 * a ^ 2 * c)) / S ^ 2), 0, 0; (-((((((a ^ 2) * 1) * P) + (((a ^ 2) * c) * P1)) * (S * Q) - (((a ^ 2) * c) * P) * ((2 * a ^ 2 * c) * Q)) / (S * Q) ^ 2)), ((-(r * (2 * a ^ 2 * c))) / S ^ 2), 0, 0; 0, 0, (-((-(r * (2 * a ^ 2 * c))) / S ^ 2)), ((-((a * r) * (2 * a ^ 2 * c))) / S ^ 2); 0, 0, ((((a * r) * P1) * (S * Q) - ((a * r) * P) * ((2 * a ^ 2 * c) * Q)) / (S * Q) ^ 2), ((((2 * a ^ 2 * c) * Q1) * ((2 * S) * Q) - ((S * Q1) - ((2 * r) * Q)) * ((2 * (2 * a ^ 2 * c)) * Q)) / ((2 * S) * Q) ^ 2)]

/-- The derivative of `w2` along `r`. -/
def w2r (a r c S Q P Q1 P1 Q2 P2 : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  !![((-(((a ^ 2) * c) * (2 * r))) / S ^ 2), (-((((1 * Q) + (r * Q1)) * (S * P) - (r * Q) * ((2 * r) * P)) / (S * P) ^ 2)), 0, 0; ((1 * S - r * (2 * r)) / S ^ 2), (-((((2 * r) * P1) * ((2 * S) * P) - ((S * P1) - (((2 * (a ^ 2)) * c) * P)) * ((2 * (2 * r)) * P)) / ((2 * S) * P) ^ 2)), 0, 0; 0, 0, ((((2 * r) * P1) * ((2 * S) * P) - ((S * P1) - (((2 * (a ^ 2)) * c) * P)) * ((2 * (2 * r)) * P)) / ((2 * S) * P) ^ 2), ((((a * c) * Q1) * (S * P) - ((a * c) * Q) * ((2 * r) * P)) / (S * P) ^ 2); 0, 0, ((-((a * c) * (2 * r))) / S ^ 2), (-((-(((a ^ 2) * c) * (2 * r))) / S ^ 2))]

/-- The derivative of `w2` along `c`. -/
def w2c (a r c S Q P Q1 P1 Q2 P2 : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  !![((((a ^ 2) * 1) * S - ((a ^ 2) * c) * (2 * a ^ 2 * c)) / S ^ 2), (-((-((r * Q) * (((2 * a ^ 2 * c) * P) + (S * P1)))) / (S * P) ^ 2)), 0, 0; ((-(r * (2 * a ^ 2 * c))) / S ^ 2), (-((((((2 * a ^ 2 * c) * P1) + (S * P2)) - ((((2 * (a ^ 2)) * 1) * P) + (((2 * (a ^ 2)) * c) * P1))) * ((2 * S) * P) - ((S * P1) - (((2 * (a ^ 2)) * c) * P)) * (((2 * (2 * a ^ 2 * c)) * P) + ((2 * S) * P1))) / ((2 * S) * P) ^ 2)), 0, 0; 0, 0, ((((((2 * a ^ 2 * c) * P1) + (S * P2)) - ((((2 * (a ^ 2)) * 1) * P) + (((2 * (a ^ 2)) * c) * P1))) * ((2 * S) * P) - ((S * P1) - (((2 * (a ^ 2)) * c) * P)) * (((2 * (2 * a ^ 2 * c)) * P) + ((2 * S) * P1))) / ((2 * S) * P) ^ 2), ((((a * 1) * Q) * (S * P) - ((a * c) * Q) * (((2 * a ^ 2 * c) * P) + (S * P1))) / (S * P) ^ 2); 0, 0, (((a * 1) * S - (a * c) * (2 * a ^ 2 * c)) / S ^ 2), (-((((a ^ 2) * 1) * S - ((a ^ 2) * c) * (2 * a ^ 2 * c)) / S ^ 2))]

/-- The derivative of `w3` along `r`. -/
def w3r (a r c S Q P Q1 P1 Q2 P2 : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  !![0, 0, (((((1 * P) * Q) + ((r * P) * Q1)) * (S ^ 2) - ((r * P) * Q) * (2 * S * (2 * r))) / (S ^ 2) ^ 2), (-(((((a * Q1) * ((((2 * ((r ^ 2) + (a ^ 2))) * r) * P) + ((1 - (c ^ 2)) * ((S * Q1) - ((2 * r) * Q))))) + ((a * Q) * (((((2 * (2 * r * 1)) * r) + ((2 * ((r ^ 2) + (a ^ 2))) * 1)) * P) + ((1 - (c ^ 2)) * ((((2 * r) * Q1) + (S * Q2)) - (((2 * 1) * Q) + ((2 * r) * Q1))))))) * (2 * (S ^ 3)) - ((a * Q) * ((((2 * ((r ^ 2) + (a ^ 2))) * r) * P) + ((1 - (c ^ 2)) * ((S * Q1) - ((2 * r) * Q))))) * (2 * (3 * S ^ 2 * (2 * r)))) / (2 * (S ^ 3)) ^ 2)); 0, 0, (((P * ((((2 * r * 1) * ((S * P1) - (((2 * (a ^ 2)) * c) * P))) + (((r ^ 2) + (a ^ 2)) * ((2 * r) * P1))) + ((((2 * (a ^ 2)) * (1 - (c ^ 2))) * c) * Q1))) * (2 * (S ^ 3)) - (P * ((((r ^ 2) + (a ^ 2)) * ((S * P1) - (((2 * (a ^ 2)) * c) * P))) + ((((2 * (a ^ 2)) * (1 - (c ^ 2))) * c) * Q))) * (2 * (3 * S ^ 2 * (2 * r)))) / (2 * (S ^ 3)) ^ 2), (((((a * c) * P) * Q1) * (S ^ 2) - (((a * c) * P) * Q) * (2 * S * (2 * r))) / (S ^ 2) ^ 2); (-1), (-((((((2 * r * 1) * ((S * P1) - (((2 * (a ^ 2)) * c) * P))) + (((r ^ 2) + (a ^ 2)) * ((2 * r) * P1))) + ((((2 * (a ^ 2)) * (1 - (c ^ 2))) * c) * Q1)) * ((2 * S) * P) - ((((r ^ 2) + (a ^ 2)) * ((S * P1) - (((2 * (a ^ 2)) * c) * P))) + ((((2 * (a ^ 2)) * (1 - (c ^ 2))) * c) * Q)) * ((2 * (2 * r)) * P)) / ((2 * S) * P) ^ 2)), 0, 0; (-(((a * (((((2 * (2 * r * 1)) * r) + ((2 * ((r ^ 2) + (a ^ 2))) * 1)) * P) + ((1 - (c ^ 2)) * ((((2 * r) * Q1) + (S * Q2)) - (((2 * 1) * Q) + ((2 * r) * Q1)))))) * ((2 * S) * Q) - (a * ((((2 * ((r ^ 2) + (a ^ 2))) * r) * P) + ((1 - (c ^ 2)) * ((S * Q1) - ((2 * r) * Q))))) * (((2 * (2 * r)) * Q) + ((2 * S) * Q1))) / ((2 * S) * Q) ^ 2)), 0, 0, 0]

/-- The derivative of `w3` along `c`. -/
def w3c (a r c S Q P Q1 P1 Q2 P2 : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  !![0, 0, ((((r * P1) * Q) * (S ^ 2) - ((r * P) * Q) * (2 * S * (2 * a ^ 2 * c))) / (S ^ 2) ^ 2), (-((((a * Q) * ((((2 * ((r ^ 2) + (a ^ 2))) * r) * P1) + (((-(2 * c * 1)) * ((S * Q1) - ((2 * r) * Q))) + ((1 - (c ^ 2)) * ((2 * a ^ 2 * c) * Q1))))) * (2 * (S ^ 3)) - ((a * Q) * ((((2 * ((r ^ 2) + (a ^ 2))) * r) * P) + ((1 - (c ^ 2)) * ((S * Q1) - ((2 * r) * Q))))) * (2 * (3 * S ^ 2 * (2 * a ^ 2 * c)))) / (2 * (S ^ 3)) ^ 2)); 0, 0, ((((P1 * ((((r ^ 2) + (a ^ 2)) * ((S * P1) - (((2 * (a ^ 2)) * c) * P))) + ((((2 * (a ^ 2)) * (1 - (c ^ 2))) * c) * Q))) + (P * ((((r ^ 2) + (a ^ 2)) * ((((2 * a ^ 2 * c) * P1) + (S * P2)) - ((((2 * (a ^ 2)) * 1) * P) + (((2 * (a ^ 2)) * c) * P1)))) + (((((2 * (a ^ 2)) * (-(2 * c * 1))) * c) + (((2 * (a ^ 2)) * (1 - (c ^ 2))) * 1)) * Q)))) * (2 * (S ^ 3)) - (P * ((((r ^ 2) + (a ^ 2)) * ((S * P1) - (((2 * (a ^ 2)) * c) * P))) + ((((2 * (a ^ 2)) * (1 - (c ^ 2))) * c) * Q))) * (2 * (3 * S ^ 2 * (2 * a ^ 2 * c)))) / (2 * (S ^ 3)) ^ 2), ((((((a * 1) * P) + ((a * c) * P1)) * Q) * (S ^ 2) - (((a * c) * P) * Q) * (2 * S * (2 * a ^ 2 * c))) / (S ^ 2) ^ 2); 0, (-((((((r ^ 2) + (a ^ 2)) * ((((2 * a ^ 2 * c) * P1) + (S * P2)) - ((((2 * (a ^ 2)) * 1) * P) + (((2 * (a ^ 2)) * c) * P1)))) + (((((2 * (a ^ 2)) * (-(2 * c * 1))) * c) + (((2 * (a ^ 2)) * (1 - (c ^ 2))) * 1)) * Q)) * ((2 * S) * P) - ((((r ^ 2) + (a ^ 2)) * ((S * P1) - (((2 * (a ^ 2)) * c) * P))) + ((((2 * (a ^ 2)) * (1 - (c ^ 2))) * c) * Q)) * (((2 * (2 * a ^ 2 * c)) * P) + ((2 * S) * P1))) / ((2 * S) * P) ^ 2)), 0, 0; (-(((a * ((((2 * ((r ^ 2) + (a ^ 2))) * r) * P1) + (((-(2 * c * 1)) * ((S * Q1) - ((2 * r) * Q))) + ((1 - (c ^ 2)) * ((2 * a ^ 2 * c) * Q1))))) * ((2 * S) * Q) - (a * ((((2 * ((r ^ 2) + (a ^ 2))) * r) * P) + ((1 - (c ^ 2)) * ((S * Q1) - ((2 * r) * Q))))) * ((2 * (2 * a ^ 2 * c)) * Q)) / ((2 * S) * Q) ^ 2)), (a * 1), 0, 0]

/-- `tdw i j` is `∂_i ω_j`. -/
def tdw (a r c S Q P Q1 P1 Q2 P2 : ℝ) : Fin 4 → Fin 4 → Matrix (Fin 4) (Fin 4) ℝ :=
  ![0, ![w0r a r c S Q P Q1 P1 Q2 P2, w1r a r c S Q P Q1 P1 Q2 P2, w2r a r c S Q P Q1 P1 Q2 P2, w3r a r c S Q P Q1 P1 Q2 P2], ![w0c a r c S Q P Q1 P1 Q2 P2, w1c a r c S Q P Q1 P1 Q2 P2, w2c a r c S Q P Q1 P1 Q2 P2, w3c a r c S Q P Q1 P1 Q2 P2], 0]

variable {a r c S Q P : ℝ}

theorem tE_inv (R : Rel a r c S Q P) : tE a r c * tEi a r c S = 1 := by
  ext x y
  revert x y
  refine all4 ?_ ?_ ?_ ?_ <;> refine all4 ?_ ?_ ?_ ?_ <;> rw [Matrix.mul_apply] <;> simp only [tE, tEi] <;> entries <;>
    simp only [Matrix.one_apply_eq, ne_eq, Fin.reduceEq, not_false_eq_true, Matrix.one_apply_ne] <;> lfin R

/-- The connection has no torsion. -/
theorem t_torsion (R : Rel a r c S Q P) (Q1 P1 : ℝ) : ∀ x i j : Fin 4, (tdE a r c i + tw a r c S Q P Q1 P1 i * tE a r c) x j = (tdE a r c j + tw a r c S Q P Q1 P1 j * tE a r c) x i := by
  refine all4 ?_ ?_ ?_ ?_ <;> refine all4 ?_ ?_ ?_ ?_ <;> refine all4 ?_ ?_ ?_ ?_ <;> first
    | rfl
    | (simp only [tE, tdE, tw, w0, w1, w2, w3, Matrix.add_apply, Matrix.mul_apply] <;> entries <;> lfin R)

/-- The connection keeps the metric of the frame. -/
theorem t_keeps (R : Rel a r c S Q P) (Q1 P1 : ℝ) : ∀ i : Fin 4, tdD a r c S Q P Q1 P1 i = (tw a r c S Q P Q1 P1 i)ᵀ * tD S Q P + tD S Q P * tw a r c S Q P Q1 P1 i := by
  intro i
  ext x y
  revert i x y
  refine all4 ?_ ?_ ?_ ?_ <;> refine all4 ?_ ?_ ?_ ?_ <;> refine all4 ?_ ?_ ?_ ?_ <;>
    simp only [tD, tdD, tw, w0, w1, w2, w3, Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply] <;> entries <;> lfin R

end RH.TurningLambda
