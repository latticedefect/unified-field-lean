import Vendor.Whole.Dec26.DiracTwistor.FrameCurvature
import Vendor.Whole.Dec24.GravityLaw.KerrVacuum.AlgGamma

/-!
# The tables of the hole with two hands

The frame `dr, dx, α dt + (r² − α² − N²) dφ, dt + (2N x − α (1 − x²)) dφ`, `x = cos θ`, of the spinning hole of mass `M`, twist `N` and spin `α` in imaginary time; the matrices of its connection along the four coordinates
(`tw`), their derivatives, and its curvature (`handF`). In the frame the curvature has two numbers in it, `u` and `t`. The letters are `p = N + α x`, `S = r² − p²`, `D = r² − 2Mr + N² − α²`, `v = 1 − x²`.

The tables were written by a script from the symbolic form of the metric; every entry is proved here and in `TwoHandsAlg*.lean`.
-/

set_option autoImplicit false
set_option linter.unusedVariables false

noncomputable section

namespace RH.DiracTwistor

open RH.GravityLaw RH.GravityLaw.KerrVacuum Matrix

/-- The relations between the letters. -/
structure TRel (M N α r x S D v p : ℝ) : Prop where
  hS : S = r ^ 2 - p ^ 2
  hD : D = r ^ 2 - 2 * M * r + N ^ 2 - α ^ 2
  hv : v = 1 - x ^ 2
  hp : p = N + α * x
  S0 : S ≠ 0
  D0 : D ≠ 0
  v0 : v ≠ 0

/-- The letters as functions, with their partial derivatives at `q`. -/
structure TJets (M N α : ℝ) (S D v p : Coord 4 → ℝ) (q : Coord 4) : Prop where
  rel : TRel M N α (q 1) (q 2) (S q) (D q) (v q) (p q)
  S : Jet S q (2 * q 1) (-(2 * α * p q))
  D : Jet D q (2 * q 1 - 2 * M) 0
  v : Jet v q 0 (-(2 * q 2))
  p : Jet p q 0 α

theorem TJets.S0 {M N α : ℝ} {S D v p : Coord 4 → ℝ} {q : Coord 4} (J : TJets M N α S D v p q) : S q ≠ 0 := J.rel.S0
theorem TJets.D0 {M N α : ℝ} {S D v p : Coord 4 → ℝ} {q : Coord 4} (J : TJets M N α S D v p q) : D q ≠ 0 := J.rel.D0
theorem TJets.v0 {M N α : ℝ} {S D v p : Coord 4 → ℝ} {q : Coord 4} (J : TJets M N α S D v p q) : v q ≠ 0 := J.rel.v0

/-- Identities between the tables, from the relations of the letters. -/
macro "tfin " R:term : tactic => `(tactic| (
  have hS := TRel.hS $R
  have hD := TRel.hD $R
  have hv := TRel.hv $R
  have hp := TRel.hp $R
  have S0 := TRel.S0 $R
  have D0 := TRel.D0 $R
  have v0 := TRel.v0 $R
  first
    | (ring1; done)
    | (field_simp; done)
    | (field_simp; ring1; done)
    | (field_simp; simp only [hS, hD, hv, hp]; ring1)))

/-- The coframe. -/
def tE (M N α r x S D v p : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  !![0, 1, 0, 0; 0, 0, 1, 0; α, 0, 0, ((r ^ 2 - α ^ 2) - N ^ 2); 1, 0, 0, (((2 * N) * x) - (α * v))]

/-- Its inverse. -/
def tEi (M N α r x S D v p : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  !![0, 0, -((((2 * N) * x) - (α * v)) / S), ((r ^ 2 - α ^ 2) - N ^ 2) / S; 1, 0, 0, 0; 0, 1, 0, 0; 0, 0, 1 / S, -(α / S)]

/-- The derivative of the coframe. -/
def tdE (M N α r x S D v p : ℝ) : Fin 4 → Matrix (Fin 4) (Fin 4) ℝ :=
  ![0, !![0, 0, 0, 0; 0, 0, 0, 0; 0, 0, 0, 2 * r; 0, 0, 0, 0], !![0, 0, 0, 0; 0, 0, 0, 0; 0, 0, 0, 0; 0, 0, 0, 2 * p], 0]

/-- The metric in the frame. -/
def tD (M N α r x S D v p : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  !![S / D, 0, 0, 0; 0, S / v, 0, 0; 0, 0, v / S, 0; 0, 0, 0, D / S]

/-- Its derivative. -/
def tdD (M N α r x S D v p : ℝ) : Fin 4 → Matrix (Fin 4) (Fin 4) ℝ :=
  ![0, !![((((2 * r) * D) - (S * ((2 * r) - (2 * M)))) / D ^ 2), 0, 0, 0; 0, (((2 * r) * v) / v ^ 2), 0, 0; 0, 0, ((-(v * (2 * r))) / S ^ 2), 0; 0, 0, 0, (((((2 * r) - (2 * M)) * S) - (D * (2 * r))) / S ^ 2)], !![(((-((2 * α) * p)) * D) / D ^ 2), 0, 0, 0; 0, ((((-((2 * α) * p)) * v) - (S * (-(2 * x)))) / v ^ 2), 0, 0; 0, 0, ((((-(2 * x)) * S) - (v * (-((2 * α) * p)))) / S ^ 2), 0; 0, 0, 0, ((-(D * (-((2 * α) * p)))) / S ^ 2)], 0]

/-- The connection along the coordinate `0`. -/
def tw0 (M N α r x S D v p : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  !![0, 0, 0, (-((D * ((M * (r ^ 2 + p ^ 2)) - (((2 * N) * r) * p))) / S ^ 3)); 0, 0, (-((v * ((N * (r ^ 2 + p ^ 2)) - (((2 * M) * r) * p))) / S ^ 3)), 0; 0, (((N * (r ^ 2 + p ^ 2)) - (((2 * M) * r) * p)) / (v * S)), 0, 0; (((M * (r ^ 2 + p ^ 2)) - (((2 * N) * r) * p)) / (D * S)), 0, 0, 0]

/-- The connection along the coordinate `1`. -/
def tw1 (M N α r x S D v p : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  !![(-((((M * (r ^ 2 + p ^ 2)) - (((2 * N) * r) * p)) + ((r * α ^ 2) * v)) / (D * S))), (-((α * p) / S)), 0, 0; (((α * v) * p) / (D * S)), (r / S), 0, 0; 0, 0, (-(r / S)), ((α * r) / S); 0, 0, (-(((α * v) * r) / (D * S))), ((((M * (r ^ 2 + p ^ 2)) - (((2 * N) * r) * p)) + ((r * α ^ 2) * v)) / (D * S))]

/-- The connection along the coordinate `2`. -/
def tw2 (M N α r x S D v p : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  !![(-((α * p) / S)), (-((r * D) / (v * S))), 0, 0; (r / S), (-((((α * v) * p) - (x * S)) / (v * S))), 0, 0; 0, 0, ((((α * v) * p) - (x * S)) / (v * S)), ((D * p) / (v * S)); 0, 0, (-(p / S)), ((α * p) / S)]

/-- The connection along the coordinate `3`. -/
def tw3 (M N α r x S D v p : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  !![0, 0, (-(((v * r) * D) / S ^ 2)), (-((D * (((((2 * N) * x) - (α * v)) * ((M * (r ^ 2 + p ^ 2)) - (((2 * N) * r) * p))) - (((α * v) * r) * S))) / S ^ 3)); 0, 0, ((v * (((x * S ^ 2) - ((((2 * N) * x) - (α * v)) * ((N * (r ^ 2 + p ^ 2)) - (((2 * M) * r) * p)))) - (((α * v) * p) * S))) / S ^ 3), (-(((v * D) * p) / S ^ 2)); r, (-((((x * S ^ 2) - ((((2 * N) * x) - (α * v)) * ((N * (r ^ 2 + p ^ 2)) - (((2 * M) * r) * p)))) - (((α * v) * p) * S)) / (v * S))), 0, 0; ((((((2 * N) * x) - (α * v)) * ((M * (r ^ 2 + p ^ 2)) - (((2 * N) * r) * p))) - (((α * v) * r) * S)) / (D * S)), p, 0, 0]

/-- The connection. -/
def tw (M N α r x S D v p : ℝ) : Fin 4 → Matrix (Fin 4) (Fin 4) ℝ :=
  ![tw0 M N α r x S D v p, tw1 M N α r x S D v p, tw2 M N α r x S D v p, tw3 M N α r x S D v p]

/-- The derivative of `tw0` along `r`. -/
def tw0r (M N α r x S D v p : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  !![0, 0, 0, (-(((((((2 * r) - (2 * M)) * ((M * (r ^ 2 + p ^ 2)) - (((2 * N) * r) * p))) + (D * ((M * (2 * r)) - ((2 * N) * p)))) * S ^ 3) - ((D * ((M * (r ^ 2 + p ^ 2)) - (((2 * N) * r) * p))) * ((3 * S ^ 2) * (2 * r)))) / (S ^ 3) ^ 2)); 0, 0, (-((((v * ((N * (2 * r)) - ((2 * M) * p))) * S ^ 3) - ((v * ((N * (r ^ 2 + p ^ 2)) - (((2 * M) * r) * p))) * ((3 * S ^ 2) * (2 * r)))) / (S ^ 3) ^ 2)), 0; 0, (((((N * (2 * r)) - ((2 * M) * p)) * (v * S)) - (((N * (r ^ 2 + p ^ 2)) - (((2 * M) * r) * p)) * (v * (2 * r)))) / (v * S) ^ 2), 0, 0; (((((M * (2 * r)) - ((2 * N) * p)) * (D * S)) - (((M * (r ^ 2 + p ^ 2)) - (((2 * N) * r) * p)) * ((((2 * r) - (2 * M)) * S) + (D * (2 * r))))) / (D * S) ^ 2), 0, 0, 0]

/-- The derivative of `tw0` along `x`. -/
def tw0x (M N α r x S D v p : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  !![0, 0, 0, (-((((D * ((M * ((2 * p) * α)) - (((2 * N) * r) * α))) * S ^ 3) - ((D * ((M * (r ^ 2 + p ^ 2)) - (((2 * N) * r) * p))) * ((3 * S ^ 2) * (-((2 * α) * p))))) / (S ^ 3) ^ 2)); 0, 0, (-((((((-(2 * x)) * ((N * (r ^ 2 + p ^ 2)) - (((2 * M) * r) * p))) + (v * ((N * ((2 * p) * α)) - (((2 * M) * r) * α)))) * S ^ 3) - ((v * ((N * (r ^ 2 + p ^ 2)) - (((2 * M) * r) * p))) * ((3 * S ^ 2) * (-((2 * α) * p))))) / (S ^ 3) ^ 2)), 0; 0, (((((N * ((2 * p) * α)) - (((2 * M) * r) * α)) * (v * S)) - (((N * (r ^ 2 + p ^ 2)) - (((2 * M) * r) * p)) * (((-(2 * x)) * S) + (v * (-((2 * α) * p)))))) / (v * S) ^ 2), 0, 0; (((((M * ((2 * p) * α)) - (((2 * N) * r) * α)) * (D * S)) - (((M * (r ^ 2 + p ^ 2)) - (((2 * N) * r) * p)) * (D * (-((2 * α) * p))))) / (D * S) ^ 2), 0, 0, 0]

/-- The derivative of `tw1` along `r`. -/
def tw1r (M N α r x S D v p : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  !![(-((((((M * (2 * r)) - ((2 * N) * p)) + (α ^ 2 * v)) * (D * S)) - ((((M * (r ^ 2 + p ^ 2)) - (((2 * N) * r) * p)) + ((r * α ^ 2) * v)) * ((((2 * r) - (2 * M)) * S) + (D * (2 * r))))) / (D * S) ^ 2)), (-((-((α * p) * (2 * r))) / S ^ 2)), 0, 0; ((-(((α * v) * p) * ((((2 * r) - (2 * M)) * S) + (D * (2 * r))))) / (D * S) ^ 2), ((S - (r * (2 * r))) / S ^ 2), 0, 0; 0, 0, (-((S - (r * (2 * r))) / S ^ 2)), (((α * S) - ((α * r) * (2 * r))) / S ^ 2); 0, 0, (-((((α * v) * (D * S)) - (((α * v) * r) * ((((2 * r) - (2 * M)) * S) + (D * (2 * r))))) / (D * S) ^ 2)), ((((((M * (2 * r)) - ((2 * N) * p)) + (α ^ 2 * v)) * (D * S)) - ((((M * (r ^ 2 + p ^ 2)) - (((2 * N) * r) * p)) + ((r * α ^ 2) * v)) * ((((2 * r) - (2 * M)) * S) + (D * (2 * r))))) / (D * S) ^ 2)]

/-- The derivative of `tw1` along `x`. -/
def tw1x (M N α r x S D v p : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  !![(-((((((M * ((2 * p) * α)) - (((2 * N) * r) * α)) + ((r * α ^ 2) * (-(2 * x)))) * (D * S)) - ((((M * (r ^ 2 + p ^ 2)) - (((2 * N) * r) * p)) + ((r * α ^ 2) * v)) * (D * (-((2 * α) * p))))) / (D * S) ^ 2)), (-((((α * α) * S) - ((α * p) * (-((2 * α) * p)))) / S ^ 2)), 0, 0; ((((((α * (-(2 * x))) * p) + ((α * v) * α)) * (D * S)) - (((α * v) * p) * (D * (-((2 * α) * p))))) / (D * S) ^ 2), ((-(r * (-((2 * α) * p)))) / S ^ 2), 0, 0; 0, 0, (-((-(r * (-((2 * α) * p)))) / S ^ 2)), ((-((α * r) * (-((2 * α) * p)))) / S ^ 2); 0, 0, (-(((((α * (-(2 * x))) * r) * (D * S)) - (((α * v) * r) * (D * (-((2 * α) * p))))) / (D * S) ^ 2)), ((((((M * ((2 * p) * α)) - (((2 * N) * r) * α)) + ((r * α ^ 2) * (-(2 * x)))) * (D * S)) - ((((M * (r ^ 2 + p ^ 2)) - (((2 * N) * r) * p)) + ((r * α ^ 2) * v)) * (D * (-((2 * α) * p))))) / (D * S) ^ 2)]

/-- The derivative of `tw2` along `r`. -/
def tw2r (M N α r x S D v p : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  !![(-((-((α * p) * (2 * r))) / S ^ 2)), (-((((D + (r * ((2 * r) - (2 * M)))) * (v * S)) - ((r * D) * (v * (2 * r)))) / (v * S) ^ 2)), 0, 0; ((S - (r * (2 * r))) / S ^ 2), (-((((-(x * (2 * r))) * (v * S)) - ((((α * v) * p) - (x * S)) * (v * (2 * r)))) / (v * S) ^ 2)), 0, 0; 0, 0, ((((-(x * (2 * r))) * (v * S)) - ((((α * v) * p) - (x * S)) * (v * (2 * r)))) / (v * S) ^ 2), ((((((2 * r) - (2 * M)) * p) * (v * S)) - ((D * p) * (v * (2 * r)))) / (v * S) ^ 2); 0, 0, (-((-(p * (2 * r))) / S ^ 2)), ((-((α * p) * (2 * r))) / S ^ 2)]

/-- The derivative of `tw2` along `x`. -/
def tw2x (M N α r x S D v p : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  !![(-((((α * α) * S) - ((α * p) * (-((2 * α) * p)))) / S ^ 2)), (-((-((r * D) * (((-(2 * x)) * S) + (v * (-((2 * α) * p)))))) / (v * S) ^ 2)), 0, 0; ((-(r * (-((2 * α) * p)))) / S ^ 2), (-(((((((α * (-(2 * x))) * p) + ((α * v) * α)) - (S + (x * (-((2 * α) * p))))) * (v * S)) - ((((α * v) * p) - (x * S)) * (((-(2 * x)) * S) + (v * (-((2 * α) * p)))))) / (v * S) ^ 2)), 0, 0; 0, 0, (((((((α * (-(2 * x))) * p) + ((α * v) * α)) - (S + (x * (-((2 * α) * p))))) * (v * S)) - ((((α * v) * p) - (x * S)) * (((-(2 * x)) * S) + (v * (-((2 * α) * p)))))) / (v * S) ^ 2), ((((D * α) * (v * S)) - ((D * p) * (((-(2 * x)) * S) + (v * (-((2 * α) * p)))))) / (v * S) ^ 2); 0, 0, (-(((α * S) - (p * (-((2 * α) * p)))) / S ^ 2)), ((((α * α) * S) - ((α * p) * (-((2 * α) * p)))) / S ^ 2)]

/-- The derivative of `tw3` along `r`. -/
def tw3r (M N α r x S D v p : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  !![0, 0, (-(((((v * D) + ((v * r) * ((2 * r) - (2 * M)))) * S ^ 2) - (((v * r) * D) * ((2 * S) * (2 * r)))) / (S ^ 2) ^ 2)), (-(((((((2 * r) - (2 * M)) * (((((2 * N) * x) - (α * v)) * ((M * (r ^ 2 + p ^ 2)) - (((2 * N) * r) * p))) - (((α * v) * r) * S))) + (D * (((((2 * N) * x) - (α * v)) * ((M * (2 * r)) - ((2 * N) * p))) - (((α * v) * S) + (((α * v) * r) * (2 * r)))))) * S ^ 3) - ((D * (((((2 * N) * x) - (α * v)) * ((M * (r ^ 2 + p ^ 2)) - (((2 * N) * r) * p))) - (((α * v) * r) * S))) * ((3 * S ^ 2) * (2 * r)))) / (S ^ 3) ^ 2)); 0, 0, ((((v * (((x * ((2 * S) * (2 * r))) - ((((2 * N) * x) - (α * v)) * ((N * (2 * r)) - ((2 * M) * p)))) - (((α * v) * p) * (2 * r)))) * S ^ 3) - ((v * (((x * S ^ 2) - ((((2 * N) * x) - (α * v)) * ((N * (r ^ 2 + p ^ 2)) - (((2 * M) * r) * p)))) - (((α * v) * p) * S))) * ((3 * S ^ 2) * (2 * r)))) / (S ^ 3) ^ 2), (-(((((v * ((2 * r) - (2 * M))) * p) * S ^ 2) - (((v * D) * p) * ((2 * S) * (2 * r)))) / (S ^ 2) ^ 2)); 1, (-((((((x * ((2 * S) * (2 * r))) - ((((2 * N) * x) - (α * v)) * ((N * (2 * r)) - ((2 * M) * p)))) - (((α * v) * p) * (2 * r))) * (v * S)) - ((((x * S ^ 2) - ((((2 * N) * x) - (α * v)) * ((N * (r ^ 2 + p ^ 2)) - (((2 * M) * r) * p)))) - (((α * v) * p) * S)) * (v * (2 * r)))) / (v * S) ^ 2)), 0, 0; ((((((((2 * N) * x) - (α * v)) * ((M * (2 * r)) - ((2 * N) * p))) - (((α * v) * S) + (((α * v) * r) * (2 * r)))) * (D * S)) - ((((((2 * N) * x) - (α * v)) * ((M * (r ^ 2 + p ^ 2)) - (((2 * N) * r) * p))) - (((α * v) * r) * S)) * ((((2 * r) - (2 * M)) * S) + (D * (2 * r))))) / (D * S) ^ 2), 0, 0, 0]

/-- The derivative of `tw3` along `x`. -/
def tw3x (M N α r x S D v p : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  !![0, 0, (-((((((-(2 * x)) * r) * D) * S ^ 2) - (((v * r) * D) * ((2 * S) * (-((2 * α) * p))))) / (S ^ 2) ^ 2)), (-((((D * (((((2 * N) - (α * (-(2 * x)))) * ((M * (r ^ 2 + p ^ 2)) - (((2 * N) * r) * p))) + ((((2 * N) * x) - (α * v)) * ((M * ((2 * p) * α)) - (((2 * N) * r) * α)))) - ((((α * (-(2 * x))) * r) * S) + (((α * v) * r) * (-((2 * α) * p)))))) * S ^ 3) - ((D * (((((2 * N) * x) - (α * v)) * ((M * (r ^ 2 + p ^ 2)) - (((2 * N) * r) * p))) - (((α * v) * r) * S))) * ((3 * S ^ 2) * (-((2 * α) * p))))) / (S ^ 3) ^ 2)); 0, 0, ((((((-(2 * x)) * (((x * S ^ 2) - ((((2 * N) * x) - (α * v)) * ((N * (r ^ 2 + p ^ 2)) - (((2 * M) * r) * p)))) - (((α * v) * p) * S))) + (v * (((S ^ 2 + (x * ((2 * S) * (-((2 * α) * p))))) - ((((2 * N) - (α * (-(2 * x)))) * ((N * (r ^ 2 + p ^ 2)) - (((2 * M) * r) * p))) + ((((2 * N) * x) - (α * v)) * ((N * ((2 * p) * α)) - (((2 * M) * r) * α))))) - (((((α * (-(2 * x))) * p) + ((α * v) * α)) * S) + (((α * v) * p) * (-((2 * α) * p))))))) * S ^ 3) - ((v * (((x * S ^ 2) - ((((2 * N) * x) - (α * v)) * ((N * (r ^ 2 + p ^ 2)) - (((2 * M) * r) * p)))) - (((α * v) * p) * S))) * ((3 * S ^ 2) * (-((2 * α) * p))))) / (S ^ 3) ^ 2), (-(((((((-(2 * x)) * D) * p) + ((v * D) * α)) * S ^ 2) - (((v * D) * p) * ((2 * S) * (-((2 * α) * p))))) / (S ^ 2) ^ 2)); 0, (-((((((S ^ 2 + (x * ((2 * S) * (-((2 * α) * p))))) - ((((2 * N) - (α * (-(2 * x)))) * ((N * (r ^ 2 + p ^ 2)) - (((2 * M) * r) * p))) + ((((2 * N) * x) - (α * v)) * ((N * ((2 * p) * α)) - (((2 * M) * r) * α))))) - (((((α * (-(2 * x))) * p) + ((α * v) * α)) * S) + (((α * v) * p) * (-((2 * α) * p))))) * (v * S)) - ((((x * S ^ 2) - ((((2 * N) * x) - (α * v)) * ((N * (r ^ 2 + p ^ 2)) - (((2 * M) * r) * p)))) - (((α * v) * p) * S)) * (((-(2 * x)) * S) + (v * (-((2 * α) * p)))))) / (v * S) ^ 2)), 0, 0; ((((((((2 * N) - (α * (-(2 * x)))) * ((M * (r ^ 2 + p ^ 2)) - (((2 * N) * r) * p))) + ((((2 * N) * x) - (α * v)) * ((M * ((2 * p) * α)) - (((2 * N) * r) * α)))) - ((((α * (-(2 * x))) * r) * S) + (((α * v) * r) * (-((2 * α) * p))))) * (D * S)) - ((((((2 * N) * x) - (α * v)) * ((M * (r ^ 2 + p ^ 2)) - (((2 * N) * r) * p))) - (((α * v) * r) * S)) * (D * (-((2 * α) * p))))) / (D * S) ^ 2), α, 0, 0]

/-- The derivatives of the connection: `tdw i j` is `∂_i ω_j`. -/
def tdw (M N α r x S D v p : ℝ) : Fin 4 → Fin 4 → Matrix (Fin 4) (Fin 4) ℝ :=
  ![0, ![tw0r M N α r x S D v p, tw1r M N α r x S D v p, tw2r M N α r x S D v p, tw3r M N α r x S D v p], ![tw0x M N α r x S D v p, tw1x M N α r x S D v p, tw2x M N α r x S D v p, tw3x M N α r x S D v p], 0]

/-- The two numbers of the curvature, times `S³`. -/
def tU (M N r p : ℝ) : ℝ := ((N * (p ^ 3 + ((3 * r ^ 2) * p))) - (M * (r ^ 3 + ((3 * r) * p ^ 2))))
def tT (M N r p : ℝ) : ℝ := ((M * (p ^ 3 + ((3 * r ^ 2) * p))) - (N * (r ^ 3 + ((3 * r) * p ^ 2))))

/-- **The curvature in the frame**: `handF d₀ d₁ d₂ d₃ u t c d` is the matrix of the curvature in the plane of the `c`-th and `d`-th directions; `dᵢ` are the entries of the metric in the frame. Only two numbers, `u` and `t`,
are in it. -/
def handF (d₀ d₁ d₂ d₃ u t : ℝ) : Fin 4 → Fin 4 → Matrix (Fin 4) (Fin 4) ℝ :=
  let f01 : Matrix (Fin 4) (Fin 4) ℝ := !![0, u * d₁, 0, 0; -(u * d₀), 0, 0, 0; 0, 0, 0, t * d₁; 0, 0, -(t * d₀), 0]
  let f02 : Matrix (Fin 4) (Fin 4) ℝ := !![0, 0, u * d₂, 0; 0, 0, 0, -(t * d₂); -(u * d₀), 0, 0, 0; 0, t * d₀, 0, 0]
  let f03 : Matrix (Fin 4) (Fin 4) ℝ := !![0, 0, 0, -(2 * u * d₃); 0, 0, -(2 * t * d₂), 0; 0, 2 * t * d₁, 0, 0; 2 * u * d₀, 0, 0, 0]
  let f12 : Matrix (Fin 4) (Fin 4) ℝ := !![0, 0, 0, -(2 * t * d₃); 0, 0, -(2 * u * d₂), 0; 0, 2 * u * d₁, 0, 0; 2 * t * d₀, 0, 0, 0]
  let f13 : Matrix (Fin 4) (Fin 4) ℝ := !![0, 0, -(t * d₃), 0; 0, 0, 0, u * d₃; t * d₁, 0, 0, 0; 0, -(u * d₁), 0, 0]
  let f23 : Matrix (Fin 4) (Fin 4) ℝ := !![0, t * d₃, 0, 0; -(t * d₂), 0, 0, 0; 0, 0, 0, u * d₃; 0, 0, -(u * d₂), 0]
  ![![0, f01, f02, f03], ![-f01, 0, f12, f13], ![-f02, -f12, 0, f23], ![-f03, -f13, -f23, 0]]

/-! ## The partial derivatives -/

variable {M N α : ℝ} {S D v p : Coord 4 → ℝ} {q : Coord 4}

theorem jw0_03 (J : TJets M N α S D v p q) : Jet (fun q => (-((D q * ((M * (q 1 ^ 2 + p q ^ 2)) - (((2 * N) * q 1) * p q))) / S q ^ 3))) q (-(((((((2 * q 1) - (2 * M)) * ((M * (q 1 ^ 2 + p q ^ 2)) - (((2 * N) * q 1) * p q))) + (D q * ((M * (2 * q 1)) - ((2 * N) * p q)))) * S q ^ 3) - ((D q * ((M * (q 1 ^ 2 + p q ^ 2)) - (((2 * N) * q 1) * p q))) * ((3 * S q ^ 2) * (2 * q 1)))) / (S q ^ 3) ^ 2)) (-((((D q * ((M * ((2 * p q) * α)) - (((2 * N) * q 1) * α))) * S q ^ 3) - ((D q * ((M * (q 1 ^ 2 + p q ^ 2)) - (((2 * N) * q 1) * p q))) * ((3 * S q ^ 2) * (-((2 * α) * p q))))) / (S q ^ 3) ^ 2)) :=
  Jet.congr ((J.D.mul (((Jet.const M q).mul ((Jet.r q).pow2.add J.p.pow2)).sub ((((Jet.const 2 q).mul (Jet.const N q)).mul (Jet.r q)).mul J.p))).div J.S.pow3 (by have := J.S0; have := J.D0; have := J.v0; positivity)).neg (by ring1) (by ring1)

theorem jw0_12 (J : TJets M N α S D v p q) : Jet (fun q => (-((v q * ((N * (q 1 ^ 2 + p q ^ 2)) - (((2 * M) * q 1) * p q))) / S q ^ 3))) q (-((((v q * ((N * (2 * q 1)) - ((2 * M) * p q))) * S q ^ 3) - ((v q * ((N * (q 1 ^ 2 + p q ^ 2)) - (((2 * M) * q 1) * p q))) * ((3 * S q ^ 2) * (2 * q 1)))) / (S q ^ 3) ^ 2)) (-((((((-(2 * q 2)) * ((N * (q 1 ^ 2 + p q ^ 2)) - (((2 * M) * q 1) * p q))) + (v q * ((N * ((2 * p q) * α)) - (((2 * M) * q 1) * α)))) * S q ^ 3) - ((v q * ((N * (q 1 ^ 2 + p q ^ 2)) - (((2 * M) * q 1) * p q))) * ((3 * S q ^ 2) * (-((2 * α) * p q))))) / (S q ^ 3) ^ 2)) :=
  Jet.congr ((J.v.mul (((Jet.const N q).mul ((Jet.r q).pow2.add J.p.pow2)).sub ((((Jet.const 2 q).mul (Jet.const M q)).mul (Jet.r q)).mul J.p))).div J.S.pow3 (by have := J.S0; have := J.D0; have := J.v0; positivity)).neg (by ring1) (by ring1)

theorem jw0_21 (J : TJets M N α S D v p q) : Jet (fun q => (((N * (q 1 ^ 2 + p q ^ 2)) - (((2 * M) * q 1) * p q)) / (v q * S q))) q (((((N * (2 * q 1)) - ((2 * M) * p q)) * (v q * S q)) - (((N * (q 1 ^ 2 + p q ^ 2)) - (((2 * M) * q 1) * p q)) * (v q * (2 * q 1)))) / (v q * S q) ^ 2) (((((N * ((2 * p q) * α)) - (((2 * M) * q 1) * α)) * (v q * S q)) - (((N * (q 1 ^ 2 + p q ^ 2)) - (((2 * M) * q 1) * p q)) * (((-(2 * q 2)) * S q) + (v q * (-((2 * α) * p q)))))) / (v q * S q) ^ 2) :=
  Jet.congr ((((Jet.const N q).mul ((Jet.r q).pow2.add J.p.pow2)).sub ((((Jet.const 2 q).mul (Jet.const M q)).mul (Jet.r q)).mul J.p)).div (J.v.mul J.S) (by have := J.S0; have := J.D0; have := J.v0; positivity)) (by ring1) (by ring1)

theorem jw0_30 (J : TJets M N α S D v p q) : Jet (fun q => (((M * (q 1 ^ 2 + p q ^ 2)) - (((2 * N) * q 1) * p q)) / (D q * S q))) q (((((M * (2 * q 1)) - ((2 * N) * p q)) * (D q * S q)) - (((M * (q 1 ^ 2 + p q ^ 2)) - (((2 * N) * q 1) * p q)) * ((((2 * q 1) - (2 * M)) * S q) + (D q * (2 * q 1))))) / (D q * S q) ^ 2) (((((M * ((2 * p q) * α)) - (((2 * N) * q 1) * α)) * (D q * S q)) - (((M * (q 1 ^ 2 + p q ^ 2)) - (((2 * N) * q 1) * p q)) * (D q * (-((2 * α) * p q))))) / (D q * S q) ^ 2) :=
  Jet.congr ((((Jet.const M q).mul ((Jet.r q).pow2.add J.p.pow2)).sub ((((Jet.const 2 q).mul (Jet.const N q)).mul (Jet.r q)).mul J.p)).div (J.D.mul J.S) (by have := J.S0; have := J.D0; have := J.v0; positivity)) (by ring1) (by ring1)

theorem jw1_00 (J : TJets M N α S D v p q) : Jet (fun q => (-((((M * (q 1 ^ 2 + p q ^ 2)) - (((2 * N) * q 1) * p q)) + ((q 1 * α ^ 2) * v q)) / (D q * S q)))) q (-((((((M * (2 * q 1)) - ((2 * N) * p q)) + (α ^ 2 * v q)) * (D q * S q)) - ((((M * (q 1 ^ 2 + p q ^ 2)) - (((2 * N) * q 1) * p q)) + ((q 1 * α ^ 2) * v q)) * ((((2 * q 1) - (2 * M)) * S q) + (D q * (2 * q 1))))) / (D q * S q) ^ 2)) (-((((((M * ((2 * p q) * α)) - (((2 * N) * q 1) * α)) + ((q 1 * α ^ 2) * (-(2 * q 2)))) * (D q * S q)) - ((((M * (q 1 ^ 2 + p q ^ 2)) - (((2 * N) * q 1) * p q)) + ((q 1 * α ^ 2) * v q)) * (D q * (-((2 * α) * p q))))) / (D q * S q) ^ 2)) :=
  Jet.congr (((((Jet.const M q).mul ((Jet.r q).pow2.add J.p.pow2)).sub ((((Jet.const 2 q).mul (Jet.const N q)).mul (Jet.r q)).mul J.p)).add (((Jet.r q).mul (Jet.const α q).pow2).mul J.v)).div (J.D.mul J.S) (by have := J.S0; have := J.D0; have := J.v0; positivity)).neg (by ring1) (by ring1)

theorem jw1_01 (J : TJets M N α S D v p q) : Jet (fun q => (-((α * p q) / S q))) q (-((-((α * p q) * (2 * q 1))) / S q ^ 2)) (-((((α * α) * S q) - ((α * p q) * (-((2 * α) * p q)))) / S q ^ 2)) :=
  Jet.congr (((Jet.const α q).mul J.p).div J.S (by have := J.S0; have := J.D0; have := J.v0; positivity)).neg (by ring1) (by ring1)

theorem jw1_10 (J : TJets M N α S D v p q) : Jet (fun q => (((α * v q) * p q) / (D q * S q))) q ((-(((α * v q) * p q) * ((((2 * q 1) - (2 * M)) * S q) + (D q * (2 * q 1))))) / (D q * S q) ^ 2) ((((((α * (-(2 * q 2))) * p q) + ((α * v q) * α)) * (D q * S q)) - (((α * v q) * p q) * (D q * (-((2 * α) * p q))))) / (D q * S q) ^ 2) :=
  Jet.congr ((((Jet.const α q).mul J.v).mul J.p).div (J.D.mul J.S) (by have := J.S0; have := J.D0; have := J.v0; positivity)) (by ring1) (by ring1)

theorem jw1_11 (J : TJets M N α S D v p q) : Jet (fun q => (q 1 / S q)) q ((S q - (q 1 * (2 * q 1))) / S q ^ 2) ((-(q 1 * (-((2 * α) * p q)))) / S q ^ 2) :=
  Jet.congr ((Jet.r q).div J.S (by have := J.S0; have := J.D0; have := J.v0; positivity)) (by ring1) (by ring1)

theorem jw1_22 (J : TJets M N α S D v p q) : Jet (fun q => (-(q 1 / S q))) q (-((S q - (q 1 * (2 * q 1))) / S q ^ 2)) (-((-(q 1 * (-((2 * α) * p q)))) / S q ^ 2)) :=
  Jet.congr ((Jet.r q).div J.S (by have := J.S0; have := J.D0; have := J.v0; positivity)).neg (by ring1) (by ring1)

theorem jw1_23 (J : TJets M N α S D v p q) : Jet (fun q => ((α * q 1) / S q)) q (((α * S q) - ((α * q 1) * (2 * q 1))) / S q ^ 2) ((-((α * q 1) * (-((2 * α) * p q)))) / S q ^ 2) :=
  Jet.congr (((Jet.const α q).mul (Jet.r q)).div J.S (by have := J.S0; have := J.D0; have := J.v0; positivity)) (by ring1) (by ring1)

theorem jw1_32 (J : TJets M N α S D v p q) : Jet (fun q => (-(((α * v q) * q 1) / (D q * S q)))) q (-((((α * v q) * (D q * S q)) - (((α * v q) * q 1) * ((((2 * q 1) - (2 * M)) * S q) + (D q * (2 * q 1))))) / (D q * S q) ^ 2)) (-(((((α * (-(2 * q 2))) * q 1) * (D q * S q)) - (((α * v q) * q 1) * (D q * (-((2 * α) * p q))))) / (D q * S q) ^ 2)) :=
  Jet.congr ((((Jet.const α q).mul J.v).mul (Jet.r q)).div (J.D.mul J.S) (by have := J.S0; have := J.D0; have := J.v0; positivity)).neg (by ring1) (by ring1)

theorem jw1_33 (J : TJets M N α S D v p q) : Jet (fun q => ((((M * (q 1 ^ 2 + p q ^ 2)) - (((2 * N) * q 1) * p q)) + ((q 1 * α ^ 2) * v q)) / (D q * S q))) q ((((((M * (2 * q 1)) - ((2 * N) * p q)) + (α ^ 2 * v q)) * (D q * S q)) - ((((M * (q 1 ^ 2 + p q ^ 2)) - (((2 * N) * q 1) * p q)) + ((q 1 * α ^ 2) * v q)) * ((((2 * q 1) - (2 * M)) * S q) + (D q * (2 * q 1))))) / (D q * S q) ^ 2) ((((((M * ((2 * p q) * α)) - (((2 * N) * q 1) * α)) + ((q 1 * α ^ 2) * (-(2 * q 2)))) * (D q * S q)) - ((((M * (q 1 ^ 2 + p q ^ 2)) - (((2 * N) * q 1) * p q)) + ((q 1 * α ^ 2) * v q)) * (D q * (-((2 * α) * p q))))) / (D q * S q) ^ 2) :=
  Jet.congr (((((Jet.const M q).mul ((Jet.r q).pow2.add J.p.pow2)).sub ((((Jet.const 2 q).mul (Jet.const N q)).mul (Jet.r q)).mul J.p)).add (((Jet.r q).mul (Jet.const α q).pow2).mul J.v)).div (J.D.mul J.S) (by have := J.S0; have := J.D0; have := J.v0; positivity)) (by ring1) (by ring1)

theorem jw2_00 (J : TJets M N α S D v p q) : Jet (fun q => (-((α * p q) / S q))) q (-((-((α * p q) * (2 * q 1))) / S q ^ 2)) (-((((α * α) * S q) - ((α * p q) * (-((2 * α) * p q)))) / S q ^ 2)) :=
  Jet.congr (((Jet.const α q).mul J.p).div J.S (by have := J.S0; have := J.D0; have := J.v0; positivity)).neg (by ring1) (by ring1)

theorem jw2_01 (J : TJets M N α S D v p q) : Jet (fun q => (-((q 1 * D q) / (v q * S q)))) q (-((((D q + (q 1 * ((2 * q 1) - (2 * M)))) * (v q * S q)) - ((q 1 * D q) * (v q * (2 * q 1)))) / (v q * S q) ^ 2)) (-((-((q 1 * D q) * (((-(2 * q 2)) * S q) + (v q * (-((2 * α) * p q)))))) / (v q * S q) ^ 2)) :=
  Jet.congr (((Jet.r q).mul J.D).div (J.v.mul J.S) (by have := J.S0; have := J.D0; have := J.v0; positivity)).neg (by ring1) (by ring1)

theorem jw2_10 (J : TJets M N α S D v p q) : Jet (fun q => (q 1 / S q)) q ((S q - (q 1 * (2 * q 1))) / S q ^ 2) ((-(q 1 * (-((2 * α) * p q)))) / S q ^ 2) :=
  Jet.congr ((Jet.r q).div J.S (by have := J.S0; have := J.D0; have := J.v0; positivity)) (by ring1) (by ring1)

theorem jw2_11 (J : TJets M N α S D v p q) : Jet (fun q => (-((((α * v q) * p q) - (q 2 * S q)) / (v q * S q)))) q (-((((-(q 2 * (2 * q 1))) * (v q * S q)) - ((((α * v q) * p q) - (q 2 * S q)) * (v q * (2 * q 1)))) / (v q * S q) ^ 2)) (-(((((((α * (-(2 * q 2))) * p q) + ((α * v q) * α)) - (S q + (q 2 * (-((2 * α) * p q))))) * (v q * S q)) - ((((α * v q) * p q) - (q 2 * S q)) * (((-(2 * q 2)) * S q) + (v q * (-((2 * α) * p q)))))) / (v q * S q) ^ 2)) :=
  Jet.congr (((((Jet.const α q).mul J.v).mul J.p).sub ((Jet.c q).mul J.S)).div (J.v.mul J.S) (by have := J.S0; have := J.D0; have := J.v0; positivity)).neg (by ring1) (by ring1)

theorem jw2_22 (J : TJets M N α S D v p q) : Jet (fun q => ((((α * v q) * p q) - (q 2 * S q)) / (v q * S q))) q ((((-(q 2 * (2 * q 1))) * (v q * S q)) - ((((α * v q) * p q) - (q 2 * S q)) * (v q * (2 * q 1)))) / (v q * S q) ^ 2) (((((((α * (-(2 * q 2))) * p q) + ((α * v q) * α)) - (S q + (q 2 * (-((2 * α) * p q))))) * (v q * S q)) - ((((α * v q) * p q) - (q 2 * S q)) * (((-(2 * q 2)) * S q) + (v q * (-((2 * α) * p q)))))) / (v q * S q) ^ 2) :=
  Jet.congr (((((Jet.const α q).mul J.v).mul J.p).sub ((Jet.c q).mul J.S)).div (J.v.mul J.S) (by have := J.S0; have := J.D0; have := J.v0; positivity)) (by ring1) (by ring1)

theorem jw2_23 (J : TJets M N α S D v p q) : Jet (fun q => ((D q * p q) / (v q * S q))) q ((((((2 * q 1) - (2 * M)) * p q) * (v q * S q)) - ((D q * p q) * (v q * (2 * q 1)))) / (v q * S q) ^ 2) ((((D q * α) * (v q * S q)) - ((D q * p q) * (((-(2 * q 2)) * S q) + (v q * (-((2 * α) * p q)))))) / (v q * S q) ^ 2) :=
  Jet.congr ((J.D.mul J.p).div (J.v.mul J.S) (by have := J.S0; have := J.D0; have := J.v0; positivity)) (by ring1) (by ring1)

theorem jw2_32 (J : TJets M N α S D v p q) : Jet (fun q => (-(p q / S q))) q (-((-(p q * (2 * q 1))) / S q ^ 2)) (-(((α * S q) - (p q * (-((2 * α) * p q)))) / S q ^ 2)) :=
  Jet.congr (J.p.div J.S (by have := J.S0; have := J.D0; have := J.v0; positivity)).neg (by ring1) (by ring1)

theorem jw2_33 (J : TJets M N α S D v p q) : Jet (fun q => ((α * p q) / S q)) q ((-((α * p q) * (2 * q 1))) / S q ^ 2) ((((α * α) * S q) - ((α * p q) * (-((2 * α) * p q)))) / S q ^ 2) :=
  Jet.congr (((Jet.const α q).mul J.p).div J.S (by have := J.S0; have := J.D0; have := J.v0; positivity)) (by ring1) (by ring1)

theorem jw3_02 (J : TJets M N α S D v p q) : Jet (fun q => (-(((v q * q 1) * D q) / S q ^ 2))) q (-(((((v q * D q) + ((v q * q 1) * ((2 * q 1) - (2 * M)))) * S q ^ 2) - (((v q * q 1) * D q) * ((2 * S q) * (2 * q 1)))) / (S q ^ 2) ^ 2)) (-((((((-(2 * q 2)) * q 1) * D q) * S q ^ 2) - (((v q * q 1) * D q) * ((2 * S q) * (-((2 * α) * p q))))) / (S q ^ 2) ^ 2)) :=
  Jet.congr (((J.v.mul (Jet.r q)).mul J.D).div J.S.pow2 (by have := J.S0; have := J.D0; have := J.v0; positivity)).neg (by ring1) (by ring1)

theorem jw3_03 (J : TJets M N α S D v p q) : Jet (fun q => (-((D q * (((((2 * N) * q 2) - (α * v q)) * ((M * (q 1 ^ 2 + p q ^ 2)) - (((2 * N) * q 1) * p q))) - (((α * v q) * q 1) * S q))) / S q ^ 3))) q (-(((((((2 * q 1) - (2 * M)) * (((((2 * N) * q 2) - (α * v q)) * ((M * (q 1 ^ 2 + p q ^ 2)) - (((2 * N) * q 1) * p q))) - (((α * v q) * q 1) * S q))) + (D q * (((((2 * N) * q 2) - (α * v q)) * ((M * (2 * q 1)) - ((2 * N) * p q))) - (((α * v q) * S q) + (((α * v q) * q 1) * (2 * q 1)))))) * S q ^ 3) - ((D q * (((((2 * N) * q 2) - (α * v q)) * ((M * (q 1 ^ 2 + p q ^ 2)) - (((2 * N) * q 1) * p q))) - (((α * v q) * q 1) * S q))) * ((3 * S q ^ 2) * (2 * q 1)))) / (S q ^ 3) ^ 2)) (-((((D q * (((((2 * N) - (α * (-(2 * q 2)))) * ((M * (q 1 ^ 2 + p q ^ 2)) - (((2 * N) * q 1) * p q))) + ((((2 * N) * q 2) - (α * v q)) * ((M * ((2 * p q) * α)) - (((2 * N) * q 1) * α)))) - ((((α * (-(2 * q 2))) * q 1) * S q) + (((α * v q) * q 1) * (-((2 * α) * p q)))))) * S q ^ 3) - ((D q * (((((2 * N) * q 2) - (α * v q)) * ((M * (q 1 ^ 2 + p q ^ 2)) - (((2 * N) * q 1) * p q))) - (((α * v q) * q 1) * S q))) * ((3 * S q ^ 2) * (-((2 * α) * p q))))) / (S q ^ 3) ^ 2)) :=
  Jet.congr ((J.D.mul ((((((Jet.const 2 q).mul (Jet.const N q)).mul (Jet.c q)).sub ((Jet.const α q).mul J.v)).mul (((Jet.const M q).mul ((Jet.r q).pow2.add J.p.pow2)).sub ((((Jet.const 2 q).mul (Jet.const N q)).mul (Jet.r q)).mul J.p))).sub ((((Jet.const α q).mul J.v).mul (Jet.r q)).mul J.S))).div J.S.pow3 (by have := J.S0; have := J.D0; have := J.v0; positivity)).neg (by ring1) (by ring1)

theorem jw3_12 (J : TJets M N α S D v p q) : Jet (fun q => ((v q * (((q 2 * S q ^ 2) - ((((2 * N) * q 2) - (α * v q)) * ((N * (q 1 ^ 2 + p q ^ 2)) - (((2 * M) * q 1) * p q)))) - (((α * v q) * p q) * S q))) / S q ^ 3)) q ((((v q * (((q 2 * ((2 * S q) * (2 * q 1))) - ((((2 * N) * q 2) - (α * v q)) * ((N * (2 * q 1)) - ((2 * M) * p q)))) - (((α * v q) * p q) * (2 * q 1)))) * S q ^ 3) - ((v q * (((q 2 * S q ^ 2) - ((((2 * N) * q 2) - (α * v q)) * ((N * (q 1 ^ 2 + p q ^ 2)) - (((2 * M) * q 1) * p q)))) - (((α * v q) * p q) * S q))) * ((3 * S q ^ 2) * (2 * q 1)))) / (S q ^ 3) ^ 2) ((((((-(2 * q 2)) * (((q 2 * S q ^ 2) - ((((2 * N) * q 2) - (α * v q)) * ((N * (q 1 ^ 2 + p q ^ 2)) - (((2 * M) * q 1) * p q)))) - (((α * v q) * p q) * S q))) + (v q * (((S q ^ 2 + (q 2 * ((2 * S q) * (-((2 * α) * p q))))) - ((((2 * N) - (α * (-(2 * q 2)))) * ((N * (q 1 ^ 2 + p q ^ 2)) - (((2 * M) * q 1) * p q))) + ((((2 * N) * q 2) - (α * v q)) * ((N * ((2 * p q) * α)) - (((2 * M) * q 1) * α))))) - (((((α * (-(2 * q 2))) * p q) + ((α * v q) * α)) * S q) + (((α * v q) * p q) * (-((2 * α) * p q))))))) * S q ^ 3) - ((v q * (((q 2 * S q ^ 2) - ((((2 * N) * q 2) - (α * v q)) * ((N * (q 1 ^ 2 + p q ^ 2)) - (((2 * M) * q 1) * p q)))) - (((α * v q) * p q) * S q))) * ((3 * S q ^ 2) * (-((2 * α) * p q))))) / (S q ^ 3) ^ 2) :=
  Jet.congr ((J.v.mul ((((Jet.c q).mul J.S.pow2).sub (((((Jet.const 2 q).mul (Jet.const N q)).mul (Jet.c q)).sub ((Jet.const α q).mul J.v)).mul (((Jet.const N q).mul ((Jet.r q).pow2.add J.p.pow2)).sub ((((Jet.const 2 q).mul (Jet.const M q)).mul (Jet.r q)).mul J.p)))).sub ((((Jet.const α q).mul J.v).mul J.p).mul J.S))).div J.S.pow3 (by have := J.S0; have := J.D0; have := J.v0; positivity)) (by ring1) (by ring1)

theorem jw3_13 (J : TJets M N α S D v p q) : Jet (fun q => (-(((v q * D q) * p q) / S q ^ 2))) q (-(((((v q * ((2 * q 1) - (2 * M))) * p q) * S q ^ 2) - (((v q * D q) * p q) * ((2 * S q) * (2 * q 1)))) / (S q ^ 2) ^ 2)) (-(((((((-(2 * q 2)) * D q) * p q) + ((v q * D q) * α)) * S q ^ 2) - (((v q * D q) * p q) * ((2 * S q) * (-((2 * α) * p q))))) / (S q ^ 2) ^ 2)) :=
  Jet.congr (((J.v.mul J.D).mul J.p).div J.S.pow2 (by have := J.S0; have := J.D0; have := J.v0; positivity)).neg (by ring1) (by ring1)

theorem jw3_20 (J : TJets M N α S D v p q) : Jet (fun q => q 1) q 1 0 :=
  Jet.congr (Jet.r q) (by ring1) (by ring1)

theorem jw3_21 (J : TJets M N α S D v p q) : Jet (fun q => (-((((q 2 * S q ^ 2) - ((((2 * N) * q 2) - (α * v q)) * ((N * (q 1 ^ 2 + p q ^ 2)) - (((2 * M) * q 1) * p q)))) - (((α * v q) * p q) * S q)) / (v q * S q)))) q (-((((((q 2 * ((2 * S q) * (2 * q 1))) - ((((2 * N) * q 2) - (α * v q)) * ((N * (2 * q 1)) - ((2 * M) * p q)))) - (((α * v q) * p q) * (2 * q 1))) * (v q * S q)) - ((((q 2 * S q ^ 2) - ((((2 * N) * q 2) - (α * v q)) * ((N * (q 1 ^ 2 + p q ^ 2)) - (((2 * M) * q 1) * p q)))) - (((α * v q) * p q) * S q)) * (v q * (2 * q 1)))) / (v q * S q) ^ 2)) (-((((((S q ^ 2 + (q 2 * ((2 * S q) * (-((2 * α) * p q))))) - ((((2 * N) - (α * (-(2 * q 2)))) * ((N * (q 1 ^ 2 + p q ^ 2)) - (((2 * M) * q 1) * p q))) + ((((2 * N) * q 2) - (α * v q)) * ((N * ((2 * p q) * α)) - (((2 * M) * q 1) * α))))) - (((((α * (-(2 * q 2))) * p q) + ((α * v q) * α)) * S q) + (((α * v q) * p q) * (-((2 * α) * p q))))) * (v q * S q)) - ((((q 2 * S q ^ 2) - ((((2 * N) * q 2) - (α * v q)) * ((N * (q 1 ^ 2 + p q ^ 2)) - (((2 * M) * q 1) * p q)))) - (((α * v q) * p q) * S q)) * (((-(2 * q 2)) * S q) + (v q * (-((2 * α) * p q)))))) / (v q * S q) ^ 2)) :=
  Jet.congr (((((Jet.c q).mul J.S.pow2).sub (((((Jet.const 2 q).mul (Jet.const N q)).mul (Jet.c q)).sub ((Jet.const α q).mul J.v)).mul (((Jet.const N q).mul ((Jet.r q).pow2.add J.p.pow2)).sub ((((Jet.const 2 q).mul (Jet.const M q)).mul (Jet.r q)).mul J.p)))).sub ((((Jet.const α q).mul J.v).mul J.p).mul J.S)).div (J.v.mul J.S) (by have := J.S0; have := J.D0; have := J.v0; positivity)).neg (by ring1) (by ring1)

theorem jw3_30 (J : TJets M N α S D v p q) : Jet (fun q => ((((((2 * N) * q 2) - (α * v q)) * ((M * (q 1 ^ 2 + p q ^ 2)) - (((2 * N) * q 1) * p q))) - (((α * v q) * q 1) * S q)) / (D q * S q))) q ((((((((2 * N) * q 2) - (α * v q)) * ((M * (2 * q 1)) - ((2 * N) * p q))) - (((α * v q) * S q) + (((α * v q) * q 1) * (2 * q 1)))) * (D q * S q)) - ((((((2 * N) * q 2) - (α * v q)) * ((M * (q 1 ^ 2 + p q ^ 2)) - (((2 * N) * q 1) * p q))) - (((α * v q) * q 1) * S q)) * ((((2 * q 1) - (2 * M)) * S q) + (D q * (2 * q 1))))) / (D q * S q) ^ 2) ((((((((2 * N) - (α * (-(2 * q 2)))) * ((M * (q 1 ^ 2 + p q ^ 2)) - (((2 * N) * q 1) * p q))) + ((((2 * N) * q 2) - (α * v q)) * ((M * ((2 * p q) * α)) - (((2 * N) * q 1) * α)))) - ((((α * (-(2 * q 2))) * q 1) * S q) + (((α * v q) * q 1) * (-((2 * α) * p q))))) * (D q * S q)) - ((((((2 * N) * q 2) - (α * v q)) * ((M * (q 1 ^ 2 + p q ^ 2)) - (((2 * N) * q 1) * p q))) - (((α * v q) * q 1) * S q)) * (D q * (-((2 * α) * p q))))) / (D q * S q) ^ 2) :=
  Jet.congr (((((((Jet.const 2 q).mul (Jet.const N q)).mul (Jet.c q)).sub ((Jet.const α q).mul J.v)).mul (((Jet.const M q).mul ((Jet.r q).pow2.add J.p.pow2)).sub ((((Jet.const 2 q).mul (Jet.const N q)).mul (Jet.r q)).mul J.p))).sub ((((Jet.const α q).mul J.v).mul (Jet.r q)).mul J.S)).div (J.D.mul J.S) (by have := J.S0; have := J.D0; have := J.v0; positivity)) (by ring1) (by ring1)

theorem jw3_31 (J : TJets M N α S D v p q) : Jet (fun q => p q) q 0 α :=
  Jet.congr J.p (by ring1) (by ring1)

theorem jD_0 (J : TJets M N α S D v p q) : Jet (fun q => (S q / D q)) q ((((2 * q 1) * D q) - (S q * ((2 * q 1) - (2 * M)))) / D q ^ 2) (((-((2 * α) * p q)) * D q) / D q ^ 2) :=
  Jet.congr (J.S.div J.D (by have := J.S0; have := J.D0; have := J.v0; positivity)) (by ring1) (by ring1)

theorem jD_1 (J : TJets M N α S D v p q) : Jet (fun q => (S q / v q)) q (((2 * q 1) * v q) / v q ^ 2) ((((-((2 * α) * p q)) * v q) - (S q * (-(2 * q 2)))) / v q ^ 2) :=
  Jet.congr (J.S.div J.v (by have := J.S0; have := J.D0; have := J.v0; positivity)) (by ring1) (by ring1)

theorem jD_2 (J : TJets M N α S D v p q) : Jet (fun q => (v q / S q)) q ((-(v q * (2 * q 1))) / S q ^ 2) ((((-(2 * q 2)) * S q) - (v q * (-((2 * α) * p q)))) / S q ^ 2) :=
  Jet.congr (J.v.div J.S (by have := J.S0; have := J.D0; have := J.v0; positivity)) (by ring1) (by ring1)

theorem jD_3 (J : TJets M N α S D v p q) : Jet (fun q => (D q / S q)) q (((((2 * q 1) - (2 * M)) * S q) - (D q * (2 * q 1))) / S q ^ 2) ((-(D q * (-((2 * α) * p q)))) / S q ^ 2) :=
  Jet.congr (J.D.div J.S (by have := J.S0; have := J.D0; have := J.v0; positivity)) (by ring1) (by ring1)

theorem jw0 (J : TJets M N α S D v p q) (a b : Fin 4) : Jet (fun q => tw0 M N α (q 1) (q 2) (S q) (D q) (v q) (p q) a b) q (tw0r M N α (q 1) (q 2) (S q) (D q) (v q) (p q) a b) (tw0x M N α (q 1) (q 2) (S q) (D q) (v q) (p q) a b) := by
  fin_cases a <;> fin_cases b
  exacts [Jet.const 0 q, Jet.const 0 q, Jet.const 0 q, jw0_03 J, Jet.const 0 q, Jet.const 0 q, jw0_12 J, Jet.const 0 q, Jet.const 0 q, jw0_21 J, Jet.const 0 q, Jet.const 0 q, jw0_30 J, Jet.const 0 q, Jet.const 0 q, Jet.const 0 q]

theorem jw1 (J : TJets M N α S D v p q) (a b : Fin 4) : Jet (fun q => tw1 M N α (q 1) (q 2) (S q) (D q) (v q) (p q) a b) q (tw1r M N α (q 1) (q 2) (S q) (D q) (v q) (p q) a b) (tw1x M N α (q 1) (q 2) (S q) (D q) (v q) (p q) a b) := by
  fin_cases a <;> fin_cases b
  exacts [jw1_00 J, jw1_01 J, Jet.const 0 q, Jet.const 0 q, jw1_10 J, jw1_11 J, Jet.const 0 q, Jet.const 0 q, Jet.const 0 q, Jet.const 0 q, jw1_22 J, jw1_23 J, Jet.const 0 q, Jet.const 0 q, jw1_32 J, jw1_33 J]

theorem jw2 (J : TJets M N α S D v p q) (a b : Fin 4) : Jet (fun q => tw2 M N α (q 1) (q 2) (S q) (D q) (v q) (p q) a b) q (tw2r M N α (q 1) (q 2) (S q) (D q) (v q) (p q) a b) (tw2x M N α (q 1) (q 2) (S q) (D q) (v q) (p q) a b) := by
  fin_cases a <;> fin_cases b
  exacts [jw2_00 J, jw2_01 J, Jet.const 0 q, Jet.const 0 q, jw2_10 J, jw2_11 J, Jet.const 0 q, Jet.const 0 q, Jet.const 0 q, Jet.const 0 q, jw2_22 J, jw2_23 J, Jet.const 0 q, Jet.const 0 q, jw2_32 J, jw2_33 J]

theorem jw3 (J : TJets M N α S D v p q) (a b : Fin 4) : Jet (fun q => tw3 M N α (q 1) (q 2) (S q) (D q) (v q) (p q) a b) q (tw3r M N α (q 1) (q 2) (S q) (D q) (v q) (p q) a b) (tw3x M N α (q 1) (q 2) (S q) (D q) (v q) (p q) a b) := by
  fin_cases a <;> fin_cases b
  exacts [Jet.const 0 q, Jet.const 0 q, jw3_02 J, jw3_03 J, Jet.const 0 q, Jet.const 0 q, jw3_12 J, jw3_13 J, jw3_20 J, jw3_21 J, Jet.const 0 q, Jet.const 0 q, jw3_30 J, jw3_31 J, Jet.const 0 q, Jet.const 0 q]

theorem jDm (J : TJets M N α S D v p q) (a b : Fin 4) : Jet (fun q => tD M N α (q 1) (q 2) (S q) (D q) (v q) (p q) a b) q (tdD M N α (q 1) (q 2) (S q) (D q) (v q) (p q) 1 a b) (tdD M N α (q 1) (q 2) (S q) (D q) (v q) (p q) 2 a b) := by
  fin_cases a <;> fin_cases b
  exacts [jD_0 J, Jet.const 0 q, Jet.const 0 q, Jet.const 0 q, Jet.const 0 q, jD_1 J, Jet.const 0 q, Jet.const 0 q, Jet.const 0 q, Jet.const 0 q, jD_2 J, Jet.const 0 q, Jet.const 0 q, Jet.const 0 q, Jet.const 0 q, jD_3 J]

end RH.DiracTwistor
