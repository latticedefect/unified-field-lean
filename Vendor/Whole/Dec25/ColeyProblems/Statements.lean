import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Probability.StrongLaw
import Mathlib.Computability.TuringMachine.Computable
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Analysis.Complex.Basic

/-!
# Coley's open problems outside general relativity, stated in Lean

A. A. Coley, *Open problems in mathematical physics* (arXiv:1710.02105). The problems of his final list of 42 that are precise
statements about objects Mathlib has, stated here as `Prop`s, with the one part the library proves.

* **S15, Navier–Stokes** (`NavierStokesA`): Fefferman's statement (A) of the Clay problem, `ℝ³`, no force, Schwartz data.
* **BS1, Newtonian gravitating particles** (`BS1A`, `BS1B`): A, the initial conditions without a global solution have measure zero;
  B, there is a singularity that is not a collision. Settled, with no hypothesis since 2027-01-01
  (OpenAI's proof, compiled here): A is false (`RH.ShrinkingPair.simon_is_false`), true exactly up to five bodies (`lasts_iff`), and B is
  true (`painleve`); B asks for a flight to infinity and nothing else (`bs1B_iff`).
* **S3, P versus NP** (`InP`, `InNP`, `PneNP`): languages of bit strings, decided by Mathlib's two-stack Turing machines in
  polynomial time; NP through a polynomial-time verifier on the pair `(x, w)` written as doubled bits of `x`, the marker `01`, then
  `w`.
* **Y117** (`Y117`): every finite-action Yang–Mills field for `SU(2)` on `ℝ⁴` is self-dual or anti-self-dual. On `ℝ⁴` with finite
  action this is Yau's question on `S⁴` (Uhlenbeck's removable singularities). Sibner, Sibner and Uhlenbeck (1989) constructed
  `SU(2)` Yang–Mills fields on `S⁴` that are neither, so the literature answers it in the negative; not proved here.
* **H6(i), the axioms of probability with limit theorems** (`H6i`): Kolmogorov's axioms are Mathlib's measure theory, and the strong
  law of large numbers is `ProbabilityTheory.strong_law_ae`; `h6i` restates it. Hilbert's part (ii), from the atoms to the continuum,
  is not stated.

Not stated: S8, BS3 and Coley's MPF1–3, CMP1–3, which he himself calls not yet well posed; BS2 and BS8 (ergodicity of soft-core gases,
universality of the 3D anisotropic Ising exponents), which need the Hamiltonian flow of infinitely many particles and the infinite-volume
Ising measure; Y118 (connectedness of the instanton moduli space), which needs the gauge quotient and its topology.
-/

set_option autoImplicit false

noncomputable section

namespace RH.ColeyProblems

open MeasureTheory Filter Set Topology
open scoped ContDiff

/-! ## S15: Navier–Stokes on `ℝ³` -/

/-- Euclidean three-space. -/
abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- The partial derivative in the `i`-th direction. -/
def pd {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] (i : Fin 3) (f : E3 → F) (x : E3) : F :=
  fderiv ℝ f x (EuclideanSpace.single i 1)

/-- The divergence of a vector field. -/
def divergence (u : E3 → E3) (x : E3) : ℝ := ∑ i, pd i (fun y => u y i) x

/-- The Laplacian of a function. -/
def lap (f : E3 → ℝ) (x : E3) : ℝ := ∑ i, pd i (pd i f) x

/-- **A smooth solution of Navier–Stokes for all time with bounded energy** (Fefferman's (A), force `f = 0`): `u`, `p` are smooth on
`[0, ∞) × ℝ³`, `u(0) = u₀`, for `t > 0` the equations `∂ₜuⁱ + uʲ∂ⱼuⁱ = νΔuⁱ − ∂ᵢp` and `div u = 0` hold, and `∫ |u(t)|²` is finite
and bounded in `t`. -/
def IsNavierStokesSolution (ν : ℝ) (u₀ : E3 → E3) (u : ℝ → E3 → E3) (p : ℝ → E3 → ℝ) : Prop :=
  ContDiffOn ℝ ∞ (fun z : ℝ × E3 => u z.1 z.2) (Ici 0 ×ˢ univ) ∧
  ContDiffOn ℝ ∞ (fun z : ℝ × E3 => p z.1 z.2) (Ici 0 ×ˢ univ) ∧
  (∀ x, u 0 x = u₀ x) ∧
  (∀ t > 0, ∀ x i, deriv (fun s => u s x i) t + ∑ j, u t x j * pd j (fun y => u t y i) x =
      ν * lap (fun y => u t y i) x - pd i (p t) x) ∧
  (∀ t > 0, ∀ x, divergence (u t) x = 0) ∧
  (∀ t ≥ 0, Integrable (fun x => ‖u t x‖ ^ 2)) ∧
  ∃ C : ℝ, ∀ t ≥ 0, ∫ x, ‖u t x‖ ^ 2 < C

/-- **S15 (Fefferman's (A))**: for every viscosity `ν > 0` and every divergence-free Schwartz field `u₀` there is a smooth solution
for all time with bounded energy. -/
def NavierStokesA : Prop :=
  ∀ ν : ℝ, 0 < ν → ∀ u₀ : SchwartzMap E3 E3, (∀ x, divergence u₀ x = 0) →
    ∃ u : ℝ → E3 → E3, ∃ p : ℝ → E3 → ℝ, IsNavierStokesSolution ν u₀ u p

/-! ## BS1: Newtonian gravitating particles -/

/-- Newton's acceleration of the `i`-th of `N` point masses, `G = 1`. -/
def accel {N : ℕ} (m : Fin N → ℝ) (x : Fin N → E3) (i : Fin N) : E3 :=
  ∑ j, if j = i then 0 else (m j * ‖x j - x i‖⁻¹ ^ 3) • (x j - x i)

/-- The `N` bodies move by Newton's law on `[0, T)` without collision, from positions `x₀` and velocities `v₀`. The derivatives are
taken within `[0, ∞)`, so they are two-sided at every `t > 0` and one-sided only at `t = 0` (a derivative within `[t, ∞)` would let the
positions jump). -/
def IsNBodySolution {N : ℕ} (m : Fin N → ℝ) (T : ℝ) (x₀ v₀ : Fin N → E3) (q v : ℝ → Fin N → E3) : Prop :=
  q 0 = x₀ ∧ v 0 = v₀ ∧ ∀ t ∈ Ico 0 T, (∀ i j, i ≠ j → q t i ≠ q t j) ∧
    HasDerivWithinAt q (v t) (Ici 0) t ∧ HasDerivWithinAt v (fun i => accel m (q t) i) (Ici 0) t

/-- A global solution: one that exists for every `T`. -/
def HasGlobalSolution {N : ℕ} (m : Fin N → ℝ) (z : (Fin N → E3) × (Fin N → E3)) : Prop :=
  ∃ q v : ℝ → Fin N → E3, ∀ T, IsNBodySolution m T z.1 z.2 q v

/-- **BS1(A)**: for positive masses, the initial conditions with distinct positions and no global solution have measure zero. -/
def BS1A : Prop :=
  ∀ (N : ℕ) (m : Fin N → ℝ), (∀ i, 0 < m i) →
    volume {z : (Fin N → E3) × (Fin N → E3) | (∀ i j, i ≠ j → z.1 i ≠ z.1 j) ∧ ¬ HasGlobalSolution m z} = 0

/-- **BS1(B)**: a non-collision singularity exists: a solution on `[0, T)` whose positions have no limit as `t → T⁻` (by
Painlevé and von Zeipel, a collision is exactly a singularity at which the positions converge). -/
def BS1B : Prop :=
  ∃ (N : ℕ) (m : Fin N → ℝ) (T : ℝ) (x₀ v₀ : Fin N → E3) (q v : ℝ → Fin N → E3),
    (∀ i, 0 < m i) ∧ 0 < T ∧ IsNBodySolution m T x₀ v₀ q v ∧ ¬ ∃ L, Tendsto q (𝓝[<] T) (𝓝 L)

/-! ## S3: P versus NP -/

/-- A language of bit strings is in **P**: decided by a two-stack Turing machine in polynomial time. -/
def InP (L : List Bool → Prop) : Prop :=
  ∃ f : List Bool → Bool, (∀ x, L x ↔ f x = true) ∧
    Nonempty (Turing.TM2ComputableInPolyTime (id : List Bool → List Bool) Computability.encodeBool f)

/-- The pair `(x, w)` as one bit string: each bit of `x` doubled, then `0 1`, then `w`. -/
def pairCode (x w : List Bool) : List Bool := (x.flatMap fun b => [b, b]) ++ [false, true] ++ w

/-- A language is in **NP**: membership has a certificate of polynomial length checked in polynomial time. -/
def InNP (L : List Bool → Prop) : Prop :=
  ∃ V : List Bool → Prop, InP V ∧ ∃ p : Polynomial ℕ,
    ∀ x, L x ↔ ∃ w : List Bool, w.length ≤ p.eval x.length ∧ V (pairCode x w)

/-- **S3**: `P ≠ NP`. -/
def PneNP : Prop := ∃ L : List Bool → Prop, InNP L ∧ ¬ InP L

/-! ## Y117: self-duality of Yang–Mills fields -/

/-- A potential on `ℝ⁴` with values in `2 × 2` complex matrices, one for each direction. -/
abbrev Potential := Fin 4 → (Fin 4 → ℝ) → Matrix (Fin 2) (Fin 2) ℂ

/-- The partial derivative of a matrix-valued function in the `μ`-th coordinate, entry by entry. -/
def dMat (μ : Fin 4) (f : (Fin 4 → ℝ) → Matrix (Fin 2) (Fin 2) ℂ) (x : Fin 4 → ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun a b => fderiv ℝ (fun y => f y a b) x (Pi.single μ 1)

/-- The curvature `F_{μν} = ∂_μ A_ν − ∂_ν A_μ + [A_μ, A_ν]`. -/
def curv (A : Potential) (μ ν : Fin 4) (x : Fin 4 → ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  dMat μ (A ν) x - dMat ν (A μ) x + (A μ x * A ν x - A ν x * A μ x)

/-- The sign `ε_{μνρσ}`: the determinant of the matrix with rows `e_μ, e_ν, e_ρ, e_σ`. -/
def levi (μ ν ρ σ : Fin 4) : ℝ := Matrix.det (Matrix.of ![Pi.single μ 1, Pi.single ν 1, Pi.single ρ 1, Pi.single σ 1])

/-- The Hodge dual `(⋆F)_{μν} = ½ ε_{μνρσ} F_{ρσ}`. -/
def dualCurv (A : Potential) (μ ν : Fin 4) (x : Fin 4 → ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  ∑ ρ, ∑ σ, ((levi μ ν ρ σ / 2 : ℝ) : ℂ) • curv A ρ σ x

/-- `A` is an `SU(2)` potential: smooth, with values skew-Hermitian and traceless. -/
def IsSU2Potential (A : Potential) : Prop :=
  (∀ μ a b, ContDiff ℝ ∞ fun x => A μ x a b) ∧ ∀ μ x, (A μ x).conjTranspose = -A μ x ∧ (A μ x).trace = 0

/-- Finite action: `∑ |F_{μν}|²` is integrable on `ℝ⁴`. -/
def FiniteAction (A : Potential) : Prop :=
  Integrable fun x => ∑ μ, ∑ ν, ∑ a, ∑ b, ‖curv A μ ν x a b‖ ^ 2

/-- The Yang–Mills equations `∑_μ (∂_μ F_{μν} + [A_μ, F_{μν}]) = 0`. -/
def IsYangMills (A : Potential) : Prop :=
  ∀ ν x, ∑ μ, (dMat μ (fun y => curv A μ ν y) x + (A μ x * curv A μ ν x - curv A μ ν x * A μ x)) = 0

/-- **Y117** (Yau's problem 117, on `ℝ⁴` with finite action): every such Yang–Mills field is self-dual or anti-self-dual. -/
def Y117 : Prop :=
  ∀ A : Potential, IsSU2Potential A → FiniteAction A → IsYangMills A →
    (∀ μ ν x, curv A μ ν x = dualCurv A μ ν x) ∨ ∀ μ ν x, curv A μ ν x = -dualCurv A μ ν x

/-! ## H6(i): probability with its limit theorems -/

/-- **H6(i)**, the limit theorem in Kolmogorov's axioms: for every sequence of pairwise independent, identically distributed,
integrable real random variables on a probability space, the averages converge almost surely to the mean. -/
def H6i : Prop :=
  ∀ (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω), IsProbabilityMeasure μ → ∀ X : ℕ → Ω → ℝ, Integrable (X 0) μ →
    Pairwise (fun i j => ProbabilityTheory.IndepFun (X i) (X j) μ) →
    (∀ i, ProbabilityTheory.IdentDistrib (X i) (X 0) μ μ) →
    ∀ᵐ w ∂μ, Tendsto (fun n : ℕ => (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, X i w) atTop (𝓝 (∫ w', X 0 w' ∂μ))

/-- **H6(i) holds**: it is Etemadi's strong law, `ProbabilityTheory.strong_law_ae`. -/
theorem h6i : H6i := fun Ω _ μ _ X hint hindep hident => by
  have := ProbabilityTheory.strong_law_ae (μ := μ) X hint hindep hident
  simpa [smul_eq_mul] using this

end RH.ColeyProblems
