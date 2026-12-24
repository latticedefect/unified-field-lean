import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Data.Matrix.Mul
import Mathlib.Analysis.Complex.Basic

/-!
# Einstein's equations in coordinates, in any dimension

The Christoffel symbols, Riemann tensor, Ricci tensor, scalar curvature and Einstein tensor of a metric given by its
components on `ℝⁿ`, the vacuum equations and Einstein's equations as `Prop`s, the wave operator, geodesics, Killing fields
and the pullback under a change of coordinates.

At `n = 2` every definition here is, word for word, the one of OpenAI's `OAI.SmoothLocal.Geometry`
(`OAI/Geometry/IsometricImmersion/Metric.lean`: `coordPartial`, `MetricField`, `inverseMetric`, `christoffel`, `riemann`),
with `Fin n` in place of `Fin 2`; the Ricci tensor is the contraction `R_{kj} = ∑_l R^l_{k l j}` that file does not take.

On the proof path: these are the definitions that make "a metric solves Einstein's equations" a statement, so that the
holes, the Kasner epochs and the billiard of the record can be derived from the field equations.
-/

set_option autoImplicit false

noncomputable section

namespace RH.GravityLaw

open scoped BigOperators Matrix

variable {n : ℕ}

/-- Coordinates: a point of `ℝⁿ`. -/
abbrev Coord (n : ℕ) := Fin n → ℝ

/-- The partial derivative of `f` in the `i`-th coordinate at `p`. -/
def coordPartial {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (i : Fin n) (f : Coord n → V) (p : Coord n) : V :=
  fderiv ℝ f p (Pi.single i 1)

/-- A metric given by its matrix of components `g_{ij}` at each point. -/
abbrev MetricField (n : ℕ) := Coord n → Matrix (Fin n) (Fin n) ℝ

/-- The inverse metric `g^{ij}`. -/
def inverseMetric (g : MetricField n) (p : Coord n) : Matrix (Fin n) (Fin n) ℝ := (g p)⁻¹

/-- The quadratic form `g_{ij} vⁱ vʲ` of the metric at `p`. -/
def quad (g : MetricField n) (p : Coord n) (v : Coord n) : ℝ := v ⬝ᵥ (g p *ᵥ v)

/-- The Christoffel symbol `Γ^k_{ij} = ½ g^{kl}(∂_i g_{jl} + ∂_j g_{il} − ∂_l g_{ij})`. -/
def christoffel (g : MetricField n) (k i j : Fin n) (p : Coord n) : ℝ :=
  (1 / 2 : ℝ) * ∑ l, inverseMetric g p k l *
    (coordPartial i (fun q => g q j l) p + coordPartial j (fun q => g q i l) p -
      coordPartial l (fun q => g q i j) p)

/-- The Riemann tensor `R^l_{k i j} = ∂_i Γ^l_{jk} − ∂_j Γ^l_{ik} + Γ^m_{jk} Γ^l_{im} − Γ^m_{ik} Γ^l_{jm}`. -/
def riemann (g : MetricField n) (l k i j : Fin n) (p : Coord n) : ℝ :=
  coordPartial i (christoffel g l j k) p - coordPartial j (christoffel g l i k) p +
    ∑ m, (christoffel g m j k p * christoffel g l i m p -
      christoffel g m i k p * christoffel g l j m p)

/-- The Ricci tensor `R_{kj} = ∑_l R^l_{k l j}`. -/
def ricci (g : MetricField n) (k j : Fin n) (p : Coord n) : ℝ := ∑ l, riemann g l k l j p

/-- The scalar curvature `R = g^{kj} R_{kj}`. -/
def scalarCurvature (g : MetricField n) (p : Coord n) : ℝ :=
  ∑ k, ∑ j, inverseMetric g p k j * ricci g k j p

/-- The Einstein tensor `G_{kj} = R_{kj} − ½ R g_{kj}`. -/
def einsteinTensor (g : MetricField n) (k j : Fin n) (p : Coord n) : ℝ :=
  ricci g k j p - (1 / 2 : ℝ) * scalarCurvature g p * g p k j

/-- The vacuum equations on `U`: the Ricci tensor vanishes. -/
def IsVacuum (g : MetricField n) (U : Set (Coord n)) : Prop :=
  ∀ p ∈ U, ∀ k j, ricci g k j p = 0

/-- An Einstein metric on `U`: `R_{kj} = c g_{kj}`. -/
def IsEinstein (g : MetricField n) (c : ℝ) (U : Set (Coord n)) : Prop :=
  ∀ p ∈ U, ∀ k j, ricci g k j p = c * g p k j

/-- Einstein's equations on `U` with cosmological constant `Λ`, coupling `κ` and source `T`:
`G_{kj} + Λ g_{kj} = κ T_{kj}`. -/
def EinsteinEquation (g : MetricField n) (Λ κ : ℝ) (T : Coord n → Matrix (Fin n) (Fin n) ℝ)
    (U : Set (Coord n)) : Prop :=
  ∀ p ∈ U, ∀ k j, einsteinTensor g k j p + Λ * g p k j = κ * T p k j

/-- The metric at `p` is symmetric with one negative and `n − 1` positive directions. -/
def IsLorentzianAt (g : MetricField n) (p : Coord n) : Prop :=
  (g p).IsSymm ∧ ∃ (P : Matrix (Fin n) (Fin n) ℝ) (i₀ : Fin n), IsUnit P.det ∧
    Pᵀ * g p * P = Matrix.diagonal fun i => if i = i₀ then (-1 : ℝ) else 1

/-- The wave operator `□_g Φ = g^{ij}(∂_i ∂_j Φ − Γ^k_{ij} ∂_k Φ)` on real functions. -/
def waveOp (g : MetricField n) (Φ : Coord n → ℝ) (p : Coord n) : ℝ :=
  ∑ i, ∑ j, inverseMetric g p i j *
    (coordPartial i (coordPartial j Φ) p - ∑ k, christoffel g k i j p * coordPartial k Φ p)

/-- The wave operator on complex functions. -/
def waveOpC (g : MetricField n) (Φ : Coord n → ℂ) (p : Coord n) : ℂ :=
  ∑ i, ∑ j, (inverseMetric g p i j : ℂ) *
    (coordPartial i (coordPartial j Φ) p - ∑ k, (christoffel g k i j p : ℂ) * coordPartial k Φ p)

/-- A geodesic: `γ̈^k + Γ^k_{ij} γ̇^i γ̇^j = 0`. -/
def IsGeodesic (g : MetricField n) (γ : ℝ → Coord n) : Prop :=
  ∀ t : ℝ, ∀ k : Fin n,
    deriv (fun u => deriv (fun v => γ v k) u) t +
      ∑ i, ∑ j, christoffel g k i j (γ t) * deriv (fun v => γ v i) t * deriv (fun v => γ v j) t = 0

/-- The Lie derivative of the metric along the vector field `ξ`. -/
def lieMetric (g : MetricField n) (ξ : Coord n → Coord n) (i j : Fin n) (p : Coord n) : ℝ :=
  ∑ k, (ξ p k * coordPartial k (fun q => g q i j) p + g p k j * coordPartial i (fun q => ξ q k) p +
    g p i k * coordPartial j (fun q => ξ q k) p)

/-- A Killing field on `U`: the Lie derivative of the metric along it vanishes. -/
def IsKilling (g : MetricField n) (ξ : Coord n → Coord n) (U : Set (Coord n)) : Prop :=
  ∀ p ∈ U, ∀ i j, lieMetric g ξ i j p = 0

/-- The Jacobian matrix `∂φ^a/∂x^i` of a change of coordinates. -/
def jacobian (φ : Coord n → Coord n) (p : Coord n) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun a i => coordPartial i (fun q => φ q a) p

/-- The pullback of a metric under a change of coordinates `φ`. -/
def pullback (φ : Coord n → Coord n) (g : MetricField n) : MetricField n :=
  fun p => (jacobian φ p)ᵀ * g (φ p) * jacobian φ p

end RH.GravityLaw
