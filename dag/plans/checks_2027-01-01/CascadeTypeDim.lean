-- `Formulation.lean` of github.com/emad-ii/physics at 09ff338 (MIT), word for word but for the module header; ours is `DimCheck` at the end.
import Mathlib.Analysis.Real.Cardinality

import Mathlib.Analysis.CStarAlgebra.PositiveLinearMap
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Complex.Hadamard
import Mathlib.Analysis.InnerProductSpace.ProdL2
import Mathlib.Analysis.InnerProductSpace.Spectrum
import Mathlib.Analysis.InnerProductSpace.StarOrder
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Data.Matrix.Mul
import Mathlib.GroupTheory.Perm.Option
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.LpSpace.ContinuousFunctions
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.RingTheory.MvPolynomial.EulerIdentity



/-!
# One law across inference systems

Physics.oneLaw quantifies over one unique law before ranging over all systems.
A system meets MU when some consistent context entails a sentence.
For every such system this law, and no other, has exactly the possible configurations at every
positive scale, at least one at each. For all other systems there is no law.

The definitions below say which configurations are possible and what a law can record.
A law may contain whole families of local geometries and scalar field correlations. The definition of
physicalModels near the end keeps existence separate from agreement on all data.
-/

/-! ## Inference and scores -/

noncomputable section
namespace Palomar
universe u v
variable {L : Type u} {G : Type v}
/-- A system specifies which contexts are consistent and which sentences follow in each context. -/
structure Consequence (L : Type u) (G : Type v) where
  consistent : G → Prop
  valid : G → L → Prop

/-- The context in the pair is consistent and entails the paired sentence. -/
def Consequence.CI (S : Consequence L G) (x : G × L) := S.consistent x.1 ∧ S.valid x.1 x.2
/-- At least one consistent context entails at least one sentence. -/
def Consequence.MU (S : Consequence L G) := ∃ x, S.CI x

/-- Count each attainable pattern of yes/no answers once, even when some sort is empty. -/
def patterns (S : Consequence L G) (n : ℕ) : Finset (Fin n → Bool) := by
  classical
  exact Finset.univ.filter fun f => ∃ (g : G) (c : L) (T : Fin n → G → L → Prop),
    (∀ i a b, T i a b → S.CI (a,b)) ∧ (∀ i, f i = true ↔ T i g c)

/-- Real square matrices at width d + 3. -/
abbrev M (d : ℕ) := Matrix (Fin (d+3)) (Fin (d+3)) ℝ
section
open scoped Matrix
variable {d : ℕ}
local notation "I" => Fin (d+3)
local notation "V" => (I → ℝ)
/-- The coordinate vector representing label i. -/
def label (i : I) : V := fun j => if j = i then 1 else 0
/-- Mean squared prediction error at label i, with equal weight for each pattern of yes/no answers
encoded as signs. An empty set of patterns gives zero. -/
def score (A : Finset (I → Bool)) (z : V) (i : I) : ℝ :=
  let s (f : I → Bool) (j : I) : ℝ := if f j then 1 else -1
  (∑ f ∈ A, ((∑ j, z j * s f j) - s f i)^2) / (A.card : ℝ)
/-- Fit scores by a symmetric additive pairing. After the uniform shift, the score fibre through x consists of x and its image under the second matrix. -/
def matchesScores (A : Finset (I → Bool)) (p : M d × M d) : Prop :=
  let q (x : V) := score A (fun i => x i + 1 / ((d+3 : ℕ) : ℝ))
  (∃ B : V → V → ℝ, ((∀ x y, B x y = B y x) ∧ (∀ x y z, B (x+y) z = B x z + B y z) ∧
    (∀ z i, B (z - label i) (z - label i) = score A z i)) ∧
    ∀ i j, p.1 i j = B (label i) (label j)) ∧
  ∀ x y, (∃ z, q z = q x ∧ z = y) ↔ y = x ∨ y = p.2 *ᵥ x
end
end Palomar
end

/-! ## Configuration data, spinors and observables -/

noncomputable section
namespace Palomar
open MeasureTheory Filter
open scoped Topology ComplexOrder lp
/-- The five indices of a reported label matrix. The score comparison `matchesScores` is still
stated at every width d + 3. -/
abbrev Ix := Fin 5
abbrev Vec := Ix → ℝ
abbrev Mat := Matrix Ix Ix ℝ
/-- A positive real scale. The theorem determines the law on the whole of this domain at once. -/
abbrev Cal := {h : ℝ // 0 < h}
/-- A real five-by-five matrix for each ordered pair of the four positive axes in the label space. -/
abbrev Planes := Fin 4 → Fin 4 → Mat
/-- The ambient Euclidean space of the unit four-sphere used for scalar fields. -/
abbrev Space := EuclideanSpace ℝ Ix
/-- Square-integrable complex scalar fields on the unit four-sphere, modulo equality almost everywhere. -/
abbrev Field := Lp ℂ 2 ((volume : Measure Space).toSphere)
/-- The type of a scalar field correlation: any bounded complex-linear operator on the scalar
field space. -/
abbrev Cov := Field →L[ℂ] Field
abbrev Point := Fin 4 → ℝ
/-- A pointwise invertible linear map sending the coordinate basis to the frame at each point. -/
abbrev Frame := Point → (Point ≃L[ℝ] Point)
/-- Γ(x,i,j,a) has derivative direction i, input index j and lowered output index a. -/
abbrev Connection := Point → Fin 4 → Fin 4 → Fin 4 → ℝ

/-- A frame and connection together with the region on which the vacuum equations are stated. -/
structure Patch where
  E : Frame
  Γ : Connection
  U : Set Point
/-- The coefficient of the displacement commutator, the ordered plane matrices and one local
geometry. -/
structure Geometry where
  coefficient : ℝ
  planes : Planes
  patch : Patch
/- The scalar modes are restrictions of coordinate polynomials to the unit three-sphere. -/
namespace Spin
open MvPolynomial
abbrev E := EuclideanSpace ℝ (Fin 4)
/-- The unit three-sphere carrying the two-component spinors. -/
abbrev Sphere := Metric.sphere (0 : E) 1
/-- The spherical measure induced by Euclidean volume in four dimensions. -/
abbrev μ : Measure Sphere := (volume : Measure E).toSphere
abbrev Pol := MvPolynomial (Fin 4) ℂ
/-- The j-th ambient coordinate restricted to the sphere and viewed as complex-valued. -/
def coord (j : Fin 4) : C(Sphere, ℂ) :=
  ⟨fun x => (x.val j : ℂ), Complex.continuous_ofReal.comp
    ((continuous_apply j).comp ((EuclideanSpace.equiv (Fin 4) ℝ).continuous.comp
      continuous_subtype_val))⟩
/-- Restrict a complex polynomial to the sphere and take its square-integrable equivalence class. -/
def ev : Pol →ₗ[ℂ] Lp ℂ 2 μ :=
  (ContinuousMap.toLp 2 μ ℂ).toLinearMap.comp (MvPolynomial.aeval coord).toLinearMap
/-- The image of polynomial restriction, with the inherited inner product. -/
abbrev Scalar := ev.range
/-- Two polynomial components with the Hilbert sum norm form the domain of the differential operator. -/
abbrev Spinor := WithLp 2 (Scalar × Scalar)
/-- The full Hilbert space of pairs of square-integrable functions on the three-sphere. -/
abbrev FullSpinor := WithLp 2 (Lp ℂ 2 μ × Lp ℂ 2 μ)
/-- Expose the two components of a spinor as an ordered pair. -/
abbrev unpack := WithLp.prodContinuousLinearEquiv 2 ℂ Scalar Scalar
/-- Include both polynomial components into the full spinor Hilbert space. -/
def embed (x : Spinor) : FullSpinor :=
  (WithLp.prodContinuousLinearEquiv 2 ℂ (Lp ℂ 2 μ) (Lp ℂ 2 μ)).symm
    ((unpack x).1.val, (unpack x).2.val)

/-- The three tangent fields obtained by right multiplication by the quaternion units. -/
def axisTable (k : Fin 3) (x : Point) : Point :=
  ![![-x 1,x 0,x 3,-x 2], ![-x 2,-x 3,x 0,x 1], ![-x 3,x 2,-x 1,x 0]] k
/-- Differentiate an ambient polynomial along the k-th quaternion field. -/
def rotate (k : Fin 3) (p : Pol) : Pol :=
  ∑ i, ∑ j, (axisTable k (Pi.single j 1) i : ℂ) • (X j * pderiv i p)
/-- The only linear map compatible with rotation before restriction, by `Spin.derivative_unique`. -/
def axisD (k : Fin 3) : Scalar →ₗ[ℂ] Scalar :=
  Classical.epsilon fun D => ∀ p, D (ev.rangeRestrict p) = ev.rangeRestrict (rotate k p)
/-- Differentiate both spinor components along the same frame axis. -/
def deriv (k : Fin 3) (x : Spinor) : Spinor :=
  unpack.symm (axisD k (unpack x).1, axisD k (unpack x).2)
abbrev W := Matrix (Fin 2) (Fin 2) ℂ
/-- Apply a constant complex two-by-two matrix to the two polynomial components. -/
def pauli (M : W) (x : Spinor) : Spinor :=
  let (p,q) := unpack x
  unpack.symm (M 0 0 • p + M 0 1 • q, M 1 0 • p + M 1 1 • q)
/-- The three skew-Hermitian Clifford matrices in the chosen oriented frame. -/
def clifford (k : Fin 3) : W :=
  ![!![Complex.I,0;0,-Complex.I], !![0,1;-1,0], !![0,Complex.I;Complex.I,0]] k
/-- Sum the frame derivatives after multiplication by their respective Clifford matrices. -/
def firstOrder (x : Spinor) : Spinor :=
  let op := fun k => pauli (clifford k) (deriv k x)
  op 0 + op 1 + op 2
/-- The unit-round Weyl operator includes the scalar spin connection term −3/2. -/
def dirac (x : Spinor) := firstOrder x - (3/2 : ℂ) • x

/- The connection is calculated in the indicated frame, without using any velocity. -/
/-- The alternating symbol on the three spatial indices, positive on the ordered triple (0, 1, 2). -/
def eps (i j k : Fin 3) : ℤ :=
  if (i,j,k) = (0,1,2) ∨ (i,j,k) = (1,2,0) ∨ (i,j,k) = (2,0,1) then 1
  else if (i,j,k) = (0,2,1) ∨ (i,j,k) = (1,0,2) ∨ (i,j,k) = (2,1,0) then -1
  else 0
abbrev C := Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ
/-- One time index and three spatial frame indices. -/
abbrev Tetrad := Unit ⊕ Fin 3
/-- Multiply a skew-Hermitian Clifford matrix by i to obtain its Hermitian spatial block. -/
def spatialBlock (i : Fin 3) : W := Complex.I • clifford i
/-- The four upper-index Clifford matrices in two-by-two blocks, with time square −1. -/
def gUp : Tetrad → C :=
  Sum.elim (fun _ => Matrix.fromBlocks 0 (-1) 1 0)
    (fun i => Matrix.fromBlocks 0 (spatialBlock i) (spatialBlock i) 0)
/-- Frame brackets with the final index lowered. Mixed terms use v and spatial terms use 2ρ. -/
def loweredBracket (ρ v : ℂ) : Tetrad → Tetrad → Tetrad → ℂ
  | .inl _, .inr i, .inr j => if i=j then -v else 0
  | .inr i, .inl _, .inr j => if i=j then v else 0
  | .inr i, .inr j, .inr k => 2*ρ*(eps i j k : ℂ)
  | _, _, _ => 0
/-- Contract the cyclic bracket combination with the upper-left blocks of Clifford products to obtain the left spin connection. -/
def leftLift (ρ v : ℂ) (a : Tetrad) : W :=
  let B := loweredBracket ρ v
  (-1/8 : ℂ) • ∑ b, ∑ c, (B a b c - B b c a + B c a b) • (gUp b * gUp c).toBlocks₁₁
/-- The residual of the left spinor equation on a weighted spinor ψ and its time derivative Ψ. -/
def cauchy (ρ v : ℂ) (ψ Ψ : Spinor) : Spinor :=
  ρ • (Ψ + Complex.I • firstOrder ψ) +
    pauli (∑ i, spatialBlock i * leftLift ρ v (.inr i)) ψ
end Spin
abbrev Spinor := Spin.Spinor
abbrev FullSpinor := Spin.FullSpinor
/-- The open conformal-time interval from −π/2 to π/2. -/
abbrev strip := Set.Ioo (-(Real.pi/2)) (Real.pi/2)
/-- An arbitrary map from time and instantaneous spinor to a derivative. -/
abbrev Velocity := strip → Spinor → Spinor
/-- Spinor-valued curves on real time, subject to the evolution equation only on the open strip. -/
abbrev Curve := ℝ → Spinor
/-- The weighted Cauchy equation on the strip: weight cos(t)^(3/2), ρ = H cos t and v = H sin t. -/
def normal (H : ℝ) (u : Curve) : Prop :=
  let w := fun t => (1 / (1 * Real.cos t)) ^ (-3/2 : ℝ)
  ∀ t : strip, ∃ du dv : Spinor,
    HasDerivAt u du t.val ∧ HasDerivAt (fun s => w s • u s) dv t.val ∧
    Spin.cauchy (H * Real.cos t.val : ℝ) (H * Real.sin t.val : ℝ)
      (w t.val • u t.val) dv = 0
/-- The same velocity gives the derivative of every curve satisfying P, at each time on the strip. -/
def fits (P : Curve → Prop) (F : Velocity) : Prop :=
  ∀ u, P u → ∀ t : strip, HasDerivAt u (F t (u t.val)) t.val
/- Degree filtration and its orthogonal layers. Each mode occupies one encoded slot. -/
namespace Spin
/-- Spinors whose two components have polynomial representatives of total degree at most n. -/
def piece (n : ℕ) : Submodule ℂ Spinor :=
  let P := ((MvPolynomial.restrictTotalDegree (Fin 4) ℂ n).map ev).comap ev.range.subtype
  (P.prod P).comap unpack.toLinearEquiv.toLinearMap
/-- The orthogonal increment at each degree, starting with the constant spinors. -/
def layer : ℕ → Submodule ℂ Spinor
  | 0 => piece 0
  | n+1 => piece (n+1) ⊓ (piece n)ᗮ
/-- A degree together with a basis index in its orthogonal layer. -/
abbrev Mode := Σ n : ℕ, Fin (Module.finrank ℂ (layer n))
/-- Encode a mode as a natural number indexing an occupation slot. -/
def slot (k : Mode) : ℕ := Encodable.encode k
end Spin

/-! ### The occupation algebra and equilibrium -/

/-- Square-summable amplitudes indexed by finite sets of occupied slots. -/
abbrev Occupation := ℓ²(Finset ℕ, ℂ)
/-- Bounded complex-linear operators on the occupation space. -/
abbrev Operators := Occupation →L[ℂ] Occupation
/-- T creates at slot i when b is true and removes there otherwise. Earlier occupied slots determine the sign. -/
def ladder (i : ℕ) (b : Bool) (T : Operators) : Prop :=
  ∀ (x : Occupation) (s : Finset ℕ),
    T x s = (if decide (i ∈ s) = b then (-1 : ℂ) ^ (s.filter (· < i)).card else 0) *
      x (if i ∈ s then s.erase i else insert i s)
/-- The norm-closed complex star algebra generated by both ladder operators at every encoded mode. -/
def fieldAlgebra : StarSubalgebra ℂ Operators :=
  (StarAlgebra.adjoin ℂ {T | ∃ k b, ladder (Spin.slot k) b T}).topologicalClosure

/- The continuous field is specified on the eigenbasis of each restriction. -/
/-- Require a finite symmetric restriction. Its chosen eigenbasis maps to annihilation at positive eigenvalues and creation otherwise. -/
def readsLayer {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (X : Submodule ℂ E) (D : E → E) (encode : Fin (Module.finrank ℂ X) → ℕ)
    (read : E → Operators) : Prop :=
  ∃ (fd : FiniteDimensional ℂ X) (R : X →ₗ[ℂ] X) (sym : R.IsSymmetric),
    (∀ x, (R x).val = D x.val) ∧
    ∀ i : Fin (Module.finrank ℂ X),
      letI := fd
      ladder (encode i) (!decide (0 < sym.eigenvalues rfl i))
        (read (sym.eigenvectorBasis rfl i).val)
/-- A continuous linear field map must reproduce the prescribed ladder action on every degree layer. -/
def fieldGraph (Φ : FullSpinor →L[ℂ] Operators) : Prop :=
  ∀ n, readsLayer (Spin.layer n) Spin.dirac (fun i => Spin.slot ⟨n,i⟩)
    (fun x => Φ (Spin.embed x))
/-- The layer equations for the chosen bases and slots determine a unique continuous linear map on all spinors into the generated algebra. Take its value at u. -/
def field (u : FullSpinor) : ↥fieldAlgebra :=
  Classical.epsilon fun T => ∃ Φ, fieldGraph Φ ∧ T.val = Φ u
/- States and flows vary on the generated field algebra. No particular state or
temperature law is supplied. -/
open Complex.HadamardThreeLines
/-- The full range of positive inverse temperatures β. -/
abbrev Temp := Set.Ioi (0 : ℝ)
/-- A complex star subalgebra of the bounded occupation operators. -/
abbrev Algebra := StarSubalgebra ℂ Operators
/-- A positive complex-linear functional. The KMS relation separately requires unit normalization. -/
abbrev StateFor (A : Algebra) := ↥A →ₚ[ℂ] ℂ
/-- A family of star algebra automorphisms indexed by real time, with no group law imposed by this type. -/
abbrev FlowFor (A : Algebra) := ℝ → (↥A ≃⋆ₐ[ℂ] ↥A)
/-- The point a − it on a vertical boundary of the complex strip. -/
def edge (a t : ℝ) : ℂ := (a : ℂ) - (t : ℂ) * Complex.I
/-- Require φ(1) = 1. For each x and y a bounded continuous function on the strip of width b, holomorphic inside, relates the two orderings. -/
def KMS {A : Algebra} (α : FlowFor A) (b : ℝ) (φ : StateFor A) : Prop :=
  φ 1 = 1 ∧ ∀ x y : ↥A, ∃ f : ℂ → ℂ,
    (ContinuousOn f (verticalClosedStrip 0 b) ∧
     DifferentiableOn ℂ f (verticalStrip 0 b) ∧
     ∃ M : ℝ, ∀ z ∈ verticalClosedStrip 0 b, ‖f z‖ ≤ M) ∧
    (∀ t, f (edge 0 t) = φ (x * α t y)) ∧ (∀ t, f (edge b t) = φ (α t y * x))
/-- A time evolution together with one functional for every positive inverse temperature. -/
structure ProfileFor (A : Algebra) where
  flow : FlowFor A
  family : Temp → StateFor A
/-- If v t x = −iνx at every t, the field of x evolves by exp(−iνs). Require KMS at each β and pointwise convergence to φ as β → ∞. -/
def ExtendsFor (A : Algebra) (F : FullSpinor → ↥A)
    (v : Velocity) (φ : StateFor A) (p : ProfileFor A) : Prop :=
  (∀ (x : Spinor) (ν : ℝ), (∀ t, v t x = (-Complex.I) • ((ν : ℂ) • x)) →
    ∀ s, p.flow s (F (Spin.embed x)) =
      Complex.exp ((↑(-(s * ν)) : ℂ) * Complex.I) • F (Spin.embed x)) ∧
    (∀ b, KMS p.flow b.val (p.family b)) ∧
    ∀ x, Tendsto (fun b => p.family b x) atTop (𝓝 (φ x))
/-- A velocity, a positive functional and an occupation measurement for every full spinor. -/
abbrev ReportFor (A : Algebra) := Velocity × StateFor A × (FullSpinor → ℂ)
/-- At each scale a law records labels, a matrix pair, sets of scalar field correlations and local
geometries, a coefficient, ordered planes and a spinor report. -/
structure LawFor (A : Algebra) where
  labels : ℕ
  pair : Mat × Mat
  scalars : Set Cov
  coefficient : ℝ
  planes : Planes
  patches : Set Patch
  report : ReportFor A
/-- Compare the scalar field correlation and local geometry by set membership and the remaining data
by equality. -/
def LawFor.covers {A : Algebra} (s : LawFor A) (n : ℕ) (p : Mat × Mat)
    (C : Cov) (g : Geometry) (r : ReportFor A) : Prop :=
  n = s.labels ∧ p = s.pair ∧ C ∈ s.scalars ∧ g.coefficient = s.coefficient ∧
    g.planes = s.planes ∧ g.patch ∈ s.patches ∧ r = s.report
/-- A law record and a thermal profile at each positive scale. -/
abbrev CandidateFor (A : Algebra) := (Cal → LawFor A) × (Cal → ProfileFor A)
/-- The type of a law at all positive scales for the concrete occupation algebra. -/
abbrev Candidate := CandidateFor fieldAlgebra
end Palomar
end

/-! ## The joint relation -/

namespace Palomar
noncomputable section
open scoped Matrix ContDiff

namespace Cartan

/-! ### Torsion and curvature on a four-dimensional local geometry -/

/-- Four frame indices, with index zero marking time. -/
abbrev J := Fin 4
/-- A four-index real array. Each curvature symmetry is imposed where needed. -/
abbrev Tensor := J → J → J → J → ℝ
/-- A three-index array with an output component and two frame directions. -/
abbrev Torsion := J → J → J → ℝ
abbrev Matrix4 := J → J → ℝ
/-- The time index has sign −1 and each spatial index has sign +1. -/
def sign (i : J) : ℝ := if i = 0 then -1 else 1
/-- The Lorentz form in the chosen orthonormal frame. -/
def metric (i j : J) : ℝ := if i = j then sign i else 0
/-- The contribution of an ordered pair of indices to the inversion count. -/
def inversion (i j : J) : ℕ := if j < i then 1 else 0
/-- The four-dimensional alternating symbol, zero on repeated indices and positive on (0, 1, 2, 3). -/
def ε (a b c d : J) : ℝ :=
  if a = b ∨ a = c ∨ a = d ∨ b = c ∨ b = d ∨ c = d then 0
  else (-1) ^ (inversion a b + inversion a c + inversion a d +
    inversion b c + inversion b d + inversion c d)

/-- Apply the frame map to the i-th coordinate vector. -/
def axis (E : Frame) (i : J) (x : Point) : Point := E x (Pi.single i 1)
/-- Apply the real Fréchet derivative of f to the i-th frame vector at x. -/
def along (E : Frame) (i : J) (f : Point → ℝ) (x : Point) : ℝ :=
  fderiv ℝ f x (axis E i x)
/-- The a-component of the Lie bracket of frame fields i and j, with its index lowered. -/
def bracket (E : Frame) (x : Point) (i j a : J) : ℝ :=
  sign a * ((E x).symm (fderiv ℝ (axis E j) x (axis E i x) -
    fderiv ℝ (axis E i) x (axis E j x))) a
/-- Antisymmetrize the connection in its two directions, subtract the frame bracket and raise the output index. -/
def torsion (E : Frame) (Γ : Connection) (x : Point) (a i j : J) : ℝ :=
  sign a * (Γ x i j a - Γ x j i a - bracket E x i j a)
/-- Compute R with the frame bracket correction. Each scalar Fréchet derivative defaults to zero where it does not exist. -/
def curvature (E : Frame) (Γ : Connection) (x : Point) (a b i j : J) : ℝ :=
  along E i (fun y => Γ y j b a) x - along E j (fun y => Γ y i b a) x +
    ∑ k, sign k * (Γ x j b k * Γ x i k a - Γ x i b k * Γ x j k a -
      bracket E x i j k * Γ x k b a)
/-- On the nonempty open U the frame is C², its inverse differentiable, Γ x i j k skew in j, k. -/
def regular (v : Patch) : Prop :=
  IsOpen v.U ∧ v.U.Nonempty ∧ (∀ x ∈ v.U, ∀ i j k, v.Γ x i j k = -v.Γ x i k j) ∧
  (∀ x ∈ v.U, ∀ i, ContDiffAt ℝ 2 (axis v.E i) x) ∧
  (∀ x ∈ v.U, DifferentiableAt ℝ (fun y => (v.E y).symm.toContinuousLinearMap) x)

/-- Data on individual directions and on ordered pairs of directions, with separate value spaces. -/
structure Input (I U V : Type) where
  one : I → U
  two : I → I → V
/-- The torsion vector and curvature array for one pair of directions. -/
abbrev Joint := J ⊕ (J × J) → ℝ
/-- Three vectors with joint data on every ordered pair. Alternation is a separate condition. -/
abbrev Data := Input (Fin 3) Point Joint
/-- An arbitrary response with two free frame indices. The type imposes no skewness in these indices. -/
abbrev Biv := J → J → Data → ℝ
/-- A response with one free frame index on each triple of input directions. -/
abbrev VecRow := J → Data → ℝ
/-- The four-dimensional real space from which a triple of directions is drawn. -/
abbrev Carrier := Option (Fin 3) → ℝ
/-- Evaluate the one-index data linearly and the two-index data bilinearly on the three selected vectors. -/
def pullback (d : Input (Option (Fin 3)) Point Joint) (x : Fin 3 → Carrier) : Data :=
  ⟨fun i => ∑ j, x i j • d.one j,
   fun i j => ∑ a, ∑ b, (x i a * x j b) • d.two a b⟩
/-- For every d with alternating pair data, F (pullback d x) is alternating and trilinear in x. -/
def natural (F : Data → ℝ) : Prop :=
  ∀ d : Input (Option (Fin 3)) Point Joint, (∀ i, d.two i i = 0) →
    (∀ i j, d.two i j = -d.two j i) →
    ∃ A : Carrier [⋀^(Fin 3)]→ₗ[ℝ] ℝ, ∀ x, F (pullback d x) = A x

/-- The matrix preserves the Lorentz form, has determinant one and preserves the time orientation. -/
def proper (M : Matrix4) : Prop :=
  (Matrix.of M).det = 1 ∧ 0 < M 0 0 ∧
    ∀ i j, (∑ p, sign p * M p i * M p j) = metric i j
/-- Transform the frame and torsion as vectors and the raised curvature with two copies of the same matrix. -/
def move (M : Matrix4) (d : Data) : Data :=
  ⟨fun k a => ∑ i, M a i * d.one k i,
   fun k l => Sum.elim (fun a => ∑ i, M a i * d.two k l (.inl i))
     (fun a => ∑ i, ∑ j, (M a.1 i * M a.2 j) * d.two k l (.inr (i,j)))⟩
/-- For alternating pair data, transform the input by M and pull back both output indices to recover B. -/
def covariant (M : Matrix4) (B : Biv) : Prop :=
  ∀ d : Data, (∀ i, d.two i i = 0) → (∀ i j, d.two i j = -d.two j i) →
    ∀ a : Fin 2 → J, (∑ b : Fin 2 → J, (∏ i, M (b i) (a i)) *
      B (b 0) (b 1) (move M d)) = B (a 0) (a 1) d

/-- The coordinate frame vector with its single nonzero entry at i. -/
def basis (i : J) : Point := Pi.single i 1
/-- Raise both internal curvature indices using the diagonal Lorentz form. -/
def raised (R : Tensor) (i j : J) (p : J × J) := sign p.1 * sign p.2 * R p.1 p.2 i j
/-- Restrict torsion and raised curvature to the three coordinate directions indexed by e. -/
def samples (e : Fin 3 → J) (T : Torsion) (R : Tensor) : Data :=
  ⟨basis ∘ e, fun p q => Sum.elim (fun c => T c (e p) (e q)) (raised R (e p) (e q))⟩
/-- Contract both responses over ordered frame triples with the alternating symbol divided by 3!. -/
def volumes (B : Biv) (V : VecRow) (T : Torsion) (R : Tensor) : Torsion × Matrix4 :=
  let d (i j k : J) := samples ![i,j,k] T R
  (fun s a b => (1 / 6) * ∑ i, ∑ j, ∑ k, ε i j k s * B a b (d i j k),
   fun s a => (1 / 6) * ∑ i, ∑ j, ∑ k, ε i j k s * V a (d i j k))
/-- Contract the change in B when torsion is added at zero curvature against the alternating symbol, with factor 1/6. -/
def torsionReading (B : Biv) (T : Torsion) (s a b : J) : ℝ :=
  (1 / 6) * ∑ i, ∑ j, ∑ k, ε i j k s *
    (let e : Fin 3 → J := ![i,j,k]
     let d (t : Fin 3 → Fin 3 → Point) : Data :=
       ⟨basis ∘ e, fun p q => Sum.elim (t p q) 0⟩
     B a b (d fun p q c => T c (e p) (e q)) - B a b (d 0))
/-- Contract the change in V when curvature is added at zero torsion against the alternating symbol, with factor 1/6. -/
def curvatureReading (V : VecRow) (R : Tensor) (s a : J) : ℝ :=
  (1 / 6) * ∑ i, ∑ j, ∑ k, ε i j k s *
    (let e : Fin 3 → J := ![i,j,k]
     let d (r : Fin 3 → Fin 3 → J × J → ℝ) : Data :=
       ⟨basis ∘ e, fun p q => Sum.elim 0 (r p q)⟩
     V a (d fun p q => raised R (e p) (e q)) - V a (d 0))
/-- The constant-curvature tensor at H² used to calibrate the vector response. -/
def reference (H : ℝ) (a b i j : J) :=
  H^2 * (metric a i * metric b j - metric a j * metric b i)

/-- Natural and `proper` covariant. B detects torsion, V some curvature. V is 0 on `reference H`. -/
structure Response (H : ℝ) (B : Biv) (V : VecRow) : Prop where
  bivector : ∀ a b, natural (B a b)
  vector : ∀ a, natural (V a)
  properB : ∀ M, proper M → covariant M B
  properV : ∀ M, proper M → ∀ d a, (∑ b, M b a * V b (move M d)) = V a d
  detects : ∀ T : Torsion, (∀ a i j, T a i j = -T a j i) →
    (∀ s a b, torsionReading B T s a b = 0) → T = 0
  nonzero : ∃ R : Tensor, (∀ a b i j, R a b i j = -R b a i j) ∧
    (∀ a b i j, R a b i j = -R a b j i) ∧
    (∀ a i j k, R a i j k + R a j k i + R a k i j = 0) ∧
    ∃ s a, curvatureReading V R s a ≠ 0
  calibrated : ∀ a e, V a (samples e 0 (reference H)) = 0

end Cartan

namespace Higher

/- The two alternating determinant channels in dimensions m + 5. -/
/-! ### Determinant responses in dimensions five and above -/

abbrev Rows (I : Type) := Matrix I I ℝ
abbrev Vec (I : Type) := I → ℝ
variable {I : Type} [Fintype I] [DecidableEq I]
/-- The skew matrix of the exterior product of two row vectors. -/
def wedge (u v : Vec I) : Rows I := Matrix.of fun a b => u a * v b - v a * u b
/-- Contract K with determinants obtained by replacing rows i and j by coordinate vectors, with factor 1/2. -/
def insert (K X : Rows I) (i j : I) : ℝ :=
  (1/2) * ∑ a, ∑ b, K a b * ((X.updateRow i (Pi.single a 1)).updateRow j (Pi.single b 1)).det
/-- Contract two pairs of replacement rows against K and L with total factor 1/4. -/
def twice (K L X : Rows I) (i j k l : I) : ℝ :=
  (1/2) * ∑ a, ∑ b, L a b * insert K ((X.updateRow k (Pi.single a 1)).updateRow l (Pi.single b 1)) i j
/-- A square matrix with one distinguished row and column in addition to the indices in I. -/
abbrev Block (I : Type) := Rows (Option I)
abbrev Point (I : Type) := Vec (Option I)
/-- Permute the ordinary rows while fixing the distinguished row. -/
def relabel (X : Block I) (σ : Equiv.Perm I) : Block I :=
  Matrix.of (fun p => X (σ.optionCongr p))
/-- Average a single insertion over row permutations with the permutation sign. -/
def first (X : Block I) (K : I → I → Block I) (i j : I) : ℝ :=
  (∑ σ : Equiv.Perm I, Equiv.Perm.sign σ •
    insert (K (σ i) (σ j)) (relabel X σ) (some i) (some j)) /
      (Fintype.card (Equiv.Perm I) : ℝ)
/-- Average a double insertion over row permutations with the permutation sign. -/
def second (X : Block I) (K : I → I → Block I) (i j k l : I) : ℝ :=
  (∑ σ : Equiv.Perm I, Equiv.Perm.sign σ •
    twice (K (σ i) (σ j)) (K (σ k) (σ l)) (relabel X σ)
      (some i) (some j) (some k) (some l)) / (Fintype.card (Equiv.Perm I) : ℝ)
/-- The exterior product of the two specified ordinary rows. -/
def area (X : Block I) (i j : I) := wedge (X (some i)) (X (some j))
/-- There are m + 4 ordinary directions in the comparison for dimension m + 5. -/
abbrev Slot (m : ℕ) := Fin (m+4)
/-- Insert the difference between curvature and area once. When b is true, subtract the double insertion as well. -/
def row (m : ℕ) (b : Bool) (X : Block (Slot m)) (R : Slot m → Slot m → Block (Slot m)) :=
  let K := R - area X
  if b then first X K 0 1 - second X K 0 1 2 3 else first X K 0 1
/-- The torsion expression shared by the two responses inserts the wedge of the torsion vector with v. -/
def common (m : ℕ) (X : Block (Slot m)) (v : Point (Slot m))
    (T : Slot m → Slot m → Point (Slot m)) := first X (fun p q => wedge (T p q) v) 0 1
/-- Place u in the distinguished row and the linear images of the supplied directions in the remaining rows. -/
def rows {E : Type} [AddCommGroup E] [Module ℝ E] (h : E →ₗ[ℝ] Point I)
    (u : Point I) (x : I → E) : Block I := Matrix.of (fun k => k.elim u (fun i => h (x i)))

/-- Alternating, SL invariant (R skew), probe skew, calibrated, detects torsion (h invertible). -/
structure Class (m : ℕ) (b : Bool) : Prop where
  carrier : ∀ {E : Type} [AddCommGroup E] [Module ℝ E]
      (h : E →ₗ[ℝ] Point (Slot m)) (u v : Point (Slot m))
      (T : E →ₗ[ℝ] E →ₗ[ℝ] Point (Slot m)) (R : E →ₗ[ℝ] E →ₗ[ℝ] Block (Slot m)),
      ∃ A B : E [⋀^(Slot m)]→ₗ[ℝ] ℝ, ∀ x,
        common m (rows h u x) v (fun p q => T (x p) (x q)) = A x ∧
        row m b (rows h u x) (fun p q => R (x p) (x q)) = B x
  internal : ∀ (M X : Block (Slot m)), M.det = 1 →
    ∀ (v : Point (Slot m)) (T : Slot m → Slot m → Point (Slot m))
      (R : Slot m → Slot m → Block (Slot m)), (∀ i j a c, R i j a c = -R i j c a) →
      common m (X*M) (v ᵥ* M) (fun p q => T p q ᵥ* M) = common m X v T ∧
      row m b (X*M) (fun p q => Mᵀ * R p q * M) = row m b X R
  skew : ∀ (X : Block (Slot m)) (u v : Point (Slot m)) (T : Slot m → Slot m → Point (Slot m)),
    common m (X.updateRow none u) v T = -common m (X.updateRow none v) u T
  calibration : ∀ (X : Block (Slot m)) (v : Point (Slot m)),
    common m X v 0 = 0 ∧ row m b X (area X) = 0
  detects : ∀ {E : Type} [AddCommGroup E] [Module ℝ E]
    (h : E ≃ₗ[ℝ] Point (Slot m)) (T : E →ₗ[ℝ] E →ₗ[ℝ] Point (Slot m)),
    (∀ a c, T a c = -T c a) →
    ((∀ x : Slot m → E, ∀ a c : Point (Slot m),
      common m (rows h.toLinearMap a x) c (fun p q => T (x p) (x q)) = 0) ↔ T = 0)

/-- Differentiate in one coordinate with all other coordinates held fixed. -/
def partialAt (f : Point I → ℝ) (i : Option I) (p : Point I) :=
  deriv (fun u : ℝ => f (Function.update p i u)) (p i)
/-- The spatial scale factor exp(Ht) of the comparison family. -/
def warp (H t : ℝ) := Real.exp (H*t)
/-- The time component has scale one and each spatial component has scale exp(Ht). -/
def scale (H : ℝ) (p : Point I) : Option I → ℝ
  | none => 1
  | some _ => warp H (p none)
/-- The diagonal coframe coefficients scaled by cH, allowing the degenerate parameter values. -/
def solder (H c : ℝ) (p : Point I) (a i : Option I) := c * H * (if a = i then scale H p i else 0)
/-- Only time-space entries can be nonzero. Each matching spatial direction contributes H exp(Ht). -/
def omega (H : ℝ) (p : Point I) (a b i : Option I) : ℝ :=
  match a, b, i with
  | some a, none, some i => if a = i then H * warp H (p none) else 0
  | none, some b, some i => if b = i then H * warp H (p none) else 0
  | _, _, _ => 0
/-- The diagonal signs of the Lorentz form, negative in the distinguished direction. -/
def eta : Option I → ℝ
  | none => -1
  | some _ => 1
/-- The curvature two-form dω + ω ∧ ω of the displayed connection. -/
def curvature (H : ℝ) (p : Point I) (a b i j : Option I) :=
  partialAt (fun q => omega H q a b j) i p - partialAt (fun q => omega H q a b i) j p +
    ∑ d, (omega H p a d i * omega H p d b j - omega H p a d j * omega H p d b i)
/-- The covariant exterior derivative of the displayed solder form. -/
def torsion (H c : ℝ) (p : Point I) (a i j : Option I) :=
  partialAt (fun q => solder H c q a j) i p - partialAt (fun q => solder H c q a i) j p +
    ∑ b, (omega H p a b i * solder H c p b j - omega H p a b j * solder H c p b i)
/-- Keep the probe in the distinguished row and evaluate the solder form on the remaining directions. -/
def evaluate (H c : ℝ) (p probe : Point I) (axes : I → Point I) : Block I :=
  Matrix.of (fun i => i.elim probe (fun k a => ∑ j, axes k j * solder H c p a j))
/-- Evaluate the curvature two-form on v and w and raise the second internal index. -/
def value (H : ℝ) (p v w : Point I) : Block I :=
  Matrix.of (fun a b => ∑ i, ∑ j, (v i * w j) * (curvature H p a b i j * eta b))
/-- The torsion vanishes at every point of this family for the given H and c. -/
def torsionFree (m : ℕ) (H c : ℝ) : Prop :=
  ∀ p : Point (Slot m), ∀ a i j, torsion H c p a i j = 0
/-- The specified determinant response vanishes at every point for every probe and list of directions. -/
def vanishes (m : ℕ) (H : ℝ) (b : Bool) (c : ℝ) : Prop :=
  ∀ p probe : Point (Slot m), ∀ axes : Slot m → Point (Slot m),
    row m b (evaluate H c p probe axes) (fun i j => value H p (axes i) (axes j)) = 0

end Higher

namespace Native
open Cartan
/-! ### Comparing vacuum sets in their own field spaces -/

/-- Each dimension has its own fields, responses, permitted responses and vacuum relation. -/
structure Problem where
  response : Type
  field : Type
  permits : response → Prop
  vacuum : response → field → Prop

/-- A vector in ℝ² and a single pair slot holding a 2 × 2 array. -/
abbrev TwoInput := Input (Fin 1) (Fin 2 → ℝ) (Fin 2 → Fin 2 → ℝ)
/-- A permitted response vanishes on zero pair data but not on all data with zero diagonal slots. -/
def two : Problem where
  response := TwoInput → ℝ
  field := {d : TwoInput // ∀ i, d.two i i = 0}
  permits := fun r => (∀ u, r ⟨u,0⟩ = 0) ∧ ∃ d : TwoInput, (∀ i, d.two i i = 0) ∧ r d ≠ 0
  vacuum := fun r f => r f.val = 0

/-- A rank-four tensor in dimension three with skew pairs, pair exchange symmetry and zero Lorentz trace over the first and third indices. -/
structure Weyl where
  W : Fin 3 → Fin 3 → Fin 3 → Fin 3 → ℝ
  left : ∀ a b c d, W a b c d = -W b a c d
  right : ∀ a b c d, W a b c d = -W a b d c
  pairs : ∀ a b c d, W a b c d = W c d a b
  trace : ∀ b d, -W 0 b 0 d + W 1 b 1 d + W 2 b 2 d = 0
/-- Every predicate on the specified three-dimensional curvature arrays defines a response. -/
def three : Problem := ⟨Weyl → Prop, Weyl, fun _ => True, fun r f => r f⟩

/-- A permitted response pair gives a vacuum on a regular local geometry when both alternating
contractions vanish at each point. -/
def four (H : ℝ) : Problem where
  response := Biv × VecRow
  field := {v : Patch // regular v}
  permits := fun r => Response H r.1 r.2
  vacuum := fun r v => ∀ x ∈ v.val.U, volumes r.1 r.2
    (torsion v.val.E v.val.Γ x) (curvature v.val.E v.val.Γ x) = 0

/-- A permitted response satisfies Higher.Class and takes a nonzero value somewhere on a
torsion-free member of the family. -/
def higher (m : ℕ) (H : ℝ) : Problem where
  response := Bool
  field := ℝ
  permits := fun b => Higher.Class m b ∧
    ∃ c, Higher.torsionFree m H c ∧ ¬ Higher.vanishes m H b c
  vacuum := fun b c => Higher.torsionFree m H c ∧ Higher.vanishes m H b c

/-- Index d refers to dimension d + 2. Dimensions five and above use the two determinant responses. -/
def problem (H : ℝ) : ℕ → Problem
  | 0 => two
  | 1 => three
  | 2 => four H
  | m+3 => higher m H

/-- A permitted response has exactly V as its vacuum set. V may be empty. -/
def realized (P : Problem) (V : Set P.field) : Prop :=
  ∃ r, P.permits r ∧ V = {f | P.vacuum r f}

/-- The native field space has exactly one realized vacuum set, and a member of it matches the
reported regular local geometry by HEq. -/
def accepts (H : ℝ) (d : ℕ) (v : Patch) : Prop :=
  let P := problem H d
  (∃! V, realized P V) ∧ ∃ (f : P.field) (hv : regular v),
    HEq f (⟨v,hv⟩ : {w : Patch // regular w}) ∧ ∃ r, P.permits r ∧ P.vacuum r f
end Native

universe u v
variable {L : Type u} {G : Type v}

/-- In some dimension d + 2 the only vacuum set contains the local geometry v, the width is
n = d + 3 and a pair fitting the scores matches p by HEq. -/
def starts (S : Consequence L G) (H : ℝ) (n : ℕ) (p : Mat × Mat) (v : Patch) :=
  ∃ d, n = d+3 ∧ Native.accepts H d v ∧ ∃ q : M d × M d,
    matchesScores (patterns S (d+3)) q ∧ HEq q p

namespace Scalar
open MeasureTheory
open scoped InnerProductSpace

/-! ### Reflection positivity and the scalar operator -/

/-- The unit four-sphere in five Euclidean coordinates. -/
abbrev Sphere := Metric.sphere (0 : Space) 1
/-- The surface measure induced by ambient Euclidean volume. -/
def round : Measure Sphere := (volume : Measure Space).toSphere
/-- Negate coordinate zero and preserve the other four coordinates. -/
def flip (x : Vec) (i : Ix) := if i = 0 then -x i else x i
/-- For almost every point x on the sphere, v at x equals u at the reflection of x. -/
def reflected (u v : Field) : Prop :=
  ∀ᵐ x ∂round, ∀ y : Sphere, (∀ i, y.val i = flip (fun j => x.val j) i) → v x = u y
/-- The field vanishes almost everywhere on the closed southern hemisphere. -/
def north (u : Field) : Prop := ∀ᵐ x ∂round, x.val 0 ≤ 0 → u x = 0
/-- For northern u with reflection v, Re⟨v, C u⟩ is nonnegative for all u and nonzero for some u. -/
def positive (C : Cov) : Prop :=
  (∀ u v, north u → reflected u v → 0 ≤ (inner ℂ v (C u)).re) ∧
    ∃ u v, north u ∧ reflected u v ∧ (inner ℂ v (C u)).re ≠ 0

/-- The directional derivative along the infinitesimal rotation xᵢ∂ⱼ − xⱼ∂ᵢ. -/
def angular (i j : Ix) (f : Space → ℂ) (x : Space) : ℂ :=
  fderiv ℝ f x ((EuclideanSpace.equiv Ix ℝ).symm fun a =>
    (if a = j then x i else 0) - (if a = i then x j else 0))
/-- The positive-sign spherical Laplacian is minus half the sum of squared angular derivatives over ordered pairs. -/
def laplace (f : Space → ℂ) (x : Space) : ℂ :=
  (-1/2 : ℂ) * ∑ i, ∑ j, angular i j (angular i j f) x
/-- Repeatedly apply the angular Laplacian, with the original function at step zero. -/
def iterate (f : Space → ℂ) : ℕ → Space → ℂ
  | 0 => f
  | j+1 => laplace (iterate f j)
/-- Pass from a continuous function on the sphere to its square-integrable equivalence class. -/
def asField (f : C(Sphere, ℂ)) : Field :=
  ContinuousMap.toLp 2 (volume : Measure Space).toSphere ℂ f
/-- Restrict f and P(Δ)f to the sphere for each smooth ambient f. Continuous functions record the
successive iterates. -/
def graph {n : ℕ} (c : Fin n → ℝ) : Set (Field × Field) :=
  {q | ∃ (f : Space → ℂ) (g : ℕ → C(Sphere, ℂ)), ContDiff ℝ ∞ f ∧
    (∀ j x, g j x = iterate f j x.val) ∧
    q = (asField (g 0), ∑ j : Fin n, (c j : ℂ) • asField (g j.val))}
/-- Evaluate the real polynomial whose coefficients multiply the successive Laplacian powers. -/
def symbol {n : ℕ} (c : Fin n → ℝ) (x : ℝ) := ∑ j : Fin n, c j * x^j.val
/-- C is `positive` and inverts the closure of P(Δ), P a polynomial > 0 at all k(k + 3). -/
def accepts (C : Cov) : Prop :=
  positive C ∧ ∃ (n : ℕ) (c : Fin n → ℝ),
    (∀ k : ℕ, 0 < symbol c ((k:ℝ) * ((k:ℝ) + (5:ℕ) - 2))) ∧
    ∀ f u, (u, f) ∈ closure (graph c) ↔ u = C f
/-- For every f, the pair (b C f, f − t b C f) belongs to the closed graph of the unit-sphere Laplacian. -/
def resolution (C : Cov) (b t : ℝ) : Prop :=
  ∀ f : Field,
    let u := (b : ℂ) • C f
    (u, f - (t : ℂ) • u) ∈ closure (graph ![0,1])
end Scalar

namespace Planar

/-! ### The measured action of the ordered planes -/

/-- The fixed linear change of coordinates used to compare the five labels with the equatorial reflection. -/
def chart (x : Vec) (i : Ix) :=
  let s := Real.sqrt 5
  let d := ((s+1)*x 0 - (1+s/5)*(∑ j, x j))/4
  let e := x 0 + d - s/5*(∑ j, x j)
  x i + d - (if i = 0 then e else 0)
/-- The second matrix of the pair acts as the equatorial reflection in the chart. -/
def mirror (p : Mat × Mat) := ∀ x : Vec, chart (p.2 *ᵥ x) = Scalar.flip (chart x)
/-- The i-th coordinate unit vector in the five-dimensional matrix representation. -/
def axis (i : Ix) : Vec := fun j => if j = i then 1 else 0
/-- The distinguished coordinate has negative sign and the other four have positive sign. -/
def sign (i : Ix) : ℝ := if decide (i = 0) then -1 else 1
/-- The matrix is skew relative to the diagonal form with signs (−, +, +, +, +). -/
def skew (A : Mat) : Prop := ∀ i j, sign i * A i j + sign j * A j i = 0
/-- For the signed form, the plane generator acts by x ↦ a (⟨v,x⟩ u − ⟨u,x⟩ v). -/
def plane (a : ℝ) (u v : Vec) : Mat := fun i j =>
  a * (sign j * v j * u i - sign j * u j * v i)
/-- Pair the two chart images after applying the second matrix to the first argument and the first matrix to the second. -/
def polarized (p : Mat × Mat) (x y : Vec) : ℝ := ∑ i, (p.2 *ᵥ chart x) i * (p.1 *ᵥ chart y) i
/-- The boost maps into the span of axes 0 and k + 1. Its coefficients use the polarized pairing. -/
def boost (p : Mat × Mat) (k : Fin 4) : Mat := fun i j =>
  let u := axis k.succ
  let v := axis 0
  1 * (polarized p v (axis j) * u i - polarized p u (axis j) * v i)
/-- The difference AB − BA records the order of the two matrix actions. -/
def commutator (A B : Mat) := A * B - B * A
open scoped InnerProductSpace

/-- Smooth ambient functions on ℝ⁵ vanishing wherever x₀ < δ for some fixed δ > 0 depending on the function. -/
abbrev Probe := {f : Space → ℂ // ContDiff ℝ ∞ f ∧
  ∃ δ : ℝ, 0 < δ ∧ ∀ x, x 0 < δ → f x = 0}
/-- Restrict the smooth probe to the sphere and take its square-integrable class. -/
def restrict (f : Probe) : Field :=
  Scalar.asField ⟨fun x => f.val x.val, f.property.1.continuous.comp continuous_subtype_val⟩
/-- Restrict the angular derivative of the probe to the sphere. -/
def tangent (i j : Ix) (f : Probe) : Field :=
  Scalar.asField ⟨fun x => Scalar.angular i j f.val x.val, by
    have h : Continuous (Scalar.angular i j f.val) := by
      apply (f.property.1.continuous_fderiv (by simp)).clm_apply
      apply (EuclideanSpace.equiv Ix ℝ).symm.continuous.comp
      apply continuous_pi
      intro a
      split_ifs <;> fun_prop
    exact h.comp continuous_subtype_val⟩

/-- The mixed entries acquire a factor i in row zero and −i in column zero. All other entries are unchanged. -/
def wick (A : Mat) (i j : Ix) : ℂ :=
  let b := decide (i = 0)
  let c := decide (j = 0)
  if b = c then A i j else if b then (A i j : ℂ) * Complex.I else -(A i j : ℂ) * Complex.I
/-- Contract the transposed complex coefficients with the angular derivatives, dividing by two for ordered pairs. -/
def act (A : Mat) (f : Probe) : Field :=
  ∑ i, ∑ j, (wick A j i / 2) • tangent i j f

/-- A is skew for the signed form, and its action is skew for the reflected pairing defined by C. -/
def realizes (C : Cov) (A : Mat) : Prop :=
  skew A ∧ ∀ (f g : Probe) (u v : Field),
    Scalar.reflected (act A f) u → Scalar.reflected (restrict f) v →
    inner ℂ u (C (restrict g)) = -inner ℂ v (C (act A g))
/-- `realizes C` holds for all boosts and planes, and R i j is the ordered boost commutator. -/
def planes (p : Mat × Mat) (C : Cov) (R : Planes) : Prop :=
  (∀ i, realizes C (boost p i)) ∧
    ∀ i j, commutator (boost p i) (boost p j) = R i j ∧ realizes C (R i j)

/-- Compare all reflected probe matrix elements of the two actions. Differences in the right radical
leave every such matrix element unchanged. -/
def agrees (C : Cov) (A B : Mat) : Prop :=
  ∀ (f g : Probe) (u : Field), Scalar.reflected (restrict f) u →
    inner ℂ u (C (act A g)) = inner ℂ u (C (act B g))
/-- Compare the measured actions of the commutator of the H-scaled (1,4) and (2,4) planes and the (1,2) plane at coefficient a. -/
def bracket (H : ℝ) (C : Cov) (a : ℝ) : Prop :=
  agrees C (commutator (plane H (axis 1) (axis 4)) (plane H (axis 2) (axis 4)))
    (plane a (axis 1) (axis 2))
/-- If b, t > 0 and u = b C f solves (Δ + t)u = f for every f, then the bracket comparison holds. -/
def measured (H : ℝ) (C : Cov) (a : ℝ) : Prop :=
  ∀ b t : ℝ, 0 < b → 0 < t → Scalar.resolution C b t → bracket H C a
end Planar

/-- All the steps at scale H use the same matrix pair p for scores, reflection and planes. The same
scalar field correlation enters reflection positivity, the bracket and every plane. -/
def relations {L : Type u} {G : Type v} (S : Consequence L G) (H : ℝ) (n : ℕ)
    (p : Mat × Mat) (C : Cov) (g : Geometry) : Prop :=
  starts S H n p g.patch ∧ (Planar.mirror p ∧ Scalar.accepts C) ∧
    Planar.measured H C g.coefficient ∧ Planar.planes p C g.planes

end
end Palomar

namespace Palomar
noncomputable section
universe u v
variable {L : Type u} {G : Type v}

/-- One joint configuration, stated without any law. The operator and field
arguments make the dependence of thermal and occupation measurements explicit. -/
def geometricFor (A : Algebra) (F : FullSpinor → ↥A) (S : Consequence L G)
    (H : ℝ) (n : ℕ) (p : Mat × Mat) (C : Cov) (g : Geometry)
    (r : ReportFor A) (a : ProfileFor A) : Prop :=
  relations S H n p C g ∧ fits (normal H) r.1 ∧ ExtendsFor A F r.1 r.2.1 a ∧
    ∀ u, r.2.2 u = r.2.1 (F u * star (F u))

/-- The laws that have exactly the configurations of `geometricFor` at every positive scale,
with at least one at each. -/
def physicalModelsFor (A : Algebra) (F : FullSpinor → ↥A)
    (S : Consequence L G) : Set (CandidateFor A) :=
  {z | (∀ h : Cal, ∃ n p C g r a, geometricFor A F S h.val n p C g r a) ∧
    ∀ (h : Cal) n p C g r a, geometricFor A F S h.val n p C g r a ↔
      (z.1 h).covers n p C g r ∧ a = z.2 h}

/-! ### The law at all positive scales -/

/-- `physicalModelsFor` with the concrete field algebra and field map. -/
def physicalModels (S : Consequence L G) : Set Candidate := physicalModelsFor fieldAlgebra field S
end
end Palomar

namespace DimCheck
open Palomar Palomar.Native Palomar.Cartan Cardinal

/-- A regular four-dimensional patch for every set of reals: the connection is free off the region. -/
noncomputable def wild (s : Set ℝ) : Patch := by
  classical
  exact ⟨fun _ => ContinuousLinearEquiv.refl ℝ _, fun x _ _ _ => if 1 ≤ x 1 ∧ x 0 ∈ s then 1 else 0, {x | x 1 < 1}⟩

theorem wild_regular (s : Set ℝ) : regular (wild s) := by
  have ho : IsOpen {x : Palomar.Point | x 1 < 1} := isOpen_lt (continuous_apply (1 : Fin 4)) continuous_const
  refine ⟨ho, ⟨0, by simp [wild]⟩, ?_, ?_, ?_⟩
  · intro x hx i j k
    have h : ¬ (1 : ℝ) ≤ x 1 := not_le.2 hx
    simp [wild, h]
  · intro x _ i
    exact contDiffAt_const
  · intro x _
    change DifferentiableAt ℝ (fun _ : Palomar.Point => ((ContinuousLinearEquiv.refl ℝ Palomar.Point).symm.toContinuousLinearMap)) x
    exact differentiableAt_const _

theorem wild_inj : Function.Injective (fun s => (⟨wild s, wild_regular s⟩ : {w : Patch // regular w})) := by
  intro s t h
  have h1 : (wild s).Γ = (wild t).Γ := congrArg (fun w => w.val.Γ) h
  ext r
  have h2 := congrFun (congrFun (congrFun (congrFun h1 ![r, 2, 0, 0]) 0) 0) 0
  by_cases a : r ∈ s <;> by_cases b : r ∈ t <;> simp [wild, a, b] at h2 ⊢

theorem big : 𝔠 < #{w : Patch // regular w} :=
  calc 𝔠 < 2 ^ 𝔠 := cantor _
    _ = #(Set ℝ) := by rw [mk_set, mk_real]
    _ ≤ _ := mk_le_of_injective wild_inj

theorem small_fun (α : Type) [Countable α] : #(α → ℝ) ≤ 𝔠 := by
  rw [← power_def, mk_real]
  calc 𝔠 ^ #α ≤ 𝔠 ^ ℵ₀ := power_le_power_left continuum_ne_zero (mk_le_aleph0)
    _ = 𝔠 := continuum_power_aleph0

theorem small (H : ℝ) : ∀ d, d ≠ 2 → #(problem H d).field ≤ 𝔠
  | 0, _ => by
    let f : {d : TwoInput // ∀ i, d.two i i = 0} → ((Fin 1 × Fin 2) ⊕ (Fin 1 × Fin 1 × Fin 2 × Fin 2) → ℝ) :=
      fun d => Sum.elim (fun p => d.val.one p.1 p.2) (fun p => d.val.two p.1 p.2.1 p.2.2.1 p.2.2.2)
    refine (mk_le_of_injective (f := f) ?_).trans (small_fun _)
    rintro ⟨⟨a, b⟩, _⟩ ⟨⟨a', b'⟩, _⟩ h
    have h1 : a = a' := by funext i j; exact congrFun h (.inl (i, j))
    have h2 : b = b' := by funext i j k l; exact congrFun h (.inr (i, j, k, l))
    subst h1; subst h2; rfl
  | 1, _ => by
    let f : Native.Weyl → (Fin 3 × Fin 3 × Fin 3 × Fin 3 → ℝ) := fun w p => w.W p.1 p.2.1 p.2.2.1 p.2.2.2
    refine (mk_le_of_injective (f := f) ?_).trans (small_fun _)
    rintro ⟨a, _, _, _, _⟩ ⟨b, _, _, _, _⟩ h
    have h1 : a = b := by funext i j k l; exact congrFun h (i, j, k, l)
    subst h1; rfl
  | 2, h => (h rfl).elim
  | m + 3, _ => by
    change #ℝ ≤ 𝔠
    exact mk_real.le

/-- **The types alone fix the dimension**: no response class and no vacuum set is used. -/
theorem type_fixes_dimension (H : ℝ) (d : ℕ) (f : (problem H d).field) (v : Patch) (hv : regular v)
    (h : HEq f (⟨v, hv⟩ : {w : Patch // regular w})) : d = 2 := by
  by_contra hd
  have e : (problem H d).field = {w : Patch // regular w} := type_eq_of_heq h
  exact absurd (small H d hd) (not_le.2 (by rw [e]; exact big))

end DimCheck
#print axioms DimCheck.type_fixes_dimension
