import Vendor.Whole.Jan01.OpenAIGalois.WMDefs

/-!
# OpenAI's Galois reciprocity for `GL_n`: the definitions it adds

Source: OpenAI's release of 31 December 2026, `openai/math` at commit `a2bbc6fd79ca`, file
`lean/ComparatorChallenges/GaloisReciprocity.lean`. Checked by `diff` against the two earlier ports:
* its lines 534–980 (the namespace `…Challenges.GaloisTheory` up to the end of `World`) are BlochKato's lines 78–524 exactly;
* its `FinPlace`, `FinPlace.q`, `FinPlace.p` and `FRep` (with `Subrep`, `Simple`) are BlochKato's and WeightMonodromy's lines;
  those declarations are imported from `OpenAIBlochKato.Defs` and `OpenAIGalois.WMDefs`, so all the ports import together.
Everything else is copied here word for word, in their namespaces and order, each under the `variable` lines in force at its
place in their file: their lines 11–12 (opens), 14–15, 20–33 (`Place` and its coercions, `FinPlace.toPlace`), 36–288 (`MGL`,
`integers`, `resField`, `Satake`, `HilbRep`, the measurable structure on matrices, `ArchBlock`, `Carta`, `Blocks`,
`AEMeasurableLeftTranslations`, `IndSpec`), 347–352 (`FRep.Equiv`, `FRep.Iso`), 355–533 (`Completions`, adeles, `Atlas`
with cusp forms, components, Satake parameters, `Atlas.Sound`) and 983–1163 (parabolic induction, the archimedean blocks,
`Cusps`, the de Rham filtration `Sound.step`, `AlgebraicCusp`, `SamePair`, `IrreducibleGeometric`, `AtPrime`, `Match`,
`FiniteMatch`, `HodgeTate`, `Angles`, `Signs`, `Correspondence`). The header `module` / `public import` /
`@[expose] public noncomputable section` is written `noncomputable section`. Their theorem `galoisReciprocity` is the named
statement `RH.OpenAIGalois.GaloisReciprocityStatement` in `Statement.lean`.
-/

noncomputable section

set_option autoImplicit false

open NumberField IsDedekindDomain IsLocalRing
open scoped Matrix InnerProductSpace

namespace OAI.NumberTheory.Langlands

/-- All places of a number field. -/
inductive Place (K : Type) [Field K] [NumberField K] where
  | finite (v : FinPlace K)
  | infinite (v : InfinitePlace K)

variable {K : Type} [Field K] [NumberField K]

instance : Coe (FinPlace K) (Place K) := ⟨.finite⟩

instance : Coe (InfinitePlace K) (Place K) := ⟨.infinite⟩

/-- A finite place viewed as a place. -/
abbrev FinPlace.toPlace (v : FinPlace K) : Place K := v

abbrev MGL (n : ℕ) (R : Type) [Semiring R] := GL (Fin n) R

def integers (L : Type) [NormedField L] [IsUltrametricDist L] : ValuationSubring L :=
  NormedField.valuation.valuationSubring

abbrev resField (L : Type) [NormedField L] [IsUltrametricDist L] :=
  ResidueField (integers L)

namespace Satake

/-- Indexing type for the r-th minuscule Hecke operator. -/
structure Cell (n : ℕ) (K : Type) [NontriviallyNormedField K] [IsUltrametricDist K] (r : ℕ) where
  sub : Submodule (resField K) (Fin n → resField K)
  rk : Module.finrank (resField K) sub + r = n

variable {n : ℕ} {K : Type} [NontriviallyNormedField K] [IsUltrametricDist K] {r : ℕ}

/-- Column lattice of an invertible matrix. -/
def colLattice (g : MGL n K) : Set (Fin n → K) :=
  Set.range fun v : Fin n → integers K => g.val *ᵥ fun i => (v i : K)

/-- Lattice defined by a residue subspace. -/
def Cell.lattice (W : Cell n K r) : Set (Fin n → K) :=
  (fun v : Fin n → integers K => fun i => (v i : K)) ''
    {v | (fun i => residue (integers K) (v i)) ∈ W.sub}

open Classical in
/-- A coset representative, chosen to have column lattice `W.lattice` if possible. -/
def Cell.rep (W : Cell n K r) : MGL n K :=
  if h : ∃ g, colLattice g = W.lattice then h.choose else 1

end Satake

universe u

/-- A representation of a topological group on a Hilbert space, with continuous orbit
maps. For locally compact groups (or unitary representations) this implies joint
continuity. -/
structure HilbRep (G : Type*) [Group G] [TopologicalSpace G] where
  V : Type
  [normed : NormedAddCommGroup V]
  [ips : InnerProductSpace ℂ V]
  [complete : CompleteSpace V]
  ρ : G →* V →L[ℂ] V
  continuous_ρ (x : V) : Continuous fun g => ρ g x

variable {G : Type u} [Group G] [TopologicalSpace G]

namespace HilbRep

attribute [instance] normed ips complete

instance : CoeSort (HilbRep G) Type := ⟨V⟩

attribute [coe] V

variable (π σ : HilbRep G)

/-- The norm on the representation space is invariant. -/
def Unitary : Prop :=
  ∀ (g : G) (x : π), ‖π.ρ g x‖ = ‖x‖

/-- Stability of a subspace (not necessarily closed). -/
def Stable (S : Submodule ℂ π) : Prop :=
  ∀ (g : G) {x : π}, x ∈ S → π.ρ g x ∈ S

/-- Topologically irreducible. -/
def Irred : Prop :=
  Nontrivial π ∧
    ∀ (S : Submodule ℂ π), IsClosed (S : Set π) → π.Stable S → S = ⊥ ∨ S = ⊤

/-- Equivariance. Unbundled, so it can be used e.g. on a CLM or a linear isometry. -/
def Intertwines (f : π → σ) : Prop :=
  ∀ (g : G) (x : π), f (π.ρ g x) = σ.ρ g (f x)

/-- The representations are isometrically equivalent. -/
def IsIso : Prop :=
  ∃ e : π ≃ₗᵢ[ℂ] σ, π.Intertwines σ e

attribute [-instance] CStarModule.toInner in
/-- The set of diagonal matrix coefficients. -/
def diagonal : Set (G → ℂ) :=
  Set.range (fun x : π => fun g => ⟪x, π.ρ g x⟫_ℂ)

end HilbRep

end OAI.NumberTheory.Langlands

namespace OAI.MeasureTheory.Langlands

instance instMeasurableSpaceMatrix {m n R : Type*} [MeasurableSpace R] :
    MeasurableSpace (Matrix m n R) :=
  inferInstanceAs (MeasurableSpace (m → n → R))

end OAI.MeasureTheory.Langlands

namespace OAI.NumberTheory.Langlands

open scoped InnerProductSpace
open _root_.MeasureTheory

/-- Archimedean parameter block. -/
inductive ArchBlock where
| real (e : Fin 2) (s : ℂ)
| plane (k : ℕ+) (s : ℂ)
| complex (m : ℤ) (s : ℂ)

namespace ArchBlock

/-- Degree over ℝ (the place at which the block is used must have this degree). -/
def degree : ArchBlock → ℕ
  | real .. => 1
  | plane .. => 1
  | complex .. => 2

/-- Dimension of the block. -/
def dim : ArchBlock → ℕ
  | real .. => 1
  | plane .. => 2
  | complex .. => 1

/-- Exponent of normalized modulus. -/
def exponent : ArchBlock → ℂ
  | real _ s | plane _ s | complex _ s => s

/-- Unitarity. -/
def Unitary (b : ArchBlock) : Prop := b.exponent.re = 0

/-- Twist by exponent. -/
def twist (b : ArchBlock) (t : ℂ) : ArchBlock :=
  match b with
  | real e s => real e (s + t)
  | plane k s => plane k (s + t)
  | complex m s => complex m (s + t)

/-- Characters on ℂˣ after restriction (angular weight, modulus exponent). -/
def weights : ArchBlock → Multiset (ℤ × ℂ)
  | real _ s => {(0, s)}
  | plane k s => {((k.val : ℤ), s), (-(k.val : ℤ), s)}
  | complex m s => {(m, s)}

end ArchBlock

namespace Carta

variable (n : ℕ)

/-- Ordered archimedean parameters, with shape for parabolic induction. -/
structure Shape where
  I : Type
  [fin : Fintype I]
  [ord : LinearOrder I]
  b : I → ArchBlock
  shape : ∑ i, (b i).dim = n
attribute [instance] Shape.fin Shape.ord
variable {n} in
def Shape.labels (s : Shape n) : Multiset ArchBlock := Finset.univ.val.map s.b

end Carta

structure Blocks (n : ℕ) (ι : Type) [Fintype ι] [LinearOrder ι] where
  size : ι → ℕ
  total : ∑ i, size i = n

namespace Blocks

variable {n : ℕ} {ι : Type}

section Coordinate

variable [Fintype ι] [LinearOrder ι] (s : Blocks n ι)
/-- Offset of block `i`. -/
def offset (i : ι) : ℕ := ∑ j, if j < i then s.size j else 0

end Coordinate

end Blocks

end OAI.NumberTheory.Langlands

namespace OAI.MeasureTheory.Langlands

open _root_.MeasureTheory

class AEMeasurableLeftTranslations {G : Type*} [MeasurableSpace G] [Mul G] (μ : Measure G) : Prop where
  aemeasurable (g : G) : AEMeasurable (g * ·) μ

end OAI.MeasureTheory.Langlands

namespace OAI.NumberTheory.Langlands

open scoped InnerProductSpace
open _root_.MeasureTheory

structure IndSpec (G P M : Type) [Group G] [Group P] [Group M] where
  K : Subgroup G
  emb : P →* G
  proj : P →* M
  half : P →* ℝ

namespace IndSpec

attribute [-instance] CStarModule.toInner CommCStarAlgebra.toNormedCommRing

open MeasureTheory.Langlands

variable {G P M : Type} [Group G] [Group P] [Group M]
  [TopologicalSpace G] [TopologicalSpace M] (s : IndSpec G P M)

open Classical in
/-- Average on `K` with probability Haar measure (in the compact
second-countable topological group case). The a.e. condition expresses left
invariance on a general σ-algebra as in `invariant_mapOrZero_iff`. -/
def kMean (f : G → ℂ) : ℂ :=
  letI := borel s.K
  if h : ∃ μ : Measure s.K, (μ.IsMulLeftInvariant ∧ AEMeasurableLeftTranslations μ) ∧
      IsProbabilityMeasure μ then
    ∫ k : s.K, f k ∂h.choose
  else 0

variable (τ : HilbRep M)

omit [TopologicalSpace G] in
/-- Transformation law of a section. -/
def Transforms (f : G → τ) : Prop :=
  ∀ (p : P) (g : G), f (s.emb p * g) = (s.half p : ℂ) • τ.ρ (s.proj p) (f g)

/-- Continuous sections in the induced representation. -/
def sections : Submodule ℂ (G → τ) where
  carrier := {f | Continuous f ∧ s.Transforms τ f}
  add_mem' := by
    rintro f g ⟨hf, hf'⟩ ⟨hg, hg'⟩
    refine ⟨hf.add hg, fun p x => ?_⟩
    rw [Pi.add_apply, hf', hg', Pi.add_apply, map_add, smul_add]
  zero_mem' := by
    refine ⟨continuous_const, fun p x => ?_⟩
    simp only [Pi.zero_apply, map_zero, smul_zero]
  smul_mem' := by
    rintro z f ⟨hf, hf'⟩
    refine ⟨continuous_const.smul hf, fun p x => ?_⟩
    rw [Pi.smul_apply, hf', Pi.smul_apply, map_smul, smul_comm]

/-- Compact-model property. `π` with `j` is obtained by completion
for the indicated inner product and the action extends right translation. -/
structure CompactModel (π : HilbRep G) (j : s.sections τ →ₗ[ℂ] π) : Prop where
  dense : DenseRange j
  inner_eq (f f') :
    ⟪j f, j f'⟫_ℂ = s.kMean (fun g => ⟪f.val g, f'.val g⟫_ℂ)
  action (g : G) (f f' : s.sections τ) (e : ∀ x, f'.val x = f.val (x * g)) :
    π.ρ g (j f) = j f'

end IndSpec

universe u

namespace FRep

variable {k l : Type} {G : Type u} {H : Type*} [Field k] [Field l] [Group G] [Group H]
  (X Y Z : FRep k G)

/-- An intertwining linear equivalence. -/
abbrev Equiv := X.ρ.Equiv Y.ρ

/-- Isomorphic. -/
def Iso : Prop := Nonempty (X.Equiv Y)


end FRep

end OAI.NumberTheory.Langlands

namespace OAI.NumberTheory.Langlands.Challenges

open Filter _root_.MeasureTheory Topology _root_.NumberField
open scoped Matrix InnerProductSpace _root_.RestrictedProduct

variable (F : Type) [Field F] [NumberField F]

/-- Completions with their dense embeddings. At a finite place the norm induces
the adic valuation. Its normalization in the idèle norm is fixed below. -/
structure Completions where
  K : Place F → Type
  [field (v : Place F) : NontriviallyNormedField (K v)]
  [complete (v : Place F) : CompleteSpace (K v)]
  [ultra (v : FinPlace F) : IsUltrametricDist (K v.toPlace)]
  emb (v : Place F) : F →+* K v
  dense (v : Place F) : DenseRange (emb v)
  finiteNorm (v : FinPlace F) : ∃ (b : NNReal) (hb : 1 < b),
    ∀ x : F, ‖emb v x‖ = v.adicAbv hb x
  archNorm (v : InfinitePlace F) (x : F) : ‖emb v x‖ = v x
  [cells (v : FinPlace F) (n r : ℕ) : Finite (Satake.Cell n (K v.toPlace) r)]

attribute [instance] Completions.field Completions.complete Completions.ultra Completions.cells

variable {F} (C : Completions F) (n : ℕ)

instance (v : Place F) : MeasurableSpace (C.K v) := borel _

instance (v : FinPlace F) (r : ℕ) : Fintype (Satake.Cell n (C.K v.toPlace) r) :=
  Fintype.ofFinite _

def Completions.ring (v : Place F) : Subring (C.K v) :=
  match v with
  | .finite u => (integers (C.K u.toPlace)).toSubring
  | .infinite _ => ⊤

abbrev Adeles := Πʳ v : Place F, [C.K v, C.ring v]

instance : MeasurableSpace (Adeles C) := borel _

abbrev Global := HilbRep (MGL n (Adeles C))
abbrev Local (v : Place F) := HilbRep (MGL n (C.K v))

/-- Choices of quotient, Haar measures, and local inclusions for GL(n). -/
structure Atlas where
  diag : F →+* Adeles C
  degree : Place F → ℕ
  norm : MGL n (Adeles C) → ℝ
  single (v : Place F) : MGL n (C.K v) → MGL n (Adeles C)
  haar : Measure (MGL n (Adeles C))
  center : Subgroup (MGL n (Adeles C)) -- rational points times split center
  space : Measure (MGL n (Adeles C) ⧸ center)
  unip (l r : ℕ) (h : l + r = n) : Subgroup (MGL n (Adeles C))

  period (l r) (h : l + r = n) : Measure (unip l r h)
  K (v : Place F) : Subgroup (MGL n (C.K v))
  axis (v : InfinitePlace F) : (C.K v) →+* ℂ

variable {C n}

namespace Atlas

variable (A : Atlas C n)
local notation "G" => MGL n (Adeles C)

abbrev Space := G ⧸ A.center
def project (g : G) : A.Space := (g⁻¹ : G)

/-- Vanishing constant terms in L² convention. -/
def Cuspidal (f : A.Space → ℂ) : Prop :=
  ∀ (l r : ℕ) (h : l + r = n), 0 < l → 0 < r →
    ∀ᵐ g ∂A.haar, ∫ u, f (A.project ((u : A.unip l r h).val * g)) ∂A.period l r h = 0

/-- Irreducible unitary cusp. Spectral convention: after some imaginary power twist,
embeds in cuspidal L² on the automorphic quotient by the split center. -/
structure Cusp (π : Global C n) : Prop where
  unitary : π.Unitary
  irred : π.Irred
  spectral : ∃ (t : ℝ) (T : π →ₗᵢ[ℂ] Lp ℂ 2 A.space),
    (∀ g v, T (((A.norm g : ℂ) ^ (Complex.I * t)) • π.ρ g v)
      =ᵐ[A.space] fun x => T v (g⁻¹ • x)) ∧
    (∀ v, A.Cuspidal (T v))

/-- Local component, via embedding. -/
structure Component (π : Global C n) (v : Place F) (σ : Local C n v) : Prop where
  unitary : σ.Unitary
  irred : σ.Irred

  embeds : ∃ T : σ →ₗᵢ[ℂ] π, ∀ g u, T (σ.ρ g u) = π.ρ (A.single v g) (T u)

def Fixed (v : Place F) (σ : Local C n v) (x : σ) : Prop :=
  ∀ k ∈ A.K v, σ.ρ k x = x

def Spherical (v : Place F) (σ : Local C n v) : Prop :=
  ∃ x : σ, x ≠ 0 ∧ A.Fixed v σ x

structure Hecke (v : FinPlace F) (σ : Local C n v.toPlace) (roots : Multiset ℂ) : Prop where
  spherical : A.Spherical v σ
  card : roots.card = n
  eigen (r : ℕ) : r ≤ n → ∀ x, A.Fixed v σ x →
    ∑ W : Satake.Cell n (C.K v.toPlace) r, σ.ρ W.rep x =
      ((Real.sqrt v.q : ℂ) ^ (r * (n - r)) * roots.esymm r) • x

def SatakeMatch (π : Global C n) (v : FinPlace F) (roots : Multiset ℂ) : Prop :=
  ∃ σ, A.Component π v σ ∧ A.Hecke v σ roots

def projectMatrix (C : Completions F) (v : Place F) : MGL n (Adeles C) →* MGL n (C.K v) :=
  Matrix.GeneralLinearGroup.map (_root_.RestrictedProduct.evalRingHom _ v)

abbrev rational : MGL n F →* G := Matrix.GeneralLinearGroup.map A.diag

def localNorm (v : Place F) {m : ℕ} (g : MGL m (C.K v)) : ℝ :=
  ‖g.val.det‖ ^ A.degree v

/-- Field facts on display so that construction of completion needn't be checked. -/

def Scalar (g : G) (a : ℝ) : Prop :=
  (∀ v : FinPlace F, projectMatrix C v g = 1) ∧
  (∀ (v : InfinitePlace F) i j,
    A.axis v ((projectMatrix C v g) i j) = if i = j then a else 0)

/-- These conditions determine the adèlic quotient and its constant terms.
They are part of the conclusion. -/
structure Sound : Prop where
  diagonal (x : F) (v : Place F) : A.diag x v = C.emb v x
  degree_pos (v : Place F) : 0 < A.degree v
  uniformizer (v : FinPlace F) : ∃ ϖ : (C.K v), 0 < ‖ϖ‖ ∧ ‖ϖ‖ < 1 ∧
    ‖ϖ‖ ^ A.degree v = (v.q : ℝ)⁻¹ ∧ ∀ y : (C.K v), ‖y‖ < 1 → ‖y‖ ≤ ‖ϖ‖
  axis (v : InfinitePlace F) : Isometry (A.axis v)
  range (v : InfinitePlace F) :
    (A.degree v = 1 ∧ Set.range (A.axis v) = Set.range Complex.ofReal) ∨
    (A.degree v = 2 ∧ Function.Surjective (A.axis v))

  total (g : G) :
    (Function.mulSupport fun v => A.localNorm v (projectMatrix C v g)).Finite ∧
    A.norm g = ∏ᶠ v, A.localNorm v (projectMatrix C v g)
  single (v : Place F) (g : MGL n (C.K v)) :
    projectMatrix C v (A.single v g) = g ∧
    ∀ w, w ≠ v → projectMatrix C w (A.single v g) = 1
  integral (v : FinPlace F) (k : MGL n (C.K v)) :
    k ∈ A.K v ↔ (∀ i j, ‖k i j‖ ≤ 1) ∧ ∀ i j, ‖(k⁻¹) i j‖ ≤ 1
  lattice (v : FinPlace F) {r : ℕ} (W : Satake.Cell n (C.K v.toPlace) r) :
    Satake.colLattice W.rep = W.lattice
  archK (v : InfinitePlace F) (k : MGL n (C.K v)) :
    k ∈ A.K v ↔ ∀ x : Fin n → (C.K v),
      Real.sqrt (∑ i, ‖(x ᵥ* k.val) i‖ ^ 2) = Real.sqrt (∑ i, ‖x i‖ ^ 2)
  compact (v : Place F) : IsCompact (A.K v : Set (MGL n (C.K v)))

  borel : BorelSpace G
  haar : A.haar.IsHaarMeasure
  split (a : ℝ) : 0 < a → ∃ z, A.Scalar z a
  center (g : G) :
    g ∈ A.center ↔ ∃ γ z a, 0 < a ∧ A.Scalar z a ∧ g = A.rational γ * z
  closed : IsClosed (A.center : Set G)
  quotientBorel : BorelSpace A.Space
  invariant (g : G) : MeasurePreserving (g • ·) A.space A.space
  finite : IsFiniteMeasure A.space
  nonzero : A.space ≠ 0

  unip (l r : ℕ) (h : l + r = n) (g : G) :
    g ∈ A.unip l r h ↔ ∀ i j : Fin n, (l ≤ i.val ∨ j.val < l) →
      g.val i j = if i = j then 1 else 0
  prob (l r : ℕ) (h : l + r = n) : IsProbabilityMeasure (A.period l r h)
  -- invariant measure once passing to the quotient
  period (l r : ℕ) (h : l + r = n) (p : A.unip l r h → ENNReal) (hp : Measurable p)
      (inv : ∀ x : A.unip l r h, x.val ∈ A.rational.range → ∀ y, p (x * y) = p y)
      (u : A.unip l r h) :
    ∫⁻ y, p (y * u) ∂A.period l r h = ∫⁻ y, p y ∂A.period l r h
  regular (w : Lp ℂ 2 A.space) (f : A.Space → ℂ) (hf : Measurable f)
      (e : w =ᵐ[A.space] f) :
    (A.Cuspidal f ↔ A.Cuspidal w) ∧
    ∀ l r (h : l + r = n), ∀ᵐ g ∂A.haar,
      Integrable (fun u : A.unip l r h => f (A.project (u.val * g))) (A.period l r h)

end Atlas

end OAI.NumberTheory.Langlands.Challenges

namespace OAI.NumberTheory.Langlands.Challenges

open Filter _root_.MeasureTheory _root_.NumberField
open scoped Matrix InnerProductSpace

variable {F : Type} [Field F] [NumberField F] {C : Completions F} {n : ℕ}

namespace Atlas

variable (A : Atlas C n)

variable {I : Type} [Fintype I] [LinearOrder I]
variable (v : Place F) (s : Blocks n I)

def delta (g : ∀ i, MGL (s.size i) (C.K v)) : ℝ :=
  ∏ i, ∏ j with i < j,
    A.localNorm v (g i) ^ s.size j / A.localNorm v (g j) ^ s.size i

/-- Inducing from lower standard parabolic. -/
structure Parabolic (coord : ∀ i, Fin (s.size i) → Fin n) (P : Subgroup (MGL n (C.K v)))
    (spec : IndSpec (MGL n (C.K v)) P (∀ i, MGL (s.size i) (C.K v))) : Prop where
  mem (g) : g ∈ P ↔ ∀ i j, i < j → ∀ x y, g.val (coord i x) (coord j y) = 0
  compact : spec.K = A.K v
  emb : spec.emb = P.subtype
  proj (p : P) (i x y) : (spec.proj p i).val x y = p.val.val (coord i x) (coord i y)
  half (p : P) : spec.half p = (Real.sqrt (A.delta v s (spec.proj p)))⁻¹
  mean : ∃ μ : Measure spec.K, μ.IsHaarMeasure ∧ IsProbabilityMeasure μ ∧
    ∀ f, spec.kMean f = ∫ k, f k.val ∂μ


def IsExternal (σ : ∀ i, Local C (s.size i) v)
    (τ : HilbRep (∀ i, MGL (s.size i) (C.K v))) : Prop :=
  τ.Unitary ∧
  ∃ pure : (∀ i, σ i) → τ,
    Dense (Submodule.span ℂ (Set.range pure) : Set τ) ∧
    (∀ x y, ⟪pure x, pure y⟫_ℂ = ∏ i, ⟪x i, y i⟫_ℂ) ∧
    (∀ g x, τ.ρ g (pure x) = pure fun i => (σ i).ρ (g i) (x i))

def Induced (σ : ∀ i, Local C (s.size i) v) (π : Local C n v) : Prop :=
  ∃ (coord : ∀ i, Fin (s.size i) → Fin n), ∃ P spec,
    (∀ i j, (coord i j).val = s.offset i + j.val) ∧ A.Parabolic v s coord P spec ∧
    ∃ τ, IsExternal v s σ τ ∧ ∃ j, spec.CompactModel τ π j

variable (w : InfinitePlace F)

/-- Coefficient for inducing block. Square root in plane case automatically gives zero
on the other component. -/
def bare : (b : ArchBlock) → MGL b.dim (C.K w) → ℂ
  | .real e _, g => (A.axis w g.val.det / ‖g.val.det‖) ^ e.val
  | .complex m _, g => (A.axis w g.val.det / ‖g.val.det‖) ^ m
  | .plane k _, g =>
    let entry : Fin 2 → Fin 2 → ℂ := fun i j => A.axis w (g.val i j)
    ((2 * (Real.sqrt (A.axis w g.val.det).re : ℂ)) /
      (entry 0 0 + entry 1 1 + Complex.I * (entry 1 0 - entry 0 1))) ^ (k.val + 1)

structure Block (b : ArchBlock) (σ : Local C b.dim (Place.infinite w)) : Prop where
  unitary : σ.Unitary
  irred : σ.Irred

  coefficient : (fun g => (A.localNorm w g : ℂ) ^ b.exponent * A.bare w b g) ∈ σ.diagonal

/-- The archimedean component is the indicated normalized parabolic induction. -/
def AtInfinity (π : Global C n) (v : InfinitePlace F) (s : Carta.Shape n) : Prop :=
  (∀ i, (s.b i).degree = A.degree v ∧ (s.b i).Unitary) ∧
  ∃ σ, A.Component π v σ ∧ ∃ τ : ∀ i, Local C (s.b i).dim (Place.infinite v),
    (∀ i, A.Block v (s.b i) (τ i)) ∧ A.Induced v ⟨_, s.shape⟩ τ σ

end Atlas

/-- One representative per isomorphism class of unitary cuspidal representations. -/
structure Cusps (A : Atlas C n) where
  P : Type
  rep : P → Global C n
  cusp (π) : A.Cusp (rep π)
  exhaust (σ) : A.Cusp σ → ∃ π, σ.IsIso (rep π)
  unique (π τ) : (rep π).IsIso (rep τ) → π = τ
  loc (π : P) (v : FinPlace F) : Local C n v.toPlace
  component (π) (v : FinPlace F) : A.Component (rep π) v (loc π v)
  shape (π : P) (v : InfinitePlace F) : Carta.Shape n
  infinity (π v) : A.AtInfinity (rep π) v (shape π v)
  cofinite (π) : ∀ᶠ v in cofinite, ∃ α, A.SatakeMatch (rep π) v α

namespace GaloisTheory

section
variable [Closures] {p : ℕ} [Fact p.Prime] {A : Atlas C n}

namespace Sound

attribute [local instance] scalars tower

variable {v : FinPlace F} {s : Site v} (b : Beaker p) (c : Lift p s) (X : GaloisRep p s.K)

def lattice (j : ℤ) :=
  LinearMap.range (LinearMap.mul ℚ_[p] b.B (b.t ^ j) ∘ₗ b.plus.val.toLinearMap)

/-- The filtered piece on the τ-component of the de Rham periods. -/
def step (τ : s.K →+* Coeff p) (j : ℤ) : Submodule (Coeff p) (T X b.B) :=
  DdR b c X ⊓ LinearMap.range (tensor X X LinearMap.id (lattice b j).subtype) ⊓
  ⨅ a : s.K, LinearMap.ker (times X (b.const (c.bar (algebraMap s.K _ a))) -
    τ a • LinearMap.id)

end Sound

/-- The exponents of the restriction to ℂˣ after twisting by |det|^(-w/2) are integral. -/
def AlgebraicCusp (B : Cusps A) (π : B.P) (w : ℤ) : Prop :=
  ∀ v, ∀ a ∈ (((B.shape π v).labels.map (·.twist (-(w : ℂ)/2))).bind ArchBlock.weights),
    ∃ z : ℤ, a.2 + (a.1 : ℂ)/2 = z

def SamePair {k W : Type} [Field k] [Group W] (D E : Pair k W) : Prop :=
  ∃ f : D.r.ρ.Equiv E.r.ρ, ∀ x, f (D.N x) = E.N (f x)

variable (w : World p F) (ι : Coeff p ≃+* ℂ)
  (φ : ∀ v, (w.s v).W) (B : Cusps A)

def IrreducibleGeometric (n : ℕ) (X : GaloisRep p F) : Prop :=
  X.Simple ∧ w.Geometric X ∧ X.dim = n

/-- Satake parameters for the unitary normalization, using geometric Frobenius. -/
def AtPrime (X : GaloisRep p F) (π : B.P) (a : ℤ) (v : FinPlace F) : Prop :=
  let g := (w.s v).gal ((w.s v).send (φ v))⁻¹
  A.SatakeMatch (B.rep π) v
    (((X.ρ g).charpoly.roots).map fun z => (v.q : ℂ)^(-(a : ℂ)/2) * ι z)

def Match (X : GaloisRep p F) (π : B.P) (a : ℤ) : Prop :=
  ∀ᶠ v in cofinite, AtPrime w ι φ B X π a v

/-- Unramifiedness of the Weil–Deligne pair and its normalized geometric
Frobenius roots, including places over the coefficient prime. -/
def FiniteMatch (X : GaloisRep p F) (π : B.P) (a : ℤ) (v : FinPlace F) : Prop :=
  let d := w.D X v
  let unram := d.N = 0 ∧ ∀ g, (w.s v).deg g = 0 → d.r.ρ g = 1
  (A.Spherical v (B.loc π v) ↔ unram) ∧
    (unram → A.SatakeMatch (B.rep π) v
      (((d.r.ρ (w.s v).frob⁻¹).charpoly.roots).map fun z => (v.q : ℂ)^(-(a : ℂ)/2) * ι z))

/-- Hodge–Tate labels read from the filtered de Rham periods at the embedding η. -/
def HodgeTate (b : Beaker p) (X : GaloisRep p F) (η : F →+* Coeff p) (h : Multiset ℤ) : Prop :=
  ∃ v : FinPlace F, v.p.val = p ∧ ∃ (τ : (w.s v).K →+* Coeff p) (c : Sound.Lift p (w.s v)),
    Isometry τ ∧ τ.comp (w.s v).inc = η ∧
    ∀ j : ℤ, Module.finrank (Coeff p) (Sound.step b c (w.loc X v) τ j) =
      (h.filter (· ≤ -j)).card

open Classical in
/-- Both orientations of the angular weights at infinity. -/
def Angles (b : Beaker p) (X : GaloisRep p F) (π : B.P) (a : ℤ) (v : InfinitePlace F) : Prop :=
  ∀ e : C.K v →+* ℂ, Isometry e →
    ∃ h, HodgeTate w b X (ι.symm.toRingHom.comp (e.comp (C.emb v))) h ∧
      let t := ((B.shape π v).labels.map (·.twist (-(a : ℂ)/2))).bind ArchBlock.weights
      (if e = A.axis v then t else t.map fun z => (-z.1, z.2)) =
        h.map fun i => (a + 2*i, -(a : ℂ)/2)

/-- Real blocks contribute their signs to the trace at j, and plane blocks contribute zero. -/
def Signs (X : GaloisRep p F) (π : B.P) (a : ℤ) (v : InfinitePlace F) : Prop :=
  ∃ (i : Closure F →+* ℂ) (g : Galois F),
    (∀ x, i (algebraMap F _ x) = A.axis v (C.emb v x)) ∧
    (∀ x, i (g x) = star (i x)) ∧
    ι (LinearMap.trace (Coeff p) X (X.ρ g)) = Complex.I ^ a *
      ((B.shape π v).labels.map (ArchBlock.rec (motive := fun _ => ℂ)
        (fun e _ => (-1 : ℂ)^e.val) (fun _ _ => 0) (fun _ _ => 1))).sum

structure Correspondence (b : Beaker p) : Prop where
  forward (X) : IrreducibleGeometric w n X → ∃! t : B.P × ℤ, Match w ι φ B X t.1 t.2
  backward (π a) : AlgebraicCusp B π a →
    ∃ X, IrreducibleGeometric w n X ∧ Match w ι φ B X π a
  unique (X Y π a) : IrreducibleGeometric w n X → IrreducibleGeometric w n Y →
    Match w ι φ B X π a → Match w ι φ B Y π a → X.Iso Y
  algebraic (X π a) : IrreducibleGeometric w n X → Match w ι φ B X π a → AlgebraicCusp B π a
  good (X π a) : IrreducibleGeometric w n X → Match w ι φ B X π a →
    ∀ v : FinPlace F, v.p.val ≠ p → w.Unramified X v → AtPrime w ι φ B X π a v
  finite (X π a) : IrreducibleGeometric w n X → Match w ι φ B X π a →
    ∀ v, FiniteMatch w ι B X π a v
  angles (X π a) : IrreducibleGeometric w n X → Match w ι φ B X π a →
    ∀ v, Angles w ι B b X π a v
  signs (X π a) : IrreducibleGeometric w n X → Match w ι φ B X π a →
    ∀ v : InfinitePlace F, v.IsReal → Signs ι B X π a v
  localCompatibility (X Y π τ a) : IrreducibleGeometric w n X → IrreducibleGeometric w n Y →
    Match w ι φ B X π a → Match w ι φ B Y τ a →
    ∀ v, (B.loc π v).IsIso (B.loc τ v) ↔ SamePair (w.D X v) (w.D Y v)

end

end GaloisTheory

end OAI.NumberTheory.Langlands.Challenges
