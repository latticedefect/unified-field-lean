import Mathlib
import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Abelian.StatementsAbelianEuler

/-!
# OpenAI's strong Birch and Swinnerton-Dyer conjecture for every abelian variety over every number field, as a named statement

Tom, 2027-01-01: "keep mining". OpenAI's `lean/ComparatorChallenges/NumberFieldBSD.lean` (`openai/math` at `a2bbc6fd79ca`), solution
module `OAI.AlgebraicGeometry.AbelianVariety.BirchSwinnertonDyer`, permitted axioms `propext`, `Classical.choice`, `Quot.sound`.

**Shared with the tree.** Lines 1–156 of their file (`Points`, `IsAV`, `Model`, `Hom`, `bc`, `Galois`, `FinitePrime`, `EulerProduct`,
`q`, `Prolong`, `IsFactor`, `tate`, `onTate`, `IsLinear`) are, word for word, the tree's
`OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Abelian` (`Ports/OpenaiErh/.../BSDSpec/Abelian/StatementsAbelianEuler.lean`), which
`Dec27/GLnPolarized` and `Dec28/WeilDischarge` already use; they are imported, not copied, so the statement is about the tree's abelian
varieties. Lines 157–636 (`TateDual`, `IsEulerProduct`, completions, Tate–Shafarevich, Néron models, heights, periods, Tamagawa numbers,
`Arithmetic`, `IsHasseWeilLFunction`) are copied word for word, in their namespaces; their theorem `birchSwinnertonDyer`
is `RH.NumberFieldBSD.NumberFieldBSDStatement`, its binders under a `∀`.

It says: for every abelian variety `A` over every number field `K`, `A(K)` is finitely generated, every Tate–Shafarevich group is finite,
arithmetic data exist, the Hasse–Weil `L`-function exists, and there is one `c > 0` equal to every choice of the BSD quotient `X.B` with
`ord_{s=1} L = rank A(K)` and `L^{(r)}(1)/r! = c`.

Nothing of their solution is compiled here; the statement is a hypothesis wherever it is used.
-/

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Abelian

set_option autoImplicit false

attribute [-instance] CategoryTheory.catToReflQuiver

variable {K : Type} [Field K]

variable {A : Points K} {ℓ : Nat.Primes}

/-- Model of H¹(A) = Hom_{ℤℓ}(Tℓ(A), ℂ), with its Galois action. -/
structure TateDual (A : Points K) (ℓ : Nat.Primes) [Algebra ℚ_[ℓ] ℂ] where
  V : Type
  [add : AddCommGroup V]
  [moduleC : Module ℂ V]
  [fin : FiniteDimensional ℂ V]
  ρ : Representation ℂ (Galois K) V
  pair : V →ₗ[ℂ] (tate A ℓ →+ ℂ)
  linear (v : V) : IsLinear (pair v)
  perfect (f) : IsLinear f → ∃! v, pair v = f
  galois (σ v x) : pair (ρ σ v) x = pair v (onTate (A.act σ⁻¹) x)

attribute [instance] TateDual.add TateDual.moduleC TateDual.fin

variable [NumberField K]

def IsEulerProduct (A : Points K) (D : EulerProduct K) : Prop :=
  ∀ (v : FinitePrime K) (ℓ : Nat.Primes) [Algebra ℚ_[ℓ] ℂ],
    ¬ ℓ.val ∣ q v → ∀ H : TateDual A ℓ, IsFactor v H.ρ (D v)

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Abelian

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Abelian

attribute [-instance] CategoryTheory.catToReflQuiver

open NumberField

variable {K : Type} [Field K]

/-! ## Completions -/

section
variable [NumberField K]

/-- A completion at a finite place v. Norm extending the p-adic norm. -/
structure FiniteLocal (v : FinitePrime K) where
  F : Type
  [field : NontriviallyNormedField F]
  [ultra : IsUltrametricDist F]
  [alg : Algebra K F]
  p : Nat.Primes
  [padicAlg : NormedAlgebra ℚ_[p] F]
  [finite : FiniteDimensional ℚ_[p] F]
  dense : DenseRange (algebraMap K F)
  place (x : K) : ‖algebraMap K F x‖ ≤ 1 ↔ v.valuation K x ≤ 1

attribute [instance] FiniteLocal.field FiniteLocal.ultra FiniteLocal.alg FiniteLocal.padicAlg FiniteLocal.finite

/-- Completion (isomorphic to ℝ or ℂ) at an infinite place. -/
structure InfiniteLocal (v : InfinitePlace K) where
  F : Type
  [rc : RCLike F]
  [alg : Algebra K F]
  dense : DenseRange (algebraMap K F)
  place (x : K) : ‖algebraMap K F x‖ = v x

structure Completions (K : Type) [Field K] [NumberField K] where
  finite : ∀ v : FinitePrime K, FiniteLocal v
  infinite : ∀ v : InfinitePlace K, InfiniteLocal v

end

/-- Swap between finite and infinite places without duplication. -/
structure Local (K : Type) [Field K] where
  F : Type
  [field : NontriviallyNormedField F]
  [alg : Algebra K F]
  degree : ℕ

attribute [instance] Local.field Local.alg

section
variable [NumberField K]

abbrev PlaceIndex (K : Type) [Field K] [NumberField K] := FinitePrime K ⊕ InfinitePlace K

def FiniteLocal.degree {v : FinitePrime K} (M : FiniteLocal v) : ℕ :=
  Module.finrank ℚ_[M.p] M.F

def Completions.atPlace (C : Completions K) : PlaceIndex K → Local K
  | .inl v => ⟨(C.finite v).F, (C.finite v).degree⟩
  | .inr v =>
    letI := (C.infinite v).rc
    letI := (C.infinite v).alg
    ⟨(C.infinite v).F, Module.finrank ℝ (C.infinite v).F⟩

end

/-! ## Tate–Shafarevich -/

abbrev Points.over (A : Points K) (L : Type) [Field L] [Algebra K L] :=
  A.bc (algebraMap K L)

def Split (A : Points K) (z : Galois K → A.geom)
    (L : Type) [Field L] [Algebra K L] : Prop :=
  ∀ (i : AlgebraicClosure K →+* AlgebraicClosure L)
    (h : i.comp (algebraMap _ _) = (algebraMap L _).comp (algebraMap K L)),
    ∃ y : (A.over L).geom, ∀ (σ : Galois K) (τ : Galois L),
      (∀ a, i (σ a) = τ (i a)) → A.map i h (z σ) = (A.over L).act τ y - y

section
variable [NumberField K] (A : Points K) (C : Completions K)

structure LocallySplit (z : Galois K → A.geom) : Prop where
  continuous : IsLocallyConstant z
  cocycle (σ τ : Galois K) : z (σ * τ) = z σ + A.act σ (z τ)
  split (v : PlaceIndex K) : Split A z (C.atPlace v).F

/-- Locally split continuous cocycles modulo coboundaries. -/
def Sha : Type :=
  Quot (fun z z' : {z // LocallySplit A C z} =>
    ∃ x : A.geom, ∀ σ, z.val σ - z'.val σ = A.act σ x - x)

end

/-! ## Height pairing -/

/-- Torus, additive notation. We will use powers indexed by sets of one
or two elements. -/
@[instance_reducible]
def torus (K : Type) [Field K] (ι : Type) : Points K where
  pt {S} _ _ := ι → Additive Sˣ
  group _ := inferInstance
  map i _ :=
    { toFun := fun x j => (Units.map i.toMonoidHom).toAdditive (x j)
      map_zero' := by ext1; exact map_zero (Units.map i.toMonoidHom).toAdditive
      map_add' := by
        intro x y; ext1 j
        exact map_add (Units.map i.toMonoidHom).toAdditive (x j) (y j) }

/-- A commutative group scheme extension (fpqc exact). -/
structure Extension (A : Points K) (ι : Type) where
  G : Points K
  model : Nonempty G.Model
  i : (torus K ι).Hom G
  p : G.Hom A
  injective {S : Type} [CommRing S] (f : K →+* S) : Function.Injective (i.app f)
  exact {S : Type} [CommRing S] (f : K →+* S) (x : G.pt f) :
    p.app f x = 0 ↔ ∃ u, i.app f u = x
  surjective {S : Type} [CommRing S] (f : K →+* S) (x : A.pt f) :
    ∃ (T : Type) (_ : CommRing T) (j : S →+* T), j.FaithfullyFlat ∧
      ∃ y, p.app (j.comp f) y = A.map j rfl x

namespace Extension

variable {A : Points K}

/-- E pushes forward to F along the character with exponents m. -/
def Push {ι : Type} [Fintype ι] (E : Extension A ι)
    (m : ι → ℤ) (F : Extension A Unit) : Prop :=
  ∃ u : E.G.Hom F.G,
    (∀ {S : Type} [CommRing S] (f : K →+* S) x,
      F.p.app f (u.app f x) = E.p.app f x) ∧
    ∀ {S : Type} [CommRing S] (f : K →+* S) (x : ι → Additive Sˣ),
      u.app f (E.i.app f x) = F.i.app f (fun _ => ∑ j, m j • x j)

/-- Same extension class; a map over both endpoints is
automatically an isomorphism. -/
def Same (E F : Extension A Unit) : Prop := Push E (fun _ => 1) F

/-- Baer sum: from some double extension, projecting gives E,F
and multiplying gives H. -/
def Plus (E F H : Extension A Unit) : Prop :=
  ∃ B : Extension A (Fin 2),
    Push B ![1,0] E ∧ Push B ![0,1] F ∧ Push B ![1,1] H

end Extension

/-- The rational points of the dual, presented by their standard
Barsotti–Weil characterization. -/
structure Dual (A : Points K) where
  D : Type
  [add : AddCommGroup D]
  ext : D → Extension A Unit
  classifies (E) : ∃! y, Extension.Same E (ext y)
  plus (y z) : (ext y).Plus (ext z) (ext (y+z))

attribute [instance] Dual.add

variable {A : Points K}

abbrev Points.rational (A : Points K) := A.pts K

/-- Local log norm on an extension by Gₘ. Continuity is tested on
families coming from affine probes (in particular on affine charts). -/
structure LocalLog (E : Extension A Unit) (L : Local K) where
  log : E.G.pts L.F →+ ℝ
  norm (u : L.Fˣ) : log (E.i.app _ (fun _ => .ofMul u)) = Real.log ‖(u : L.F)‖
  continuous {S : Type} [CommRing S] (f : K →+* S) (x : E.G.pt f)
      {Z : Type} [TopologicalSpace Z] (j : Z → S →+* L.F)
      (h : ∀ z, (j z).comp f = algebraMap K L.F) :
    (∀ a, Continuous fun z => j z a) →
      Continuous (fun z => log (E.G.map (j z) (h z) x))

def LocalLog.term {E : Extension A Unit} {L : Local K} (l : LocalLog E L)
    (z : E.G.rational) : ℝ :=
  L.degree * l.log (E.G.map (algebraMap K L.F) rfl z)

section
variable [NumberField K]

/-- The Poincaré height pairing (no division by field degree).
Value on (x, y): lift x to the extension given by y, take the
negative sum of the weighted local log norms. -/
def IsHeight (C : Completions K) (D : Dual A) (H : A.rational → D.D → ℝ) : Prop :=
  ∀ (y : D.D) (l : ∀ v, LocalLog (D.ext y) (C.atPlace v))
    (z : (D.ext y).G.rational),
    H ((D.ext y).p.app _ z) y = - ∑ᶠ v, (l v).term z

end

/-! ## Néron models -/

variable {R S : Type} [CommRing R] [CommRing S]

section
open CategoryTheory AlgebraicGeometry

/-- Néron model of A over R (which we use for the ring of integers of
a local field). The last condition is the mapping property: restriction
of morphisms from a smooth scheme to the generic fibre gives a bijection. -/
structure Neron (R : Type) [CommRing R] [Algebra R K] (A : Points K) where
  G : Points R
  model : G.Model
  smooth : Smooth model.obj.hom
  separated : IsSeparated model.obj.hom
  qc : QuasiCompact model.obj.hom
  generic : (G.bc (algebraMap R K)).Hom A
  iso {S : Type} [CommRing S] (f : K →+* S) : Function.Bijective (generic.app f)
  mapping (X : Over (Spec (.of R))) : Smooth X.hom →
    Function.Bijective (fun u : X ⟶ model.obj =>
      (Over.pullback (Spec.map (CommRingCat.ofHom (algebraMap R K)))).map u)

end

abbrev Neron.special [Algebra R K] [IsLocalRing R] (N : Neron R A) :=
  N.G.bc (IsLocalRing.residue R)

namespace Points.Model

variable (m : A.Model)

attribute [local instance 2000] ValuationRing.isLocalRing EuclideanDomain.toNontrivial in
def support (x : A.geom) : m.obj.left :=
  (m.equiv _ x).left (IsLocalRing.closedPoint _)

/-- Membership in the neutral component. Use connected component of 0
over the ground field (equivalently geometric: the neutral component
is geometrically connected). -/
def Neutral (x : A.geom) : Prop :=
  m.support x ∈ connectedComponent (m.support 0)

/-- Rational points of the component group: Galois-fixed elements
of the geometric component group. -/
def ComponentPoints : Type :=
  Quot (fun x y : {x : A.geom // ∀ σ, m.Neutral (A.act σ x - x)} =>
    m.Neutral (x.val - y.val))

end Points.Model

section
variable (F : Type) [NontriviallyNormedField F] [IsUltrametricDist F]

def integers : ValuationSubring F where
  carrier := {x | ‖x‖ ≤ 1}
  zero_mem' := norm_zero.trans_le zero_le_one
  one_mem' := norm_one.le
  mul_mem' hx hy := (norm_mul _ _).trans_le (_root_.le_trans (_root_.mul_le_of_le_one_left (norm_nonneg _) hx) hy)
  neg_mem' hx := (norm_neg _).trans_le hx
  add_mem' hx hy := (IsUltrametricDist.norm_add_le_max _ _).trans (max_le hx hy)
  mem_or_inv_mem' x := by
    change ‖x‖ ≤ 1 ∨ ‖x⁻¹‖ ≤ 1
    exact (le_total ‖x‖ 1).imp id fun h =>
      (norm_inv x).trans_le (inv_le_one_of_one_le₀ h)

end

/-! ## Period -/

variable {d : ℕ}

namespace Points

set_option backward.isDefEq.respectTransparency false in
/-- Coefficient change on dual numbers, sending ε to a·ε. -/
def jetMap (f : R →+* S) (a : S) : DualNumber R →+* DualNumber S where
  toFun x := ⟨f x.fst, a * f x.snd⟩
  map_zero' := by ext <;> simp
  map_one' := by ext <;> simp
  map_add' _ _ := by ext <;> simp [mul_add]
  map_mul' _ _ := by ext <;> simp; ring

abbrev Jet (G : Points R) := G.pts (DualNumber R)

def Tangent (G : Points R) (x : G.Jet) : Prop :=
  G.map (g := RingHom.id R) (TrivSqZeroExt.fstHom R R R).toRingHom rfl x = 0

def extend (G : Points R) (f : R →+* S) (a : S) : G.Jet →+ (G.bc f).Jet :=
  G.map (jetMap f a) (by
    ext
    · rfl
    · change a * f 0 = 0
      simp)

/-- Linear combination in the Lie algebra, with coefficients in S. -/
def lincomb (G : Points R) (b : Fin d → G.Jet) (f : R →+* S) (v : Fin d → S) :
    (G.bc f).Jet :=
  ∑ i, G.extend f (v i) (b i)

structure LieBasis (G : Points R) (d : ℕ) where
  b : Fin d → G.Jet
  tangent (i) : G.Tangent (b i)
  coords (x) : G.Tangent x → ∃! v, G.lincomb b (.id R) v = x

end Points

open Points

/-- Finite-place data: Néron model, scheme presentation of its special
fibre, and a basis of the Néron Lie lattice. Rows of M are this
basis expressed in the chosen global basis. -/
structure FinData (b : A.LieBasis d)
    (F : Type) [Field F] [Algebra K F]
    (R : Type) [CommRing R] [IsLocalRing R] [Algebra R F] where
  N : Neron R (A.over F)
  special : N.special.Model
  basis : N.G.LieBasis d
  M : Matrix (Fin d) (Fin d) F
  eqn (i) :
    A.lincomb b.b (algebraMap K F) (M i) =
      N.generic.app _ (N.G.extend (algebraMap R F) 1 (basis.b i))

open Filter

section
variable (F : Type) [RCLike F]

attribute [local instance 2000] instPolynormableSpace in
attribute [-instance] NormedDivisionRing.toDivisionRing in
/-- A real curve in G(F) having first jet x at zero.
Witnessed near zero by a curve on an affine F-scheme:
the F-valued coordinate functions have the prescribed first jets. -/
def Velocity (G : Points F) (c : ℝ → G.rational) (x : G.Jet) : Prop :=
  ∃ (S : Type) (_ : CommRing S) (_ : Algebra F S) (y : G.pts S)
    (a : ℝ → S →ₐ[F] F) (j : S →ₐ[F] DualNumber F),
    (∀ s, a 0 s = (j s).fst ∧ HasDerivAt (fun t => a t s) (j s).snd 0) ∧
    (∀ᶠ t in nhds 0, G.map (a t).toRingHom (a t).comp_algebraMap y = c t) ∧
    G.map j.toRingHom j.comp_algebraMap y = x

/-- Archimedean data. The exponential, in coordinates using
the chosen global Lie basis: an additive map whose velocity on
each line through zero is as prescribed.
`P` is a basis over ℝ, also an integral basis of the period lattice. -/
structure InfData (b : A.LieBasis d) [Algebra K F] where
  exp : (Fin d → F) →+ (A.over F).rational
  velocity (v) : Velocity F (A.over F) (fun t => exp (t • v))
    (A.lincomb b.b (algebraMap K F) v)
  n : ℕ
  P : Module.Basis (Fin n) ℝ (Fin d → F)
  lattice (x) : exp x = 0 ↔ x ∈ Submodule.span ℤ (Set.range P)

/-- Volume factor using the real trace form.
Equivalently Lebesgue in each real coordinate and twice Lebesgue
in each complex coordinate: the form has matrix [1] in a real
coordinate and diag(2,-2) in a complex one. We use the volume of
the period parallelepiped (thus measure of the exponential image)
and multiply by the index to measure the whole group. -/
def archFactor [Algebra K F] {b : A.LieBasis d} (D : InfData F b) : ℝ :=
  let gram := Matrix.of fun i j => Algebra.trace ℝ F (∑ k, D.P i k * D.P j k)
  Real.sqrt |gram.det| * D.exp.range.index

end

variable [NumberField K]

/-- Local choices at all places. -/
structure LocalData (C : Completions K) (b : A.LieBasis d) where
  finite (v : FinitePrime K) :
    FinData b (C.finite v).F (integers (C.finite v).F)
  infinite (v : InfinitePlace K) :
    letI := (C.infinite v).rc
    letI := (C.infinite v).alg
    InfData (C.infinite v).F b

namespace LocalData

variable {C : Completions K} {b : A.LieBasis d} (Y : LocalData C b)

def tamagawa (v : FinitePrime K) : ℕ :=
  Nat.card (Y.finite v).special.ComponentPoints

def finiteFactor (v : FinitePrime K) : ℝ :=
  ‖(Y.finite v).M.det‖ ^ (C.finite v).degree

def infiniteFactor (v : InfinitePlace K) : ℝ :=
  letI := (C.infinite v).rc
  letI := (C.infinite v).alg
  archFactor _ (Y.infinite v)

/-- Period with respect to the top form normalized by b. -/
def period : ℝ :=
  (Real.sqrt |(NumberField.discr K : ℝ)| ^ d)⁻¹ *
    (∏ᶠ v, Y.infiniteFactor v) *
    (∏ᶠ v, Y.finiteFactor v)

end LocalData

/-! ## Arithmetic constant -/

def Points.rank (A : Points K) : ℕ := Module.finrank ℤ A.rational

def torsionOrder (M : Type) [AddCommGroup M] : ℕ :=
  Nat.card (Submodule.torsion ℤ M)

section
attribute [local instance high] Submodule.Quotient.module Submodule.Quotient.instSMul

def BasisModTorsion {r : ℕ} {M : Type} [AddCommGroup M] (P : Fin r → M) : Prop :=
  ∃ b : Module.Basis (Fin r) ℤ (M ⧸ Submodule.torsion ℤ M),
    ∀ i, b i = (Submodule.torsion ℤ M).mkQ (P i)

end

structure HeightData (C : Completions K) (dual : Dual A) where
  P : Fin A.rank → A.rational
  Q : Fin A.rank → dual.D
  height : A.rational → dual.D → ℝ
  P_basis : BasisModTorsion P
  Q_basis : BasisModTorsion Q
  height_eq : IsHeight C dual height

def HeightData.regulator {C : Completions K} {dual : Dual A} (Z : HeightData C dual) : ℝ :=
  |(Matrix.of fun i j => Z.height (Z.P i) (Z.Q j)).det|

structure Arithmetic (A : Points K) where
  C : Completions K
  d : ℕ
  b : A.LieBasis d
  Y : LocalData C b
  dual : Dual A
  Z : HeightData C dual

/-- BSD arithmetic constant. -/
def Arithmetic.B (X : Arithmetic A) : ℝ :=
  X.Y.period * X.Z.regulator * Nat.card (Sha A X.C) /
    ((torsionOrder A.rational : ℝ) * torsionOrder X.dual.D) *
    ∏ᶠ v, (X.Y.tamagawa v : ℝ)

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Abelian

end

noncomputable section

namespace OAI.AlgebraicGeometry.AbelianVariety

open OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Abelian

variable {K : Type} [Field K] [NumberField K]

/-- The Euler product converges to L on the half-plane of absolute convergence,
and L is analytic on the open half-plane Re s > 1 and at s = 1. -/
def IsHasseWeilLFunction (A : Points K) (L : ℂ → ℂ) : Prop :=
  AnalyticOnNhd ℂ L {s | 1 < s.re ∨ s = 1} ∧
    ∃ D, IsEulerProduct A D ∧ ∀ s : ℂ, 3/2 < s.re →
      HasProd (fun v => D.factor v s) (L s)



end OAI.AlgebraicGeometry.AbelianVariety

end


namespace RH.NumberFieldBSD

open OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Abelian OAI.AlgebraicGeometry.AbelianVariety

/-- **OpenAI's strong BSD for an abelian variety over a number field** (`OAI.AlgebraicGeometry.AbelianVariety.birchSwinnertonDyer`),
word for word, its binders under a `∀`. "All choices of arithmetic data give the same positive leading coefficient." -/
def NumberFieldBSDStatement : Prop := ∀ (K : Type) [Field K] [NumberField K] (A : Points K) (_hA : A.IsAV),
    Module.Finite ℤ A.rational ∧ (∀ C, Finite (Sha A C)) ∧
    Nonempty (Arithmetic A) ∧ (∃ L, IsHasseWeilLFunction A L) ∧
    ∃ c : ℝ, 0 < c ∧ (∀ X : Arithmetic A, X.B = c) ∧
      ∀ L, IsHasseWeilLFunction A L →
        analyticOrderAt L 1 = A.rank ∧ iteratedDeriv A.rank L 1 / A.rank.factorial = (c : ℂ)

end RH.NumberFieldBSD
