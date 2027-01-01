import Vendor.Whole.Jan01.OpenAIGalois.GRDefs

/-! # The global Langlands group and the grand Riemann hypothesis: the definitions they add

Copied by hand, word for word, from OpenAI's comparator challenges `ComparatorChallenges/GlobalLanglandsGroup.lean` and
`ComparatorChallenges/GrandRiemannHypothesis.lean` (repository `openai/math`, commit `a2bbc6fd79ca`, release of
31 December 2026; solution modules `OAI.NumberTheory.Langlands.Challenges.GlobalLanglandsGroup` and
`…GrandRiemannHypothesis`; permitted axioms `propext`, `Quot.sound`, `Classical.choice`). Namespaces and docstrings are
theirs.

**Built on the other ports.** The core the two files share (`FinPlace`, `FinPlace.q`, `Place` and its coercions,
`FinPlace.toPlace`, `MGL`, `integers`, `resField`, `Satake`, `HilbRep` with `Intertwines` and `IsIso`, the measurable
structure on matrices, `Completions`, the adeles, `Global`, `Local`, `Atlas` with `Cuspidal`, `Cusp`, `Component`,
`Fixed`, `Spherical`, `Hecke`, `SatakeMatch`, `Atlas.Sound`) is imported from `OpenAIGalois.GRDefs` (through
`OpenAIGalois.WMDefs` and `OpenAIBlochKato.Defs`). Checked by `diff`: every line of `GlobalLanglandsGroup.lean` from 14
to 300 (the end of `Atlas`) occurs in `GRDefs.lean` in the same order, except `FinPlace` and `FinPlace.q`, which are in
`OpenAIBlochKato/Defs.lean` word for word; `GaloisReciprocity.lean` only inserts further declarations among them
(`HilbRep.diagonal`, `ArchBlock`, `Carta`, `Blocks`, `IndSpec`, `FRep`, …). So no declaration of the shared core has a
different body in the two sources, and nothing is renamed.

Added here, none of which the other ports declare (their `Unramified`, `Geometric`, `Compatible`, `Correspondence` are in
the namespace `…Challenges.GaloisTheory`, distinct from these in `…Challenges`):
* from `GrandRiemannHypothesis.lean` (its lines 294–313): `IncompleteRH`, `Atlas.SatakeAway`;
* from `GlobalLanglandsGroup.lean` (its lines 302–379): `GLC`, `roots`, `Irreducible`, `Eligible`, `Unramified`, `Above`,
  `Inertia`, `Geometric`, `Regular`, `Z`, `Matches`, `Correspondence`, `Compatible`.

The header `module` / `public import Mathlib` / `@[expose] public noncomputable section` is written
`noncomputable section`, as in the other ports. The `variable` lines are those in force at this place in their files.
-/

noncomputable section

set_option autoImplicit false

open NumberField IsDedekindDomain IsLocalRing
open scoped Matrix

namespace OAI.NumberTheory.Langlands.Challenges

open Filter _root_.MeasureTheory Topology _root_.NumberField
open scoped Matrix InnerProductSpace _root_.RestrictedProduct

variable {F : Type} [Field F] [NumberField F] {C : Completions F} {n : ℕ}

/-- The incomplete L-function. The Euler product away
from S converges for Re > 1, extends meromorphically to ℂ, and all zeros in
Re > 0 are on Re = 1/2 (also poles in Re > 0 are simple, on Re = 1).

We spell out the meaning using the integers `k s` (orders). Since equality
holds even at s, the assigned value at a pole is 0. -/
def IncompleteRH (S : Finset (FinPlace F)) (α : FinPlace F → Multiset ℂ) : Prop :=
  ∃ (L : ℂ → ℂ) (k : ℂ → ℤ),
    (∀ s : ℂ, 1 < s.re →
      let D := fun v => ((α v).map fun a => 1 - a * (v.q : ℂ) ^ (-s)).prod
      (∀ v ∉ S, D v ≠ 0) ∧ L s ≠ 0 ∧
        HasProd (fun v : {v // v ∉ S} => (D v.val)⁻¹) (L s)) ∧
    (∀ s, ∃ g : ℂ → ℂ, AnalyticAt ℂ g s ∧ g s ≠ 0 ∧
      ∀ᶠ z in 𝓝 s, L z = (z - s) ^ k s * g z) ∧
    (∀ s : ℂ, 0 < s.re → 0 < k s → s.re = 1/2) ∧
    (∀ s : ℂ, 0 < s.re → k s < 0 → s.re = 1 ∧ k s = -1)

def Atlas.SatakeAway (A : Atlas C n) (π : Global C n) (S : Finset (FinPlace F))
    (α : FinPlace F → Multiset ℂ) : Prop :=
  ∀ v ∉ S, A.SatakeMatch π v (α v)

abbrev GLC (n : ℕ) := (Matrix (Fin n) (Fin n) ℂ)ˣ

def roots (g : GLC n) : Multiset ℂ := g.val.charpoly.roots

/-- Raw test for no proper nontrivial invariant subspaces;
used at positive rank, where this means irreducible. -/
def Irreducible {G : Type} [Group G] (ρ : G →* GLC n) : Prop :=
  ∀ V : Submodule ℂ (Fin n → ℂ),
    (∀ g x, x ∈ V → (ρ g).val.mulVec x ∈ V) →
      V = ⊥ ∨ V = ⊤

/-- Irreducible and unitarizable; used at positive rank. -/
def Eligible {G : Type} [Group G] [TopologicalSpace G] (ρ : G →ₜ* GLC n) : Prop :=
  Irreducible ρ.toMonoidHom ∧ ∃ p : GLC n, ∀ g, (p * ρ g * p⁻¹).val ∈ unitary _

def Unramified (B : Atlas C n) (π : Global C n) (v : FinPlace F) : Prop :=
  ∃ α, B.SatakeMatch π v α

section
variable {E : Type} [Field E] [NumberField E] [Algebra F E]

def Above (w : FinPlace E) (v : FinPlace F) : Prop := w.asIdeal.LiesOver v.asIdeal

def Inertia (w : FinPlace E) (σ : Gal(E/F)) : Prop :=
  ∀ x : 𝓞 E, σ • x - x ∈ w.asIdeal

/-- Geometric Frobenius lift (in a Galois extension, with w above v). -/
def Geometric (v : FinPlace F) (w : FinPlace E) (σ : Gal(E/F)) : Prop :=
  ∀ x : 𝓞 E, σ⁻¹ • x - x ^ v.q ∈ w.asIdeal
end

/-- All cusps have Hecke data almost everywhere, and at every spherical place. -/
def Regular (A : ∀ n, Atlas C n) : Prop :=
  ∀ n, n ≠ 0 → (A n).Sound ∧ ∀ π, (A n).Cusp π →
    (∀ᶠ v in cofinite, Unramified (A n) π v) ∧
    ∀ (v : FinPlace F) σ, (A n).Component π v σ → (A n).Spherical v σ → Unramified (A n) π v

variable (A : ∀ n, Atlas C n)

abbrev Z (K : Type) := Multiplicative ℝ × K

section

variable {K : Type} [Group K] [TopologicalSpace K]
  (φ : FinPlace F → Z K) (I : FinPlace F → Subgroup (Z K))

/-- Matching by Satake parameters at almost every place. -/
def Matches (π : Global C n) (ρ : Z K →ₜ* GLC n) : Prop :=
  (A n).Cusp π ∧ Eligible ρ ∧ ∀ᶠ v in cofinite, (A n).SatakeMatch π v (roots (ρ (φ v)))

/-- Gives a bijection of isomorphism classes and exact comparison at unramified places. -/
structure Correspondence (n : ℕ) : Prop where
  toMatrix (π) : (A n).Cusp π → ∃ ρ, Matches A φ π ρ
  toCusp (ρ : Z K →ₜ* GLC n) : Eligible ρ → ∃ π, Matches A φ π ρ
  classes (π π' : Global C n) (ρ ρ') :
    Matches A φ π ρ → Matches A φ π' ρ' →
      (π.IsIso π' ↔ ∃ p : GLC n, ∀ x, p * ρ x * p⁻¹ = ρ' x)
  unramified (π : Global C n) (ρ) : Matches A φ π ρ →
    ∀ v, (Unramified (A n) π v ↔ ∀ x ∈ I v, ρ x = 1) ∧
      (Unramified (A n) π v → (A n).SatakeMatch π v (roots (ρ (φ v))))

/-- Compact inertia-like subgroups and Frobenius elements really compatible with those
in Galois theory, as tested in all finite Galois extensions. -/
def Compatible {L : Type} [Field L] [Algebra F L] (gal : Z K →ₜ* Gal(L/F)) : Prop :=
  (∀ v,
    (φ v).1.toAdd = -Real.log v.q ∧
    (∀ x ∈ I v, x.1 = 1) ∧ IsCompact (I v : Set (Z K)) ∧ φ v ∈ Subgroup.normalizer (I v)) ∧
  Function.Surjective gal ∧
  (∀ x, gal x = 1 ↔ x ∈ connectedComponent 1) ∧
  ∀ (E : Type) [Field E] [NumberField E] [Algebra F E] [IsGalois F E],
    ∃ (i : E →ₐ[F] L) (r : Gal(L/F) →ₜ* Gal(E/F)),
      Function.Surjective r ∧ (∀ σ x, i (r σ x) = σ (i x)) ∧
      ∀ v, ∃ w : FinPlace E, Above w v ∧ Geometric v w (r (gal (φ v))) ∧
        ∀ σ, Inertia w σ ↔ ∃ x ∈ I v, r (gal x) = σ

end

end OAI.NumberTheory.Langlands.Challenges
