import Vendor.Whole.Jan01.OpenAILanglands.Defs

/-! # OpenAI's definitions for generalized Ramanujan and functoriality, where they differ from `Defs`

Copied by hand, word for word, from OpenAI's comparator challenges `ComparatorChallenges/GeneralizedRamanujan.lean` and
`ComparatorChallenges/LanglandsFunctoriality.lean` (repository `openai/math`, commit `a2bbc6fd79ca`, release of
31 December 2026). Namespaces and docstrings are theirs.

Checked by `diff` against `GlobalLanglandsGroup.lean` (the source of `Defs.lean`): up to `end Atlas` the three files
`GeneralizedRamanujan.lean`, `LanglandsFunctoriality.lean`, `StrongArtin.lean` agree with it line for line, except that
none of them has `HilbRep.Intertwines`, `HilbRep.IsIso` (which `Defs` has; an extra definition changes nothing else),
and `GeneralizedRamanujan.lean` adds one abbreviation, `InfinitePlace.toPlace` (its line 35), copied here. After
`end Atlas`, their definitions `GLC`, `roots`, `Irreducible`, `Unramified`, `Above`, `Inertia`, `Geometric`, `Regular`
are word for word those of `Defs`. New here: `ConjugateUnitary` (`LanglandsFunctoriality.lean`, line 298),
`ShellEstimate` and `AlmostL2` (`GeneralizedRamanujan.lean`, lines 297–309). `StrongArtin.lean` needs nothing new. The header `module` / `public import` / `@[expose] public noncomputable section` is
written `noncomputable section`, as in the other ports; `InfinitePlace.toPlace` is not in `OpenAIGalois.GRDefs`.
-/

noncomputable section

set_option autoImplicit false

open NumberField IsDedekindDomain IsLocalRing
open scoped Matrix

namespace OAI.NumberTheory.Langlands

variable {K : Type} [Field K] [NumberField K]

/-- An infinite place viewed as a place. -/
abbrev _root_.OAI.NumberTheory.Langlands.NumberField.InfinitePlace.toPlace (v : InfinitePlace K) : Place K := v

end OAI.NumberTheory.Langlands

namespace OAI.NumberTheory.Langlands.Challenges

open Filter _root_.MeasureTheory Topology _root_.NumberField
open scoped Matrix InnerProductSpace _root_.RestrictedProduct

variable {F : Type} [Field F] [NumberField F] {n : ℕ}

def ConjugateUnitary (g : GLC n) : Prop :=
  ∃ p : GLC n, (p * g * p⁻¹).val ∈ unitary _

/-- L^{2+} estimate on a shell (one period for the powers of z, for n > 0). -/
def ShellEstimate (C : Completions F) (v : Place F) (σ : Local C n v) : Prop :=
  ∃ z : (C.K v)ˣ, ‖(z : (C.K v))‖ < 1 ∧
  ∃ D : Set σ, Dense D ∧ ∀ x ∈ D, ∀ y ∈ D, ∀ p : ℝ, 2 < p →
    ∀ μ : Measure (MGL n (C.K v)), [μ.IsHaarMeasure] →
      IntegrableOn (fun g => ‖⟪x, σ.ρ g y⟫_ℂ‖ ^ p)
        {g | ‖g.val.det‖ ∈ Set.Ioc (‖(z : (C.K v))‖ ^ n) 1} μ

structure AlmostL2 (C : Completions F) (v : Place F) (σ : Local C n v) : Prop where
  borel : BorelSpace (MGL n (C.K v))
  haar : ∃ μ : Measure (MGL n (C.K v)), μ.IsHaarMeasure
  central (z : (C.K v)ˣ) : ∃ c : ℂ, ‖c‖ = 1 ∧ ∀ x, σ.ρ (Matrix.GeneralLinearGroup.scalar (Fin n) z) x = c • x
  estimate : ShellEstimate C v σ

end OAI.NumberTheory.Langlands.Challenges
