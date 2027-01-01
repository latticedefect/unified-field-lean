import Vendor.Whole.Jan01.OpenAILanglands.Defs

/-!
# OpenAI's strong Artin conjecture, as a named statement

The statement of OpenAI's theorem `OAI.NumberTheory.Langlands.Challenges.strongArtin`, copied word for word from
`ComparatorChallenges/StrongArtin.lean`, line 329 (repository `openai/math`, commit `a2bbc6fd79ca`, release of
31 December 2026). It is a comparator challenge with solution module `OAI.NumberTheory.Langlands.Challenges.StrongArtin`,
permitted axioms `propext`, `Quot.sound`, `Classical.choice`; accepted Lean, so by the tree's rule proved. Their proof is
not compiled here. Only the binder changes: `(F : Type) [Field F] [NumberField F]` is under a `∀`. All its definitions
are in `Defs.lean`, word for word.

Their docstring: "Strong Artin over a number field, including the exact unramified locus and equality of Satake
parameters with geometric Frobenius eigenvalues."
-/

set_option autoImplicit false

namespace RH.OpenAILanglands

open OAI.NumberTheory.Langlands OAI.NumberTheory.Langlands.Challenges
open NumberField IsDedekindDomain IsLocalRing Filter Topology
open scoped Matrix

/-- **OpenAI's strong Artin conjecture**, word for word. -/
def StrongArtinStatement : Prop :=
  ∀ (F : Type) [Field F] [NumberField F],
    ∃ (C : Completions F) (A : ∀ n, Atlas C n), Regular A ∧
      ∀ (E : Type) [Field E] [NumberField E] [Algebra F E] [IsGalois F E],
        (∀ v : FinPlace F, ∃ w : FinPlace E, Above w v) ∧
        (∀ (v : FinPlace F) (w : FinPlace E), Above w v → ∃ σ, Geometric v w σ) ∧
        ∀ n : ℕ, n ≠ 0 → ∀ ρ : Gal(E/F) →* GLC n, Irreducible ρ →
          ∃ π, (A n).Cusp π ∧
            ∀ v (w : FinPlace E), Above w v →
              (Unramified (A n) π v ↔ ∀ σ, Inertia w σ → ρ σ = 1) ∧
              (Unramified (A n) π v → ∀ σ, Geometric v w σ →
                (A n).SatakeMatch π v (roots (ρ σ)))

end RH.OpenAILanglands
