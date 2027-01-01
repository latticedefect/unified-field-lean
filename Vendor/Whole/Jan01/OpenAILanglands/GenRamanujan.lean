import Vendor.Whole.Jan01.OpenAILanglands.Defs2

/-!
# OpenAI's generalized Ramanujan conjecture for `GL_n`, as a named statement

The statement of OpenAI's theorem `OAI.NumberTheory.Langlands.Challenges.generalizedRamanujan`, copied word for word
from `ComparatorChallenges/GeneralizedRamanujan.lean`, line 314 (repository `openai/math`, commit `a2bbc6fd79ca`,
release of 31 December 2026). It is a comparator challenge with solution module
`OAI.NumberTheory.Langlands.Challenges.GeneralizedRamanujan`, permitted axioms `propext`, `Quot.sound`,
`Classical.choice`; accepted Lean, so by the tree's rule proved. Their proof is not compiled here. Only the binder
changes: `(F : Type) [Field F] [NumberField F]` is under a `∀`.

Their docstring: "Generalized Ramanujan over all number fields. Every cuspidal representation is tempered at every
place. At each spherical finite place all normalized Satake parameters have modulus one."

**Temperedness at infinity is in it.** The clause `∀ v σ, (A n).Component π v σ → AlmostL2 C v σ` is over every
`v : Place F`, the infinite places included: every local component, archimedean or not, has central character of
modulus one and matrix coefficients in `L^{2+ε}` on a shell (`ShellEstimate`), the almost-`L²` form of temperedness.
For `GL₂` over `ℚ` at the real place that excludes the complementary series, i.e. Selberg's `¼`; but reading off
`λ₁ ≥ ¼` for a congruence quotient of the upper half plane needs the passage from Maass forms to OpenAI's cusps, which
is not here.
-/

set_option autoImplicit false

namespace RH.OpenAILanglands

open OAI.NumberTheory.Langlands OAI.NumberTheory.Langlands.Challenges
open NumberField IsDedekindDomain IsLocalRing Filter Topology
open scoped Matrix

/-- **OpenAI's generalized Ramanujan conjecture**, word for word. -/
def GeneralizedRamanujanStatement : Prop :=
  ∀ (F : Type) [Field F] [NumberField F],
    ∃ (C : Completions F) (A : ∀ n, Atlas C n), ∀ n, n ≠ 0 →
      (A n).Sound ∧ (∃ π, (A n).Cusp π) ∧
      ∀ π, (A n).Cusp π →
        (∀ v, ∃ σ, (A n).Component π v σ) ∧
        (∀ v σ, (A n).Component π v σ → AlmostL2 C v σ) ∧
        (∀ᶠ v in cofinite, ∃ α, (A n).SatakeMatch π v α) ∧
        ∀ (v : FinPlace F) σ, (A n).Component π v σ → (A n).Spherical v σ →
          ∃ α : Multiset ℂ, (∀ z ∈ α, ‖z‖ = 1) ∧ ∀ β, (A n).Hecke v σ β ↔ β = α

end RH.OpenAILanglands
