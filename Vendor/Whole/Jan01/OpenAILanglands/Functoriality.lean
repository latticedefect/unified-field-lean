import Vendor.Whole.Jan01.OpenAILanglands.Defs2

/-!
# OpenAI's Langlands functoriality for general linear groups, as a named statement

The statement of OpenAI's theorem `OAI.NumberTheory.Langlands.Challenges.langlandsFunctoriality`, copied word for word
from `ComparatorChallenges/LanglandsFunctoriality.lean`, line 312 (repository `openai/math`, commit `a2bbc6fd79ca`,
release of 31 December 2026). It is a comparator challenge with solution module
`OAI.NumberTheory.Langlands.Challenges.LanglandsFunctoriality`, permitted axioms `propext`, `Quot.sound`,
`Classical.choice`; accepted Lean, so by the tree's rule proved. Their proof is not compiled here. Only the binder
changes: `(F : Type) [Field F] [NumberField F]` is under a `∀`.

Their docstring: "Transfer along a continuous homomorphism from a product of general linear groups. The target is an
isobaric sum of cusps with the prescribed Satake parameters."

**Against constantterm/gln's `RH.GLnGalois.Functoriality`.** The two say the same thing in two formalisations: gln's
is about its own `CuspidalRep` and `Isobaric`, with Satake data `π.roots v`; OpenAI's about `Atlas.Cusp` and
`SatakeMatch`. To compare them one needs the bridge described at the end of `Uses.lean` (gln's cuspidal
representations as OpenAI cusps, with the Satake roots and normalisations matched). It is not stated as a theorem here.
-/

set_option autoImplicit false

namespace RH.OpenAILanglands

open OAI.NumberTheory.Langlands OAI.NumberTheory.Langlands.Challenges
open NumberField IsDedekindDomain IsLocalRing Filter Topology
open scoped Matrix

/-- **OpenAI's functoriality for `GL_n`**, word for word. -/
def LanglandsFunctorialityStatement : Prop :=
  ∀ (F : Type) [Field F] [NumberField F],
    ∃ (C : Completions F) (A : ∀ n, Atlas C n), Regular A ∧
      (∀ n, n ≠ 0 → ∃ π, (A n).Cusp π) ∧
      ∀ (d : ℕ) (n : Fin d → ℕ) (m : ℕ) (π : ∀ j, Global C (n j))
        (r : (∀ j, GLC (n j)) →ₜ* GLC m),
        (∀ j, n j ≠ 0) → m ≠ 0 → (∀ j, (A (n j)).Cusp (π j)) →
        ∃ (k : ℕ) (b : Fin k → ℕ) (τ : ∀ i, Global C (b i)),
          (∀ i, b i ≠ 0) ∧ ∑ i, b i = m ∧ (∀ i, (A (b i)).Cusp (τ i)) ∧
          ∀ v, (∀ j, Unramified (A (n j)) (π j) v) →
            ∃ (S : ∀ j, GLC (n j)) (α : Fin k → Multiset ℂ),
              (∀ j, ConjugateUnitary (S j) ∧ (A (n j)).SatakeMatch (π j) v (roots (S j))) ∧
              ConjugateUnitary (r S) ∧ roots (r S) = ∑ i, α i ∧
              ∀ i, (A (b i)).SatakeMatch (τ i) v (α i)

end RH.OpenAILanglands
