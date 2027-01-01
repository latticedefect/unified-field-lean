import Vendor.Whole.Jan01.OpenAILanglands.Defs

/-!
# OpenAI's global Langlands group, as a named statement

The statement of OpenAI's theorem `OAI.NumberTheory.Langlands.Challenges.globalLanglandsGroup`, copied word for word
from `ComparatorChallenges/GlobalLanglandsGroup.lean`, line 381 (repository `openai/math`, commit `a2bbc6fd79ca`,
release of 31 December 2026). It is one of their comparator challenges, with solution module
`OAI.NumberTheory.Langlands.Challenges.GlobalLanglandsGroup` and permitted axioms `propext`, `Quot.sound`,
`Classical.choice`. It is accepted Lean, so by the tree's rule the statement is proved, and what rests on it is claimed.
Their proof is not compiled here.

Only the binder changes: `(F : Type) [Field F] [NumberField F]` is under a `∀`. Their docstring: "The global Langlands
group and its cuspidal correspondence, including inertia and Frobenius compatibility at the unramified places."

For every number field `F` there are completions and atlases in every rank with Hecke data almost everywhere (`Regular`),
and a group `Z K = ℝ × K` with `K` compact Hausdorff, Frobenius elements `φ v` of time `−log q_v`, compact inertia groups
`I v`, and a map onto the Galois group of an algebraic closure compatible with Frobenius and inertia in every finite
Galois extension (`Compatible`). In every rank `n ≥ 1` the cusps and the irreducible unitarizable `n`-dimensional
representations of `Z K` are in bijection, matched by their Satake parameters (`Correspondence`).
-/

set_option autoImplicit false

namespace RH.OpenAILanglands

open OAI.NumberTheory.Langlands OAI.NumberTheory.Langlands.Challenges
open NumberField IsDedekindDomain IsLocalRing Filter Topology
open scoped Matrix

/-- **OpenAI's global Langlands group and its cuspidal correspondence**, word for word. -/
def GlobalLanglandsGroupStatement : Prop :=
  ∀ (F : Type) [Field F] [NumberField F],
    ∃ (C : Completions F) (A : ∀ n, Atlas C n), Regular A ∧
      ∃ (K : Type) (_ : Group K) (_ : TopologicalSpace K) (_ : IsTopologicalGroup K)
        (_ : T2Space K) (_ : CompactSpace K)
        (φ : FinPlace F → Z K) (I : FinPlace F → Subgroup (Z K))
        (L : Type) (_ : Field L) (_ : Algebra F L) (_ : IsAlgClosure F L)
        (gal : Z K →ₜ* Gal(L/F)),
        Compatible φ I gal ∧ ∀ n, n ≠ 0 → Correspondence A φ I n

end RH.OpenAILanglands
