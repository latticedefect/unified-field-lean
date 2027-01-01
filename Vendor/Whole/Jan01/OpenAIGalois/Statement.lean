import Vendor.Whole.Jan01.OpenAIGalois.GRDefs

/-!
# OpenAI's weight–monodromy, unramified Fontaine–Mazur and Galois reciprocity, as named statements

Source: OpenAI's release of 31 December 2026, `openai/math` at commit `a2bbc6fd79ca`, files
`lean/ComparatorChallenges/{WeightMonodromy, UnramifiedFontaineMazur, GaloisReciprocity}.lean`. Each has a comparator file
`.json` with the permitted axioms `propext`, `Quot.sound`, `Classical.choice` and a solution module
`OAI.NumberTheory.Langlands.Challenges.{WeightMonodromy, UnramifiedFontaineMazur, GaloisReciprocity}` in their tree, whose
files have no `sorry`: accepted Lean proofs, not built here. Each statement below is the body of their theorem, word for
word; for `finiteImageOfUnramifiedAtP`, whose hypotheses are binders of the theorem, the binders are written as `∀` and `→`
in the same order.

* **`WeightMonodromyStatement`** (their `OAI.NumberTheory.Langlands.Challenges.GaloisTheory.weightMonodromy`; paper V):
  over every number field and every prime, irreducible geometric representations have a common integral weight `a` with
  weights `a − j` on the grades `j` of the monodromy filtration at every finite place (`GradedWeights`), including those
  above `p`; purity of weight `m` at almost all Frobenius elements gives `GradedWeights (−m)`; and for semisimple geometric
  representations every element of the Weil group acts semisimply on the Weil–Deligne representation (Frobenius
  semisimplicity).
* **`UnramifiedFontaineMazurStatement`** (their `OAI.NumberTheory.Langlands.WeightMonodromy.finiteImageOfUnramifiedAtP`;
  paper XVII and V): a continuous `p`-adic representation of `Gal(F̄/F)`, unramified outside a finite set of primes none of
  which is `p`, in particular unramified at every place above `p`, has finite image.
* **`GaloisReciprocityStatement`** (their `…GaloisTheory.galoisReciprocity`; papers VI and VIII): for every number field and
  every `n ≠ 0`, irreducible geometric `p`-adic representations of dimension `n` and algebraic cuspidal representations of
  `GL_n` over the adeles correspond one to one (`Correspondence`), matching Satake parameters almost everywhere, the
  Weil–Deligne pairs at every finite place, the Hodge–Tate weights at infinity and the real signs.

Under Tom's rule of 2026-12-30 these are proved, in OpenAI's tree; here they are named, and `Uses.lean` derives what follows.
-/

set_option autoImplicit false

noncomputable section

namespace RH.OpenAIGalois

open Function Filter _root_.Topology _root_.NumberField
open OAI.NumberTheory.Langlands OAI.NumberTheory.Langlands.Challenges
  OAI.NumberTheory.Langlands.Challenges.GaloisTheory

/-- **Weight–monodromy at all finite places, including those over p** (OpenAI, `weightMonodromy`, commit `a2bbc6fd79ca`).
Irreducible geometric representations have a common integral weight. For any geometric representation pure of weight m at
almost all geometric Frobenius elements, the arithmetic weight is −m. Semisimple geometric representations also have
Frobenius-semisimple Weil–Deligne representations. -/
def WeightMonodromyStatement : Prop :=
    ∃ _ : Closures, ∀ (p : ℕ) [Fact p.Prime], ∃ b : Beaker p, Standard b ∧
      Nonempty (Coeff p ≃+* ℂ) ∧
      ∀ (F : Type) [Field F] [NumberField F], ∃ w : World p F, w.SoundAt b ∧
        ∀ X : GaloisRep p F, w.Geometric X →
          (X.Simple → ∃ a : ℤ, w.GradedWeights X a) ∧
          (∀ (ι : Coeff p ≃+* ℂ) (m : ℤ),
            (∀ᶠ v in cofinite, ∀ α ∈ ((w.loc X v).ρ ((w.s v).send (w.s v).frob⁻¹)).charpoly.roots,
              ‖ι α‖ = (v.q : ℝ) ^ ((m : ℝ) / 2)) →
            w.GradedWeights X (-m)) ∧
          (X.Semisimple → ∀ v g, Module.End.IsSemisimple ((w.D X v).r.ρ g))

/-- **The unramified Fontaine–Mazur conjecture** (OpenAI, `finiteImageOfUnramifiedAtP`, commit `a2bbc6fd79ca`). A continuous
p-adic representation of the absolute Galois group of a number field has finite image if it is unramified outside finitely
many primes and everywhere over p. At a place above ℓ, inertia acts trivially on the residue field of the valuation ring. -/
def UnramifiedFontaineMazurStatement : Prop :=
  ∀ {F : Type} [Field F] [NumberField F] {L : Type} [Field L] [Algebra F L] [IsAlgClosure F L]
    {p : ℕ} [Fact p.Prime] {k : Type} [NormedField k] [NormedAlgebra ℚ_[p] k]
    [FiniteDimensional ℚ_[p] k] {V : Type} [AddCommGroup V] [Module k V] [FiniteDimensional k V]
    (ρ : Representation k Gal(L/F) V),
    (∀ (x : V) (f : V →ₗ[k] k), Continuous (fun g => f (ρ g x))) →
    ∀ (S : Finset Nat.Primes), (∀ ℓ ∈ S, ℓ.val ≠ p) →
    (∀ ℓ : Nat.Primes, ℓ ∉ S → ∀ w : AbsoluteValue L ℝ, w ℓ.val < 1 →
      ∀ g : Gal(L/F), (∀ x : L, w x ≤ 1 → w (g x - x) < 1) → ρ g = 1) →
    (Set.range ρ).Finite

/-- **Global Galois reciprocity for GL(n) over every number field** (OpenAI, `galoisReciprocity`, commit `a2bbc6fd79ca`).
Matching almost everywhere gives a bijection up to isomorphism, with exact unramified Weil–Deligne matching, comparison of
finite local classes, Hodge–Tate weights and real signs. -/
def GaloisReciprocityStatement : Prop :=
    ∃ _ : Closures, ∀ (p : ℕ) [Fact p.Prime], ∃ b : Beaker p, Standard b ∧
      Nonempty (Coeff p ≃+* ℂ) ∧
      ∀ (F : Type) [Field F] [NumberField F],
        ∃ (w : World p F) (φ : ∀ v, (w.s v).W) (C : Completions F),
          w.SoundAt b ∧ (∀ v, (w.s v).deg (φ v) = 1) ∧
          ∀ n : ℕ, n ≠ 0 → ∃ (A : Atlas C n) (B : Cusps A), A.Sound ∧ Nonempty B.P ∧
            ∀ ι : Coeff p ≃+* ℂ, Correspondence w ι φ B b

end RH.OpenAIGalois
