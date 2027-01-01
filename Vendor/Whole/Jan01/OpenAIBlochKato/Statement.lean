import Vendor.Whole.Jan01.OpenAIBlochKato.Defs

/-!
# OpenAI's Bloch–Kato at the centre, as a named statement

Source: OpenAI's release of 31 December 2026, `openai/math` at commit `a2bbc6fd79ca`, file
`lean/ComparatorChallenges/BlochKato.lean`, theorem `OAI.NumberTheory.Langlands.Challenges.GaloisTheory.blochKato`
(lines 645–659). Its comparator file `BlochKato.json` gives the solution module
`OAI.NumberTheory.Langlands.Challenges.BlochKato` in their tree and the permitted axioms `propext`, `Quot.sound`,
`Classical.choice`: an accepted Lean proof, not built here. The papers: "The arithmetic tensor curve" XI (Selmer groups and the
multiplicity of a central zero, the bound) and XII (Central orders and Bloch–Kato Selmer groups, the equality).

**`BlochKatoStatement`** is the body of their theorem, word for word, with the definitions of `Defs.lean`. In words: there are
choices of algebraic closures, and for every prime `p` standard period rings and crystalline periods, such that for every number
field `F` there are local data (sites, Weil groups, Weil–Deligne functors) satisfying the local prescriptions, and for every
geometric `p`-adic representation `X` of `Gal(F̄/F)` there are Euler roots at every finite place such that, for every
identification `ι` of the coefficients with `ℂ` under which almost all Euler roots have absolute value `q_v^{−1/2}` (weight
`−1`), `CentralOrder` holds: the classes of cocycles satisfying the Bloch–Kato finite condition at every place form a
finite-dimensional space `S`, they are exactly the classes of geometric extensions of the unit by `X`, and the Euler product
continues to a meromorphic `L` analytic at `0` whose order of vanishing at `0` is `dim S`.

Under Tom's rule of 2026-12-30 ("if I cited an accepted lean proof as a hypothesis it should be proved or we claim it") this
statement is proved, in OpenAI's tree; here it is named, and `Uses.lean` derives what follows from it.
-/

set_option autoImplicit false

noncomputable section

namespace RH.OpenAIBlochKato

open Function Filter _root_.Topology _root_.NumberField
open OAI.NumberTheory.Langlands OAI.NumberTheory.Langlands.Challenges.GaloisTheory

/-- **Bloch–Kato over every number field** (OpenAI, `blochKato`, commit `a2bbc6fd79ca`, accepted). For geometric `p`-adic
representations of weight −1 the finite local conditions cut out precisely the geometric extensions, and their dimension
equals the order of vanishing at zero. -/
def BlochKatoStatement : Prop :=
    ∃ _ : Closures, ∀ (p : ℕ) [Fact p.Prime], ∃ b : Beaker p, Standard b ∧
      Nonempty (Coeff p ≃+* ℂ) ∧ ∃ D : Crystalline b,
      ∀ (F : Type) [Field F] [NumberField F], ∃ w : World p F, w.SoundAt b ∧
        ∃ j : ∀ v : FinPlace F, v.p.val = p → Sound.Lift p (w.s v),
        ∀ X : GaloisRep p F, w.Geometric X →
          ∃ α : FinPlace F → Multiset (Coeff p), (∀ v, EulerRoots w X v (α v)) ∧
            ∀ ι : Coeff p ≃+* ℂ,
              (∀ᶠ v in cofinite, ∀ a ∈ α v, ‖ι a‖ = (v.q : ℝ) ^ (-(1 : ℝ)/2)) →
              CentralOrder w X D j ι α

end RH.OpenAIBlochKato
