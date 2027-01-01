import Vendor.Whole.Jan01.OpenAIBlochKato.Defs

/-!
# OpenAI's weight–monodromy statement: the definitions it adds to Bloch–Kato's

Source: OpenAI's release of 31 December 2026, `openai/math` at commit `a2bbc6fd79ca`, file
`lean/ComparatorChallenges/WeightMonodromy.lean`. That file is `ComparatorChallenges/BlochKato.lean` (ported in
`Vendor/Whole/Jan01/OpenAIBlochKato/Defs.lean`) with three insertions and a different end; checked by `diff`: every other line
of its lines 1–554 is a line of BlochKato's. The shared declarations are imported from `OpenAIBlochKato.Defs`, so the two
ports can be imported together. The three insertions are copied here word for word, in their namespaces, each under the
`variable` lines that are in force at its place in their file:
* their lines 65–73, in `OAI.NumberTheory.Langlands.FRep`: `Subrep`, `Simple`, `Semisimple`;
* their lines 501–509, in `OAI.NumberTheory.Langlands.Challenges.GaloisTheory`: `Monodromy`, the centred monodromy
  filtration;
* their lines 539–549, in `…GaloisTheory.World`: `GradedWeights`, the weights on the grades of that filtration.
The paper: "The arithmetic tensor curve" V (Weight–monodromy and Frobenius semisimplicity from one coefficient prime).
-/

noncomputable section

set_option autoImplicit false

open NumberField IsDedekindDomain

namespace OAI.NumberTheory.Langlands

universe u

namespace FRep

variable {k l : Type} {G : Type u} {H : Type*} [Field k] [Field l] [Group G] [Group H]
  (X Y Z : FRep k G)

/-- Subrepresentations. -/
abbrev Subrep := Subrepresentation X.ρ

/-- Irreducible. Defeq `Representation.IsIrreducible`. -/
def Simple : Prop := IsSimpleOrder X.Subrep

/-- Completely reducible. Defeq `Representation.IsSemisimpleRepresentation`. -/
def Semisimple : Prop := ComplementedLattice X.Subrep

end FRep

end OAI.NumberTheory.Langlands

namespace OAI.NumberTheory.Langlands.Challenges.GaloisTheory

open Function Filter _root_.Topology _root_.NumberField
open scoped TensorProduct

section
variable [Ω : Closures]

variable {p : ℕ} [Fact p.Prime]
variable {F : Type} [Field F] [NumberField F]

section
variable {v : FinPlace F}

variable {s : Site v} {k W : Type} [Field k] [Group W]

/-- Centered monodromy filtration, g-stable for all g. -/
structure Monodromy (d : Pair k W) (M : ℤ → Submodule k d.r) : Prop where
  mono : Monotone M
  lo : ∃ j, M j = ⊥
  hi : ∃ j, M j = ⊤
  stable (g j) : ∀ x ∈ M j, d.r.ρ g x ∈ M j
  shift (j) : ∀ x ∈ M j, d.N x ∈ M (j-2)
  inj (j : ℕ) : ∀ x ∈ M j, (d.N ^ j) x ∈ M (-(j:ℤ) - 1) → x ∈ M ((j:ℤ)-1)
  surj (j : ℕ) : ∀ y ∈ M (-(j:ℤ)), ∃ x ∈ M j, y - (d.N ^ j) x ∈ M (-(j:ℤ) - 1)

end

namespace World

variable (w : World p F) (X : GaloisRep p F) (v : FinPlace F)


open IntermediateField in
/-- On grade j of the centered monodromy filtration, every positive-degree
Weil element acts with arithmetic weight a − j, under every embedding. -/
def GradedWeights (a : ℤ) : Prop :=
  ∀ v : FinPlace F, ∃ M : ℤ → Submodule (Coeff p) (w.D X v).r, Monodromy (w.D X v) M ∧
    ∀ g, 0 < (w.s v).deg g → ∀ (j : ℤ) (α : Coeff p),
      (∃ x ∈ M j, x ∉ M (j-1) ∧ (w.D X v).r.ρ g x - α • x ∈ M (j-1)) →
      IsAlgebraic ℚ α ∧ ∀ γ : ℚ⟮α⟯ →+* ℂ,
        ‖γ (IntermediateField.AdjoinSimple.gen ℚ α)‖ =
          (v.q : ℝ) ^ (((w.s v).deg g : ℝ) * ((a : ℝ) - j) / 2)

end World

end

end OAI.NumberTheory.Langlands.Challenges.GaloisTheory
