import Statements
import New.Main
import Vendor.Whole.Nov20.AlpoClose
import Vendor.Whole.Dec12.OpenaiErh.ERHNodes
import Vendor.Whole.Dec12.OpenaiErh.ERHDoors
import Vendor.Whole.Dec12.VonKoch.NFVonKoch
import Vendor.Whole.Dec16.DedekindLine.DedekindLine
import Vendor.Whole.Dec22.HartnollAdelic.DirichletHecke

/-!
# The statement layer: grh-compact's challenge forms, OpenAI's forms and the von Koch door for number fields

grh-compact's four challenge propositions (`RiemannZetaZerosOnLine`, `DirichletLNonvanishingRightOfHalf`,
`DirichletLZerosOnLine`, `PrimitiveDirichletLZerosOnLine`) are theorems of the tree, from `New.grh`
(`riemannZetaZerosOnLine`, `dirichletLZerosOnLine`, `primitiveDirichletLZerosOnLine`) and, separately, from OpenAI's route
alone (`grhCompact_challenge_openai`). Each is the same proposition as the record's own name for it (Mathlib's
`RiemannHypothesis`, `RH.OpenAIERH.DirichletCriticalLine`, `RH.AlpoClose.EveryCharacter`), and the half-plane and strip
forms are equivalent (`nonvanishing_iff_zerosOnLine`). The von Koch door for a number field `K` took
`RH.NFVonKoch.OpenAICriticalLine` as a hypothesis; that proposition is OpenAI's `CriticalLine` (`openAICriticalLine_iff`),
so the door is filled (`zeroFree_of_lcmBoundK`), and its conclusion holds for every `K` from OpenAI's ERH alone
(`zeroFree_of_criticalLine`).
-/

set_option autoImplicit false

namespace RH.FieldLines.Forms

/-! ## grh-compact's challenge statements -/

/-- grh-compact's `DirichletLZerosOnLine`: for every modulus `N ≠ 0` and every Dirichlet character `χ` mod `N`, every zero
of `L(χ, s)` with `0 < Re s < 1` has `Re s = ½`. On the path it is `New.zeros_on_line New.grh`, the challenge's strip form
in the built tree. -/
theorem dirichletLZerosOnLine : DirichletLZerosOnLine := New.zeros_on_line New.grh

/-- The strip form gives the primitive form: `DirichletLZerosOnLine` implies grh-compact's
`PrimitiveDirichletLZerosOnLine`, the same statement for primitive `χ` only. On the path it carries either proof of the
strip form to the comparator's primitive statement. -/
theorem primitive_of_zerosOnLine (h : DirichletLZerosOnLine) : PrimitiveDirichletLZerosOnLine :=
  fun N _ χ _ s h0 h1 hz => h N χ s h0 h1 hz

/-- grh-compact's `PrimitiveDirichletLZerosOnLine`: every zero of `L(χ, s)` with `0 < Re s < 1`, `χ` primitive, has
`Re s = ½`. On the path it is the comparator's challenge statement, from `New.grh`. -/
theorem primitiveDirichletLZerosOnLine : PrimitiveDirichletLZerosOnLine :=
  primitive_of_zerosOnLine dirichletLZerosOnLine

/-- grh-compact's `RiemannZetaZerosOnLine`: every zero `s ≠ 1` of `ζ` other than `−2, −4, …` has `Re s = ½`. On the path it
is `New.zeta_zeros_on_line New.grh`, RH in grh-compact's own name. -/
theorem riemannZetaZerosOnLine : RiemannZetaZerosOnLine := New.zeta_zeros_on_line New.grh

/-! ## The same propositions under the record's names -/

/-- grh-compact's `RiemannZetaZerosOnLine` is Mathlib's `RiemannHypothesis`, by definition. On the path it lets either
side's proof stand for the other. -/
theorem riemannZetaZerosOnLine_iff : RiemannZetaZerosOnLine ↔ _root_.RiemannHypothesis := Iff.rfl

/-- grh-compact's `DirichletLZerosOnLine` is OpenAI's `RH.OpenAIERH.DirichletCriticalLine`, by definition. On the path it
joins OpenAI's Dirichlet layer to grh-compact's strip form. -/
theorem dirichletLZerosOnLine_iff : DirichletLZerosOnLine ↔ RH.OpenAIERH.DirichletCriticalLine := Iff.rfl

/-- The record's `RH.AlpoClose.EveryCharacter` is grh-compact's `DirichletLNonvanishingRightOfHalf`, by definition. On the
path it joins the root's input to grh-compact's half-plane form. -/
theorem everyCharacter_iff : RH.AlpoClose.EveryCharacter ↔ DirichletLNonvanishingRightOfHalf := Iff.rfl

/-- The half-plane form and the strip form of GRH for Dirichlet `L`-functions are equivalent: grh-compact's
`New.zeros_on_line` one way, OpenAI's door (b) `RH.OpenAIERH.generalizedRH_of_dirichletCriticalLine` the other. On the path
it joins grh-compact's two challenge forms through both proofs' doors. -/
theorem nonvanishing_iff_zerosOnLine : DirichletLNonvanishingRightOfHalf ↔ DirichletLZerosOnLine :=
  ⟨New.zeros_on_line, RH.OpenAIERH.generalizedRH_of_dirichletCriticalLine⟩

/-- grh-compact's four challenge statements, each from OpenAI's route with no use of `New.grh`: RH from
`RH.OpenAIERH.riemannHypothesis`, the half-plane form from `RH.BilliardBound.generalizedRH_openai`, the strip and primitive
forms from `RH.BilliardBound.dirichletCriticalLine_openai`. On the path it is grh-compact's challenge read off OpenAI's
theorem. -/
theorem grhCompact_challenge_openai : RiemannZetaZerosOnLine ∧ DirichletLNonvanishingRightOfHalf ∧
    DirichletLZerosOnLine ∧ PrimitiveDirichletLZerosOnLine :=
  ⟨RH.OpenAIERH.riemannHypothesis, RH.BilliardBound.generalizedRH_openai, RH.BilliardBound.dirichletCriticalLine_openai,
    primitive_of_zerosOnLine RH.BilliardBound.dirichletCriticalLine_openai⟩

/-! ## The von Koch door for a number field -/

/-- The von Koch door's `RH.NFVonKoch.OpenAICriticalLine` is OpenAI's `RH.OpenAIERH.CriticalLine`, by definition (both
include `g 1 ≠ 0`). On the path it lets OpenAI's proved ERH fill the door's hypothesis. -/
theorem openAICriticalLine_iff : RH.NFVonKoch.OpenAICriticalLine ↔ RH.OpenAIERH.CriticalLine := Iff.rfl

/-- `RH.NFVonKoch.OpenAICriticalLine`, from OpenAI's `dedekindZeta_criticalLine`. On the path it is the door's first
hypothesis supplied. -/
theorem openAICriticalLine : RH.NFVonKoch.OpenAICriticalLine :=
  openAICriticalLine_iff.2 RH.OpenAIERH.dedekindZeta_criticalLine

/-- The von Koch door for `K` with OpenAI's ERH supplied: von Koch's bound in the `lcm` form for `K` gives an entire `g`
with `g 1 ≠ 0`, `g = (s − 1) ζ_K` on `Re s > 1` and no zero with `Re s > ½`. On the path it is
`RH.NFVonKoch.zeroFree_of_lcmBoundK` with one hypothesis fewer; `LcmBoundK K` stays. -/
theorem zeroFree_of_lcmBoundK (K : Type) [Field K] [NumberField K] (h : RH.NFVonKoch.LcmBoundK K) :
    ∃ g : ℂ → ℂ, Differentiable ℂ g ∧ g 1 ≠ 0 ∧
      (∀ s : ℂ, 1 < s.re → g s = (s - 1) * NumberField.dedekindZeta K s) ∧ ∀ s : ℂ, 1 / 2 < s.re → g s ≠ 0 :=
  RH.NFVonKoch.zeroFree_of_lcmBoundK K openAICriticalLine h

/-- For every number field `K`, an entire `g` with `g 1 ≠ 0`, `g = (s − 1) ζ_K` on `Re s > 1` and no zero with
`Re s > ½`: OpenAI's `g`, whose strip zeros are on the line, with `RH.DedekindLine.ne_zero_of_one_le_re` on `Re s ≥ 1`.
On the path it is the conclusion of the von Koch door `RH.NFVonKoch.zeroFree_of_lcmBoundK` without its input
`LcmBoundK K`. -/
theorem zeroFree_of_criticalLine (K : Type) [Field K] [NumberField K] :
    ∃ g : ℂ → ℂ, Differentiable ℂ g ∧ g 1 ≠ 0 ∧
      (∀ s : ℂ, 1 < s.re → g s = (s - 1) * NumberField.dedekindZeta K s) ∧ ∀ s : ℂ, 1 / 2 < s.re → g s ≠ 0 := by
  obtain ⟨g, hg, hg1, hgz, hzero⟩ := RH.OpenAIERH.dedekindZeta_criticalLine K
  refine ⟨g, hg, hg1, hgz, fun s hs => ?_⟩
  rcases lt_or_ge s.re 1 with h1 | h1
  · intro h
    have := hzero s (by linarith) h1 h
    linarith
  · exact RH.DedekindLine.ne_zero_of_one_le_re hg hgz h1

end RH.FieldLines.Forms
