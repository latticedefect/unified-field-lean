import Vendor.Whole.Dec14.AbcRow.AbcWire

/-!
# E2: the two abc statements

`dag/plans/2026-12-25_big_picture.md` §5 E2: Alpöge's qualitative abc (`w860328`) against `OAI.NumberTheory.ABC.Conjecture`,
"the same statement up to which `radical` is used".

**What is on disk.** `w860328` itself is not: no file of the tree, `.lake` included, holds that name in Lean (searched with
`rg --no-ignore --hidden 860328` and `lean_tree_search`; the only hit is the map). The map says its cone is 275 modules beyond
the ports. What the tree has of Alpöge's abc over `ℚ` is his statement layer, restated in
`Vendor/Whole/Dec13/AlpogeStatements/AbcInequalityRationals.lean`: `Alpoge.AbcInequalityRationals.AbcStatement.naturalRadical`
(`∏_{p | m} p`), `NaturalInequalityAt ε K` (`c ≤ K rad(abc)^{1+ε}` for coprime positive `a + b = c`), and the explicit
`Statement` (`NaturalInequalityAt (1/(n+1)) (tower 3 (12n + 90))` for every `n`). So the join is stated against that layer: the
qualitative form of his inequality, `∀ ε > 0, ∃ K, NaturalInequalityAt ε K`, named `AlpogeQualitativeAbc` below. That it is
what `w860328` states cannot be checked until its source is on disk.

**Used by name.** `OAI.NumberTheory.ABC.Conjecture`, `OAI.NumberTheory.ABC.radical` (`Ports/OpenaiErh/OAI/NumberTheory/ABC/Basic.lean`);
from `Vendor/Whole/Dec14/AbcRow/AbcWire.lean`: `RH.AbcRow.conjecture` (OpenAI's abc, proved from their
`abc.variants.lt_constant_mul`), `RH.AbcRow.naturalRadical_eq_radical` (the two radicals are equal by `rfl`),
`RH.AbcRow.radical_eq_radical` (both are Mathlib's `UniqueFactorizationMonoid.radical`), `RH.AbcRow.naturalInequalityAt_exists`
and `RH.AbcRow.abc_of_alpoge` (one direction each, already joined there).

**New here.**
* **`conjecture_iff_qualitative`**: `OAI.NumberTheory.ABC.Conjecture ↔ AlpogeQualitativeAbc`. The two statements differ in three
  places, each handled: the radical (equal by `rfl`); OpenAI asks `0 < c` and `K > 0`, Alpöge neither; and the order of the
  hypotheses. The direction from Alpöge's form to OpenAI's is new: `K > 0` is forced by the triple `1 + 1 = 2`.
* `qualitative_holds`: Alpöge's qualitative abc over `ℚ` holds, from OpenAI's proof.
* `explicit_implies_qualitative`: his explicit `Statement` implies the qualitative one (its constants are a witness).

**Triviality check.** The iff is not the same expression twice: the quantifier structure differs (`0 < K`, `0 < c`), and the
converse uses a specific triple. `qualitative_holds` rests on OpenAI's abc theorem (an imported theorem, its axioms printed
below), not on a definition. `explicit_implies_qualitative` has a conclusion that is proved outright (`qualitative_holds`), so
as an implication it is vacuous in content; it is kept to record that the explicit statement refines the qualitative one, and
its proof uses the hypothesis, not `qualitative_holds`.
-/

set_option autoImplicit false

namespace RH.InputJoins.Rest

open Alpoge.AbcInequalityRationals.AbcStatement

/-- Alpöge's abc over `ℚ` in qualitative form, in his statement layer's terms: for every `ε > 0` some constant `K` makes his
`NaturalInequalityAt ε K` hold. -/
def AlpogeQualitativeAbc : Prop := ∀ ε : ℝ, 0 < ε → ∃ K : ℝ, NaturalInequalityAt ε K

theorem naturalRadical_two : naturalRadical (1 * 1 * 2) = 2 := by
  simp [naturalRadical, Nat.prime_two.primeFactors]

/-- **E2. The two abc statements are one.** OpenAI's `Conjecture` holds exactly when Alpöge's qualitative abc does. -/
theorem conjecture_iff_qualitative : OAI.NumberTheory.ABC.Conjecture ↔ AlpogeQualitativeAbc := by
  constructor
  · intro h ε hε
    obtain ⟨K, -, hK⟩ := h ε hε
    refine ⟨K, fun a b c ha hb hab hc => ?_⟩
    rw [RH.AbcRow.naturalRadical_eq_radical]
    exact hK a b c ha hb (by omega) hc hab
  · intro h ε hε
    obtain ⟨K, hK⟩ := h ε hε
    have h2 := hK 1 1 2 one_pos one_pos (Nat.coprime_one_left 1) rfl
    rw [naturalRadical_two] at h2
    norm_num at h2
    have hpos : (0 : ℝ) < (2 : ℝ) ^ (1 + ε) := by positivity
    have hKpos : 0 < K := by
      by_contra hk
      have hk' : K ≤ 0 := le_of_not_gt hk
      nlinarith [mul_nonpos_of_nonpos_of_nonneg hk' hpos.le]
    refine ⟨K, hKpos, fun a b c ha hb _ hc hab => ?_⟩
    rw [← RH.AbcRow.naturalRadical_eq_radical]
    exact hK a b c ha hb hab hc

/-- Alpöge's qualitative abc over `ℚ` holds: OpenAI's abc, through the iff. -/
theorem qualitative_holds : AlpogeQualitativeAbc := conjecture_iff_qualitative.mp RH.AbcRow.conjecture

/-- Alpöge's explicit abc over `ℚ` (`tower 3 (12n + 90)` at `ε = 1/(n+1)`) implies the qualitative form. -/
theorem explicit_implies_qualitative (h : Alpoge.AbcInequalityRationals.Statement) : AlpogeQualitativeAbc := by
  intro ε hε
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
  have hA := h n
  generalize (tower 3 (12 * n + 90) : ℕ) = T at hA
  refine ⟨(T : ℝ), fun a b c ha hb hab hc => ?_⟩
  have hbound := hA a b c ha hb hab hc
  have hR1 : (1 : ℝ) ≤ (naturalRadical (a * b * c) : ℝ) := by
    rw [RH.AbcRow.naturalRadical_eq_radical]; exact_mod_cast RH.AbcRow.radical_pos _
  have hexp : (naturalRadical (a * b * c) : ℝ) ^ (1 + 1 / ((n : ℝ) + 1)) ≤
      (naturalRadical (a * b * c) : ℝ) ^ (1 + ε) :=
    Real.rpow_le_rpow_of_exponent_le hR1 (by linarith)
  exact hbound.trans (mul_le_mul_of_nonneg_left hexp (by positivity))

end RH.InputJoins.Rest

#print axioms RH.InputJoins.Rest.conjecture_iff_qualitative
#print axioms RH.InputJoins.Rest.qualitative_holds
#print axioms RH.InputJoins.Rest.explicit_implies_qualitative
#print axioms RH.AbcRow.conjecture
#print axioms RH.AbcRow.naturalRadical_eq_radical
