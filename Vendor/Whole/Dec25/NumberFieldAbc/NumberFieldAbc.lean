import Vendor.Whole.Dec25.NumberFieldAbc.Data
import Vendor.Whole.Dec25.NumberFieldAbc.WittLift
import Vendor.Whole.Dec25.NumberFieldAbc.Divisors
import Vendor.Whole.Dec25.NumberFieldAbc.Deduction
import OAI.NumberTheory.ABC.Effective.OneTarget

/-!
# abc over number fields, uniform in the discriminant, from OpenAI's one-target obstruction

Target: Alpöge's `UniformImpl` (`Vendor/Whole/Dec19/MordellWeil/NaturalAndRelativeAbc.lean`): for every `ε > 0` and
degree `d` there is `A` with `ht x ≤ (1 + ε) logarithmicRadical x + A (1 + log |disc F|)` for all `x ≠ 0, 1` in all
number fields `F` of degree `d`.

The chain:

1. `relativeInequality_of_noCase` (`Deduction.lean`, proved): a violation gives a bad point `IsBad ε s k F x` at the
   scales `s`, `k` of OpenAI's effective parameters, and every target height `H ≥ ht x` completes them to parameters
   `P : Effective.Params`.
2. `NFProbes Dg` (**open**): at every bad point over a field whose degree satisfies `Dg` there is a target height
   `H ≥ ht x` such that parameters with that height give `NFData P ε F`, one-target data from a form over `𝓞 F`
   (`Data.lean`).
3. `exampleOfData` (`Data.lean`, proved): the data and its certificates (`certificatesR`, from OpenAI's
   `Line.nonvanishing`, residuals and `splitLemma`, carried to forms over `𝓞 F` by integer shadows) make OpenAI's
   `Effective.Example P F`. The primes come from `witt_lift_primes` (`WittLift.lean`, proved: Schur, Hensel, an
   integral primitive element).
4. `Effective.one_target` (OpenAI, proved, every number field): no example exists.

`uniformImpl_of_probes`: `NFProbes (fun _ => True)` gives `UniformImpl`; `relativeAbc_le_six_of_probes`:
`NFProbes (· ≤ 6)` gives the degree-bounded form needed for integral points on `y² = x³ + Ax + B` through the cubic's
splitting field. No other hypothesis.

`NFProbesD` is the open step in elementary terms (`Divisors.lean`: archimedean sizes, three pairwise coprime divisors
of the target blocks, an archimedean balance); `NFProbesD → NFProbes` (`probes_of_divisors`), so
`uniformImpl_of_divisors` and `relativeAbc_le_six_of_divisors` hold from it.
-/

set_option autoImplicit false

noncomputable section

open Real NumberField Module
open OAI.NumberTheory.ABC.Effective
open Alpoge.AbcStatement

namespace RH.NumberFieldAbc

/-- **The open step.** A target case over a number field whose degree satisfies `Dg` gives one-target data from a form
over its ring of integers: the number-field form of OpenAI's `Effective.Rational.build`
(`Effective/Rational/Deduction.lean`), which over `ℚ` takes the digit form of the triple (`exists_record`,
`digitForm`), its cheap replacements (`replace_label`), and its saving (`Record.good`). -/
def NFProbes (Dg : ℕ → Prop) : Prop :=
  ∀ (ε : ℝ) (s k : ℕ) (F : Type) [Field F] [NumberField F] (x : F),
    Dg (finrank ℚ F) → IsBad ε s k F x →
      ∃ H, ht x ≤ H ∧ ∀ P : Params, P.s = s → P.k = k → P.H = H → Nonempty (NFData P ε F)

/-- With the open step, no target case exists: its data would be an example for OpenAI's one-target criterion. -/
theorem noCase_of_probes {Dg : ℕ → Prop} (hP : NFProbes Dg)
    (ε : ℝ) (s k : ℕ) (F : Type) [Field F] [NumberField F] (x : F)
    (hd : Dg (finrank ℚ F)) (hb : IsBad ε s k F x) :
    ∃ H, ht x ≤ H ∧ ∀ P : Params, P.s = s → P.k = k → P.H = H → False := by
  obtain ⟨H, hH, hdata⟩ := hP ε s k F x hd hb
  refine ⟨H, hH, fun P hs hk hHP => ?_⟩
  obtain ⟨D⟩ := hdata P hs hk hHP
  obtain ⟨ex⟩ := exampleOfData Line.nonvanishing witt_lift_primes hb.εpos hb.εle
    (hs ▸ hb.init) D
  exact one_target P F ex

/-- The relative abc inequality at every degree satisfying `Dg`. -/
theorem relativeAbc_of_probes {Dg : ℕ → Prop} (hP : NFProbes Dg) :
    ∀ ε > 0, ∀ d, Dg d → ∃ A, RelativeInequalityAt d ε A :=
  relativeInequality_of_noCase Dg fun F _ _ x hd ε s k hb => noCase_of_probes hP ε s k F x hd hb

/-- **abc over number fields, uniform in the discriminant** (`UniformImpl`), from the open step. -/
theorem uniformImpl_of_probes (hP : NFProbes fun _ => True) : UniformImpl :=
  fun ε hε d => relativeAbc_of_probes hP ε hε d trivial

/-- The degree-bounded form, `d ≤ 6`, from the open step at degrees `≤ 6`. -/
theorem relativeAbc_le_six_of_probes (hP : NFProbes (· ≤ 6)) :
    ∀ ε > 0, ∀ d ≤ 6, ∃ A, RelativeInequalityAt d ε A :=
  fun ε hε d hd => relativeAbc_of_probes hP ε hε d hd

/-- **The open step, in elementary terms** (`NFDataD`, `Divisors.lean`). -/
def NFProbesD (Dg : ℕ → Prop) : Prop :=
  ∀ (ε : ℝ) (s k : ℕ) (F : Type) [Field F] [NumberField F] (x : F),
    Dg (finrank ℚ F) → IsBad ε s k F x →
      ∃ H, ht x ≤ H ∧ ∀ P : Params, P.s = s → P.k = k → P.H = H → Nonempty (NFDataD P ε F)

theorem probes_of_divisors {Dg : ℕ → Prop} (h : NFProbesD Dg) : NFProbes Dg := by
  intro ε s k F _ _ x hd hb
  obtain ⟨H, hH, hdata⟩ := h ε s k F x hd hb
  exact ⟨H, hH, fun P hs hk hHP => (hdata P hs hk hHP).map NFDataD.toNFData⟩

/-- `UniformImpl` from the open step in elementary terms. -/
theorem uniformImpl_of_divisors (h : NFProbesD fun _ => True) : UniformImpl :=
  uniformImpl_of_probes (probes_of_divisors h)

/-- The degree-bounded form, `d ≤ 6`, from the open step in elementary terms at degrees `≤ 6`. -/
theorem relativeAbc_le_six_of_divisors (h : NFProbesD (· ≤ 6)) :
    ∀ ε > 0, ∀ d ≤ 6, ∃ A, RelativeInequalityAt d ε A :=
  relativeAbc_le_six_of_probes (probes_of_divisors h)

end RH.NumberFieldAbc

#print axioms RH.NumberFieldAbc.uniformImpl_of_probes
#print axioms RH.NumberFieldAbc.relativeAbc_le_six_of_probes
#print axioms RH.NumberFieldAbc.uniformImpl_of_divisors
#print axioms RH.NumberFieldAbc.relativeAbc_le_six_of_divisors
#print axioms RH.NumberFieldAbc.witt_lift_primes
#print axioms RH.NumberFieldAbc.certificatesR
