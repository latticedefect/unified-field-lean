-- PORT: from the math.inc Sphere-Packing-Lean corpus, as ported to this pin on 2026-11-02, `intake/raw/plans_2026-11-02/sphere_packing_mathinc/port/SpherePacking/ForMathlib/FourierPhase.lean`
-- (Lean v4.33.1 / Mathlib 0df444a there and here). Tom, 2026-12-24: "Viazovska packing", "Move it in".
-- PORT: every `-- PORT:` line below marks a change from that file; nothing else differs.
-- PORT: `module` dropped (the tree's Vendor files are not on the module system)

import Mathlib.Analysis.Normed.Group.Defs  -- PORT: was `public import Mathlib.Analysis.Normed.Group.Defs`
import Mathlib.Analysis.InnerProductSpace.Defs  -- PORT: was `public import Mathlib.Analysis.InnerProductSpace.Defs`
import Mathlib.Data.Complex.Basic  -- PORT: was `public import Mathlib.Data.Complex.Basic`
import Mathlib.Data.Real.Basic  -- PORT: was `public import Mathlib.Data.Real.Basic`
import Mathlib.Order.Filter.Basic  -- PORT: was `public import Mathlib.Order.Filter.Basic`
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic  -- PORT: was `public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic`
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef  -- PORT: was `public import Mathlib.MeasureTheory.Measure.MeasureSpaceDef`
import Mathlib.MeasureTheory.OuterMeasure.AE  -- PORT: was `public import Mathlib.MeasureTheory.OuterMeasure.AE`

import Mathlib.Analysis.InnerProductSpace.Continuous
import Mathlib.Analysis.Complex.Trigonometric  -- PORT: was `public import Mathlib.Analysis.Complex.Trigonometric`
import Mathlib.MeasureTheory.Function.StronglyMeasurable.AEStronglyMeasurable  -- PORT: was `public import Mathlib.MeasureTheory.Function.StronglyMeasurable.AEStronglyMeasurable`

namespace SPPort  -- PORT: every name of this file is under `SPPort` (no clash with OpenAI's sphere-packing file or the tree)

/-!
# Fourier phase factor

Many permutation and integrability arguments multiply an integrable Gaussian-type function by the
bounded phase `x ↦ cexp (↑(-2 * (π * ⟪x, w⟫)) * I)`.

This file collects boilerplate measurability and norm facts about that phase so dimension-specific
developments do not duplicate them.
-/

namespace SpherePacking.ForMathlib

open scoped RealInnerProductSpace Topology

open MeasureTheory Complex Real Filter _root_.Complex _root_.Filter  -- PORT: also opens the root namespace (inside `SPPort` a bare name opens only `SPPort.<name>`)

noncomputable section

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- The phase factor `exp (i * real)` has norm `1`. -/
lemma norm_phase_eq_one (w x : V) :  -- PORT: dropped `public`
    ‖cexp (↑(-2 * (π * ⟪x, w⟫)) * Complex.I)‖ = (1 : ℝ) := by
  simpa using (Complex.norm_exp_ofReal_mul_I (-2 * (π * ⟪x, w⟫)))

/-- Multiplying by the phase factor preserves the norm. -/
lemma norm_phase_mul (w : V) (x : V) (z : ℂ) :  -- PORT: dropped `public`
    ‖cexp (↑(-2 * (π * ⟪x, w⟫)) * Complex.I) * z‖ = ‖z‖ := by
  simpa [norm_mul] using congrArg (fun r : ℝ => r * ‖z‖) (norm_phase_eq_one w x)

section

variable [MeasureSpace V] [BorelSpace V]

/-- The phase factor is a.e. strongly measurable with respect to Lebesgue measure. -/
lemma aestronglyMeasurable_phase (w : V) :  -- PORT: dropped `public`
    AEStronglyMeasurable (fun x : V ↦ cexp (↑(-2 * (π * ⟪x, w⟫)) * Complex.I))
      (volume : Measure V) := by
  have hcont : Continuous fun x : V => cexp (↑(-2 * (π * ⟪x, w⟫)) * Complex.I) := by continuity
  simpa using hcont.aestronglyMeasurable

end

section

variable [MeasureSpace V]

/-- Almost everywhere, the phase factor has norm at most `1`. -/
lemma ae_norm_phase_le_one (w : V) :  -- PORT: dropped `public`
    (∀ᵐ x : V ∂(volume : Measure V),
      ‖cexp (↑(-2 * (π * ⟪x, w⟫)) * Complex.I)‖ ≤ (1 : ℝ)) :=
  Filter.Eventually.of_forall (fun x => (norm_phase_eq_one (w := w) (x := x)).le)

end

end

end SpherePacking.ForMathlib

end SPPort  -- PORT: see the namespace line
