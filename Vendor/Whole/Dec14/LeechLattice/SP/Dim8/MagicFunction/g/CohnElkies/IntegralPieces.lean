-- PORT: from the math.inc Sphere-Packing-Lean corpus, as ported to this pin on 2026-11-02, `intake/raw/plans_2026-11-02/sphere_packing_mathinc/port/SpherePacking/Dim8/MagicFunction/g/CohnElkies/IntegralPieces.lean`
-- (Lean v4.33.1 / Mathlib 0df444a there and here). Tom, 2026-12-24: "Viazovska packing", "Move it in".
-- PORT: every `-- PORT:` line below marks a change from that file; nothing else differs.
-- PORT: `module` dropped (the tree's Vendor files are not on the module system)
import Vendor.Whole.Dec14.LeechLattice.SP.Dim8.MagicFunction.a.Basic  -- PORT: was `import SpherePacking.Dim8.MagicFunction.a.Basic`
import Vendor.Whole.Dec14.LeechLattice.SP.Dim8.MagicFunction.b.Basic  -- PORT: was `import SpherePacking.Dim8.MagicFunction.b.Basic`
import Mathlib.Analysis.Complex.Trigonometric  -- PORT: was `public import Mathlib.Analysis.Complex.Trigonometric`
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic  -- PORT: was `public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic`
import Mathlib.Data.Matrix.Mul  -- PORT: was `public import Mathlib.Data.Matrix.Mul`

namespace SPPort  -- PORT: every name of this file is under `SPPort` (no clash with OpenAI's sphere-packing file or the tree)


/-!
# Trigonometric helper lemmas for the `g` integrals

These isolate the algebraic and trigonometric manipulations needed to factor out the term
`sin(π u / 2)^2` from the vertical-segment pieces of the defining integrals of `a'` and `b'`.

## Main statements
* `MagicFunction.g.CohnElkies.Trig.two_sub_exp_pi_mul_I_sub_exp_neg_pi_mul_I`
* `MagicFunction.g.CohnElkies.Trig.two_sub_two_cos_eq_four_sin_sq`
-/

namespace MagicFunction.g.CohnElkies

open scoped BigOperators
open MeasureTheory Real Complex intervalIntegral _root_.Complex  -- PORT: also opens the root namespace (inside `SPPort` a bare name opens only `SPPort.<name>`)

noncomputable section

namespace Trig

/-- Rewrite `2 - exp(π u i) - exp(-π u i)` as `2 - 2 cos(π u)`. -/
lemma two_sub_exp_pi_mul_I_sub_exp_neg_pi_mul_I (u : ℝ) :  -- PORT: dropped `public`
    (2 : ℂ) - Complex.exp (((π * u : ℝ) : ℂ) * Complex.I) -
        Complex.exp (-(((π * u : ℝ) : ℂ) * Complex.I)) =
      ((2 - 2 * Real.cos (π * u) : ℝ) : ℂ) := by
  set z : ℂ := ((π * u : ℝ) : ℂ)
  have hcos : Complex.exp (z * Complex.I) + Complex.exp (-(z * Complex.I)) =
      (2 : ℂ) * Complex.cos z := by
    simpa [neg_mul] using (Complex.two_cos (x := z)).symm
  calc
    (2 : ℂ) - Complex.exp (z * Complex.I) - Complex.exp (-(z * Complex.I)) =
        (2 : ℂ) - (Complex.exp (z * Complex.I) + Complex.exp (-(z * Complex.I))) := by
          simpa using sub_sub (2 : ℂ) (Complex.exp (z * Complex.I)) (Complex.exp (-(z * Complex.I)))
    _ = (2 : ℂ) - (2 : ℂ) * Complex.cos z := by simp [hcos]
    _ = ((2 - 2 * Real.cos (π * u) : ℝ) : ℂ) := by simp [z, sub_eq_add_neg]

/-- Rewrite `2 - 2 cos(π u)` as `4 sin(π u / 2)^2`. -/
lemma two_sub_two_cos_eq_four_sin_sq (u : ℝ) :  -- PORT: dropped `public`
    (2 - 2 * Real.cos (π * u) : ℝ) = 4 * (Real.sin (π * u / 2)) ^ (2 : ℕ) := by
  have hsin : (Real.sin (π * u / 2)) ^ (2 : ℕ) = 1 / 2 - Real.cos (π * u) / 2 := by
    have : (2 : ℝ) * (π * u / 2) = π * u := by ring
    simpa [pow_two, this] using (Real.sin_sq_eq_half_sub (x := π * u / 2))
  calc
    (2 - 2 * Real.cos (π * u) : ℝ) = 4 * (1 / 2 - Real.cos (π * u) / 2) := by ring
    _ = 4 * (Real.sin (π * u / 2)) ^ (2 : ℕ) := by simp [hsin]

end Trig

end

end MagicFunction.g.CohnElkies

end SPPort  -- PORT: see the namespace line
