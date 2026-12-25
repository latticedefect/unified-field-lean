-- PORT: from the math.inc Sphere-Packing-Lean corpus, as ported to this pin on 2026-11-02, `intake/raw/plans_2026-11-02/sphere_packing_mathinc/port/SpherePacking/Dim8/MagicFunction/b/Schwartz/SmoothJ2.lean`
-- (Lean v4.33.1 / Mathlib 0df444a there and here). Tom, 2026-12-24: "Viazovska packing", "Move it in".
-- PORT: every `-- PORT:` line below marks a change from that file; nothing else differs.
-- PORT: `module` dropped (the tree's Vendor files are not on the module system)
import Vendor.Whole.Dec14.LeechLattice.SP.Dim8.MagicFunction.b.Basic  -- PORT: was `public import SpherePacking.Dim8.MagicFunction.b.Basic`
import Vendor.Whole.Dec14.LeechLattice.SP.Dim8.MagicFunction.b.PsiBounds  -- PORT: was `public import SpherePacking.Dim8.MagicFunction.b.PsiBounds`

import Vendor.Whole.Dec14.LeechLattice.SP.Dim8.MagicFunction.b.Schwartz.SmoothJ24Common  -- PORT: was `import SpherePacking.Dim8.MagicFunction.b.Schwartz.SmoothJ24Common`
import Vendor.Whole.Dec14.LeechLattice.SP.MagicFunction.IntegralParametrisationsContinuity  -- PORT: was `import SpherePacking.MagicFunction.IntegralParametrisationsContinuity`

namespace SPPort  -- PORT: every name of this file is under `SPPort` (no clash with OpenAI's sphere-packing file or the tree)

/-!
# Smooth J2

This file proves smoothness/decay bounds for `RealIntegrals.J₂'` by differentiating under the
integral sign.
-/

namespace MagicFunction.b.Schwartz.J2Smooth

noncomputable section

open scoped Interval Manifold Topology UpperHalfPlane _root_.UpperHalfPlane  -- PORT: also opens the root namespace (inside `SPPort` a bare name opens only `SPPort.<name>`)

open Complex Real Set MeasureTheory Filter intervalIntegral _root_.Complex _root_.Set _root_.Filter  -- PORT: also opens the root namespace (inside `SPPort` a bare name opens only `SPPort.<name>`)

open MagicFunction.Parametrisations
open MagicFunction.b.RealIntegrals
open MagicFunction.b.PsiBounds
open SpherePacking.ForMathlib

/-- Smoothness of `J₂'` (the primed radial profile used to define the Schwartz kernel `J₂`).

The prime in `contDiff_J₂'` refers to the function `J₂'`. -/
theorem contDiff_J₂' : ContDiff ℝ (⊤ : ℕ∞) J₂' := by  -- PORT: dropped `public`
  refine
    (SmoothJ24Common.contDiff_of_eq_I0_mul (z := z₂') (c := (1 : ℂ)) (f := J₂')
      (hfEq := ?_) continuous_z₂'
      (fun t => by simpa using (MagicFunction.Parametrisations.im_z₂'_pos_all t))
      (fun t => norm_z₂'_le_two t))
  intro x
  simp [SpherePacking.Integration.SmoothIntegralCommon.I, RealIntegrals.J₂', SmoothJ24Common.coeff,
    SpherePacking.Integration.DifferentiationUnderIntegral.gN,
    SpherePacking.Integration.DifferentiationUnderIntegral.g, mul_assoc, mul_left_comm, mul_comm]

/-- Schwartz-type decay bounds for `J₂'` and its iterated derivatives on `0 ≤ x`.

The prime in `decay_J₂'` refers to the function `J₂'`. -/
theorem decay_J₂' :  -- PORT: dropped `public`
    ∀ (k n : ℕ), ∃ C, ∀ x : ℝ, 0 ≤ x → ‖x‖ ^ k * ‖iteratedFDeriv ℝ n J₂' x‖ ≤ C := by
  refine
    (SmoothJ24Common.decay_of_eq_I0_of_coeff_re_mul (z := z₂') (c := (1 : ℂ)) (f := J₂')
      (hfEq := ?_) continuous_z₂'
      (fun t => by simpa using (MagicFunction.Parametrisations.im_z₂'_pos_all t))
      (fun t => norm_z₂'_le_two t) (fun t => im_z₂'_eq_one t))
  intro x
  simp [SpherePacking.Integration.SmoothIntegralCommon.I, RealIntegrals.J₂', SmoothJ24Common.coeff,
    SpherePacking.Integration.DifferentiationUnderIntegral.gN,
    SpherePacking.Integration.DifferentiationUnderIntegral.g, mul_assoc, mul_left_comm, mul_comm]

end

end MagicFunction.b.Schwartz.J2Smooth

end SPPort  -- PORT: see the namespace line
