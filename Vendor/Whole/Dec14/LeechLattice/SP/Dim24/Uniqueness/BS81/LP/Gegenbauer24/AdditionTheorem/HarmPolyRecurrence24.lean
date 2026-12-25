-- PORT: from the math.inc Sphere-Packing-Lean corpus, from the lean_clean thesis copy (Lean v4.31), `intake/raw/thesis_rh/lean_clean/ClassicalRH/Vendored/SpherePacking/Dim24/Uniqueness/BS81/LP/Gegenbauer24/AdditionTheorem/HarmPolyRecurrence24.lean`
-- (Lean v4.31 there, v4.33.1 / Mathlib 0df444a here). Tom, 2026-12-24: "Move the dimension 24 proof in too".
-- PORT: every `-- PORT:` line below marks a change from that file; nothing else differs.
-- PORT: `module` dropped (the tree's Vendor files are not on the module system)
import Vendor.Whole.Dec14.LeechLattice.SP.Dim24.Uniqueness.BS81.LP.Gegenbauer24.AdditionTheorem.ZonalPolynomial24  -- PORT: was `public import SpherePacking.Dim24.Uniqueness.BS81.LP.Gegenbauer24.AdditionTheorem.ZonalPolynomial24`
import Vendor.Whole.Dec14.LeechLattice.SP.Dim24.Uniqueness.BS81.LP.Gegenbauer24.Kernel  -- PORT: was `public import SpherePacking.Dim24.Uniqueness.BS81.LP.Gegenbauer24.Kernel`

namespace SPPort  -- PORT: every name of this file is under `SPPort` (no clash with OpenAI's sphere-packing file or the tree)

/-!
# Gegenbauer recurrence for the harmonic zonal kernel (dimension 24)

This file completes the addition-theorem bridge: the zonal polynomial `harmPoly24` extracted from
harmonic projection agrees with the normalized Gegenbauer polynomial `Gegenbauer24`. As a result,
the harmonic Gram kernel `harmKernel24` is a scalar multiple of
`(Gegenbauer24 k).eval (⟪u, v⟫ : ℝ)`.

## Main statements
* `harmKernel24_eq_gegenbauer_eval`
* `zonalKernel24_eq_inv_harmKernelScalar24_mul_harmKernel24`
-/


namespace SpherePacking.Dim24.Uniqueness.BS81.LP.Gegenbauer24.AdditionTheorem
noncomputable section

open scoped RealInnerProductSpace

open Polynomial

local notation "ℝ²⁴" => EuclideanSpace ℝ (Fin 24)

/-- Express `harmKernel24` as a scalar multiple of the normalized Gegenbauer kernel. -/
theorem harmKernel24_eq_gegenbauer_eval  -- PORT: dropped `public`
    (k : ℕ) {u v : ℝ²⁴} (hu : ‖u‖ = (1 : ℝ)) (hv : ‖v‖ = (1 : ℝ)) :
    PSD.ZonalKernel.harmKernel24 k u v =
      (harmKernelScalar24 k) *
        (Gegenbauer24 k).eval (⟪u, v⟫ : ℝ) := by
  simpa [harmPoly24, mul_assoc, mul_left_comm, mul_comm] using
    (harmKernel24_eq_harmPoly24_eval (k := k) (u := u) (v := v) hu hv)

theorem harmKernel24_eq_zonalKernel24
    (k : ℕ) {u v : ℝ²⁴} (hu : ‖u‖ = (1 : ℝ)) (hv : ‖v‖ = (1 : ℝ)) :
    PSD.ZonalKernel.harmKernel24 k u v =
      (harmKernelScalar24 k) *
        zonalKernel24 k u v := by
  simpa [zonalKernel24, mul_assoc] using
    (harmKernel24_eq_gegenbauer_eval (k := k) (u := u) (v := v) hu hv)

/-- Solve for `zonalKernel24` in terms of `harmKernel24` and `harmKernelScalar24`. -/
theorem zonalKernel24_eq_inv_harmKernelScalar24_mul_harmKernel24  -- PORT: dropped `public`
    (k : ℕ) {u v : ℝ²⁴} (hu : ‖u‖ = (1 : ℝ)) (hv : ‖v‖ = (1 : ℝ)) :
    zonalKernel24 k u v =
      (harmKernelScalar24 k)⁻¹ *
        PSD.ZonalKernel.harmKernel24 k u v := by
  have hs : harmKernelScalar24 k ≠ 0 := harmKernelScalar24_ne_zero (k := k)
  have h :=
    (harmKernel24_eq_zonalKernel24 (k := k) (u := u) (v := v) hu hv)
  exact (eq_inv_mul_iff_mul_eq₀ hs).mpr (id (Eq.symm h))

end

end SpherePacking.Dim24.Uniqueness.BS81.LP.Gegenbauer24.AdditionTheorem

end SPPort  -- PORT: see the namespace line
