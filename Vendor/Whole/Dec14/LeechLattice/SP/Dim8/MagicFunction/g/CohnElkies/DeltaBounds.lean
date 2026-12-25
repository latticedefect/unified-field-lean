-- PORT: from the math.inc Sphere-Packing-Lean corpus, as ported to this pin on 2026-11-02, `intake/raw/plans_2026-11-02/sphere_packing_mathinc/port/SpherePacking/Dim8/MagicFunction/g/CohnElkies/DeltaBounds.lean`
-- (Lean v4.33.1 / Mathlib 0df444a there and here). Tom, 2026-12-24: "Viazovska packing", "Move it in".
-- PORT: every `-- PORT:` line below marks a change from that file; nothing else differs.
-- PORT: `module` dropped (the tree's Vendor files are not on the module system)
import Vendor.Whole.Dec14.LeechLattice.SP.ModularForms.Delta.Basic  -- PORT: was `public import SpherePacking.ModularForms.Delta.Basic`
import Vendor.Whole.Dec14.LeechLattice.SP.ModularForms.Delta.ImagAxis  -- PORT: was `import SpherePacking.ModularForms.Delta.ImagAxis`

namespace SPPort  -- PORT: every name of this file is under `SPPort` (no clash with OpenAI's sphere-packing file or the tree)


/-!
# Bounds for `Δ⁻¹` near `i∞`

This file proves an exponential growth bound for the inverse modular discriminant `Δ⁻¹` in terms
of `exp (2π * im z)` for `im z` sufficiently large.

## Main statement
* `exists_inv_Delta_bound_exp`

-/

namespace MagicFunction.g.CohnElkies.IntegralReps

open scoped UpperHalfPlane Real _root_.UpperHalfPlane  -- PORT: also opens the root namespace (inside `SPPort` a bare name opens only `SPPort.<name>`)

open UpperHalfPlane Filter _root_.UpperHalfPlane _root_.Filter  -- PORT: also opens the root namespace (inside `SPPort` a bare name opens only `SPPort.<name>`)

/-- Exponential growth bound for `Δ⁻¹` for `im z` sufficiently large. -/
lemma exists_inv_Delta_bound_exp :  -- PORT: dropped `public`
    ∃ C A : ℝ, 0 < C ∧ ∀ z : ℍ, A ≤ z.im → ‖(Δ z)⁻¹‖ ≤ C * Real.exp (2 * π * z.im) := by
  have hBigO :
      (fun τ : ℍ => Real.exp (-2 * π * τ.im)) =O[atImInfty] Delta := by
    simpa using (Delta_isTheta_rexp.2)
  rcases (Asymptotics.isBigO_iff'').1 hBigO with ⟨c, hcpos, hEvent⟩
  rcases (UpperHalfPlane.atImInfty_mem _).1 (by simpa using! hEvent) with ⟨A, hA⟩
  refine ⟨c⁻¹, A, inv_pos.2 hcpos, ?_⟩
  intro z hz
  have hLower : c * Real.exp (-2 * π * z.im) ≤ ‖Δ z‖ := by
    simpa [Delta_apply] using hA z hz
  have ha : 0 < c * Real.exp (-2 * π * z.im) := mul_pos hcpos (Real.exp_pos _)
  have hΔpos : 0 < ‖Δ z‖ := by simpa [norm_pos_iff] using (Δ_ne_zero z)
  calc
    ‖(Δ z)⁻¹‖ = ‖Δ z‖⁻¹ := by simp [norm_inv]
    _ ≤ (c * Real.exp (-2 * π * z.im))⁻¹ := (inv_le_inv₀ hΔpos ha).2 hLower
    _ = c⁻¹ * Real.exp (2 * π * z.im) := by
          simp [mul_inv_rev, Real.exp_neg, mul_assoc, mul_comm]

end MagicFunction.g.CohnElkies.IntegralReps

end SPPort  -- PORT: see the namespace line
