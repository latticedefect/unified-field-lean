import Vendor.P2M.Definitions.Def_SpherePacking
-- PORT: MetricCodes.lean imports the sphere-packing file of its source repository. The tree holds that file's
-- definitions as Vendor.P2M.Definitions.Def_SpherePacking; the four results below, which MetricCodes.lean uses
-- (Part01, Part03), are stated here at the names MetricCodes.lean uses. Two are proved here; the two whose proofs
-- are in the source repository's sphere-packing file and are not on disk keep their statements with `sorry`.

set_option autoImplicit false

noncomputable section

open Filter

namespace CohnElkies

/-- The binary exponent `½ log₂ (2π/e)` as a quotient of natural logarithms. -/
theorem criticalBinaryExponent_eq_log_div :
    criticalBinaryExponent =
      Real.log (2 * Real.pi / Real.exp 1) / (2 * Real.log 2) := by
  unfold criticalBinaryExponent
  rw [Real.logb]
  ring

/-- The Cohn–Elkies radial linear program decays like `2 ^ (-(criticalBinaryExponent + o(1)) n)`. -/
theorem exists_manuscriptBinaryIsLittleO :
    ∃ e : ℕ → ℝ,
      e =o[atTop] (fun _ => (1 : ℝ)) ∧
      ∀ᶠ n : ℕ in atTop,
        linearProgram n =
          (2 : ℝ) ^ (-(criticalBinaryExponent + e n) * (n : ℝ)) := by
  -- PORT: proof does not compile at this pin: the proof is in the source repository's sphere-packing file, not on disk
  sorry

end CohnElkies

namespace SpherePacking

/-- Rescaling a packing leaves its upper density unchanged. -/
theorem rescale_upper_packing_density {d : ℕ} (S : SpherePacking d) {c : ℝ} (hc : 0 < c) :
    (S.rescaleConfiguration hc).upperPackingDensity = S.upperPackingDensity := by
  unfold SpherePacking.upperPackingDensity
  have h : (S.rescaleConfiguration hc).densityInsideRadius =
      S.densityInsideRadius ∘ (fun R : ℝ => R / c) := by
    funext R
    exact rescale_local_packing_density_radius S hc R
  rw [h, Filter.limsup_comp, Filter.map_div_atTop_eq c hc]

end SpherePacking

namespace PackingBounds.PackingBridge

/-- The Cohn–Elkies bound: in dimension `n ≥ 1` the sphere packing constant is at most the radial linear
program. -/
theorem sphere_packing_le_radial_linear_program_ennreal {n : ℕ} (hn : 0 < n) :
    SpherePackingConstant n ≤ ENNReal.ofReal (CohnElkies.linearProgram n) := by
  -- PORT: proof does not compile at this pin: the proof is in the source repository's sphere-packing file, not on disk
  sorry

end PackingBounds.PackingBridge

end
