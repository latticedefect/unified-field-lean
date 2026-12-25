-- PORT: from the math.inc Sphere-Packing-Lean corpus, as ported to this pin on 2026-11-02, `intake/raw/plans_2026-11-02/sphere_packing_mathinc/port/SpherePacking/Dim8/MagicFunction/g/CohnElkies/TheoremG1.lean`
-- (Lean v4.33.1 / Mathlib 0df444a there and here). Tom, 2026-12-24: "Viazovska packing", "Move it in".
-- PORT: every `-- PORT:` line below marks a change from that file; nothing else differs.
-- PORT: `module` dropped (the tree's Vendor files are not on the module system)

import Vendor.Whole.Dec14.LeechLattice.SP.Dim8.MagicFunction.g.Basic  -- PORT: was `public import SpherePacking.Dim8.MagicFunction.g.Basic`
import Vendor.Whole.Dec14.LeechLattice.SP.Dim8.MagicFunction.g.CohnElkies.RealValued  -- PORT: was `import SpherePacking.Dim8.MagicFunction.g.CohnElkies.RealValued`
import Vendor.Whole.Dec14.LeechLattice.SP.Dim8.MagicFunction.g.CohnElkies.SignConditions  -- PORT: was `import SpherePacking.Dim8.MagicFunction.g.CohnElkies.SignConditions`

namespace SPPort  -- PORT: every name of this file is under `SPPort` (no clash with OpenAI's sphere-packing file or the tree)


/-!
# Cohn-Elkies hypotheses for `g`

This file packages the real-valuedness and sign properties of Viazovska's magic function `g`
needed for the Cohn-Elkies linear programming bound, corresponding to blueprint Theorem `thm:g1`.

This is a lightweight aggregation layer; proofs live in the smaller files.

## Main statements
* `MagicFunction.g.CohnElkies.g_cohnElkies₁`
* `MagicFunction.g.CohnElkies.g_cohnElkies₂`
-/

namespace MagicFunction.g.CohnElkies

open scoped FourierTransform SchwartzMap _root_.SchwartzMap  -- PORT: also opens the root namespace (inside `SPPort` a bare name opens only `SPPort.<name>`)

local notation "ℝ⁸" => EuclideanSpace ℝ (Fin 8)

/-- Cohn-Elkies condition (g1): `g` is nonpositive outside radius `sqrt 2`. -/
theorem g_cohnElkies₁ : ∀ x : ℝ⁸, ‖x‖ ≥ Real.sqrt 2 → (g x).re ≤ 0 := by  -- PORT: dropped `public`
  intro x hx
  have hx2 : (2 : ℝ) ≤ ‖x‖ ^ (2 : ℕ) := by
    have hxSq : (Real.sqrt 2) ^ (2 : ℕ) ≤ ‖x‖ ^ (2 : ℕ) :=
      pow_le_pow_left₀ (Real.sqrt_nonneg 2) (by simpa using hx) 2
    simpa [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)] using hxSq
  exact g_nonpos_of_norm_sq_ge_two x hx2

/-- Cohn-Elkies condition (g2): the Fourier transform `𝓕 g` has nonnegative real part. -/
theorem g_cohnElkies₂ : ∀ x : ℝ⁸, (𝓕 g x).re ≥ 0 := by  -- PORT: dropped `public`
  simpa using fourier_g_nonneg

end MagicFunction.g.CohnElkies

end SPPort  -- PORT: see the namespace line
