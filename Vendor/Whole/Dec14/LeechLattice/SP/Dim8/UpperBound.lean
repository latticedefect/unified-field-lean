-- PORT: from the math.inc Sphere-Packing-Lean corpus, as ported to this pin on 2026-11-02, `intake/raw/plans_2026-11-02/sphere_packing_mathinc/port/SpherePacking/Dim8/UpperBound.lean`
-- (Lean v4.33.1 / Mathlib 0df444a there and here). Tom, 2026-12-24: "Viazovska packing", "Move it in".
-- PORT: every `-- PORT:` line below marks a change from that file; nothing else differs.
-- PORT: `module` dropped (the tree's Vendor files are not on the module system)
import Vendor.Whole.Dec14.LeechLattice.SP.Basic.SpherePacking  -- PORT: was `public import SpherePacking.Basic.SpherePacking`
import Vendor.Whole.Dec14.LeechLattice.SP.Dim8.E8.Packing  -- PORT: was `public import SpherePacking.Dim8.E8.Packing`
import Vendor.Whole.Dec14.LeechLattice.SP.CohnElkies.LPBound  -- PORT: was `import SpherePacking.CohnElkies.LPBound`
import Vendor.Whole.Dec14.LeechLattice.SP.Dim8.ScaledMagic  -- PORT: was `import SpherePacking.Dim8.ScaledMagic`
import Vendor.Whole.Dec14.LeechLattice.SP.Dim8.MagicFunction.g.CohnElkies.ScaledMagic  -- PORT: was `import SpherePacking.Dim8.MagicFunction.g.CohnElkies.ScaledMagic`

namespace SPPort  -- PORT: every name of this file is under `SPPort` (no clash with OpenAI's sphere-packing file or the tree)

/-!
# Upper bound for sphere packing in dimension 8

This file proves an upper bound for `SpherePackingConstant 8` using the Cohn-Elkies linear
programming bound and Viazovska's magic function (after a scaling).

This is the upper-bound direction for `SpherePacking.Dim8.MainTheorem`.

## Main statements
* `SpherePacking.SpherePackingConstant_le_E8Packing_density`
-/

namespace SpherePacking

open scoped FourierTransform ENNReal SchwartzMap _root_.ENNReal _root_.SchwartzMap  -- PORT: also opens the root namespace (inside `SPPort` a bare name opens only `SPPort.<name>`)
open MeasureTheory Real SpherePacking Metric

local notation "ℝ⁸" => EuclideanSpace ℝ (Fin 8)


private theorem scaledMagic_ne_zero : (scaledMagic : 𝓢(ℝ⁸, ℂ)) ≠ 0 := by
  intro h; simpa [scaledMagic_zero] using congrArg (fun f : 𝓢(ℝ⁸, ℂ) => f 0) h

/-!
## The resulting bound
-/

private lemma scaledMagic_ratio_toNNReal :
    (scaledMagic 0).re.toNNReal / (𝓕 (⇑scaledMagic) 0).re.toNNReal = (16 : ℝ≥0∞) := by
  simp [ENNReal.ofNNReal_toNNReal, scaledMagic_zero, fourier_scaledMagic_zero_fun]

private lemma sixteen_mul_volume_ball_half :
    (16 : ℝ≥0∞) * volume (ball (0 : ℝ⁸) (1 / 2 : ℝ)) = ENNReal.ofReal π ^ 4 / 384 := by
  have h384pos : (0 : ℝ) < (384 : ℝ) := by norm_num
  have hpow : ((1 / 2 : ℝ) ^ 8) = (1 / 256 : ℝ) := by norm_num
  calc
    (16 : ℝ≥0∞) * volume (ball (0 : ℝ⁸) (1 / 2 : ℝ))
        = (16 : ℝ≥0∞) *
          (ENNReal.ofReal (1 / 2 : ℝ) ^ 8 * ENNReal.ofReal (π ^ 4 / 24)) := by
          simp [InnerProductSpace.volume_ball_of_dim_even (E := ℝ⁸) (k := 4) (hk := by simp),
            finrank_euclideanSpace, Nat.factorial]
    _ = ENNReal.ofReal ((16 : ℝ) * (((1 / 2 : ℝ) ^ 8) * (π ^ 4 / 24))) := by
          have hinv : (2⁻¹ : ℝ≥0∞) ^ 8 = (2 ^ 8 : ℝ≥0∞)⁻¹ := by
            simpa using (ENNReal.inv_pow (a := (2 : ℝ≥0∞)) (n := 8)).symm
          simp [mul_left_comm, ENNReal.ofReal_mul, (by norm_num : (0 : ℝ) ≤ (16 : ℝ)), hinv]
    _ = ENNReal.ofReal (π ^ 4 / 384 : ℝ) := by
          congr 1
          rw [hpow]
          ring_nf
    _ = ENNReal.ofReal π ^ 4 / 384 := by
          simp [ENNReal.ofReal_div_of_pos h384pos, ENNReal.ofReal_pow Real.pi_pos.le]

/-- Upper bound on `SpherePackingConstant 8` given by the density of the `E8` lattice packing. -/
theorem SpherePackingConstant_le_E8Packing_density :  -- PORT: dropped `public`
    SpherePackingConstant 8 ≤ E8Packing.density := by
  have hLP :
      SpherePackingConstant 8 ≤ (scaledMagic 0).re.toNNReal / (𝓕 (⇑scaledMagic) 0).re.toNNReal *
        volume (ball (0 : ℝ⁸) (1 / 2 : ℝ)) := by
    simpa using
      (LinearProgrammingBound (d := 8) (f := (scaledMagic : 𝓢(ℝ⁸, ℂ))) scaledMagic_ne_zero
        scaledMagic_real' scaledMagic_real_fourier' scaledMagic_cohnElkies₁'
        scaledMagic_cohnElkies₂' (Nat.succ_pos 7))
  calc
    SpherePackingConstant 8 ≤ (16 : ℝ≥0∞) * volume (ball (0 : ℝ⁸) (1 / 2 : ℝ)) := by
      simpa [mul_assoc, scaledMagic_ratio_toNNReal] using hLP
    _ = ENNReal.ofReal π ^ 4 / 384 := sixteen_mul_volume_ball_half
    _ = E8Packing.density := by simpa using (E8Packing_density).symm

end SpherePacking

end SPPort  -- PORT: see the namespace line
