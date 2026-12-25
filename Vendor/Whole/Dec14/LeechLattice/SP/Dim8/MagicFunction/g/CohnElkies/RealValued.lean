-- PORT: from the math.inc Sphere-Packing-Lean corpus, as ported to this pin on 2026-11-02, `intake/raw/plans_2026-11-02/sphere_packing_mathinc/port/SpherePacking/Dim8/MagicFunction/g/CohnElkies/RealValued.lean`
-- (Lean v4.33.1 / Mathlib 0df444a there and here). Tom, 2026-12-24: "Viazovska packing", "Move it in".
-- PORT: every `-- PORT:` line below marks a change from that file; nothing else differs.
-- PORT: `module` dropped (the tree's Vendor files are not on the module system)
import Vendor.Whole.Dec14.LeechLattice.SP.Dim8.MagicFunction.g.Basic  -- PORT: was `public import SpherePacking.Dim8.MagicFunction.g.Basic`
import Vendor.Whole.Dec14.LeechLattice.SP.Dim8.MagicFunction.g.CohnElkies.PureImaginary  -- PORT: was `import SpherePacking.Dim8.MagicFunction.g.CohnElkies.PureImaginary`
import Vendor.Whole.Dec14.LeechLattice.SP.Dim8.MagicFunction.a.Eigenfunction.FourierPermutations  -- PORT: was `import SpherePacking.Dim8.MagicFunction.a.Eigenfunction.FourierPermutations`
import Vendor.Whole.Dec14.LeechLattice.SP.Dim8.MagicFunction.b.Eigenfunction.FourierPermutations  -- PORT: was `import SpherePacking.Dim8.MagicFunction.b.Eigenfunction.FourierPermutations`

namespace SPPort  -- PORT: every name of this file is under `SPPort` (no clash with OpenAI's sphere-packing file or the tree)


/-!
# Real-valuedness of `g`

This file proves that `g` and its Fourier transform are real-valued. These lemmas are part of
blueprint Theorem `thm:g1` / `thm:g`.

## Main statements
* `MagicFunction.g.CohnElkies.g_real`
* `MagicFunction.g.CohnElkies.g_real_fourier`
-/

namespace MagicFunction.g.CohnElkies

open scoped FourierTransform SchwartzMap _root_.SchwartzMap  -- PORT: also opens the root namespace (inside `SPPort` a bare name opens only `SPPort.<name>`)
open Real Complex _root_.Complex  -- PORT: also opens the root namespace (inside `SPPort` a bare name opens only `SPPort.<name>`)

local notation "ℝ⁸" => EuclideanSpace ℝ (Fin 8)

open MagicFunction.FourierEigenfunctions

local notation "FT" => FourierTransform.fourierCLE ℂ (SchwartzMap ℝ⁸ ℂ)

private theorem ofReal_re_eq (z : ℂ) (hz : z.im = 0) : (↑z.re : ℂ) = z :=
  Complex.ext (by simp) (by simp [hz])

/-- The magic function `g` is real-valued. -/
theorem g_real : ∀ x : ℝ⁸, (↑(g x).re : ℂ) = g x := by  -- PORT: dropped `public`
  intro x
  refine ofReal_re_eq (g x) ?_
  simp [g, SchwartzMap.sub_apply, SchwartzMap.smul_apply, smul_eq_mul,
    Complex.sub_im, Complex.mul_im, a_pureImag (x := x), b_pureImag (x := x),
    div_eq_mul_inv, Complex.mul_re]

/-- The Fourier transform `𝓕 g` is real-valued. -/
theorem g_real_fourier : ∀ x : ℝ⁸, (↑((𝓕 g x).re : ℂ)) = (𝓕 g x) := by  -- PORT: dropped `public`
  intro x
  refine ofReal_re_eq (𝓕 g x) ?_
  have hFg : FT g = ((↑π * I) / 8640) • a + (I / (240 * (↑π))) • b := by
    simp [g, map_sub, map_smul, MagicFunction.a.Fourier.eig_a, MagicFunction.b.Fourier.eig_b,
      -FourierTransform.fourierCLE_apply]
  have hF : (𝓕 g) = FT g := by simp
  change ((𝓕 g) x).im = 0
  rw [hF, hFg]
  simp [SchwartzMap.add_apply, SchwartzMap.smul_apply, smul_eq_mul, Complex.add_im, Complex.mul_im,
    a_pureImag (x := x), b_pureImag (x := x), div_eq_mul_inv, Complex.mul_re]

end MagicFunction.g.CohnElkies

end SPPort  -- PORT: see the namespace line
