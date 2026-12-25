-- PORT: from the math.inc Sphere-Packing-Lean corpus, from the lean_clean thesis copy (Lean v4.31), `intake/raw/thesis_rh/lean_clean/ClassicalRH/Vendored/SpherePacking/Dim24/Inequalities/Defs.lean`
-- (Lean v4.31 there, v4.33.1 / Mathlib 0df444a here). Tom, 2026-12-24: "Move the dimension 24 proof in too".
-- PORT: every `-- PORT:` line below marks a change from that file; nothing else differs.
-- PORT: `module` dropped (the tree's Vendor files are not on the module system)
import Vendor.Whole.Dec14.LeechLattice.SP.Dim24.ModularForms.Varphi  -- PORT: was `public import SpherePacking.Dim24.ModularForms.Varphi`
import Vendor.Whole.Dec14.LeechLattice.SP.Dim24.ModularForms.Psi.Defs  -- PORT: was `public import SpherePacking.Dim24.ModularForms.Psi.Defs`

namespace SPPort  -- PORT: every name of this file is under `SPPort` (no clash with OpenAI's sphere-packing file or the tree)


/-!
# Basic definitions for imaginary-axis inequalities (Dim24)

This file isolates the upper-half-plane points `it` and `i/t`, and the Laplace kernel `B(t)` used
in the dimension-24 imaginary-axis inequalities.

## Main definitions
* `iOverT`
* `BKernel`

## Main statements
* `S_smul_it`

Paper reference: `dim_24.tex`, Appendix A and Section 4.
-/


open UpperHalfPlane _root_.UpperHalfPlane  -- PORT: also opens the root namespace (inside `SPPort` a bare name opens only `SPPort.<name>`)

noncomputable section

namespace SpherePacking.Dim24

/-- The point `i/t` in the upper half-plane. -/
  -- PORT: dropped `@[expose]`
def iOverT (t : ℝ) (ht : 0 < t) : ℍ :=  -- PORT: dropped `public`
  it (t := 1 / t) (by simpa using (one_div_pos.2 ht))

/-- The modular group element `S` sends `i t` to `i / t`. -/
lemma S_smul_it (t : ℝ) (ht : 0 < t) :  -- PORT: dropped `public`
    ModularGroup.S • it t ht = iOverT t ht := by
  have ht0 : (t : ℂ) ≠ 0 := by
    exact_mod_cast (ne_of_gt ht)
  rw [UpperHalfPlane.modular_S_smul]
  ext1
  have hinv : (-((Complex.I : ℂ) * (t : ℂ)))⁻¹ = (Complex.I : ℂ) * (t : ℂ)⁻¹ := by
    simp [mul_comm]
  simp [iOverT, it, one_div, hinv]

/-- The kernel `B(t)` from the Laplace representation of `\hat f` (paper Section 4). -/
  -- PORT: dropped `@[expose]`
def BKernel (t : ℝ) (ht : 0 < t) : ℂ :=  -- PORT: dropped `public`
  ((Real.pi : ℂ) / (28304640 : ℂ)) * (t : ℂ) ^ 10 * varphi (iOverT t ht)
    + (1 / ((65520 : ℂ) * (Real.pi : ℂ))) * ψI (it t ht)

end SpherePacking.Dim24
end  -- PORT: closes a section left open at the end of the source file, before `end SPPort`

end SPPort  -- PORT: see the namespace line
