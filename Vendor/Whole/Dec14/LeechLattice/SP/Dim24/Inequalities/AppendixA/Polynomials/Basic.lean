-- PORT: from the math.inc Sphere-Packing-Lean corpus, from the lean_clean thesis copy (Lean v4.31), `intake/raw/thesis_rh/lean_clean/ClassicalRH/Vendored/SpherePacking/Dim24/Inequalities/AppendixA/Polynomials/Basic.lean`
-- (Lean v4.31 there, v4.33.1 / Mathlib 0df444a here). Tom, 2026-12-24: "Move the dimension 24 proof in too".
-- PORT: every `-- PORT:` line below marks a change from that file; nothing else differs.
-- PORT: `module` dropped (the tree's Vendor files are not on the module system)
import Mathlib.Algebra.Polynomial.Basic  -- PORT: was `public import Mathlib.Algebra.Polynomial.Basic`
import Vendor.Whole.Dec14.LeechLattice.SP.Dim24.Inequalities.AppendixA.BLeadingCoeffs  -- PORT: was `public import SpherePacking.Dim24.Inequalities.AppendixA.BLeadingCoeffs`
import Vendor.Whole.Dec14.LeechLattice.SP.Dim24.Inequalities.AppendixA.Ineq2TruncLeOneCoeffsRigor  -- PORT: was `public import SpherePacking.Dim24.Inequalities.AppendixA.Ineq2TruncLeOneCoeffsRigor`
import Vendor.Whole.Dec14.LeechLattice.SP.Dim24.Inequalities.AppendixA.Polynomials.CoeffsVarphi  -- PORT: was `public import SpherePacking.Dim24.Inequalities.AppendixA.Polynomials.CoeffsVarphi`
import Vendor.Whole.Dec14.LeechLattice.SP.Dim24.Inequalities.AppendixA.Polynomials.CoeffsIneq2  -- PORT: was `public import SpherePacking.Dim24.Inequalities.AppendixA.Polynomials.CoeffsIneq2`
import Vendor.Whole.Dec14.LeechLattice.SP.Dim24.Inequalities.AppendixA.Polynomials.CoeffsBleading  -- PORT: was `public import SpherePacking.Dim24.Inequalities.AppendixA.Polynomials.CoeffsBleading`

namespace SPPort  -- PORT: every name of this file is under `SPPort` (no clash with OpenAI's sphere-packing file or the tree)


/-!
Truncation polynomials from explicit coefficient lists.

This file defines `polyOfCoeffs`, which turns a coefficient list `[a₀, a₁, ...]` into the
polynomial `∑ aₙ X^n`, and instantiates the core truncation polynomials used in Appendix A
(`varphi_trunc_geOne`, `varphi_trunc_leOne`, `ineq2_trunc_geOne`, `ineq2_trunc_leOne`,
`Bleading_trunc`).
-/

namespace SpherePacking.Dim24.AppendixA

noncomputable section

/-- Build a polynomial `∑ a_n X^n` from a coefficient list `[a₀, a₁, ...]`. -/
  -- PORT: dropped `@[expose]`
def polyOfCoeffs : List ℚ → Polynomial ℚ  -- PORT: dropped `public`
  | [] => 0
  | a :: l => Polynomial.C a + Polynomial.X * polyOfCoeffs l

/-- Truncation polynomial for `varphi` used in the `t ≥ 1` part of Appendix A. -/
  -- PORT: dropped `@[expose]`
noncomputable def varphi_trunc_geOne : Polynomial ℚ :=  -- PORT: dropped `public`
  polyOfCoeffs varphi_trunc_geOne_coeffs

/-- Truncation polynomial for `varphi` used in the `t ≤ 1` part of Appendix A. -/
  -- PORT: dropped `@[expose]`
noncomputable def varphi_trunc_leOne : Polynomial ℚ :=  -- PORT: dropped `public`
  polyOfCoeffs varphi_trunc_leOne_coeffs

/-- Truncation polynomial for `ineq2` used in the `t ≥ 1` part of Appendix A. -/
  -- PORT: dropped `@[expose]`
noncomputable def ineq2_trunc_geOne : Polynomial ℚ :=  -- PORT: dropped `public`
  polyOfCoeffs ineq2_trunc_geOne_coeffs

/-- Truncation polynomial for `ineq2` used in the `t ≤ 1` part of Appendix A. -/
  -- PORT: dropped `@[expose]`
noncomputable def ineq2_trunc_leOne : Polynomial ℚ :=  -- PORT: dropped `public`
  polyOfCoeffs ineq2_trunc_leOne_coeffs

/-- Truncation polynomial for `Bleading` used in Appendix A (Lemma `Bleadingterms`). -/
  -- PORT: dropped `@[expose]`
noncomputable def Bleading_trunc : Polynomial ℚ :=  -- PORT: dropped `public`
  polyOfCoeffs Bleading_trunc_coeffs

end

end SpherePacking.Dim24.AppendixA

end SPPort  -- PORT: see the namespace line
