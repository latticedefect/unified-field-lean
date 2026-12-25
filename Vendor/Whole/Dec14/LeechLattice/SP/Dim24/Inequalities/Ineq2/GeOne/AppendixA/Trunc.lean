-- PORT: from the math.inc Sphere-Packing-Lean corpus, from the lean_clean thesis copy (Lean v4.31), `intake/raw/thesis_rh/lean_clean/ClassicalRH/Vendored/SpherePacking/Dim24/Inequalities/Ineq2/GeOne/AppendixA/Trunc.lean`
-- (Lean v4.31 there, v4.33.1 / Mathlib 0df444a here). Tom, 2026-12-24: "Move the dimension 24 proof in too".
-- PORT: every `-- PORT:` line below marks a change from that file; nothing else differs.
-- PORT: `module` dropped (the tree's Vendor files are not on the module system)
import Vendor.Whole.Dec14.LeechLattice.SP.Dim24.Inequalities.Defs  -- PORT: was `public import SpherePacking.Dim24.Inequalities.Defs`
import Vendor.Whole.Dec14.LeechLattice.SP.Dim24.ModularForms.Psi.ImagAxis  -- PORT: was `public import SpherePacking.Dim24.ModularForms.Psi.ImagAxis`
import Vendor.Whole.Dec14.LeechLattice.SP.Dim24.Inequalities.AppendixA.EisensteinSeriesBounds  -- PORT: was `public import SpherePacking.Dim24.Inequalities.AppendixA.EisensteinSeriesBounds`
import Vendor.Whole.Dec14.LeechLattice.SP.Dim24.Inequalities.AppendixA.ExpBounds  -- PORT: was `public import SpherePacking.Dim24.Inequalities.AppendixA.ExpBounds`
import Vendor.Whole.Dec14.LeechLattice.SP.Dim24.Inequalities.AppendixA.BLeadingDeltaBounds  -- PORT: was `public import SpherePacking.Dim24.Inequalities.AppendixA.BLeadingDeltaBounds`
import Vendor.Whole.Dec14.LeechLattice.SP.Dim24.Inequalities.AppendixA.BLeadingCoeffs  -- PORT: was `public import SpherePacking.Dim24.Inequalities.AppendixA.BLeadingCoeffs`
import Vendor.Whole.Dec14.LeechLattice.SP.Dim24.Inequalities.AppendixA.GeometricTailBounds  -- PORT: was `public import SpherePacking.Dim24.Inequalities.AppendixA.GeometricTailBounds`
import Vendor.Whole.Dec14.LeechLattice.SP.Dim24.Inequalities.AppendixA.QSeriesMul  -- PORT: was `public import SpherePacking.Dim24.Inequalities.AppendixA.QSeriesMul`
import Vendor.Whole.Dec14.LeechLattice.SP.Dim24.Inequalities.AppendixA.QSeriesSummable  -- PORT: was `public import SpherePacking.Dim24.Inequalities.AppendixA.QSeriesSummable`
import Vendor.Whole.Dec14.LeechLattice.SP.Dim24.Inequalities.AppendixA.QSeries  -- PORT: was `public import SpherePacking.Dim24.Inequalities.AppendixA.QSeries`
import Vendor.Whole.Dec14.LeechLattice.SP.Dim24.Inequalities.AppendixA.Polynomials.Basic  -- PORT: was `public import SpherePacking.Dim24.Inequalities.AppendixA.Polynomials.Basic`
import Vendor.Whole.Dec14.LeechLattice.SP.Dim24.Inequalities.AppendixA.PolyOfCoeffsLemmas  -- PORT: was `public import SpherePacking.Dim24.Inequalities.AppendixA.PolyOfCoeffsLemmas`
import Vendor.Whole.Dec14.LeechLattice.SP.Dim24.Inequalities.AppendixA.AbsBoundQ  -- PORT: was `public import SpherePacking.Dim24.Inequalities.AppendixA.AbsBoundQ`
import Vendor.Whole.Dec14.LeechLattice.SP.Dim24.Inequalities.Ineq2.GeOneCoeffs  -- PORT: was `public import SpherePacking.Dim24.Inequalities.Ineq2.GeOneCoeffs`
import Mathlib.Analysis.Normed.Algebra.Exponential  -- PORT: was `public import Mathlib.Analysis.Normed.Algebra.Exponential`
import Mathlib.Analysis.Real.Pi.Bounds  -- PORT: was `public import Mathlib.Analysis.Real.Pi.Bounds`
import Mathlib.Data.List.GetD  -- PORT: was `public import Mathlib.Data.List.GetD`
import Mathlib.Topology.Algebra.InfiniteSum.Basic  -- PORT: was `public import Mathlib.Topology.Algebra.InfiniteSum.Basic`
import Mathlib.Topology.Algebra.InfiniteSum.Constructions  -- PORT: was `public import Mathlib.Topology.Algebra.InfiniteSum.Constructions`
import Mathlib.Topology.Algebra.InfiniteSum.Order  -- PORT: was `public import Mathlib.Topology.Algebra.InfiniteSum.Order`
import Mathlib.Topology.Algebra.InfiniteSum.NatInt  -- PORT: was `public import Mathlib.Topology.Algebra.InfiniteSum.NatInt`
import Mathlib.Tactic.NormNum

namespace SPPort  -- PORT: every name of this file is under `SPPort` (no clash with OpenAI's sphere-packing file or the tree)

/-!
# Truncation polynomial for `ineq2` (`1 ≤ t` case)

We reuse the cached coefficient list `AppendixA.ineq2_trunc_geOne_coeffs` to define the polynomial
`ineq2_trunc_geOne`.

The auxiliary rational constant `Ineq2GeOneTruncAux.ineq2_trunc_geOne_c0Q` is a uniform lower bound
for the tail polynomial on `0 ≤ x ≤ 1/23`, used later in the positivity check for
`ineq2_trunc_geOne.eval₂ _ (r t) - eps * (r t)^12`.

## Main definitions
* `ineq2_trunc_geOne`
* `Ineq2GeOneTruncAux.ineq2_trunc_geOne_c0Q`

## Main statements
* `Ineq2GeOneTruncAux.ineq2_trunc_geOne_c0Q_pos`
* `Ineq2GeOneTruncAux.one_div_25_lt_ineq2_trunc_geOne_c0Q`
-/

noncomputable section

namespace SpherePacking.Dim24

/-- Truncated polynomial approximation for the inequality in the `t ≥ 1` case.
Paper reference: Appendix A, proof of Lemma `ineq2`, first case. -/
  -- PORT: dropped `@[expose]`
noncomputable def ineq2_trunc_geOne : Polynomial ℚ :=  -- PORT: dropped `public`
  AppendixA.ineq2_trunc_geOne

namespace Ineq2GeOneTruncAux

open AppendixA

/-- A rational lower bound for the tail polynomial on `0 ≤ x ≤ 1/23` (constant term minus tail). -/
  -- PORT: dropped `@[expose]`
def ineq2_trunc_geOne_c0Q : ℚ :=  -- PORT: dropped `public`
  -- `ineq2_trunc_geOne_coeffs = 0 + ... + a₅ X⁵ + X⁶*(...)`.
  (ineq2_trunc_geOne_coeffs.getD 5 0) -
    BleadingCoeffs.cQ * absBoundQ (ineq2_trunc_geOne_coeffs.drop 6) BleadingCoeffs.cQ

/-- Positivity of the lower bound constant `ineq2_trunc_geOne_c0Q`. -/
lemma ineq2_trunc_geOne_c0Q_pos : 0 < ineq2_trunc_geOne_c0Q := by  -- PORT: dropped `public`
  -- Closed rational inequality; `decide` does not reduce far enough on this toolchain.
  set_option maxRecDepth 20000 in
  norm_num [ineq2_trunc_geOne_c0Q, absBoundQ, BleadingCoeffs.cQ, ineq2_trunc_geOne_coeffs]

/-- Convenient explicit bound: `1/25 < ineq2_trunc_geOne_c0Q`. -/
lemma one_div_25_lt_ineq2_trunc_geOne_c0Q : (1 : ℚ) / 25 < ineq2_trunc_geOne_c0Q := by  -- PORT: dropped `public`
  set_option maxRecDepth 20000 in
  norm_num [ineq2_trunc_geOne_c0Q, absBoundQ, BleadingCoeffs.cQ, ineq2_trunc_geOne_coeffs]

end SpherePacking.Dim24.Ineq2GeOneTruncAux
end  -- PORT: closes a section left open at the end of the source file, before `end SPPort`

end SPPort  -- PORT: see the namespace line
