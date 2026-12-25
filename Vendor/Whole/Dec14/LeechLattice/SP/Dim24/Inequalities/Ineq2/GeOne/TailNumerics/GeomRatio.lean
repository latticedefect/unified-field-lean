-- PORT: from the math.inc Sphere-Packing-Lean corpus, from the lean_clean thesis copy (Lean v4.31), `intake/raw/thesis_rh/lean_clean/ClassicalRH/Vendored/SpherePacking/Dim24/Inequalities/Ineq2/GeOne/TailNumerics/GeomRatio.lean`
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
import Mathlib.Tactic.Positivity
import Vendor.Whole.Dec14.LeechLattice.SP.Dim24.Inequalities.AppendixA.QSeriesTailBounds  -- PORT: was `import SpherePacking.Dim24.Inequalities.AppendixA.QSeriesTailBounds`
import Vendor.Whole.Dec14.LeechLattice.SP.Dim24.Inequalities.AppendixA.RSeriesTailBounds  -- PORT: was `import SpherePacking.Dim24.Inequalities.AppendixA.RSeriesTailBounds`

namespace SPPort  -- PORT: every name of this file is under `SPPort` (no clash with OpenAI's sphere-packing file or the tree)


/-!
# Geometric ratio bounds for tail estimates

This file provides a small interface for the geometric-ratio bounds used downstream in the
`GeOne` tail numerics, mostly as wrappers around the canonical Appendix A lemmas.
-/

noncomputable section

namespace SpherePacking.Dim24

open AppendixA

/-! ## Geometric ratio bounds -/

/-- Wrapper for the Appendix A bound `powGeomRatio q 20 50 ≤ 1/2` under `q ≤ 1/535`. -/
lemma powGeomRatio_q_le_half_of_q_le_one_div_535 {q' : ℝ}  -- PORT: dropped `public`
    (hq : q' ≤ (1 : ℝ) / 535) :
    AppendixA.powGeomRatio q' 20 50 ≤ (1 : ℝ) / 2 := by
  exact AppendixA.powGeomRatio_q_le_half_of_q_le_one_div_535 (q' := q') hq

/-- Wrapper for the Appendix A bound `powGeomRatio r 20 100 ≤ 1/2` under `r ≤ 1/23`. -/
lemma powGeomRatio_r_le_half_of_r_le_one_div_23 {r' : ℝ}  -- PORT: dropped `public`
    (hr : r' ≤ (1 : ℝ) / 23) :
    AppendixA.powGeomRatio r' 20 100 ≤ (1 : ℝ) / 2 :=
  AppendixA.powGeomRatio_r_le_half_of_r_le_one_div_23 (r' := r') hr

lemma powGeomRatio_one_div_23_27_100_le_half :
    AppendixA.powGeomRatio ((1 : ℝ) / 23) 27 100 ≤ (1 : ℝ) / 2 := by
  norm_num [AppendixA.powGeomRatio]

/-- Variant of the geometric ratio bound for exponent `27`, under `r ≤ 1/23`. -/
lemma powGeomRatio_r_le_half_of_r_le_one_div_23_27 {r' : ℝ}  -- PORT: dropped `public`
    (hr : r' ≤ (1 : ℝ) / 23) :
    AppendixA.powGeomRatio r' 27 100 ≤ (1 : ℝ) / 2 := by
  exact (AppendixA.powGeomRatio_mono_left (q := r') (q' := (1 : ℝ) / 23) hr 27 100).trans
    powGeomRatio_one_div_23_27_100_le_half

/--
Certified rational inequality used in the `varphi` tail estimate: the explicit constant is
`< eps/2`.
-/
lemma const_varphi_tail_lt_half_eps :  -- PORT: dropped `public`
    ((2 : ℚ) * (513200655360 : ℚ) * (51 : ℚ) ^ (20 : ℕ) * ((1 : ℚ) / 535) ^ (44 : ℕ)) <
      ((10 : ℚ) ^ (-50 : ℤ)) / 2 := by
  set_option maxRecDepth 6000 in
  norm_num

/--
Certified rational inequality used in the `ψS` tail estimate (exponent `20`): the explicit constant
is `< eps/2`.
-/
lemma const_psi_tail_lt_half_eps :  -- PORT: dropped `public`
    ((2 : ℚ) * ((44 : ℚ) * (16 : ℚ) * (24 : ℚ) ^ (7 : ℕ)) * (101 : ℚ) ^ (20 : ℕ) *
        ((1 : ℚ) / 23) ^ (88 : ℕ)) <
      ((10 : ℚ) ^ (-50 : ℤ)) / 2 := by
  set_option maxRecDepth 6000 in
  norm_num

/--
Certified rational inequality used in the `ψS` tail estimate (exponent `27`): the explicit constant
is `< eps/2`.
-/
lemma const_psi27_tail_lt_half_eps :  -- PORT: dropped `public`
    ((2 : ℚ) * ((44 : ℚ) * (16 : ℚ) ^ (8 : ℕ)) * (101 : ℚ) ^ (27 : ℕ) *
        ((1 : ℚ) / 23) ^ (88 : ℕ)) <
      ((10 : ℚ) ^ (-50 : ℤ)) / 2 := by
  set_option maxRecDepth 6000 in
  norm_num


end SpherePacking.Dim24
end  -- PORT: closes a section left open at the end of the source file, before `end SPPort`

end SPPort  -- PORT: see the namespace line
