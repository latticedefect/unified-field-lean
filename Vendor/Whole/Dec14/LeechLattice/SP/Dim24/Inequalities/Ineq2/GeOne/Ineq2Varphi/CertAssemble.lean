-- PORT: from the math.inc Sphere-Packing-Lean corpus, from the lean_clean thesis copy (Lean v4.31), `intake/raw/thesis_rh/lean_clean/ClassicalRH/Vendored/SpherePacking/Dim24/Inequalities/Ineq2/GeOne/Ineq2Varphi/CertAssemble.lean`
-- (Lean v4.31 there, v4.33.1 / Mathlib 0df444a here). Tom, 2026-12-24: "Move the dimension 24 proof in too".
-- PORT: every `-- PORT:` line below marks a change from that file; nothing else differs.
-- PORT: `module` dropped (the tree's Vendor files are not on the module system)
import Vendor.Whole.Dec14.LeechLattice.SP.Dim24.Inequalities.Defs  -- PORT: was `import SpherePacking.Dim24.Inequalities.Defs`
import Vendor.Whole.Dec14.LeechLattice.SP.Dim24.ModularForms.Psi.ImagAxis  -- PORT: was `import SpherePacking.Dim24.ModularForms.Psi.ImagAxis`
import Vendor.Whole.Dec14.LeechLattice.SP.Dim24.Inequalities.AppendixA.EisensteinSeriesBounds  -- PORT: was `import SpherePacking.Dim24.Inequalities.AppendixA.EisensteinSeriesBounds`
import Vendor.Whole.Dec14.LeechLattice.SP.Dim24.Inequalities.AppendixA.ExpBounds  -- PORT: was `import SpherePacking.Dim24.Inequalities.AppendixA.ExpBounds`
import Vendor.Whole.Dec14.LeechLattice.SP.Dim24.Inequalities.AppendixA.BLeadingDeltaBounds  -- PORT: was `import SpherePacking.Dim24.Inequalities.AppendixA.BLeadingDeltaBounds`
import Vendor.Whole.Dec14.LeechLattice.SP.Dim24.Inequalities.AppendixA.BLeadingCoeffs  -- PORT: was `import SpherePacking.Dim24.Inequalities.AppendixA.BLeadingCoeffs`
import Vendor.Whole.Dec14.LeechLattice.SP.Dim24.Inequalities.AppendixA.GeometricTailBounds  -- PORT: was `import SpherePacking.Dim24.Inequalities.AppendixA.GeometricTailBounds`
import Vendor.Whole.Dec14.LeechLattice.SP.Dim24.Inequalities.AppendixA.QSeriesMul  -- PORT: was `import SpherePacking.Dim24.Inequalities.AppendixA.QSeriesMul`
import Vendor.Whole.Dec14.LeechLattice.SP.Dim24.Inequalities.AppendixA.QSeriesSummable  -- PORT: was `import SpherePacking.Dim24.Inequalities.AppendixA.QSeriesSummable`
import Vendor.Whole.Dec14.LeechLattice.SP.Dim24.Inequalities.AppendixA.QSeries  -- PORT: was `import SpherePacking.Dim24.Inequalities.AppendixA.QSeries`
import Vendor.Whole.Dec14.LeechLattice.SP.Dim24.Inequalities.AppendixA.Polynomials.Basic  -- PORT: was `public import SpherePacking.Dim24.Inequalities.AppendixA.Polynomials.Basic`
import Vendor.Whole.Dec14.LeechLattice.SP.Dim24.Inequalities.AppendixA.PolyOfCoeffsLemmas  -- PORT: was `import SpherePacking.Dim24.Inequalities.AppendixA.PolyOfCoeffsLemmas`
import Vendor.Whole.Dec14.LeechLattice.SP.Dim24.Inequalities.AppendixA.AbsBoundQ  -- PORT: was `import SpherePacking.Dim24.Inequalities.AppendixA.AbsBoundQ`
import Vendor.Whole.Dec14.LeechLattice.SP.Dim24.Inequalities.AppendixA.BLeadingNumLowerBound.QSeriesHelpers  -- PORT: was `public import SpherePacking.Dim24.Inequalities.AppendixA.BLeadingNumLowerBound.QSeriesHelpers`
import Vendor.Whole.Dec14.LeechLattice.SP.Dim24.Inequalities.Ineq2.GeOneCoeffs  -- PORT: was `import SpherePacking.Dim24.Inequalities.Ineq2.GeOneCoeffs`
import Vendor.Whole.Dec14.LeechLattice.SP.Dim24.Inequalities.Ineq2.GeOnePsiSnumCert.SumRange  -- PORT: was `import SpherePacking.Dim24.Inequalities.Ineq2.GeOnePsiSnumCert.SumRange`
import Vendor.Whole.Dec14.LeechLattice.SP.Dim24.Inequalities.Ineq2.GeOnePsiSnumCert.VerifyThetaH4  -- PORT: was `import SpherePacking.Dim24.Inequalities.Ineq2.GeOnePsiSnumCert.VerifyThetaH4`
import Vendor.Whole.Dec14.LeechLattice.SP.Dim24.Inequalities.Ineq2.GeOnePsiSnumCert.VerifyH4H2  -- PORT: was `import SpherePacking.Dim24.Inequalities.Ineq2.GeOnePsiSnumCert.VerifyH4H2`
import Mathlib.Analysis.Normed.Algebra.Exponential  -- PORT: was `public import Mathlib.Analysis.Normed.Algebra.Exponential`
import Mathlib.Analysis.Real.Pi.Bounds  -- PORT: was `public import Mathlib.Analysis.Real.Pi.Bounds`
import Mathlib.Data.List.GetD  -- PORT: was `public import Mathlib.Data.List.GetD`
import Mathlib.Topology.Algebra.InfiniteSum.Basic  -- PORT: was `public import Mathlib.Topology.Algebra.InfiniteSum.Basic`
import Mathlib.Topology.Algebra.InfiniteSum.Constructions  -- PORT: was `public import Mathlib.Topology.Algebra.InfiniteSum.Constructions`
import Mathlib.Topology.Algebra.InfiniteSum.Order  -- PORT: was `public import Mathlib.Topology.Algebra.InfiniteSum.Order`
import Mathlib.Topology.Algebra.InfiniteSum.NatInt  -- PORT: was `public import Mathlib.Topology.Algebra.InfiniteSum.NatInt`
import Vendor.Whole.Dec14.LeechLattice.SP.Dim24.Inequalities.Certificate.ZVArith  -- PORT: was `public import SpherePacking.Dim24.Inequalities.Certificate.ZVArith`
import Vendor.Whole.Dec14.LeechLattice.SP.Dim24.Inequalities.Ineq2.GeOne.Ineq2Varphi.CertData  -- PORT: was `import SpherePacking.Dim24.Inequalities.Ineq2.GeOne.Ineq2Varphi.CertData`
import Vendor.Whole.Dec14.LeechLattice.SP.Dim24.Inequalities.AppendixA.Polynomials.CoeffsVarphiInt  -- PORT: was `import SpherePacking.Dim24.Inequalities.AppendixA.Polynomials.CoeffsVarphiInt`

namespace SPPort  -- PORT: every name of this file is under `SPPort` (no clash with OpenAI's sphere-packing file or the tree)


/-!
# Assembling the `varphi_num` truncation certificate

This file packages the list-based certificate identities needed to evaluate the truncation
polynomial `varphi_trunc_geOne` as a finite sum of the certified coefficients `coeffVarphiNum`.

## Main statements
* `varphi_trunc_geOne_eval_eq_sum`
-/

noncomputable section

namespace SpherePacking.Dim24

open SpherePacking.Dim24.CertificateZV

namespace Ineq2Varphi
open AppendixA

lemma coeffVarphiNum_first50 :
    List.ofFn (fun i : Fin 50 => coeffVarphiNum i.1) = AppendixA.varphi_trunc_geOne_coeffs := by
  have hlenL : coeffVarphiNumListZV.length = 50 := by
    simp [coeffVarphiNumListZV, addZV, NVarphi]
  have hcoeff :
      List.ofFn (fun i : Fin 50 => coeffVarphiNum i.1) =
        List.map (fun z : ℤ => (z : ℚ)) coeffVarphiNumListZV := by
    refine List.ext_getElem (by simp [hlenL]) ?_
    intro n hn1 hn2
    have hn : n < NVarphi := by simpa [NVarphi] using hn1
    have hlhs : (List.ofFn (fun i : Fin 50 => coeffVarphiNum i.1))[n] = coeffVarphiNum n := by
      simpa using (List.getElem_ofFn (f := fun i : Fin 50 => coeffVarphiNum i.1) (i := n) hn1)
    have hrhs :
        (List.map (fun z : ℤ => (z : ℚ)) coeffVarphiNumListZV)[n] =
          ((coeffVarphiNumListZV[n]) : ℚ) :=
      List.getElem_map _  -- PORT: was `by simp [List.getElem_map]`; the goal's index proof is `hn`, so `simp` cannot rewrite
    have hcast : (coeffVarphiNum n) = (coeffVarphiNumZV n : ℚ) := coeffVarphiNum_eq_cast n
    have hZ : coeffVarphiNumZV n = coeffVarphiNumListZV[n] := by
      have hnlen : n < coeffVarphiNumListZV.length := by simpa [hlenL, NVarphi] using hn
      have hgetD :
          coeffZV coeffVarphiNumListZV n = coeffVarphiNumListZV[n] := by
        simpa [coeffZV] using
          (List.getD_eq_getElem (l := coeffVarphiNumListZV) (d := (0 : ℤ)) hnlen)
      have hcoeffZ : coeffZV coeffVarphiNumListZV n = coeffVarphiNumZV n :=
        (coeffZV_coeffVarphiNumList_eq (n := n) hn)
      -- eliminate `coeffZV` and conclude
      exact hcoeffZ.symm.trans hgetD
    -- Finish without expanding the `ofFn` list into 50 explicit elements.
    grind only
  calc
    List.ofFn (fun i : Fin 50 => coeffVarphiNum i.1)
        = List.map (fun z : ℤ => (z : ℚ)) coeffVarphiNumListZV := hcoeff
    _ = List.map (fun z : ℤ => (z : ℚ)) varphi_trunc_geOne_coeffsZV := by
          simpa using congrArg (List.map (fun z : ℤ => (z : ℚ))) coeffVarphiNumListZV_eq_expected
    _ = AppendixA.varphi_trunc_geOne_coeffs := by
          simpa using (AppendixA.varphi_trunc_geOne_coeffs_eq_map).symm

/-- Evaluate `varphi_trunc_geOne` at `q t` as a finite sum over the first 50 coefficients. -/
lemma varphi_trunc_geOne_eval_eq_sum (t : ℝ) :  -- PORT: dropped `public`
    (AppendixA.varphi_trunc_geOne.eval₂ (algebraMap ℚ ℝ) (q t)) =
      Finset.sum (Finset.range 50) (fun n => (coeffVarphiNum n : ℝ) * (q t) ^ n) := by
  -- Evaluate the truncation polynomial as a finite sum over its coefficient list.
  have hbase :
      (AppendixA.varphi_trunc_geOne.eval₂ (algebraMap ℚ ℝ) (q t)) =
        Finset.sum (Finset.range AppendixA.varphi_trunc_geOne_coeffs.length) (fun n =>
          (algebraMap ℚ ℝ) (AppendixA.varphi_trunc_geOne_coeffs.getD n 0) * (q t) ^ n) := by
    simpa [AppendixA.varphi_trunc_geOne] using
      (AppendixA.eval₂_polyOfCoeffs_eq_sum_range_getD
        (l := AppendixA.varphi_trunc_geOne_coeffs) (x := q t))
  have hlen : AppendixA.varphi_trunc_geOne_coeffs.length = 50 := by
    simp [AppendixA.varphi_trunc_geOne_coeffs]
  have hcoeffs :
      AppendixA.varphi_trunc_geOne_coeffs = List.ofFn (fun i : Fin 50 => coeffVarphiNum i.1) := by
    simpa using coeffVarphiNum_first50.symm
  -- Rewrite the coefficient list to `List.ofFn` and simplify the `getD` coefficients.
  have hbase' :
      (AppendixA.varphi_trunc_geOne.eval₂ (algebraMap ℚ ℝ) (q t)) =
        Finset.sum (Finset.range 50) (fun n =>
          (algebraMap ℚ ℝ)
              ((List.ofFn (fun i : Fin 50 => coeffVarphiNum i.1)).getD n 0) *
            (q t) ^ n) := by
    simpa [hlen, hcoeffs] using hbase
  -- Replace each `getD` coefficient with `coeffVarphiNum n`.
  have hgetD :
      (Finset.sum (Finset.range 50) fun n =>
          (algebraMap ℚ ℝ)
              ((List.ofFn (fun i : Fin 50 => coeffVarphiNum i.1)).getD n 0) *
            (q t) ^ n)
        =
        Finset.sum (Finset.range 50) (fun n => (coeffVarphiNum n : ℝ) * (q t) ^ n) := by
    refine Finset.sum_congr rfl ?_
    intro n hn
    have hn' : n < 50 := by simpa [Finset.mem_range] using hn
    have hnlen : n < (List.ofFn (fun i : Fin 50 => coeffVarphiNum i.1)).length :=
      lt_of_lt_of_eq hn' (Eq.symm (List.length_ofFn (f := fun i : Fin 50 => coeffVarphiNum i.1)))
    have hget :
        (List.ofFn (fun i : Fin 50 => coeffVarphiNum i.1)).getD n 0 = coeffVarphiNum n := by
      grind only [= List.getD_eq_getElem?_getD, = List.getElem?_ofFn, = Option.getD_some]
    -- Cast to `ℝ` and conclude the termwise equality.
    have hcast : (algebraMap ℚ ℝ) ((List.ofFn (fun i : Fin 50 => coeffVarphiNum i.1)).getD n 0) =
        (coeffVarphiNum n : ℝ) := by
      simpa [hget]
    exact congrArg (fun c : ℝ => c * (q t) ^ n) hcast
  exact hbase'.trans hgetD


end SpherePacking.Dim24.Ineq2Varphi
end  -- PORT: closes a section left open at the end of the source file, before `end SPPort`

end SPPort  -- PORT: see the namespace line
