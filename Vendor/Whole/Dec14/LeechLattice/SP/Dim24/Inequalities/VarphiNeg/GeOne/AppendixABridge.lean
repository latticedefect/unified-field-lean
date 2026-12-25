-- PORT: from the math.inc Sphere-Packing-Lean corpus, from the lean_clean thesis copy (Lean v4.31), `intake/raw/thesis_rh/lean_clean/ClassicalRH/Vendored/SpherePacking/Dim24/Inequalities/VarphiNeg/GeOne/AppendixABridge.lean`
-- (Lean v4.31 there, v4.33.1 / Mathlib 0df444a here). Tom, 2026-12-24: "Move the dimension 24 proof in too".
-- PORT: every `-- PORT:` line below marks a change from that file; nothing else differs.
-- PORT: `module` dropped (the tree's Vendor files are not on the module system)
import Vendor.Whole.Dec14.LeechLattice.SP.Dim24.Inequalities.VarphiNeg.GeOne.Defs  -- PORT: was `public import SpherePacking.Dim24.Inequalities.VarphiNeg.GeOne.Defs`
import Vendor.Whole.Dec14.LeechLattice.SP.Dim24.Inequalities.AppendixA.BLeadingNumLowerBound.QSeriesHelpers  -- PORT: was `public import SpherePacking.Dim24.Inequalities.AppendixA.BLeadingNumLowerBound.QSeriesHelpers`
import Vendor.Whole.Dec14.LeechLattice.SP.Dim24.Inequalities.AppendixA.BLeadingNumLowerBound.Numerators  -- PORT: was `public import SpherePacking.Dim24.Inequalities.AppendixA.BLeadingNumLowerBound.Numerators`

namespace SPPort  -- PORT: every name of this file is under `SPPort` (no clash with OpenAI's sphere-packing file or the tree)


/-!
# Appendix A bridge

Bridge lemmas between the `VarphiNegGeOne` local model and Appendix A's definitions.

Appendix A contains canonical definitions for `varphi_num`, `q`, and the coefficient function
`coeffVarphiNum`. This file records definitional/rewriting facts so the `VarphiNegGeOne` files can
reuse Appendix A lemmas without duplicating the same constructions.
-/

noncomputable section

namespace SpherePacking.Dim24.VarphiNegGeOne

open AppendixA
open UpperHalfPlane _root_.UpperHalfPlane  -- PORT: also opens the root namespace (inside `SPPort` a bare name opens only `SPPort.<name>`)

/-- Rewrite lemma identifying Appendix A's `varphi_num` with `VarphiNegGeOne.varphi_num`. -/
lemma appendixA_varphi_num_eq (z : ℍ) : AppendixA.varphi_num z = varphi_num z := by  -- PORT: dropped `public`
  rfl

/-- Rewrite lemma identifying Appendix A's `q` with `VarphiNegGeOne.q`. -/
lemma appendixA_q_eq (t : ℝ) : AppendixA.q t = q t := by  -- PORT: dropped `public`
  rfl

private lemma appendixA_conv_fun_eq : AppendixA.conv = conv := by
  rfl

private lemma appendixA_coeffE2_fun_eq : AppendixA.coeffE2 = coeffE2 := by
  rfl

private lemma appendixA_coeffE4_fun_eq : AppendixA.coeffE4 = coeffE4 := by
  rfl

private lemma appendixA_coeffE6_fun_eq : AppendixA.coeffE6 = coeffE6 := by
  rfl

private lemma appendixA_coeffE2Sq_fun_eq : AppendixA.coeffE2Sq = coeffE2Sq := by rfl

private lemma appendixA_coeffE4Sq_fun_eq : AppendixA.coeffE4Sq = coeffE4Sq := by rfl

private lemma appendixA_coeffE4Cube_fun_eq : AppendixA.coeffE4Cube = coeffE4Cube := by rfl

private lemma appendixA_coeffE4Fourth_fun_eq : AppendixA.coeffE4Fourth = coeffE4Fourth := by rfl

private lemma appendixA_coeffE6Sq_fun_eq : AppendixA.coeffE6Sq = coeffE6Sq := by rfl

/-- Rewrite lemma identifying Appendix A's `coeffVarphiNum` with `VarphiNegGeOne.coeffVarphiNum`. -/
lemma appendixA_coeffVarphiNum_eq (n : ℕ) :  -- PORT: dropped `public`
    AppendixA.coeffVarphiNum n = coeffVarphiNum n := by
  -- The two definitions differ only by the helper `coeffLin`.
  simp [AppendixA.coeffVarphiNum, coeffVarphiNum, coeffLin_eq_lincomb,
    appendixA_conv_fun_eq, appendixA_coeffE2Sq_fun_eq, appendixA_coeffE4Fourth_fun_eq,
    appendixA_coeffE6Sq_fun_eq, appendixA_coeffE4Cube_fun_eq, appendixA_coeffE4Sq_fun_eq,
    appendixA_coeffE2_fun_eq, appendixA_coeffE4_fun_eq, appendixA_coeffE6_fun_eq]

end SpherePacking.Dim24.VarphiNegGeOne
end  -- PORT: closes a section left open at the end of the source file, before `end SPPort`

end SPPort  -- PORT: see the namespace line
