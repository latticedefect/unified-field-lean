-- PORT: from the math.inc Sphere-Packing-Lean corpus, from the lean_clean thesis copy (Lean v4.31), `intake/raw/thesis_rh/lean_clean/ClassicalRH/Vendored/SpherePacking/Dim24/Inequalities/Ineq2/GeOne/DenomReduction/LowerBound.lean`
-- (Lean v4.31 there, v4.33.1 / Mathlib 0df444a here). Tom, 2026-12-24: "Move the dimension 24 proof in too".
-- PORT: every `-- PORT:` line below marks a change from that file; nothing else differs.
-- PORT: `module` dropped (the tree's Vendor files are not on the module system)
import Mathlib.Tactic.Positivity
import Vendor.Whole.Dec14.LeechLattice.SP.Dim24.Inequalities.Ineq2.GeOne.DenomReduction.Numerators  -- PORT: was `public import SpherePacking.Dim24.Inequalities.Ineq2.GeOne.DenomReduction.Numerators`
import Vendor.Whole.Dec14.LeechLattice.SP.Dim24.Inequalities.AppendixA.BLeadingDeltaBounds  -- PORT: was `import SpherePacking.Dim24.Inequalities.AppendixA.BLeadingDeltaBounds`

namespace SPPort  -- PORT: every name of this file is under `SPPort` (no clash with OpenAI's sphere-packing file or the tree)


/-!
# Denominator reduction via `Δ(it).re^2`

Appendix A first bounds the numerator
`(varphi_num (it t) - (432/π^2) * psiS_num (it t)).re`,
then divides by `Δ(it).re ^ 2` using the estimate `Δ(it).re ^ 2 ≤ 1`.
This file isolates that reduction step.

## Main statements
* `ineq2_lowerBound_of_num`
-/

open UpperHalfPlane _root_.UpperHalfPlane  -- PORT: also opens the root namespace (inside `SPPort` a bare name opens only `SPPort.<name>`)

noncomputable section

namespace SpherePacking.Dim24

/--
Denominator reduction: a lower bound on the numerator real part implies the same lower bound for
`(varphi - (432/π^2) * ψS).re` on the imaginary axis.
-/
theorem ineq2_lowerBound_of_num {t : ℝ} (ht0 : 0 < t) {L : ℝ}  -- PORT: dropped `public`
    (hL : 0 ≤ L)
    (hnum :
      L ≤ (varphi_num (it t ht0) - (432 / (Real.pi ^ 2) : ℂ) * psiS_num (it t ht0)).re) :
    L ≤ (varphi (it t ht0) - (432 / (Real.pi ^ 2) : ℂ) * ψS (it t ht0)).re := by
  set d : ℝ := (Δ (it t ht0)).re ^ 2
  have hdpos : 0 < d := by
    have hΔpos : 0 < (Δ (it t ht0)).re := Delta_it_re_pos (t := t) ht0
    simpa [d] using pow_pos hΔpos 2
  have hdle : d ≤ 1 := by
    simpa [d] using (Delta_it_re_sq_le_one (t := t) ht0)
  have hinv_ge_one : (1 : ℝ) ≤ 1 / d := by
    simpa using (one_div_le_one_div_of_le hdpos hdle)
  have hL' : L ≤ L * (1 / d) := by
    simpa [mul_one] using (mul_le_mul_of_nonneg_left hinv_ge_one hL)
  have hnum' :
      L * (1 / d) ≤
        (varphi_num (it t ht0) - (432 / (Real.pi ^ 2) : ℂ) * psiS_num (it t ht0)).re * (1 / d) :=
    mul_le_mul_of_nonneg_right hnum (by positivity)
  have hdiv :
      (varphi (it t ht0) - (432 / (Real.pi ^ 2) : ℂ) * ψS (it t ht0)).re =
        (varphi_num (it t ht0) - (432 / (Real.pi ^ 2) : ℂ) * psiS_num (it t ht0)).re / d := by
    simpa [d] using (ineq2_num_it_re_eq (t := t) (ht0 := ht0))
  have : L ≤
      (varphi_num (it t ht0) - (432 / (Real.pi ^ 2) : ℂ) * psiS_num (it t ht0)).re / d :=
    hL'.trans (hnum'.trans_eq (mul_one_div _ _))  -- PORT: was `by lia`, which fails (v4.33.1 `grind`)
  simpa [hdiv] using this

end SpherePacking.Dim24
end  -- PORT: closes a section left open at the end of the source file, before `end SPPort`

end SPPort  -- PORT: see the namespace line
