-- PORT: from the math.inc Sphere-Packing-Lean corpus, from the lean_clean thesis copy (Lean v4.31), `intake/raw/thesis_rh/lean_clean/ClassicalRH/Vendored/SpherePacking/Dim24/Inequalities/Ineq2/GeOne/VarphiRealPart.lean`
-- (Lean v4.31 there, v4.33.1 / Mathlib 0df444a here). Tom, 2026-12-24: "Move the dimension 24 proof in too".
-- PORT: every `-- PORT:` line below marks a change from that file; nothing else differs.
-- PORT: `module` dropped (the tree's Vendor files are not on the module system)
import Vendor.Whole.Dec14.LeechLattice.SP.Dim24.Inequalities.AppendixA.Constants  -- PORT: was `public import SpherePacking.Dim24.Inequalities.AppendixA.Constants`
import Vendor.Whole.Dec14.LeechLattice.SP.Dim24.Inequalities.Ineq2.GeOne.AppendixA.Trunc  -- PORT: was `public import SpherePacking.Dim24.Inequalities.Ineq2.GeOne.AppendixA.Trunc`
import Vendor.Whole.Dec14.LeechLattice.SP.Dim24.Inequalities.Ineq2.GeOne.DenomReduction.Numerators  -- PORT: was `public import SpherePacking.Dim24.Inequalities.Ineq2.GeOne.DenomReduction.Numerators`
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Vendor.Whole.Dec14.LeechLattice.SP.Dim24.Inequalities.Ineq2.GeOne.Ineq2Varphi.TailBound  -- PORT: was `import SpherePacking.Dim24.Inequalities.Ineq2.GeOne.Ineq2Varphi.TailBound`

namespace SPPort  -- PORT: every name of this file is under `SPPort` (no clash with OpenAI's sphere-packing file or the tree)


/-!
# Real-part bound for `varphi_num` (t ≥ 1)

On the imaginary axis, the truncation polynomial `varphi_trunc_geOne` is real-valued. We combine
the complex norm bound on `varphi_num - varphi_trunc_geOne` with the inequality
`|(z - a).re| ≤ ‖z - a‖` to obtain a lower bound for `re (varphi_num (it t ...))`.

## Main statements
* `varphi_num_trunc_geOne_re_lower`
-/

open UpperHalfPlane _root_.UpperHalfPlane  -- PORT: also opens the root namespace (inside `SPPort` a bare name opens only `SPPort.<name>`)

noncomputable section

namespace SpherePacking.Dim24


private lemma pow_q_six_eq_pow_r_twelve (t : ℝ) :
    (AppendixA.q t) ^ (6 : ℕ) = (AppendixA.r t) ^ (12 : ℕ) := by
  simpa [AppendixA.q_eq_r_sq] using (pow_mul (AppendixA.r t) 2 6).symm

private lemma varphi_num_trunc_geOne_re_sub_le (t : ℝ) (ht : 1 ≤ t) :
    ‖(varphi_num (it t (lt_of_lt_of_le (by norm_num) ht))
          - ((AppendixA.varphi_trunc_geOne.eval₂ (algebraMap ℚ ℝ) (AppendixA.q t) : ℝ) : ℂ))‖
      ≤ (AppendixA.eps / 2) * (AppendixA.r t) ^ (12 : ℕ) := by
  simpa [pow_q_six_eq_pow_r_twelve (t := t)] using
    (Ineq2Varphi.varphi_num_trunc_geOne_norm_sub_le (t := t) ht)

/-- For `1 ≤ t`, convert the norm bound on `varphi_num - varphi_trunc_geOne` into a lower bound on
`(varphi_num (it t ...)).re`. -/
lemma varphi_num_trunc_geOne_re_lower (t : ℝ) (ht : 1 ≤ t) :  -- PORT: dropped `public`
    (AppendixA.varphi_trunc_geOne.eval₂ (algebraMap ℚ ℝ) (AppendixA.q t))
        - (AppendixA.eps / 2) * (AppendixA.r t) ^ (12 : ℕ)
      ≤ (varphi_num (it t (lt_of_lt_of_le (by norm_num) ht))).re := by
  set z : ℂ := varphi_num (it t (lt_of_lt_of_le (by norm_num) ht))
  set a : ℝ := AppendixA.varphi_trunc_geOne.eval₂ (algebraMap ℚ ℝ) (AppendixA.q t)
  have hnorm :
      ‖z - (a : ℂ)‖ ≤ (AppendixA.eps / 2) * (AppendixA.r t) ^ (12 : ℕ) := by
    simpa [z, a] using (varphi_num_trunc_geOne_re_sub_le (t := t) ht)
  have habs : |z.re - a| ≤ (AppendixA.eps / 2) * (AppendixA.r t) ^ (12 : ℕ) :=
    by
    simpa using (Complex.abs_re_le_norm (z - (a : ℂ))).trans hnorm
  -- `|z.re - a| ≤ δ` implies `a - δ ≤ z.re`.
  exact sub_le_of_abs_sub_le_left habs


end SpherePacking.Dim24
end  -- PORT: closes a section left open at the end of the source file, before `end SPPort`

end SPPort  -- PORT: see the namespace line
