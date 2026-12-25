-- PORT: from the math.inc Sphere-Packing-Lean corpus, from the lean_clean thesis copy (Lean v4.31), `intake/raw/thesis_rh/lean_clean/ClassicalRH/Vendored/SpherePacking/Dim24/Uniqueness/BS81/LP/Thm13Certificate.lean`
-- (Lean v4.31 there, v4.33.1 / Mathlib 0df444a here). Tom, 2026-12-24: "Move the dimension 24 proof in too".
-- PORT: every `-- PORT:` line below marks a change from that file; nothing else differs.
-- PORT: `module` dropped (the tree's Vendor files are not on the module system)
import Vendor.Whole.Dec14.LeechLattice.SP.Dim24.Uniqueness.BS81.LP.Delsarte  -- PORT: was `public import SpherePacking.Dim24.Uniqueness.BS81.LP.Delsarte`
import Vendor.Whole.Dec14.LeechLattice.SP.Dim24.Uniqueness.BS81.LP.F24  -- PORT: was `public import SpherePacking.Dim24.Uniqueness.BS81.LP.F24`
import Vendor.Whole.Dec14.LeechLattice.SP.Dim24.Uniqueness.BS81.LP.Gegenbauer24.F24Coefficients  -- PORT: was `public import SpherePacking.Dim24.Uniqueness.BS81.LP.Gegenbauer24.F24Coefficients`
import Vendor.Whole.Dec14.LeechLattice.SP.Dim24.Uniqueness.BS81.LP.Gegenbauer24.DualCertificate  -- PORT: was `import SpherePacking.Dim24.Uniqueness.BS81.LP.Gegenbauer24.DualCertificate`
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

namespace SPPort  -- PORT: every name of this file is under `SPPort` (no clash with OpenAI's sphere-packing file or the tree)

/-!
# BS81 Theorem 13: the dual certificate for `f24`

We define the constant `a0_24` (the `k = 0` coefficient in the normalized Gegenbauer expansion of
`f24`) and assemble the Delsarte dual certificate `IsDelsarteDual24 f24 a0_24`. We also record
the evaluation `f24(1) / a0_24 = 196560`.

## Main definitions
* `a0_24`

## Main statements
* `f24_eval_one_div_a0_24`
* `isDelsarteDual24_f24`
-/

namespace SpherePacking.Dim24.Uniqueness.BS81.LP
noncomputable section

/-!
## The constant `a0`
-/

/-- The `k = 0` coefficient in the normalized Gegenbauer expansion of `f24`. -/
def a0_24 : ℝ := f24GegenbauerCoeff 0  -- PORT: dropped `@[expose]`, dropped `public`

lemma a0_24_eq : a0_24 = (15 / 1490944 : ℝ) := by
  simpa [a0_24] using f24GegenbauerCoeff_zero

/-- The constant `a0_24` is positive. -/
lemma a0_24_pos : 0 < a0_24 := by  -- PORT: dropped `public`
  -- `a0_24` is an explicit positive rational number.
  rw [a0_24_eq]
  norm_num

/-- The normalized value `f24(1) / a0_24`, equal to `196560`. -/
lemma f24_eval_one_div_a0_24 :  -- PORT: dropped `public`
    (Uniqueness.BS81.f24).eval (1 : ℝ) / a0_24 = 196560 := by
  -- Compute both sides explicitly.
  -- `f24.eval 1 = 2025/1024` (proved in `LP/F24.lean`).
  -- The ratio is `196560`.
  simp [a0_24_eq]
  norm_num

/-!
## The dual certificate
-/

/-- The Delsarte dual certificate `IsDelsarteDual24 f24 a0_24`. -/
theorem isDelsarteDual24_f24 :  -- PORT: dropped `public`
    Uniqueness.BS81.IsDelsarteDual24 (Uniqueness.BS81.f24) a0_24 := by
  have hf24 :
      (Uniqueness.BS81.f24 : Polynomial ℝ) =
        gegenbauerExpansion 10 f24GegenbauerCoeff := by
    -- `gegenbauerExpansion 10` is exactly the `range 11` sum.
    simpa [gegenbauerExpansion] using f24_eq_sum_coeff_mul_gegenbauer24
  simpa [a0_24, hf24] using
    (isDelsarteDual24_of_gegenbauerExpansion (N := 10) (a := f24GegenbauerCoeff)
      (fun k _hk => f24GegenbauerCoeff_nonneg k))

end

end SpherePacking.Dim24.Uniqueness.BS81.LP

end SPPort  -- PORT: see the namespace line
