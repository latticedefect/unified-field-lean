-- PORT: from the math.inc Sphere-Packing-Lean corpus, from the lean_clean thesis copy (Lean v4.31), `intake/raw/thesis_rh/lean_clean/ClassicalRH/Vendored/SpherePacking/Dim24/Inequalities/AppendixA/QSeriesMul.lean`
-- (Lean v4.31 there, v4.33.1 / Mathlib 0df444a here). Tom, 2026-12-24: "Move the dimension 24 proof in too".
-- PORT: every `-- PORT:` line below marks a change from that file; nothing else differs.
-- PORT: `module` dropped (the tree's Vendor files are not on the module system)
import Vendor.Whole.Dec14.LeechLattice.SP.Dim24.Inequalities.AppendixA.QSeries  -- PORT: was `public import SpherePacking.Dim24.Inequalities.AppendixA.QSeries`
import Mathlib.Analysis.Normed.Ring.InfiniteSum

namespace SPPort  -- PORT: every name of this file is under `SPPort` (no clash with OpenAI's sphere-packing file or the tree)


/-!
Reusable multiplication lemmas for Appendix A `q`-series.

This file provides a Cauchy-product lemma for `qseries` (via antidiagonals) specialized to
`ℚ`-valued coefficients, mirroring the computations in `appendix.txt` without importing any
additional helper modules.
-/


open scoped BigOperators
open UpperHalfPlane _root_.UpperHalfPlane  -- PORT: also opens the root namespace (inside `SPPort` a bare name opens only `SPPort.<name>`)

namespace SpherePacking.Dim24.AppendixA

noncomputable section

/-- `qseries` multiplication for `ℚ`-valued coefficients, assuming absolute summability. -/
lemma qseries_mul_cast (z : ℍ) (a b : ℕ → ℚ)  -- PORT: dropped `public`
    (ha : Summable (fun n : ℕ => ‖((a n : ℂ) * qterm z n)‖))
    (hb : Summable (fun n : ℕ => ‖((b n : ℂ) * qterm z n)‖)) :
    (qseries (fun n : ℕ => (a n : ℂ)) z) * (qseries (fun n : ℕ => (b n : ℂ)) z) =
      qseries (fun m : ℕ => (conv a b m : ℂ)) z := by
  -- Apply Cauchy product on the term functions.
  let f : ℕ → ℂ := fun n => (a n : ℂ) * qterm z n
  let g : ℕ → ℂ := fun n => (b n : ℂ) * qterm z n
  have hf : Summable (fun n : ℕ => ‖f n‖) := by simpa [f] using ha
  have hg : Summable (fun n : ℕ => ‖g n‖) := by simpa [g] using hb
  have hprod :
      (∑' n : ℕ, f n) * (∑' n : ℕ, g n) =
        ∑' m : ℕ, ∑ p ∈ Finset.antidiagonal m, f p.1 * g p.2 := by
    simpa using (tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm hf hg)
  -- Rewrite the antidiagonal terms.
  have hanti : ∀ m : ℕ,
      (∑ p ∈ Finset.antidiagonal m, f p.1 * g p.2) =
        (conv a b m : ℂ) * qterm z m := by
    intro m
    calc
      (∑ p ∈ Finset.antidiagonal m, f p.1 * g p.2)
          = ∑ p ∈ Finset.antidiagonal m, ((a p.1 : ℂ) * (b p.2 : ℂ)) * qterm z m := by
              refine Finset.sum_congr rfl ?_
              intro p hp
              have hm : p.1 + p.2 = m := by simpa [Finset.mem_antidiagonal] using hp
              dsimp [f, g]
              ring_nf
              simp [qterm_mul, hm, mul_assoc, mul_left_comm, mul_comm]
      _ = (∑ p ∈ Finset.antidiagonal m, (a p.1 : ℂ) * (b p.2 : ℂ)) * qterm z m := by
            simp [Finset.sum_mul, mul_assoc]
      _ = (conv a b m : ℂ) * qterm z m := by simp [conv]
  simpa [qseries, f, g, hanti] using hprod

end

end SpherePacking.Dim24.AppendixA

end SPPort  -- PORT: see the namespace line
