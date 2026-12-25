-- PORT: from the math.inc Sphere-Packing-Lean corpus, as ported to this pin on 2026-11-02, `intake/raw/plans_2026-11-02/sphere_packing_mathinc/port/SpherePacking/Dim8/MagicFunction/g/CohnElkies/AnotherIntegral/ContinuationCommon.lean`
-- (Lean v4.33.1 / Mathlib 0df444a there and here). Tom, 2026-12-24: "Viazovska packing", "Move it in".
-- PORT: every `-- PORT:` line below marks a change from that file; nothing else differs.
-- PORT: `module` dropped (the tree's Vendor files are not on the module system)

import Mathlib.Analysis.Complex.Basic  -- PORT: was `public import Mathlib.Analysis.Complex.Basic`

import Mathlib.Tactic

namespace SPPort  -- PORT: every name of this file is under `SPPort` (no clash with OpenAI's sphere-packing file or the tree)

/-!
# Helper lemma for analytic continuation (`AnotherIntegral`)

To apply
`AnalyticOnNhd.eqOn_of_preconnected_of_frequently_eq`, we need an accumulation point for the set
where we know equality (typically real `u > 2`, accumulating at the complex point `3`).

## Main statement
* `frequently_eq_near_three`
-/

namespace MagicFunction.g.CohnElkies.IntegralReps

open scoped Topology

open Real Complex _root_.Complex  -- PORT: also opens the root namespace (inside `SPPort` a bare name opens only `SPPort.<name>`)

/-! ## Frequently equal packaging -/

/-- If `f` and `g` agree on all real `u > 2`, then `f = g` holds frequently near `3`. -/
lemma frequently_eq_near_three  -- PORT: dropped `public`
    {f g : ℂ → ℂ} (hf : ∀ u : ℝ, 2 < u → f (u : ℂ) = g (u : ℂ)) :
    (∃ᶠ z in 𝓝[≠] (3 : ℂ), f z = g z) := by
  refine (Filter.frequently_iff.2 ?_)
  intro U hU
  rcases mem_nhdsWithin_iff_exists_mem_nhds_inter.1 hU with ⟨V, hVnhds, hVsub⟩
  rcases Metric.mem_nhds_iff.1 hVnhds with ⟨ε, hεpos, hball⟩
  refine ⟨((3 + ε / 2 : ℝ) : ℂ), ?_, by
    simpa using hf (3 + ε / 2) (by nlinarith [hεpos])⟩
  refine hVsub ?_
  refine ⟨hball ?_, ?_⟩
  · have hnorm : ‖(ε / 2 : ℝ)‖ < ε := by
      have hε2 : 0 ≤ (ε / 2 : ℝ) := by positivity [hεpos.le]
      simpa [Real.norm_eq_abs, abs_of_nonneg hε2, abs_of_nonneg hεpos.le] using
        (half_lt_self hεpos)
    simp_all
  · have : (3 + ε / 2 : ℝ) ≠ 3 := by nlinarith [hεpos.ne']
    simpa [Set.mem_compl_iff, Set.mem_singleton_iff] using (show ((3 + ε / 2 : ℝ) : ℂ) ≠ 3 by
      exact_mod_cast this)

end MagicFunction.g.CohnElkies.IntegralReps

end SPPort  -- PORT: see the namespace line
