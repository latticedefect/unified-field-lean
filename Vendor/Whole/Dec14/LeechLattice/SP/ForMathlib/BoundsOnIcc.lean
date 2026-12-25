-- PORT: from the math.inc Sphere-Packing-Lean corpus, as ported to this pin on 2026-11-02, `intake/raw/plans_2026-11-02/sphere_packing_mathinc/port/SpherePacking/ForMathlib/BoundsOnIcc.lean`
-- (Lean v4.33.1 / Mathlib 0df444a there and here). Tom, 2026-12-24: "Viazovska packing", "Move it in".
-- PORT: every `-- PORT:` line below marks a change from that file; nothing else differs.
-- PORT: `module` dropped (the tree's Vendor files are not on the module system)

import Mathlib.Topology.Instances.Real.Lemmas  -- PORT: was `public import Mathlib.Topology.Instances.Real.Lemmas`
import Mathlib.Order.Interval.Set.UnorderedInterval  -- PORT: was `public import Mathlib.Order.Interval.Set.UnorderedInterval`

namespace SPPort  -- PORT: every name of this file is under `SPPort` (no clash with OpenAI's sphere-packing file or the tree)

/-!
# Bounds on compact intervals

This file provides simple existence lemmas for upper and lower bounds of continuous real
functions on compact intervals in `ℝ`.

## Main statements
* `SpherePacking.ForMathlib.exists_upper_bound_on_Icc`
* `SpherePacking.ForMathlib.exists_upper_bound_on_uIoc`
* `SpherePacking.ForMathlib.exists_lower_bound_pos_on_Icc`
-/

namespace SpherePacking.ForMathlib

open Set _root_.Set  -- PORT: also opens the root namespace (inside `SPPort` a bare name opens only `SPPort.<name>`)
open scoped Interval

/-- A continuous function on `Icc a b` admits a (global) upper bound on that interval. -/
lemma exists_upper_bound_on_Icc {g : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)  -- PORT: dropped `public`
    (hg : ContinuousOn g (Icc a b)) :
    ∃ C, ∀ x ∈ Icc a b, g x ≤ C := by
  rcases (isCompact_Icc.exists_isMaxOn (nonempty_Icc.2 hab) hg) with ⟨x0, -, hxmax⟩
  exact ⟨g x0, fun _ hx => hxmax hx⟩

/--
A continuous function on `Icc a b` admits a (global) upper bound on the unordered interval
`Ι a b`.
-/
lemma exists_upper_bound_on_uIoc {g : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)  -- PORT: dropped `public`
    (hg : ContinuousOn g (Icc a b)) :
    ∃ C, ∀ x ∈ Ι a b, g x ≤ C := by
  rcases exists_upper_bound_on_Icc (g := g) hab hg with ⟨C, hC⟩
  refine ⟨C, fun x hx => hC x (Ioc_subset_Icc_self (by simpa [uIoc_of_le hab] using hx))⟩

open _root_.Continuous in  -- PORT: the body sees Mathlib's namespace, as it did outside `SPPort`
/-- Variant of `exists_upper_bound_on_Icc` for a globally continuous function. -/
lemma Continuous.exists_upper_bound_on_Icc {g : ℝ → ℝ} (hg : Continuous g) {a b : ℝ}  -- PORT: dropped `public`
    (hab : a ≤ b) : ∃ C, ∀ x ∈ Icc a b, g x ≤ C :=
  SpherePacking.ForMathlib.exists_upper_bound_on_Icc (g := g) hab hg.continuousOn

/--
If `g` is positive and continuous on `Icc a b`, then it admits a positive uniform lower bound.
-/
lemma exists_lower_bound_pos_on_Icc {g : ℝ → ℝ} {a b : ℝ}  -- PORT: dropped `public`
    (hg : ContinuousOn g (Icc a b)) (hpos : ∀ x ∈ Icc a b, 0 < g x) :
    ∃ c, 0 < c ∧ ∀ x ∈ Icc a b, c ≤ g x := by
  simpa using (isCompact_Icc.exists_forall_le' (f := g) hg (a := (0 : ℝ)) hpos)

end SpherePacking.ForMathlib

end SPPort  -- PORT: see the namespace line
