-- PORT: from the math.inc Sphere-Packing-Lean corpus, as ported to this pin on 2026-11-02, `intake/raw/plans_2026-11-02/sphere_packing_mathinc/port/SpherePacking/ForMathlib/Tprod.lean`
-- (Lean v4.33.1 / Mathlib 0df444a there and here). Tom, 2026-12-24: "Viazovska packing", "Move it in".
-- PORT: every `-- PORT:` line below marks a change from that file; nothing else differs.
/-
Copyright (c) 2024 Sidharth Hariharan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sidharth Hariharan
-/
-- PORT: `module` dropped (the tree's Vendor files are not on the module system)
import Mathlib.Topology.Algebra.Ring.Real  -- PORT: was `public import Mathlib.Topology.Algebra.Ring.Real`
import Mathlib.Topology.Algebra.InfiniteSum.Basic  -- PORT: was `public import Mathlib.Topology.Algebra.InfiniteSum.Basic`
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

namespace SPPort  -- PORT: every name of this file is under `SPPort` (no clash with OpenAI's sphere-packing file or the tree)


/-!
# `tprod`

Auxiliary lemma about inequalities for `∏'`.

-/

variable {β : Type*} {f g : β → ℝ}

/-- Monotonicity of `∏'` under pointwise inequalities, for nonnegative and multipliable families. -/
lemma tprod_le_of_nonneg_of_multipliable (hfnn : 0 ≤ f) (hfg : f ≤ g)  -- PORT: dropped `public`
    (hf : Multipliable f) (hg : Multipliable g) :
    ∏' b, f b ≤ ∏' b, g b := le_of_tendsto_of_tendsto' hf.hasProd hg.hasProd (fun _ ↦
      Finset.prod_le_prod (fun i _ ↦ hfnn i) (fun i _ ↦ hfg i))

end SPPort  -- PORT: see the namespace line
