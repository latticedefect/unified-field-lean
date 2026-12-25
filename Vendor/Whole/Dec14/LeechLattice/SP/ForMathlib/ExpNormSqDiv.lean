-- PORT: from the math.inc Sphere-Packing-Lean corpus, as ported to this pin on 2026-11-02, `intake/raw/plans_2026-11-02/sphere_packing_mathinc/port/SpherePacking/ForMathlib/ExpNormSqDiv.lean`
-- (Lean v4.33.1 / Mathlib 0df444a there and here). Tom, 2026-12-24: "Viazovska packing", "Move it in".
-- PORT: every `-- PORT:` line below marks a change from that file; nothing else differs.
-- PORT: `module` dropped (the tree's Vendor files are not on the module system)

import Mathlib.Analysis.SpecialFunctions.Exp  -- PORT: was `public import Mathlib.Analysis.SpecialFunctions.Exp`
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic  -- PORT: was `public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic`

namespace SPPort  -- PORT: every name of this file is under `SPPort` (no clash with OpenAI's sphere-packing file or the tree)

/-!
# Continuity of a Gaussian kernel term

This file proves continuity of the map
`(x, t) ↦ cexp ((-π) * (‖x‖ ^ 2) / t)` on `univ ×ˢ Ici 1`.
-/

namespace SpherePacking.ForMathlib

open Complex Real Set _root_.Complex _root_.Set  -- PORT: also opens the root namespace (inside `SPPort` a bare name opens only `SPPort.<name>`)

/-- Continuity on `univ ×ˢ Ici 1` of the Gaussian kernel term `(x, t) ↦ exp (-π * ‖x‖^2 / t)`. -/
lemma continuousOn_exp_norm_sq_div  -- PORT: dropped `public`
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] :
    ContinuousOn
      (fun p : E × ℝ ↦ cexp ((-π : ℂ) * ((‖p.1‖ : ℂ) ^ 2) / (p.2 : ℂ)))
      (univ ×ˢ Ici (1 : ℝ)) := by
  intro p hp
  have hp1 : (1 : ℝ) ≤ p.2 := by simpa [Set.mem_prod, Set.mem_univ, true_and] using hp
  have hp2 : (p.2 : ℂ) ≠ 0 := by
    exact_mod_cast (ne_of_gt (lt_of_lt_of_le (by norm_num) hp1))
  exact
    (ContinuousAt.div
        (continuousAt_const.mul
          ((Complex.continuous_ofReal.comp continuous_fst.norm).pow 2).continuousAt)
        ((Complex.continuous_ofReal).continuousAt.comp continuous_snd.continuousAt) hp2).cexp
      |>.continuousWithinAt

end SpherePacking.ForMathlib

end SPPort  -- PORT: see the namespace line
