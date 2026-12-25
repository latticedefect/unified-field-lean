-- PORT: from the math.inc Sphere-Packing-Lean corpus, as ported to this pin on 2026-11-02, `intake/raw/plans_2026-11-02/sphere_packing_mathinc/port/SpherePacking/ForMathlib/ComplexI.lean`
-- (Lean v4.33.1 / Mathlib 0df444a there and here). Tom, 2026-12-24: "Viazovska packing", "Move it in".
-- PORT: every `-- PORT:` line below marks a change from that file; nothing else differs.
-- PORT: `module` dropped (the tree's Vendor files are not on the module system)
import Mathlib.Data.Complex.Basic  -- PORT: was `public import Mathlib.Data.Complex.Basic`

namespace SPPort  -- PORT: every name of this file is under `SPPort` (no clash with OpenAI's sphere-packing file or the tree)

/-!
# Lemmas about `Complex.I`

These are intentionally kept in a small, stable helper module so other files can use them
without importing large modular-forms developments.
-/

open Complex _root_.Complex  -- PORT: also opens the root namespace (inside `SPPort` a bare name opens only `SPPort.<name>`)

/-- Simplify `I * (I * x)` to `-x`. -/
@[grind =] lemma I_mul_I_mul (x : ℂ) : I * (I * x) = -x := by  -- PORT: dropped `public`
  simpa [mul_assoc, I_mul_I] using (mul_assoc I I x).symm

end SPPort  -- PORT: see the namespace line
