-- PORT: from the math.inc Sphere-Packing-Lean corpus, as ported to this pin on 2026-11-02, `intake/raw/plans_2026-11-02/sphere_packing_mathinc/port/SpherePacking/Basic/Domains/RightHalfPlane.lean`
-- (Lean v4.33.1 / Mathlib 0df444a there and here). Tom, 2026-12-24: "Viazovska packing", "Move it in".
-- PORT: every `-- PORT:` line below marks a change from that file; nothing else differs.
-- PORT: `module` dropped (the tree's Vendor files are not on the module system)
import Mathlib.Analysis.Complex.Basic  -- PORT: was `public import Mathlib.Analysis.Complex.Basic`

namespace SPPort  -- PORT: every name of this file is under `SPPort` (no clash with OpenAI's sphere-packing file or the tree)

/-!
# The open right half-plane

This file defines `rightHalfPlane : Set ℂ`, the open right half-plane `{u : ℂ | 0 < u.re}`,
and records basic topological facts.
-/

namespace SpherePacking

/-! ## Definitions -/

/-- The open right half-plane `{u : ℂ | 0 < u.re}`. -/
def rightHalfPlane : Set ℂ := {u : ℂ | 0 < u.re}  -- PORT: dropped `@[expose]`, dropped `public`

/-- The right half-plane is an open subset of `ℂ`. -/
lemma rightHalfPlane_isOpen : IsOpen rightHalfPlane := by  -- PORT: dropped `public`
  unfold rightHalfPlane
  exact isOpen_lt continuous_const Complex.continuous_re

end SpherePacking

end SPPort  -- PORT: see the namespace line
