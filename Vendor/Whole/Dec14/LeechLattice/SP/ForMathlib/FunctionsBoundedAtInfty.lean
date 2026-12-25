-- PORT: from the math.inc Sphere-Packing-Lean corpus, as ported to this pin on 2026-11-02, `intake/raw/plans_2026-11-02/sphere_packing_mathinc/port/SpherePacking/ForMathlib/FunctionsBoundedAtInfty.lean`
-- (Lean v4.33.1 / Mathlib 0df444a there and here). Tom, 2026-12-24: "Viazovska packing", "Move it in".
-- PORT: every `-- PORT:` line below marks a change from that file; nothing else differs.
-- PORT: `module` dropped (the tree's Vendor files are not on the module system)
import Mathlib.Analysis.Complex.UpperHalfPlane.FunctionsBoundedAtInfty  -- PORT: was `public import Mathlib.Analysis.Complex.UpperHalfPlane.FunctionsBoundedAtInfty`

namespace SPPort  -- PORT: every name of this file is under `SPPort` (no clash with OpenAI's sphere-packing file or the tree)


/-!
# Functions bounded at infinity

This file proves results such as `isBoundedAtImInfty_neg_iff`.
-/

/-- Negating a function preserves boundedness at `i∞` on the upper half-plane. -/
theorem isBoundedAtImInfty_neg_iff {α : Type*} [SeminormedAddGroup α]  -- PORT: dropped `public`
    (f : UpperHalfPlane → α) :
    UpperHalfPlane.IsBoundedAtImInfty (-f) ↔ UpperHalfPlane.IsBoundedAtImInfty f := by
  simp [UpperHalfPlane.isBoundedAtImInfty_iff]

alias ⟨_, IsBoundedAtImInfty.neg⟩ := isBoundedAtImInfty_neg_iff

end SPPort  -- PORT: see the namespace line
