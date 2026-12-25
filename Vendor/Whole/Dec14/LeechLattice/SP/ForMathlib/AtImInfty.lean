-- PORT: from the math.inc Sphere-Packing-Lean corpus, as ported to this pin on 2026-11-02, `intake/raw/plans_2026-11-02/sphere_packing_mathinc/port/SpherePacking/ForMathlib/AtImInfty.lean`
-- (Lean v4.33.1 / Mathlib 0df444a there and here). Tom, 2026-12-24: "Viazovska packing", "Move it in".
-- PORT: every `-- PORT:` line below marks a change from that file; nothing else differs.
-- PORT: `module` dropped (the tree's Vendor files are not on the module system)
import Mathlib.Analysis.Complex.UpperHalfPlane.FunctionsBoundedAtInfty  -- PORT: was `public import Mathlib.Analysis.Complex.UpperHalfPlane.FunctionsBoundedAtInfty`

namespace SPPort  -- PORT: every name of this file is under `SPPort` (no clash with OpenAI's sphere-packing file or the tree)

/-!
# At Im Infty
-/

open _root_.Filter in  -- PORT: the body sees Mathlib's namespace, as it did outside `SPPort`
/-- Unfold `∀ᶠ z in UpperHalfPlane.atImInfty, p z` into an explicit bound on the imaginary part. -/
lemma Filter.eventually_atImInfty {p : UpperHalfPlane → Prop} :  -- PORT: dropped `public`
    (∀ᶠ x in UpperHalfPlane.atImInfty, p x) ↔
      ∃ A : ℝ, ∀ z : UpperHalfPlane, A ≤ z.im → p z :=
  UpperHalfPlane.atImInfty_mem (setOf p)

open _root_.Filter in  -- PORT: the body sees Mathlib's namespace, as it did outside `SPPort`
/-- The imaginary-part map `z ↦ z.im` tends to `∞` along the filter `UpperHalfPlane.atImInfty`. -/
lemma Filter.tendsto_im_atImInfty :  -- PORT: dropped `public`
    Tendsto (fun x : UpperHalfPlane ↦ x.im) UpperHalfPlane.atImInfty atTop := by
  simp [UpperHalfPlane.atImInfty, Filter.tendsto_iff_comap]

end SPPort  -- PORT: see the namespace line

namespace Filter  -- PORT: aliases for dot notation on the port's extensions of `Filter`
export SPPort.Filter (eventually_atImInfty tendsto_im_atImInfty)
end Filter
