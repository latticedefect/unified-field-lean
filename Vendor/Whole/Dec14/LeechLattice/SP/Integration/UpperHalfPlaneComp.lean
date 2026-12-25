-- PORT: from the math.inc Sphere-Packing-Lean corpus, as ported to this pin on 2026-11-02, `intake/raw/plans_2026-11-02/sphere_packing_mathinc/port/SpherePacking/Integration/UpperHalfPlaneComp.lean`
-- (Lean v4.33.1 / Mathlib 0df444a there and here). Tom, 2026-12-24: "Viazovska packing", "Move it in".
-- PORT: every `-- PORT:` line below marks a change from that file; nothing else differs.
-- PORT: `module` dropped (the tree's Vendor files are not on the module system)
import Mathlib.Analysis.Complex.UpperHalfPlane.Topology  -- PORT: was `public import Mathlib.Analysis.Complex.UpperHalfPlane.Topology`
import Mathlib.Topology.Order  -- PORT: was `public import Mathlib.Topology.Order`
import Vendor.Whole.Dec14.LeechLattice.SP.ForMathlib.BoundsOnIcc  -- PORT: was `public import SpherePacking.ForMathlib.BoundsOnIcc`

namespace SPPort  -- PORT: every name of this file is under `SPPort` (no clash with OpenAI's sphere-packing file or the tree)


/-!
# Helpers for real parametrisations in `ℍ`

This file provides continuity and boundedness helpers for functions defined on `ℍ` and evaluated
along real parametrisations.
-/

namespace SpherePacking.Integration

open scoped Interval
open Set _root_.Set  -- PORT: also opens the root namespace (inside `SPPort` a bare name opens only `SPPort.<name>`)

/-- Imaginary part of `-1 / (t + i)` as a real function of `t`. -/
lemma im_neg_one_div_ofReal_add_I (t : ℝ) :  -- PORT: dropped `public`
    (-1 / ((t : ℂ) + Complex.I)).im = 1 / (t ^ 2 + 1) := by
  simp [div_eq_mul_inv, Complex.normSq, pow_two]

/-- Imaginary part of `-1 / (-t + i)` as a real function of `t`. -/
lemma im_neg_one_div_neg_ofReal_add_I (t : ℝ) :  -- PORT: dropped `public`
    (-1 / (-(t : ℂ) + Complex.I)).im = 1 / (t ^ 2 + 1) := by
  simpa using (im_neg_one_div_ofReal_add_I (t := -t))

/-- For `t ∈ (0,1)`, we have `1/2 < 1 / (t^2 + 1)`. -/
lemma one_half_lt_one_div_sq_add_one_of_mem_Ioo01 {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :  -- PORT: dropped `public`
    (1 / 2 : ℝ) < 1 / (t ^ 2 + 1) := by
  have hlt : t ^ 2 + 1 < 2 := by
    have ht2 : t ^ 2 < 1 := (sq_lt_one_iff₀ (le_of_lt ht.1)).2 ht.2
    linarith
  have hpos : 0 < t ^ 2 + 1 := by positivity
  -- `t^2 + 1 < 2` implies `1/2 < 1/(t^2 + 1)`.
  simpa using (one_div_lt_one_div_of_lt hpos hlt)

/-- If `Im w > 0` then `Im (-1 / w) > 0`. -/
lemma im_neg_one_div_pos_of_im_pos {w : ℂ} (hw : 0 < w.im) : 0 < (-1 / w).im := by  -- PORT: dropped `public`
  have hw0 : w ≠ 0 := by
    intro h
    exact hw.ne' (by simp [h])
  have hn0 : 0 < Complex.normSq w := (Complex.normSq_pos).2 hw0
  simpa [div_eq_mul_inv, Complex.mul_im, Complex.inv_im] using (div_pos hw hn0)

/-- A continuity helper for expressions that pass through `UpperHalfPlane.mk`.

This is useful when a function is stated on `ℍ`, but a computation is carried out on `ℂ` with an
explicit proof of positivity of the imaginary part.
-/
lemma continuous_comp_upperHalfPlane_mk {α β : Type*} [TopologicalSpace α]  -- PORT: dropped `public`
    [TopologicalSpace β] {ψT : UpperHalfPlane → β} (hψT : Continuous ψT) {z : α → ℂ}
    (hz : Continuous z) (him : ∀ a : α, 0 < (z a).im) {ψT' : ℂ → β}
    (hEq : ∀ a : α, ψT' (z a) = ψT (⟨z a, him a⟩ : UpperHalfPlane)) :
    Continuous fun a : α => ψT' (z a) :=
  by simpa [hEq] using! hψT.comp (hz.upperHalfPlaneMk him)

/-- A continuous function on `[0,1]` is bounded on `Ι (0,1)`. -/
lemma exists_bound_norm_uIoc_zero_one_of_continuous (f : ℝ → ℂ) (hf : Continuous f) :  -- PORT: dropped `public`
    ∃ M : ℝ, ∀ t ∈ (Ι (0 : ℝ) 1), ‖f t‖ ≤ M := by
  simpa using
    (SpherePacking.ForMathlib.exists_upper_bound_on_uIoc (g := fun t : ℝ => ‖f t‖)
      (a := (0 : ℝ)) (b := 1) (zero_le_one : (0 : ℝ) ≤ 1) (hg := (hf.norm).continuousOn))

end SpherePacking.Integration

end SPPort  -- PORT: see the namespace line
