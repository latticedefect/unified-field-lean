-- PORT: from the math.inc Sphere-Packing-Lean corpus, as ported to this pin on 2026-11-02, `intake/raw/plans_2026-11-02/sphere_packing_mathinc/port/SpherePacking/ForMathlib/RadialSchwartz/Cutoff.lean`
-- (Lean v4.33.1 / Mathlib 0df444a there and here). Tom, 2026-12-24: "Viazovska packing", "Move it in".
-- PORT: every `-- PORT:` line below marks a change from that file; nothing else differs.
-- PORT: `module` dropped (the tree's Vendor files are not on the module system)
import Mathlib.Analysis.SpecialFunctions.SmoothTransition  -- PORT: was `public import Mathlib.Analysis.SpecialFunctions.SmoothTransition`
import Mathlib.Analysis.InnerProductSpace.Basic  -- PORT: was `public import Mathlib.Analysis.InnerProductSpace.Basic`

namespace SPPort  -- PORT: every name of this file is under `SPPort` (no clash with OpenAI's sphere-packing file or the tree)


/-!
# Smooth cutoff for radial Schwartz constructions

`cutoff : ℝ → ℝ` is a smooth function with
* `cutoff r = 0` for `r ≤ -1`;
* `cutoff r = 1` for `0 ≤ r`.

We use it to upgrade one-sided (i.e. `r ≥ 0`) decay bounds for radial profiles `f : ℝ → ℂ` into
global Schwartz bounds for `r ↦ cutoff r * f r`, without changing the induced function on
`F` via `r = ‖x‖^2`.
-/

namespace RadialSchwartz

noncomputable section

open Complex Real _root_.Complex  -- PORT: also opens the root namespace (inside `SPPort` a bare name opens only `SPPort.<name>`)

-- We choose a transition region contained in `[-1/2, 0]`. This ensures the cutoff is identically
-- zero on a neighborhood of `(-1 : ℝ)`, which is convenient for profiles that are only naturally
-- smooth for `r > -1`.
/-- A smooth cutoff function on `ℝ` with `cutoff r = 0` for `r ≤ -1/2` and `cutoff r = 1` for
`0 ≤ r`. -/
def cutoff (r : ℝ) : ℝ := Real.smoothTransition (2 * r + 1)  -- PORT: dropped `@[expose]`, dropped `public`

/-- `cutoff r = 0` for `r ≤ -1/2`. -/
@[simp] lemma cutoff_eq_zero_of_le_neg_half {r : ℝ} (hr : r ≤ (-1 / 2 : ℝ)) :  -- PORT: dropped `public`
    cutoff r = 0 := by
  simpa [cutoff] using Real.smoothTransition.zero_of_nonpos (x := 2 * r + 1) (by linarith)

/-- `cutoff r = 0` for `r ≤ -1`. -/
@[simp] lemma cutoff_eq_zero_of_le {r : ℝ} (hr : r ≤ -1) : cutoff r = 0 :=  -- PORT: dropped `public`
  cutoff_eq_zero_of_le_neg_half (r := r) (by linarith [hr])

/-- `cutoff r = 1` for `0 ≤ r`. -/
@[simp] lemma cutoff_eq_one_of_nonneg {r : ℝ} (hr : 0 ≤ r) : cutoff r = 1 := by  -- PORT: dropped `public`
  simpa [cutoff] using Real.smoothTransition.one_of_one_le (x := 2 * r + 1) (by linarith)

/-- The cutoff function is smooth. -/
@[fun_prop]
lemma cutoff_contDiff : ContDiff ℝ (⊤ : ℕ∞) cutoff := by  -- PORT: dropped `public`
  simpa [cutoff] using!
    Real.smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_id).add contDiff_const)

/-- Complex-valued version of `cutoff`. -/
def cutoffC (r : ℝ) : ℂ := (cutoff r : ℂ)  -- PORT: dropped `@[expose]`, dropped `public`

/-- `cutoffC r = 0` for `r ≤ -1/2`. -/
@[simp] lemma cutoffC_eq_zero_of_le_neg_half {r : ℝ} (hr : r ≤ (-1 / 2 : ℝ)) :  -- PORT: dropped `public`
    cutoffC r = 0 := by
  simp [cutoffC, cutoff_eq_zero_of_le_neg_half hr]

/-- `cutoffC r = 0` for `r ≤ -1`. -/
@[simp] lemma cutoffC_eq_zero_of_le {r : ℝ} (hr : r ≤ -1) : cutoffC r = 0 := by  -- PORT: dropped `public`
  simp [cutoffC, cutoff_eq_zero_of_le hr]

/-- `cutoffC r = 1` for `0 ≤ r`. -/
@[simp] lemma cutoffC_eq_one_of_nonneg {r : ℝ} (hr : 0 ≤ r) : cutoffC r = 1 := by  -- PORT: dropped `public`
  simp [cutoffC, cutoff_eq_one_of_nonneg hr]

/-- The complex cutoff function is smooth. -/
@[fun_prop]
lemma cutoffC_contDiff : ContDiff ℝ (⊤ : ℕ∞) cutoffC := by  -- PORT: dropped `public`
  simpa [cutoffC] using! ofRealCLM.contDiff.comp cutoff_contDiff

/-- `cutoff (‖x‖^2) = 1` for all `x`. -/
@[simp] lemma cutoff_norm_sq_eq_one {F : Type*} [NormedAddCommGroup F]  -- PORT: dropped `public`
    [InnerProductSpace ℝ F] (x : F) : cutoff (‖x‖ ^ 2) = 1 :=
  cutoff_eq_one_of_nonneg (r := ‖x‖ ^ 2) (sq_nonneg ‖x‖)

/-- `cutoffC (‖x‖^2) = 1` for all `x`. -/
@[simp] lemma cutoffC_norm_sq_eq_one {F : Type*} [NormedAddCommGroup F]  -- PORT: dropped `public`
    [InnerProductSpace ℝ F] (x : F) : cutoffC (‖x‖ ^ 2) = 1 := by
  simp [cutoffC]

/-- If `f` is smooth on `(-1, ∞)` then `r ↦ cutoffC r * f r` is smooth on all of `ℝ`. -/
lemma contDiff_cutoffC_mul_of_contDiffOn_Ioi_neg1 {f : ℝ → ℂ}  -- PORT: dropped `public`
    (hf : ContDiffOn ℝ (⊤ : ℕ∞) f (Set.Ioi (-1 : ℝ))) :
    ContDiff ℝ (⊤ : ℕ∞) (fun r ↦ cutoffC r * f r) := by
  refine (contDiff_iff_contDiffAt (𝕜 := ℝ) (n := (⊤ : ℕ∞)) (f := fun r ↦ cutoffC r * f r)).2 ?_
  intro x
  by_cases hx : x < (-1 / 2 : ℝ)
  · refine (contDiffAt_const : ContDiffAt ℝ (⊤ : ℕ∞) (fun _ ↦ (0 : ℂ)) x).congr_of_eventuallyEq ?_
    filter_upwards [Iio_mem_nhds hx] with y hy
    simp [cutoffC_eq_zero_of_le_neg_half (r := y) (le_of_lt hy)]
  · have hx' : (-1 : ℝ) < x := by linarith [le_of_not_gt hx]
    exact (cutoffC_contDiff.contDiffAt (x := x)).mul (hf.contDiffAt (isOpen_Ioi.mem_nhds hx'))

end

end RadialSchwartz

end SPPort  -- PORT: see the namespace line
