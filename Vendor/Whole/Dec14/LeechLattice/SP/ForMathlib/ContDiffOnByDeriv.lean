-- PORT: from the math.inc Sphere-Packing-Lean corpus, as ported to this pin on 2026-11-02, `intake/raw/plans_2026-11-02/sphere_packing_mathinc/port/SpherePacking/ForMathlib/ContDiffOnByDeriv.lean`
-- (Lean v4.33.1 / Mathlib 0df444a there and here). Tom, 2026-12-24: "Viazovska packing", "Move it in".
-- PORT: every `-- PORT:` line below marks a change from that file; nothing else differs.
-- PORT: `module` dropped (the tree's Vendor files are not on the module system)

import Mathlib.Analysis.Calculus.ContDiff.Basic  -- PORT: was `public import Mathlib.Analysis.Calculus.ContDiff.Basic`
import Mathlib.Analysis.Calculus.ContDiff.Deriv  -- PORT: was `public import Mathlib.Analysis.Calculus.ContDiff.Deriv`

namespace SPPort  -- PORT: every name of this file is under `SPPort` (no clash with OpenAI's sphere-packing file or the tree)

/-!
# `ContDiffOn` from a derivative recursion

If a family `F n` satisfies the recursion

`HasDerivAt (F n) (F (n + 1) x) x`

on an open set `s`, then each `F n` is `C^m` on `s` for all finite `m`, hence `C^∞`.

This helper avoids duplicating the same `ContDiffOn` induction in multiple magic-function files.

## Main statements
* `SpherePacking.ForMathlib.contDiffOn_family_nat_of_hasDerivAt`
* `SpherePacking.ForMathlib.contDiffOn_family_infty_of_hasDerivAt`
-/

namespace SpherePacking.ForMathlib

open scoped ContDiff

noncomputable section

/--
If `F n` satisfies `HasDerivAt (F n) (F (n + 1) x) x` on an open set `s`, then each `F n` is
`ContDiffOn` of order `m` on `s`, for every finite `m`.
-/
lemma contDiffOn_family_nat_of_hasDerivAt  -- PORT: dropped `public`
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : ℕ → ℝ → E} {s : Set ℝ} (hs : IsOpen s)
    (hF : ∀ n : ℕ, ∀ x : ℝ, x ∈ s → HasDerivAt (F n) (F (n + 1) x) x) :
    ∀ m : ℕ, ∀ n : ℕ, ContDiffOn ℝ m (F n) s := by
  have hdiff n : DifferentiableOn ℝ (F n) s :=
    fun _ hx => (hF n _ hx).differentiableAt.differentiableWithinAt
  intro m
  induction m with
  | zero => intro n; exact contDiffOn_zero.2 (hdiff n).continuousOn
  | succ m ih =>
      intro n
      refine (contDiffOn_succ_iff_deriv_of_isOpen (𝕜 := ℝ) (f := F n) (s := s) (n := m) hs).2
        ⟨hdiff n, by simp, (ih (n + 1)).congr fun x hx => by simpa using (hF n x hx).deriv⟩

/-- Upgrade `contDiffOn_family_nat_of_hasDerivAt` to the `C^∞` statement. -/
theorem contDiffOn_family_infty_of_hasDerivAt  -- PORT: dropped `public`
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : ℕ → ℝ → E} {s : Set ℝ} (hs : IsOpen s)
    (hF : ∀ n : ℕ, ∀ x : ℝ, x ∈ s → HasDerivAt (F n) (F (n + 1) x) x) (n : ℕ) :
    ContDiffOn ℝ ∞ (F n) s := by
  simpa [contDiffOn_infty] using fun m =>
    contDiffOn_family_nat_of_hasDerivAt (F := F) (s := s) hs hF m n

end

end SpherePacking.ForMathlib

end SPPort  -- PORT: see the namespace line
