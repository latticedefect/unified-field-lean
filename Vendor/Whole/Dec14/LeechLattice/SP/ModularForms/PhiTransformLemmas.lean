-- PORT: from the math.inc Sphere-Packing-Lean corpus, as ported to this pin on 2026-11-02, `intake/raw/plans_2026-11-02/sphere_packing_mathinc/port/SpherePacking/ModularForms/PhiTransformLemmas.lean`
-- (Lean v4.33.1 / Mathlib 0df444a there and here). Tom, 2026-12-24: "Viazovska packing", "Move it in".
-- PORT: every `-- PORT:` line below marks a change from that file; nothing else differs.
-- PORT: `module` dropped (the tree's Vendor files are not on the module system)
import Vendor.Whole.Dec14.LeechLattice.SP.ModularForms.PhiTransform  -- PORT: was `public import SpherePacking.ModularForms.PhiTransform`

namespace SPPort  -- PORT: every name of this file is under `SPPort` (no clash with OpenAI's sphere-packing file or the tree)

/-!
# Lemmas about the transformation of `φ₀`

This file records translation-periodicity lemmas for the auxiliary functions `φ₂'`, `φ₄'` and `φ₀`,
as well as a convenient reformulation of `φ₀_S_transform`.

Here the prime in `φ₂'` and `φ₄'` is part of the name of these auxiliary functions.

## Main statements
* `φ₂'_periodic` and `φ₄'_periodic`
* `φ₀_periodic_neg_one`
* `φ₀_S_transform_mul_sq`
-/

open scoped Real

open EisensteinSeries UpperHalfPlane Complex _root_.UpperHalfPlane _root_.Complex  -- PORT: also opens the root namespace (inside `SPPort` a bare name opens only `SPPort.<name>`)
open _root_.ModularForm hiding E₄ E₆  -- PORT: was `open ModularForm hiding E₄ E₆`; Mathlib's `ModularForm` is `_root_.ModularForm` inside `SPPort`
open ModularForm  -- PORT: and the port's own `ModularForm`

noncomputable section

/-- `φ₂'` is 1-periodic: `φ₂' ((1 : ℝ) +ᵥ z) = φ₂' z`. -/
theorem φ₂'_periodic (z : ℍ) : φ₂' ((1 : ℝ) +ᵥ z) = φ₂' z := by  -- PORT: dropped `public`
  simp [φ₂', E₂_periodic, E₄_periodic, E₆_periodic, Δ_periodic, -E4_apply, -E6_apply]

/-- `φ₄'` is 1-periodic: `φ₄' ((1 : ℝ) +ᵥ z) = φ₄' z`. -/
theorem φ₄'_periodic (z : ℍ) : φ₄' ((1 : ℝ) +ᵥ z) = φ₄' z := by  -- PORT: dropped `public`
  simp [φ₄', E₄_periodic, Δ_periodic, -E4_apply]

private theorem periodic_neg_one {α : Type*} (F : ℍ → α)
    (hper : ∀ z : ℍ, F ((1 : ℝ) +ᵥ z) = F z) (z : ℍ) : F ((-1 : ℝ) +ᵥ z) = F z := by
  simpa [add_vadd] using (hper ((-1 : ℝ) +ᵥ z)).symm

/-- `φ₂'` is also `(-1)`-periodic. -/
theorem φ₂'_periodic_neg_one (z : ℍ) : φ₂' ((-1 : ℝ) +ᵥ z) = φ₂' z :=  -- PORT: dropped `public`
  periodic_neg_one φ₂' φ₂'_periodic z

/-- `φ₄'` is also `(-1)`-periodic. -/
theorem φ₄'_periodic_neg_one (z : ℍ) : φ₄' ((-1 : ℝ) +ᵥ z) = φ₄' z :=  -- PORT: dropped `public`
  periodic_neg_one φ₄' φ₄'_periodic z

/-- `φ₀` is also `(-1)`-periodic. -/
theorem φ₀_periodic_neg_one (z : ℍ) : φ₀ ((-1 : ℝ) +ᵥ z) = φ₀ z :=  -- PORT: dropped `public`
  periodic_neg_one φ₀ φ₀_periodic z

/-- A convenient form of `φ₀_S_transform`, clearing the denominators by multiplying by `z^2`. -/
theorem φ₀_S_transform_mul_sq (z : ℍ) :  -- PORT: dropped `public`
    φ₀ (ModularGroup.S • z) * (z : ℂ) ^ (2 : ℕ) =
      φ₀ z * (z : ℂ) ^ (2 : ℕ) - (12 * Complex.I) / π * (z : ℂ) * φ₂' z -
        36 / (π ^ 2) * φ₄' z := by
  have hz : (z : ℂ) ≠ 0 := ne_zero z
  have hπ : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hsimp :
      (φ₀ z - (12 * Complex.I) / (π * z) * φ₂' z - 36 / (π ^ 2 * z ^ (2 : ℕ)) * φ₄' z) *
            (z : ℂ) ^ (2 : ℕ) =
          φ₀ z * (z : ℂ) ^ (2 : ℕ) - (12 * Complex.I) / π * (z : ℂ) * φ₂' z -
            36 / (π ^ 2) * φ₄' z := by
    simp [pow_two, sub_eq_add_neg, div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm]
    field_simp [hz, hπ]
  simpa [hsimp] using
    congrArg (fun w : ℂ => w * (z : ℂ) ^ (2 : ℕ)) (φ₀_S_transform z)

end

end SPPort  -- PORT: see the namespace line
