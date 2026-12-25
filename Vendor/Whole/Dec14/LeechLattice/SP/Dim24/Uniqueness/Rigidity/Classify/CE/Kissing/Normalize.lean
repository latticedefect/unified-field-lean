-- PORT: from the math.inc Sphere-Packing-Lean corpus, from the lean_clean thesis copy (Lean v4.31), `intake/raw/thesis_rh/lean_clean/ClassicalRH/Vendored/SpherePacking/Dim24/Uniqueness/Rigidity/Classify/CE/Kissing/Normalize.lean`
-- (Lean v4.31 there, v4.33.1 / Mathlib 0df444a here). Tom, 2026-12-24: "Move the dimension 24 proof in too".
-- PORT: every `-- PORT:` line below marks a change from that file; nothing else differs.
-- PORT: `module` dropped (the tree's Vendor files are not on the module system)
import Mathlib.Analysis.InnerProductSpace.PiL2  -- PORT: was `public import Mathlib.Analysis.InnerProductSpace.PiL2`
import Mathlib.Data.Real.Basic  -- PORT: was `public import Mathlib.Data.Real.Basic`
import Mathlib.Data.Set.Defs  -- PORT: was `public import Mathlib.Data.Set.Defs`
import Vendor.Whole.Dec14.LeechLattice.SP.Dim24.Uniqueness.Rigidity.Classify.CE.Defs  -- PORT: was `import SpherePacking.Dim24.Uniqueness.Rigidity.Classify.CE.Defs`

namespace SPPort  -- PORT: every name of this file is under `SPPort` (no clash with OpenAI's sphere-packing file or the tree)

/-!
# Normalizing kissing configurations

This is the first step towards the Bannai-Sloane uniqueness theorem: we convert a kissing
configuration on the radius-`2` sphere to a spherical code on the unit sphere by scaling by
`1 / 2`.

The key estimates are that norms become `1` and that pairwise inner products are bounded by
`1 / 2` under the kissing-configuration separation condition.

## Main definitions
* `Uniqueness.RigidityClassify.CE.normalizeKissing`

## Main statements
* `Uniqueness.RigidityClassify.CE.norm_normalize_eq_one_of_norm_eq_two`
* `Uniqueness.RigidityClassify.CE.inner_normalize_le_half_of_norm_eq_two_of_norm_sub_ge_two`
-/


namespace SpherePacking.Dim24.Uniqueness.RigidityClassify.CE

noncomputable section

open scoped RealInnerProductSpace Pointwise

local notation "ℝ²⁴" => EuclideanSpace ℝ (Fin 24)

/-- The normalized unit-sphere code associated to a radius-2 configuration `X`: scale by `1/2`. -/
  -- PORT: dropped `@[expose]`
def normalizeKissing (X : Set ℝ²⁴) : Set ℝ²⁴ :=  -- PORT: dropped `public`
  (fun x : ℝ²⁴ => (1 / 2 : ℝ) • x) '' X

/-- Membership in `normalizeKissing` is membership in the image under scaling by `1 / 2`. -/
@[simp] lemma mem_normalizeKissing {X : Set ℝ²⁴} {y : ℝ²⁴} :  -- PORT: dropped `public`
    y ∈ normalizeKissing X ↔ ∃ x ∈ X, (1 / 2 : ℝ) • x = y := by
  rfl

/-- If `‖x‖ = 2`, then `‖(1/2) • x‖ = 1`. -/
lemma norm_normalize_eq_one_of_norm_eq_two {x : ℝ²⁴} (hx : ‖x‖ = (2 : ℝ)) :  -- PORT: dropped `public`
    ‖(1 / 2 : ℝ) • x‖ = (1 : ℝ) := by
  calc
    ‖(1 / 2 : ℝ) • x‖ = |(1 / 2 : ℝ)| * ‖x‖ := by simp [norm_smul]
    _ = (1 / 2 : ℝ) * (2 : ℝ) := by simp [hx]
    _ = (1 : ℝ) := by norm_num

/--
If `‖x‖ = ‖y‖ = 2` and `‖x - y‖ ≥ 2`, then the normalized inner product is at most `1 / 2`.
-/
lemma inner_normalize_le_half_of_norm_eq_two_of_norm_sub_ge_two  -- PORT: dropped `public`
    {x y : ℝ²⁴} (hx : ‖x‖ = (2 : ℝ)) (hy : ‖y‖ = (2 : ℝ)) (hxy : (2 : ℝ) ≤ ‖x - y‖) :
    (⟪(1 / 2 : ℝ) • x, (1 / 2 : ℝ) • y⟫ : ℝ) ≤ (1 / 2 : ℝ) := by
  -- Work with squared distances.
  have hxy2 : (4 : ℝ) ≤ ‖x - y‖ ^ 2 := by
    -- `2 ≤ ‖x-y‖` ⇒ `4 ≤ ‖x-y‖^2`
    nlinarith
  -- Expand `‖x-y‖^2` and solve for `⟪x,y⟫`.
  have hsub :
      ‖x - y‖ ^ 2 = ‖x‖ ^ 2 - 2 * (⟪x, y⟫ : ℝ) + ‖y‖ ^ 2 := by
    -- `norm_sub_sq_real` is the polarization identity.
    simpa using norm_sub_sq_real x y
  have hinner : (⟪x, y⟫ : ℝ) ≤ (2 : ℝ) := by
    -- Plug in `‖x‖=‖y‖=2` and use `‖x-y‖^2 ≥ 4`.
    have hx2 : ‖x‖ ^ 2 = (4 : ℝ) := by nlinarith [hx]
    have hy2 : ‖y‖ ^ 2 = (4 : ℝ) := by nlinarith [hy]
    -- `4 ≤ (4 - 2⟪x,y⟫ + 4)` ⇒ `⟪x,y⟫ ≤ 2`.
    nlinarith [hxy2, hsub, hx2, hy2]
  -- Scale the inner product.
  -- `⟪(1/2)x,(1/2)y⟫ = (1/4)⟪x,y⟫ ≤ 1/2`.
  have hscale :
      (⟪(1 / 2 : ℝ) • x, (1 / 2 : ℝ) • y⟫ : ℝ) = (1 / 4 : ℝ) * (⟪x, y⟫ : ℝ) := by
    have h1 :
        (⟪(1 / 2 : ℝ) • x, (1 / 2 : ℝ) • y⟫ : ℝ) =
          (2 : ℝ)⁻¹ * ((2 : ℝ)⁻¹ * (⟪x, y⟫ : ℝ)) := by
      simp [one_div, real_inner_smul_left, real_inner_smul_right]
    have hmul : (2 : ℝ)⁻¹ * (2 : ℝ)⁻¹ = (4 : ℝ)⁻¹ := by norm_num
    calc
      (⟪(1 / 2 : ℝ) • x, (1 / 2 : ℝ) • y⟫ : ℝ)
          = (2 : ℝ)⁻¹ * ((2 : ℝ)⁻¹ * (⟪x, y⟫ : ℝ)) := h1
      _ = ((2 : ℝ)⁻¹ * (2 : ℝ)⁻¹) * (⟪x, y⟫ : ℝ) := by ring_nf
      _ = (4 : ℝ)⁻¹ * (⟪x, y⟫ : ℝ) := by simp [hmul]
      _ = (1 / 4 : ℝ) * (⟪x, y⟫ : ℝ) := by norm_num
  nlinarith [hinner, hscale]

end

end SpherePacking.Dim24.Uniqueness.RigidityClassify.CE

end SPPort  -- PORT: see the namespace line
