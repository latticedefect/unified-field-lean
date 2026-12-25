-- PORT: from the math.inc Sphere-Packing-Lean corpus, as ported to this pin on 2026-11-02, `intake/raw/plans_2026-11-02/sphere_packing_mathinc/port/SpherePacking/MagicFunction/IntegralParametrisations.lean`
-- (Lean v4.33.1 / Mathlib 0df444a there and here). Tom, 2026-12-24: "Viazovska packing", "Move it in".
-- PORT: every `-- PORT:` line below marks a change from that file; nothing else differs.
/-
Copyright (c) 2025 Sidharth Hariharan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sidharth Hariharan
-/

-- PORT: `module` dropped (the tree's Vendor files are not on the module system)
import Mathlib.Analysis.InnerProductSpace.PiL2  -- PORT: was `public import Mathlib.Analysis.InnerProductSpace.PiL2`
import Mathlib.Analysis.RCLike.Basic  -- PORT: was `public import Mathlib.Analysis.RCLike.Basic`
import Mathlib.Data.Complex.Basic  -- PORT: was `public import Mathlib.Data.Complex.Basic`
import Mathlib.Analysis.Complex.UpperHalfPlane.Basic  -- PORT: was `public import Mathlib.Analysis.Complex.UpperHalfPlane.Basic`

namespace SPPort  -- PORT: every name of this file is under `SPPort` (no clash with OpenAI's sphere-packing file or the tree)


/-!
# Integral parametrisations

This file defines explicit complex-valued parametrisations used to rewrite contour integrals in
the magic function argument.

## Main definitions
* `MagicFunction.Parametrisations.z₁`, `MagicFunction.Parametrisations.z₂`,
  `MagicFunction.Parametrisations.z₃`, `MagicFunction.Parametrisations.z₄`,
  `MagicFunction.Parametrisations.z₅`, `MagicFunction.Parametrisations.z₆`
* Their extensions `z₁'`--`z₆'` to all real parameters.
-/

namespace MagicFunction.Parametrisations

open Set Complex Real _root_.Set _root_.Complex  -- PORT: also opens the root namespace (inside `SPPort` a bare name opens only `SPPort.<name>`)

local notation "ℍ₀" => UpperHalfPlane.upperHalfPlaneSet

noncomputable section Parametrisations

/-- Parametrisation `t ↦ -1 + i t` of the vertical segment from `-1` to `-1 + i`. -/
def z₁ (t : Icc (0 : ℝ) 1) : ℂ := -1 + I * t  -- PORT: dropped `@[expose]`, dropped `public`

/-- Extension of `z₁` to a map `ℝ → ℂ` via `IccExtend`.

The prime indicates we have extended a parametrisation on `Icc (0, 1)` to all real `t`.
-/
def z₁' (t : ℝ) : ℂ := IccExtend (zero_le_one) z₁ t  -- PORT: dropped `@[expose]`, dropped `public`

/-- Parametrisation `t ↦ -1 + t + i` of the horizontal segment from `-1 + i` to `i`. -/
def z₂ (t : Icc (0 : ℝ) 1) : ℂ := -1 + t + I  -- PORT: dropped `@[expose]`, dropped `public`

/-- Extension of `z₂` to a map `ℝ → ℂ` via `IccExtend`.

The prime indicates we have extended a parametrisation on `Icc (0, 1)` to all real `t`.
-/
def z₂' (t : ℝ) : ℂ := IccExtend (zero_le_one) z₂ t  -- PORT: dropped `@[expose]`, dropped `public`

/-- Parametrisation `t ↦ 1 + i t` of the vertical segment from `1` to `1 + i`. -/
def z₃ (t : Icc (0 : ℝ) 1) : ℂ := 1 + I * t  -- PORT: dropped `@[expose]`, dropped `public`

/-- Extension of `z₃` to a map `ℝ → ℂ` via `IccExtend`.

The prime indicates we have extended a parametrisation on `Icc (0, 1)` to all real `t`.
-/
def z₃' (t : ℝ) : ℂ := IccExtend (zero_le_one) z₃ t  -- PORT: dropped `@[expose]`, dropped `public`

/-- Parametrisation `t ↦ 1 - t + i` of the horizontal segment from `1 + i` to `i`. -/
def z₄ (t : Icc (0 : ℝ) 1) : ℂ := 1 - t + I  -- PORT: dropped `@[expose]`, dropped `public`

/-- Extension of `z₄` to a map `ℝ → ℂ` via `IccExtend`.

The prime indicates we have extended a parametrisation on `Icc (0, 1)` to all real `t`.
-/
def z₄' (t : ℝ) : ℂ := IccExtend (zero_le_one) z₄ t  -- PORT: dropped `@[expose]`, dropped `public`

/-- Parametrisation `t ↦ i t` of the vertical segment from `0` to `i`. -/
def z₅ (t : Icc (0 : ℝ) 1) : ℂ := I * t  -- PORT: dropped `@[expose]`, dropped `public`

/-- Extension of `z₅` to a map `ℝ → ℂ` via `IccExtend`.

The prime indicates we have extended a parametrisation on `Icc (0, 1)` to all real `t`.
-/
def z₅' (t : ℝ) : ℂ := IccExtend (zero_le_one) z₅ t  -- PORT: dropped `@[expose]`, dropped `public`

/-- Parametrisation `t ↦ i t` of the ray `i * Ici 1`. -/
def z₆ (t : Ici (1 : ℝ)) : ℂ := I * t  -- PORT: dropped `@[expose]`, dropped `public`

/-- Extension of `z₆` to a map `ℝ → ℂ` via `IciExtend`.

The prime indicates we have extended a parametrisation on `Ici 1` to all real `t`.
-/
def z₆' (t : ℝ) : ℂ := IciExtend z₆ t  -- PORT: dropped `@[expose]`, dropped `public`

/-- The imaginary part of `z₂'` is always positive (in fact, it is equal to `1`). -/
lemma im_z₂'_pos_all (t : ℝ) : 0 < (z₂' t).im := by  -- PORT: dropped `public`
  simp [z₂', Set.IccExtend_apply, z₂]

/-- The imaginary part of `z₄'` is always positive (in fact, it is equal to `1`). -/
lemma im_z₄'_pos_all (t : ℝ) : 0 < (z₄' t).im := by  -- PORT: dropped `public`
  simp [z₄', Set.IccExtend_apply, z₄]

/-- The imaginary part of `z₂'` is constantly equal to `1`. -/
lemma im_z₂'_eq_one (t : ℝ) : (z₂' t).im = (1 : ℝ) := by  -- PORT: dropped `public`
  simp [z₂', Set.IccExtend_apply, z₂]

/-- The imaginary part of `z₄'` is constantly equal to `1`. -/
lemma im_z₄'_eq_one (t : ℝ) : (z₄' t).im = (1 : ℝ) := by  -- PORT: dropped `public`
  simp [z₄', Set.IccExtend_apply, z₄]

/-- The extended parametrisation `z₅'` stays in the closed unit disk. -/
lemma norm_z₅'_le_one (t : ℝ) : ‖z₅' t‖ ≤ 1 := by  -- PORT: dropped `public`
  set u : ℝ := max 0 (min 1 t) with hu
  have hu1 : u ≤ 1 := by simp [hu]
  have hnorm : ‖z₅' t‖ = u := by
    simp [z₅', Set.IccExtend_apply, z₅, hu, Complex.norm_real]
  simpa [hnorm] using hu1

/-- The extended parametrisation `z₁'` stays in the closed ball of radius `2` centered at `0`. -/
lemma norm_z₁'_le_two (t : ℝ) : ‖z₁' t‖ ≤ 2 := by  -- PORT: dropped `public`
  set u : ℝ := max 0 (min 1 t) with hu
  have hu0 : 0 ≤ u := by simp [hu]
  have hu1 : u ≤ 1 := by simp [hu]
  have huabs : |u| ≤ 1 := by
    simpa [abs_of_nonneg hu0] using hu1
  have hz : z₁' t = (-1 : ℂ) + (I : ℂ) * (u : ℂ) := by
    simp [z₁', Set.IccExtend_apply, z₁, hu]
  calc
    ‖z₁' t‖ = ‖(-1 : ℂ) + (I : ℂ) * (u : ℂ)‖ := by simp [hz]
    _ ≤ ‖(-1 : ℂ)‖ + ‖(I : ℂ) * (u : ℂ)‖ := norm_add_le _ _
    _ = (1 : ℝ) + ‖(u : ℂ)‖ := by simp
    _ = 1 + |u| := by simp [Complex.norm_real]
    _ ≤ 1 + 1 := by
          simpa [add_comm] using add_le_add_right huabs 1
    _ = 2 := by ring

/-- The extended parametrisation `z₂'` stays in the closed ball of radius `2` centered at `0`. -/
lemma norm_z₂'_le_two (t : ℝ) : ‖z₂' t‖ ≤ 2 := by  -- PORT: dropped `public`
  set u : ℝ := max 0 (min 1 t) with hu
  have hu0 : 0 ≤ u := by simp [hu]
  have hu1 : u ≤ 1 := by simp [hu]
  have habs : |u - 1| ≤ 1 := by
    grind only [= max_def, = min_def, = abs.eq_1]
  have hnorm : ‖(-1 : ℂ) + (u : ℂ)‖ ≤ 1 := by
    have : ‖(-1 : ℂ) + (u : ℂ)‖ = |u - 1| := by
      simpa [sub_eq_add_neg, add_assoc, add_left_comm, add_comm] using
        (Complex.norm_real (u - 1))
    simpa [this] using habs
  have hz : z₂' t = ((-1 : ℂ) + (u : ℂ)) + (I : ℂ) := by
    simp [z₂', Set.IccExtend_apply, z₂, hu]
  calc
    ‖z₂' t‖ = ‖((-1 : ℂ) + (u : ℂ)) + (I : ℂ)‖ := by simp [hz]
    _ ≤ ‖(-1 : ℂ) + (u : ℂ)‖ + ‖(I : ℂ)‖ := norm_add_le _ _
    _ ≤ (1 : ℝ) + 1 := add_le_add hnorm (by simp)
    _ = 2 := by ring

/-- The extended parametrisation `z₄'` stays in the closed ball of radius `2` centered at `0`. -/
lemma norm_z₄'_le_two (t : ℝ) : ‖z₄' t‖ ≤ 2 := by  -- PORT: dropped `public`
  set u : ℝ := max 0 (min 1 t) with hu
  have hu0 : 0 ≤ u := by simp [hu]
  have hu1 : u ≤ 1 := by simp [hu]
  have habs : |1 - u| ≤ 1 := by
    have hle : 0 ≤ 1 - u := sub_nonneg.mpr hu1
    have habs_eq : |1 - u| = 1 - u := abs_of_nonneg hle
    simpa [habs_eq] using sub_le_self (1 : ℝ) hu0
  have hnorm : ‖(1 : ℂ) - (u : ℂ)‖ ≤ 1 := by
    have : ‖(1 : ℂ) - (u : ℂ)‖ = |1 - u| := by
      simpa using Complex.norm_real (1 - u)
    simpa [this] using habs
  have hz : z₄' t = ((1 : ℂ) - (u : ℂ)) + (I : ℂ) := by
    simp [z₄', Set.IccExtend_apply, z₄, hu, sub_eq_add_neg]
  calc
    ‖z₄' t‖ = ‖((1 : ℂ) - (u : ℂ)) + (I : ℂ)‖ := by simp [hz]
    _ ≤ ‖(1 : ℂ) - (u : ℂ)‖ + ‖(I : ℂ)‖ := norm_add_le _ _
    _ ≤ (1 : ℝ) + 1 := add_le_add hnorm (by simp)
    _ = 2 := by ring

end Parametrisations

section UpperHalfPlane

open scoped UpperHalfPlane _root_.UpperHalfPlane  -- PORT: also opens the root namespace (inside `SPPort` a bare name opens only `SPPort.<name>`)

private lemma im_pos_of_mapsto {s : Set ℝ} {f : ℝ → ℂ} (hf : MapsTo f s ℍ₀) {t : ℝ} (ht : t ∈ s) :
    0 < (f t).im := by
  simpa [UpperHalfPlane.upperHalfPlaneSet] using hf ht

/-- The map `z₁'` sends `Ioc 0 1` into the upper half-plane. -/
lemma z₁'_mapsto : MapsTo z₁' (Ioc 0 1) ℍ₀ := by  -- PORT: dropped `public`
  intro t ht
  simpa [UpperHalfPlane.upperHalfPlaneSet, z₁', IccExtend_of_mem, mem_Icc_of_Ioc ht, z₁] using ht.1

/-- For `t ∈ Ioc 0 1`, the point `z₁' t` has positive imaginary part. -/
lemma im_z₁'_pos {t : ℝ} (ht : t ∈ Ioc 0 1) : 0 < (z₁' t).im := by  -- PORT: dropped `public`
  simpa using im_pos_of_mapsto z₁'_mapsto ht

/-- The map `z₂'` sends `Icc 0 1` into the upper half-plane. -/
lemma z₂'_mapsto : MapsTo z₂' (Icc 0 1) ℍ₀ := by  -- PORT: dropped `public`
  intro t ht
  simp [UpperHalfPlane.upperHalfPlaneSet, z₂', IccExtend_of_mem zero_le_one z₂ ht, z₂]

/-- For `t ∈ Icc 0 1`, the point `z₂' t` has positive imaginary part. -/
lemma im_z₂'_pos {t : ℝ} (ht : t ∈ Icc 0 1) : 0 < (z₂' t).im := by  -- PORT: dropped `public`
  simpa using im_pos_of_mapsto z₂'_mapsto ht

/-- The map `z₃'` sends `Ioc 0 1` into the upper half-plane. -/
lemma z₃'_mapsto : MapsTo z₃' (Ioc 0 1) ℍ₀ := by  -- PORT: dropped `public`
  intro t ht
  simpa [UpperHalfPlane.upperHalfPlaneSet, z₃', IccExtend_of_mem, mem_Icc_of_Ioc ht, z₃] using ht.1

/-- For `t ∈ Ioc 0 1`, the point `z₃' t` has positive imaginary part. -/
lemma im_z₃'_pos {t : ℝ} (ht : t ∈ Ioc 0 1) : 0 < (z₃' t).im := by  -- PORT: dropped `public`
  simpa using im_pos_of_mapsto z₃'_mapsto ht

/-- The map `z₄'` sends `Icc 0 1` into the upper half-plane. -/
lemma z₄'_mapsto : MapsTo z₄' (Icc 0 1) ℍ₀ := by  -- PORT: dropped `public`
  intro t ht
  simp [UpperHalfPlane.upperHalfPlaneSet, z₄', IccExtend_of_mem zero_le_one z₄ ht, z₄]

/-- For `t ∈ Icc 0 1`, the point `z₄' t` has positive imaginary part. -/
lemma im_z₄'_pos {t : ℝ} (ht : t ∈ Icc 0 1) : 0 < (z₄' t).im := by  -- PORT: dropped `public`
  simpa using im_pos_of_mapsto z₄'_mapsto ht

/-- The map `z₅'` sends `Ioc 0 1` into the upper half-plane. -/
lemma z₅'_mapsto : MapsTo z₅' (Ioc 0 1) ℍ₀ := by  -- PORT: dropped `public`
  intro t ht
  simpa [UpperHalfPlane.upperHalfPlaneSet, z₅', IccExtend_of_mem, mem_Icc_of_Ioc ht, z₅] using ht.1

/-- For `t ∈ Ioc 0 1`, the point `z₅' t` has positive imaginary part. -/
lemma im_z₅'_pos {t : ℝ} (ht : t ∈ Ioc 0 1) : 0 < (z₅' t).im := by  -- PORT: dropped `public`
  simpa using im_pos_of_mapsto z₅'_mapsto ht

/-- The map `z₆'` sends `Ici 1` into the upper half-plane. -/
lemma z₆'_mapsto : MapsTo z₆' (Ici 1) ℍ₀ := by  -- PORT: dropped `public`
  intro t ht
  have ht0 : 0 < t := lt_of_lt_of_le one_pos ht
  simpa [UpperHalfPlane.upperHalfPlaneSet, z₆', IciExtend_of_mem, ht, z₆] using ht0

end UpperHalfPlane

section eq_of_mem

/-- On `Icc 0 1`, the extension `z₁'` agrees with the original parametrisation `z₁`. -/
lemma z₁'_eq_of_mem {t : ℝ} (ht : t ∈ Icc 0 1) : z₁' t = -1 + I * t := by  -- PORT: dropped `public`
  rw [z₁', IccExtend_of_mem zero_le_one z₁ ht, z₁]

/-- On `Icc 0 1`, the extension `z₂'` agrees with the original parametrisation `z₂`. -/
lemma z₂'_eq_of_mem {t : ℝ} (ht : t ∈ Icc 0 1) : z₂' t = -1 + t + I := by  -- PORT: dropped `public`
  rw [z₂', IccExtend_of_mem zero_le_one z₂ ht, z₂]

/-- On `Icc 0 1`, the extension `z₃'` agrees with the original parametrisation `z₃`. -/
lemma z₃'_eq_of_mem {t : ℝ} (ht : t ∈ Icc 0 1) : z₃' t = 1 + I * t := by  -- PORT: dropped `public`
  rw [z₃', IccExtend_of_mem zero_le_one z₃ ht, z₃]

/-- On `Icc 0 1`, the extension `z₄'` agrees with the original parametrisation `z₄`. -/
lemma z₄'_eq_of_mem {t : ℝ} (ht : t ∈ Icc 0 1) : z₄' t = 1 - t + I := by  -- PORT: dropped `public`
  rw [z₄', IccExtend_of_mem zero_le_one z₄ ht, z₄]

/-- On `Icc 0 1`, the extension `z₅'` agrees with the original parametrisation `z₅`. -/
lemma z₅'_eq_of_mem {t : ℝ} (ht : t ∈ Icc 0 1) : z₅' t = I * t := by  -- PORT: dropped `public`
  rw [z₅', IccExtend_of_mem zero_le_one z₅ ht, z₅]

/-- On `Ici 1`, the extension `z₆'` agrees with the original parametrisation `z₆`. -/
lemma z₆'_eq_of_mem {t : ℝ} (ht : t ∈ Ici 1) : z₆' t = I * t := by  -- PORT: dropped `public`
  rw [z₆', IciExtend_of_mem z₆ ht, z₆]

/-- On `Icc 0 1`, the points `z₃' t` and `z₅' t` differ by the translation `+ 1`. -/
lemma z₃'_eq_z₅'_add_one {t : ℝ} (ht : t ∈ Icc 0 1) : z₃' t = z₅' t + 1 := by  -- PORT: dropped `public`
  simp [z₃'_eq_of_mem (t := t) ht, z₅'_eq_of_mem (t := t) ht, add_comm]

end eq_of_mem

end MagicFunction.Parametrisations

end SPPort  -- PORT: see the namespace line
