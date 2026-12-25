/-
  Vendor/Whole/Dec25/GrassmannLevels/GramForm.lean

  The Cauchy–Schwarz inequality for the Gram determinant form on a complex inner product space: ym_gap
  `PLAN.md` §G, G3 (Tom 2026-12-25: "Carry it into ym_gap", "close G3 on its gramDet").

  ym_gap's own Gram determinant and its lemmas are in `YMGap/KreinPencil.lean`, whose import cone is the
  Yang–Mills library; this tree's port (`Ports/OpenaiYm/YmGapWick`, six modules) does not hold it, and the
  ym_gap checkout has had no build since it was cloned again on 2026-12-14. So the first section below is
  the `gram` section of `.lake/ym_gap/YMGap/KreinPencil.lean` @8fa51115, lines 71–125, under this namespace,
  with `ℂ` replaced by any field `𝕜` of real or complex scalars (2026-12-25, so that the tree's own steps,
  on real spaces, are instances: `RH.TransferOperator.HasRatio`); it needs Mathlib only. The second section is the new part, the same text as the `gram`
  section of `.lake/ym_gap/YMGap/GramCauchySchwarz.lean`, checked here at this tree's pin.

  * `crossGram u v u' v' = ⟪u,u'⟫⟪v,v'⟫ − ⟪u,v'⟫⟪v,u'⟫`, the inner product of `u ∧ v` and `u' ∧ v'`.
  * `bessel_two`: Bessel's inequality for two orthogonal vectors, not normalised.
  * **`norm_sq_crossGram_le`**: `‖crossGram u v u' v'‖² ≤ gramDet u v · gramDet u' v'`.
  * **`norm_sq_minor_le_of_area`** (Tom: "can't we just prove here"): G3 for any map. If `T` contracts the
    Gram determinant of every pair by `w²`, the 2×2 minors of the kernel `(x, y) ↦ ⟪x, T y⟫` are bounded by
    `w²` times the two squared areas. ym_gap's `gramDet_E_le` is that hypothesis for its transfer step, and
    `contractsAt_iff_area` says it is equivalent to the one-scale inequality, so this is G3.
  * `norm_sq_minor_le_of_area_level`, `exp_rate_le_one`: the same at every level, and ym_gap's factor
    `e^{−Δt}` at most one.

  Left for ym_gap: the instance at its transfer step, one line on `gramDet_E_le` (`norm_sq_minor_E_le` in its
  `GramCauchySchwarz.lean`), compiled when its cone is built.
-/

import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

set_option autoImplicit false

noncomputable section

namespace RH.GrassmannLevels.GramForm

/-! ### ym_gap's Gram determinant (`YMGap/KreinPencil.lean`, lines 71–125, word for word) -/

section gram

variable {𝕜 : Type*} [RCLike 𝕜] {E : Type*} [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]

/-- The Gram determinant of two vectors: the squared area of the parallelogram they span, and the squared norm of
`u ∧ v` in the antisymmetric part of two copies. -/
def gramDet (𝕜 : Type*) [RCLike 𝕜] {E : Type*} [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] (u v : E) : ℝ := ‖u‖ ^ 2 * ‖v‖ ^ 2 - ‖inner 𝕜 u v‖ ^ 2

lemma gramDet_nonneg (u v : E) : 0 ≤ gramDet 𝕜 u v := by
  unfold gramDet
  have h2 : ‖inner 𝕜 u v‖ ^ 2 ≤ (‖u‖ * ‖v‖) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) (norm_inner_le_norm (𝕜 := 𝕜) u v) 2
  rw [mul_pow] at h2
  linarith

lemma gramDet_le (u v : E) : gramDet 𝕜 u v ≤ ‖u‖ ^ 2 * ‖v‖ ^ 2 := by
  unfold gramDet
  linarith [sq_nonneg ‖inner 𝕜 u v‖]

lemma gramDet_comm (u v : E) : gramDet 𝕜 u v = gramDet 𝕜 v u := by
  unfold gramDet
  rw [norm_inner_symm, mul_comm]

lemma gramDet_zero_left (v : E) : gramDet 𝕜 (0 : E) v = 0 := by simp [gramDet]

lemma norm_sq_add_smul_of_orth {x z : E} (h : inner 𝕜 x z = 0) (t : 𝕜) :
    ‖z + t • x‖ ^ 2 = ‖z‖ ^ 2 + ‖t‖ ^ 2 * ‖x‖ ^ 2 := by
  have hzx : inner 𝕜 z x = 0 := by rw [← inner_conj_symm, h, map_zero]
  rw [norm_add_sq (𝕜 := 𝕜), inner_smul_right, hzx, mul_zero, norm_smul, mul_pow]
  simp

/-- If `z` is orthogonal to `x`, the parallelogram of `x` and `z + t x` has squared area `‖x‖² ‖z‖²`. -/
lemma gramDet_orth_add_smul {x z : E} (h : inner 𝕜 x z = 0) (t : 𝕜) :
    gramDet 𝕜 x (z + t • x) = ‖x‖ ^ 2 * ‖z‖ ^ 2 := by
  have hxx : ‖inner 𝕜 x (z + t • x)‖ = ‖t‖ * ‖x‖ ^ 2 := by
    rw [inner_add_right, h, zero_add, inner_smul_right, norm_mul, inner_self_eq_norm_sq_to_K]
    simp
  unfold gramDet
  rw [norm_sq_add_smul_of_orth h, hxx]
  ring

lemma exists_orth_decomp (x y : E) (hx : x ≠ 0) : ∃ (z : E) (t : 𝕜), inner 𝕜 x z = 0 ∧ y = z + t • x := by
  have hxx : inner 𝕜 x x ≠ 0 := inner_self_ne_zero.mpr hx
  refine ⟨y - (inner 𝕜 x y / inner 𝕜 x x) • x, inner 𝕜 x y / inner 𝕜 x x, ?_, (sub_add_cancel _ _).symm⟩
  rw [inner_sub_right, inner_smul_right, div_mul_cancel₀ _ hxx, sub_self]

/-- The Gram determinant does not change when a multiple of the first vector is added to the second. -/
lemma gramDet_add_smul (x y : E) (t : 𝕜) : gramDet 𝕜 x (y + t • x) = gramDet 𝕜 x y := by
  by_cases hx : x = 0
  · subst hx
    simp [gramDet]
  · obtain ⟨z, s, hz, rfl⟩ := exists_orth_decomp (𝕜 := 𝕜) x y hx
    rw [add_assoc, ← add_smul, gramDet_orth_add_smul hz, gramDet_orth_add_smul hz]

end gram

/-! ### The Gram form of two pairs (the `gram` section of ym_gap's `GramCauchySchwarz.lean`) -/

section gram

variable {𝕜 : Type*} [RCLike 𝕜] {E : Type*} [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]

/-- The Gram form of two pairs of vectors, `⟪u,u'⟫⟪v,v'⟫ − ⟪u,v'⟫⟪v,u'⟫`: the inner product of `u ∧ v` and
`u' ∧ v'`, and the 2×2 minor of the kernel `⟪·,·⟫` on the rows `u, v` and the columns `u', v'`. -/
def crossGram (𝕜 : Type*) [RCLike 𝕜] {E : Type*} [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
    (u v u' v' : E) : 𝕜 := inner 𝕜 u u' * inner 𝕜 v v' - inner 𝕜 u v' * inner 𝕜 v u'

lemma crossGram_zero_left (v u' v' : E) : crossGram 𝕜 (0 : E) v u' v' = 0 := by simp [crossGram]

lemma crossGram_zero_right (u v v' : E) : crossGram 𝕜 u v (0 : E) v' = 0 := by simp [crossGram]

/-- The Gram form does not change when a multiple of `u` is added to `v`. -/
lemma crossGram_add_smul_left (u z u' v' : E) (t : 𝕜) :
    crossGram 𝕜 u (z + t • u) u' v' = crossGram 𝕜 u z u' v' := by
  unfold crossGram
  rw [inner_add_left, inner_add_left, inner_smul_left, inner_smul_left]
  ring

/-- The Gram form does not change when a multiple of `u'` is added to `v'`. -/
lemma crossGram_add_smul_right (u v u' z' : E) (t : 𝕜) :
    crossGram 𝕜 u v u' (z' + t • u') = crossGram 𝕜 u v u' z' := by
  unfold crossGram
  rw [inner_add_right, inner_add_right, inner_smul_right, inner_smul_right]
  ring

/-- **Bessel's inequality for two orthogonal vectors**, without normalising them. -/
lemma bessel_two {f g : E} (hfg : inner 𝕜 f g = 0) (x : E) :
    ‖inner 𝕜 x f‖ ^ 2 * ‖g‖ ^ 2 + ‖inner 𝕜 x g‖ ^ 2 * ‖f‖ ^ 2 ≤ ‖x‖ ^ 2 * (‖f‖ ^ 2 * ‖g‖ ^ 2) := by
  by_cases hf : f = 0
  · subst hf
    simp
  obtain ⟨x₁, s, hx₁, rfl⟩ := exists_orth_decomp (𝕜 := 𝕜) f x hf
  have hx₁f : inner 𝕜 x₁ f = 0 := by rw [← inner_conj_symm, hx₁, map_zero]
  have h1 : ‖inner 𝕜 (x₁ + s • f) f‖ = ‖s‖ * ‖f‖ ^ 2 := by
    rw [inner_add_left, hx₁f, zero_add, inner_smul_left, norm_mul, inner_self_eq_norm_sq_to_K]
    simp
  have h2 : inner 𝕜 (x₁ + s • f) g = inner 𝕜 x₁ g := by
    rw [inner_add_left, inner_smul_left, hfg, mul_zero, add_zero]
  have h3 : ‖inner 𝕜 x₁ g‖ ^ 2 ≤ ‖x₁‖ ^ 2 * ‖g‖ ^ 2 := by
    have h := pow_le_pow_left₀ (norm_nonneg _) (norm_inner_le_norm (𝕜 := 𝕜) x₁ g) 2
    rwa [mul_pow] at h
  rw [h1, h2, norm_sq_add_smul_of_orth hx₁]
  have h4 := mul_le_mul_of_nonneg_right h3 (sq_nonneg ‖f‖)
  nlinarith [h4]

/-- With the second pair orthogonal, the Gram form is bounded by the four norms. -/
lemma norm_sq_crossGram_le_of_orth (u z : E) {u' z' : E} (h : inner 𝕜 u' z' = 0) :
    ‖crossGram 𝕜 u z u' z'‖ ^ 2 ≤ (‖u‖ ^ 2 * ‖z‖ ^ 2) * (‖u'‖ ^ 2 * ‖z'‖ ^ 2) := by
  have hw : crossGram 𝕜 u z u' z' = inner 𝕜 z (inner 𝕜 u u' • z' + (-inner 𝕜 u z') • u') := by
    unfold crossGram
    rw [inner_add_right, inner_smul_right, inner_smul_right]
    ring
  have horth : inner 𝕜 u' (inner 𝕜 u u' • z') = 0 := by rw [inner_smul_right, h, mul_zero]
  have hnorm : ‖inner 𝕜 u u' • z' + (-inner 𝕜 u z') • u'‖ ^ 2
      = ‖inner 𝕜 u u'‖ ^ 2 * ‖z'‖ ^ 2 + ‖inner 𝕜 u z'‖ ^ 2 * ‖u'‖ ^ 2 := by
    rw [norm_sq_add_smul_of_orth horth, norm_smul, mul_pow, norm_neg]
  have hcs : ‖inner 𝕜 z (inner 𝕜 u u' • z' + (-inner 𝕜 u z') • u')‖ ^ 2
      ≤ ‖z‖ ^ 2 * ‖inner 𝕜 u u' • z' + (-inner 𝕜 u z') • u'‖ ^ 2 := by
    have h := pow_le_pow_left₀ (norm_nonneg _)
      (norm_inner_le_norm (𝕜 := 𝕜) z (inner 𝕜 u u' • z' + (-inner 𝕜 u z') • u')) 2
    rwa [mul_pow] at h
  have hbes := bessel_two h u
  rw [hw]
  calc ‖inner 𝕜 z (inner 𝕜 u u' • z' + (-inner 𝕜 u z') • u')‖ ^ 2
      ≤ ‖z‖ ^ 2 * ‖inner 𝕜 u u' • z' + (-inner 𝕜 u z') • u'‖ ^ 2 := hcs
    _ = ‖z‖ ^ 2 * (‖inner 𝕜 u u'‖ ^ 2 * ‖z'‖ ^ 2 + ‖inner 𝕜 u z'‖ ^ 2 * ‖u'‖ ^ 2) := by rw [hnorm]
    _ ≤ ‖z‖ ^ 2 * (‖u‖ ^ 2 * (‖u'‖ ^ 2 * ‖z'‖ ^ 2)) := mul_le_mul_of_nonneg_left hbes (sq_nonneg _)
    _ = (‖u‖ ^ 2 * ‖z‖ ^ 2) * (‖u'‖ ^ 2 * ‖z'‖ ^ 2) := by ring

/-- **The Cauchy–Schwarz inequality for the Gram determinant form.** For two pairs of vectors of a complex inner
product space, `|⟪u,u'⟫⟪v,v'⟫ − ⟪u,v'⟫⟪v,u'⟫|² ≤ gramDet 𝕜 u v · gramDet 𝕜 u' v'`. -/
theorem norm_sq_crossGram_le (u v u' v' : E) :
    ‖crossGram 𝕜 u v u' v'‖ ^ 2 ≤ gramDet 𝕜 u v * gramDet 𝕜 u' v' := by
  by_cases hu : u = 0
  · subst hu
    rw [crossGram_zero_left, norm_zero, zero_pow two_ne_zero]
    exact mul_nonneg (gramDet_nonneg _ _) (gramDet_nonneg _ _)
  by_cases hu' : u' = 0
  · subst hu'
    rw [crossGram_zero_right, norm_zero, zero_pow two_ne_zero]
    exact mul_nonneg (gramDet_nonneg _ _) (gramDet_nonneg _ _)
  obtain ⟨z, t, hz, rfl⟩ := exists_orth_decomp (𝕜 := 𝕜) u v hu
  obtain ⟨z', t', hz', rfl⟩ := exists_orth_decomp (𝕜 := 𝕜) u' v' hu'
  rw [crossGram_add_smul_left, crossGram_add_smul_right, gramDet_orth_add_smul hz, gramDet_orth_add_smul hz']
  exact norm_sq_crossGram_le_of_orth u z hz'

/-- **The 2×2 minors of a kernel with contracting areas** (`PLAN.md` §G, G3, for any map). If `T` contracts the
Gram determinant of every pair by `w²`, the minor of the kernel `(x, y) ↦ ⟪x, T y⟫` on the rows `u, v` and the
columns `u', v'` has squared norm at most `w²` times the two squared areas. -/
theorem norm_sq_minor_le_of_area (T : E → E) {w : ℝ}
    (hT : ∀ u v : E, gramDet 𝕜 (T u) (T v) ≤ w ^ 2 * gramDet 𝕜 u v) (u v u' v' : E) :
    ‖crossGram 𝕜 u v (T u') (T v')‖ ^ 2 ≤ w ^ 2 * (gramDet 𝕜 u v * gramDet 𝕜 u' v') :=
  calc ‖crossGram 𝕜 u v (T u') (T v')‖ ^ 2
      ≤ gramDet 𝕜 u v * gramDet 𝕜 (T u') (T v') := norm_sq_crossGram_le _ _ _ _
    _ ≤ gramDet 𝕜 u v * (w ^ 2 * gramDet 𝕜 u' v') := mul_le_mul_of_nonneg_left (hT u' v') (gramDet_nonneg u v)
    _ = w ^ 2 * (gramDet 𝕜 u v * gramDet 𝕜 u' v') := by ring

end gram

/-! ### Levels -/

section levels

variable {𝕜 : Type*} [RCLike 𝕜] {E : Type*} [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]

/-- **The minors at every level.** For a family of maps `T t` whose Gram determinants contract by `ρ t ²`, the
2×2 minors of the kernel at level `t` are bounded by `ρ t ²` times the two squared areas: as `ρ t` tends to zero
the kernel tends to rank one at that rate. -/
theorem norm_sq_minor_le_of_area_level {ι : Type*} (T : ι → E → E) (ρ : ι → ℝ)
    (hT : ∀ t u v, gramDet 𝕜 (T t u) (T t v) ≤ ρ t ^ 2 * gramDet 𝕜 u v) (t : ι) (u v u' v' : E) :
    ‖crossGram 𝕜 u v (T t u') (T t v')‖ ^ 2 ≤ ρ t ^ 2 * (gramDet 𝕜 u v * gramDet 𝕜 u' v') :=
  norm_sq_minor_le_of_area (T t) (hT t) u v u' v'

/-- ym_gap's factor at level `t`, `e^{−Δt}` with `Δ = −log w / ℓ`, is at most one. -/
lemma exp_rate_le_one {w ℓ t : ℝ} (hw0 : 0 < w) (hw1 : w < 1) (hℓ : 0 ≤ ℓ) (ht : 0 ≤ t) :
    Real.exp (-(-Real.log w / ℓ) * t) ≤ 1 := by
  rw [Real.exp_le_one_iff]
  have h1 : 0 ≤ -Real.log w / ℓ := div_nonneg (neg_nonneg.mpr (Real.log_nonpos hw0.le hw1.le)) hℓ
  nlinarith [mul_nonneg h1 ht]

end levels

end RH.GrassmannLevels.GramForm

#print axioms RH.GrassmannLevels.GramForm.norm_sq_crossGram_le
#print axioms RH.GrassmannLevels.GramForm.bessel_two
#print axioms RH.GrassmannLevels.GramForm.norm_sq_minor_le_of_area
#print axioms RH.GrassmannLevels.GramForm.norm_sq_minor_le_of_area_level
