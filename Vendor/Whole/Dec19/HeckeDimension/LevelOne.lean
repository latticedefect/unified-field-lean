import Mathlib
import Vendor.Whole.Dec19.HeckeDimension.HeckeSpace

/-!
# Hecke's space at `λ = 1`: the level-one modular forms

For even natural `k`, a modular form of level one and weight `k` is a Hecke form of signature `(1, k, (−1)^{k/2})`
(`isHeckeForm_of_modularForm`), and conversely (`exists_modularForm_of_isHeckeForm`); the two spaces are linearly
equivalent (`levelOneEquiv`), so `M(1, k, (−1)^{k/2})` has the dimension `⌊k/12⌋` or `⌊k/12⌋ + 1` of the level-one
dimension formula (`rank_heckeSpace_one`) and is finite-dimensional (`finite_heckeSpace_one`).

On the proof path: `λ = 1 = 2 cos(π/3)` is the first rung of the ladder in Hecke's dimension theorem, where the
functional equation `Φ(k − s) = (−1)^{k/2} Φ(s)` determines its Dirichlet series up to a finite-dimensional space.
-/

set_option autoImplicit false

open Complex UpperHalfPlane ModularGroup MatrixGroups ModularForm

namespace RH.HeckeDimension

open scoped MatrixGroups

/-- The sign of level one at even weight `k`: `(−1)^{k/2}`. -/
def levelOneSign (k : ℕ) : ℂ := (-1) ^ (k / 2)

/-- For even `k`, `τ^k = (−1)^{k/2} (−iτ)^k`. -/
theorem pow_eq_levelOneSign_mul {k : ℕ} (hk : Even k) (z : ℂ) :
    z ^ k = levelOneSign k * (-Complex.I * z) ^ (((k : ℝ) : ℂ)) := by
  obtain ⟨m, rfl⟩ := hk
  have hm : (m + m) / 2 = m := by omega
  have hc : (((m + m : ℕ) : ℝ) : ℂ) = ((m + m : ℕ) : ℂ) := by push_cast; ring
  rw [levelOneSign, hm, hc, cpow_natCast, mul_pow, ← two_mul, pow_mul, pow_mul, neg_sq, I_sq, ← mul_assoc,
    ← mul_pow, show ((-1 : ℂ) * -1) = 1 by ring, one_pow, one_mul]

set_option backward.isDefEq.respectTransparency false in
/-- The automorphy factor of `T` is `1`. -/
theorem denom_T_eq_one (z : ℍ) : denom T z = 1 := by simp [ModularGroup.T, ModularGroup.denom_apply]

/-- A Hecke form of width `1` is periodic under `T`. -/
theorem slash_T_eq {k : ℕ} {f : ℍ → ℂ} (hf : IsHeckeForm 1 (k : ℝ) (levelOneSign k) f) :
    f ∣[(k : ℤ)] T = f := by
  ext τ
  rw [ModularForm.SL_slash_apply, modular_T_smul, hf.periodic, denom_T_eq_one]
  simp

/-- A Hecke form of signature `(1, k, (−1)^{k/2})`, `k` even, is invariant under the slash action of `S`. -/
theorem slash_S_eq {k : ℕ} (hk : Even k) {f : ℍ → ℂ} (hf : IsHeckeForm 1 (k : ℝ) (levelOneSign k) f) :
    f ∣[(k : ℤ)] S = f := by
  ext τ
  rw [SlashInvariantForm.slash_S_apply]
  have h := hf.inversion τ
  rw [modular_S_smul] at h
  rw [h, ← pow_eq_levelOneSign_mul hk, zpow_neg, zpow_natCast]
  field_simp [pow_ne_zero k τ.ne_zero]

/-- A growth bound gives boundedness at `i∞`. -/
theorem isBoundedAtImInfty_of_growth {f : ℍ → ℂ} {C : ℝ} {n : ℕ}
    (h : ∀ τ : ℍ, ‖f τ‖ ≤ C * (1 + (τ.im⁻¹) ^ n)) : IsBoundedAtImInfty f := by
  rw [isBoundedAtImInfty_iff]
  refine ⟨2 * |C|, 1, fun τ hτ => ?_⟩
  have hx : 0 < τ.im⁻¹ := inv_pos.mpr τ.im_pos
  have hx1 : τ.im⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hτ
  have hp : (τ.im⁻¹) ^ n ≤ 1 := pow_le_one₀ hx.le hx1
  have hp0 : 0 ≤ (τ.im⁻¹) ^ n := pow_nonneg hx.le n
  calc ‖f τ‖ ≤ C * (1 + (τ.im⁻¹) ^ n) := h τ
    _ ≤ |C| * (1 + (τ.im⁻¹) ^ n) := mul_le_mul_of_nonneg_right (le_abs_self C) (by linarith)
    _ ≤ |C| * 2 := mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg C)
    _ = 2 * |C| := by ring

/-- The level-one modular form with the same function as a Hecke form of signature `(1, k, (−1)^{k/2})`. -/
noncomputable def ofHeckeForm {k : ℕ} (hk : Even k) {f : ℍ → ℂ}
    (hf : IsHeckeForm 1 (k : ℝ) (levelOneSign k) f) : ModularForm 𝒮ℒ (k : ℤ) where
  toFun := f
  slash_action_eq' γ hγ := by
    obtain ⟨g, rfl⟩ := MonoidHom.mem_range.mp hγ
    exact SlashInvariantForm.slash_action_generators_SL2Z (slash_S_eq hk hf) (slash_T_eq hf) g
  holo' := UpperHalfPlane.mdifferentiable_iff.mpr hf.holo
  bdd_at_cusps' {c} hc := by
    obtain ⟨C, n, h⟩ := hf.growth
    have hinv := SlashInvariantForm.slash_action_generators_SL2Z (slash_S_eq hk hf) (slash_T_eq hf)
    obtain ⟨γ, rfl⟩ := isCusp_SL2Z_iff'.mp hc
    refine (OnePoint.isBoundedAt_iff_exists_SL2Z hc).mpr ⟨γ, rfl, ?_⟩
    rw [hinv γ]
    exact isBoundedAtImInfty_of_growth h

theorem coe_ofHeckeForm {k : ℕ} (hk : Even k) {f : ℍ → ℂ} (hf : IsHeckeForm 1 (k : ℝ) (levelOneSign k) f) :
    (ofHeckeForm hk hf : ℍ → ℂ) = f :=
  rfl

/-- A modular form of level one and even weight `k` is a Hecke form of signature `(1, k, (−1)^{k/2})`. -/
theorem isHeckeForm_of_modularForm {k : ℕ} (hk : Even k) (f : ModularForm 𝒮ℒ (k : ℤ)) :
    IsHeckeForm 1 (k : ℝ) (levelOneSign k) (f : ℍ → ℂ) := by
  refine ⟨UpperHalfPlane.mdifferentiable_iff.mp (ModularFormClass.holo f), fun τ => ?_, fun τ => ?_, ?_⟩
  · exact SlashInvariantForm.vAdd_apply_of_mem_strictPeriods f τ one_mem_strictPeriods_SL
  · have h := congr_fun (SlashInvariantForm.slash_action_eqn f _ (MonoidHom.mem_range.mpr ⟨S, rfl⟩)) τ
    change (⇑f ∣[(k : ℤ)] S) τ = f τ at h
    rw [SlashInvariantForm.slash_S_apply, ← modular_S_smul, zpow_neg,
      zpow_natCast] at h
    rw [← pow_eq_levelOneSign_mul hk]
    field_simp [pow_ne_zero k τ.ne_zero] at h
    exact h
  · obtain ⟨C, hC⟩ := ModularFormClass.exists_bound (k := (k : ℤ)) (by positivity) f
    refine ⟨|C|, k, fun τ => ?_⟩
    have hx : 0 < τ.im⁻¹ := inv_pos.mpr τ.im_pos
    have hm : max 1 (1 / τ.im ^ (k : ℤ)) ≤ 1 + (τ.im⁻¹) ^ k := by
      rw [zpow_natCast, one_div, ← inv_pow]
      exact max_le (by linarith [pow_nonneg hx.le k]) (by linarith)
    have hm0 : 0 ≤ max 1 (1 / τ.im ^ (k : ℤ)) := le_trans zero_le_one (le_max_left _ _)
    calc ‖f τ‖ ≤ C * max 1 (1 / τ.im ^ (k : ℤ)) := hC τ
      _ ≤ |C| * max 1 (1 / τ.im ^ (k : ℤ)) := mul_le_mul_of_nonneg_right (le_abs_self C) hm0
      _ ≤ |C| * (1 + (τ.im⁻¹) ^ k) := mul_le_mul_of_nonneg_left hm (abs_nonneg C)

/-- A Hecke form of signature `(1, k, (−1)^{k/2})`, `k` even, is a modular form of level one and weight `k`. -/
theorem exists_modularForm_of_isHeckeForm {k : ℕ} (hk : Even k) {f : ℍ → ℂ}
    (hf : IsHeckeForm 1 (k : ℝ) (levelOneSign k) f) : ∃ F : ModularForm 𝒮ℒ (k : ℤ), (F : ℍ → ℂ) = f :=
  ⟨ofHeckeForm hk hf, rfl⟩

/-- The linear map sending a level-one modular form of even weight `k` to itself in `M(1, k, (−1)^{k/2})`. -/
noncomputable def toHeckeSpace {k : ℕ} (hk : Even k) :
    ModularForm 𝒮ℒ (k : ℤ) →ₗ[ℂ] heckeSpace 1 (k : ℝ) (levelOneSign k) where
  toFun f := ⟨f, isHeckeForm_of_modularForm hk f⟩
  map_add' f g := Subtype.ext (by simp)
  map_smul' c f := Subtype.ext (by simp)

/-- **Hecke's space at `λ = 1` is the space of level-one modular forms.** -/
noncomputable def levelOneEquiv {k : ℕ} (hk : Even k) :
    ModularForm 𝒮ℒ (k : ℤ) ≃ₗ[ℂ] heckeSpace 1 (k : ℝ) (levelOneSign k) :=
  LinearEquiv.ofBijective (toHeckeSpace hk)
    ⟨fun _ _ h => DFunLike.coe_injective (congrArg Subtype.val h),
      fun g => ⟨ofHeckeForm hk g.2, Subtype.ext rfl⟩⟩

theorem levelOneEquiv_apply {k : ℕ} (hk : Even k) (f : ModularForm 𝒮ℒ (k : ℤ)) :
    ((levelOneEquiv hk f : heckeSpace 1 (k : ℝ) (levelOneSign k)) : ℍ → ℂ) = (f : ℍ → ℂ) :=
  rfl

/-- **The first rung of Hecke's dimension theorem**: the dimension of `M(1, k, (−1)^{k/2})` for even `k`. -/
theorem rank_heckeSpace_one {k : ℕ} (hk : Even k) :
    Module.rank ℂ (heckeSpace 1 (k : ℝ) (levelOneSign k)) = if k ≡ 2 [MOD 12] then k / 12 else k / 12 + 1 := by
  rw [← (levelOneEquiv hk).rank_eq, ModularForm.dimension_level_one k hk]

/-- At `λ = 1` and even weight the space is finite-dimensional. -/
theorem finite_heckeSpace_one {k : ℕ} (hk : Even k) : Module.Finite ℂ (heckeSpace 1 (k : ℝ) (levelOneSign k)) :=
  Module.Finite.equiv (levelOneEquiv hk)

/-! ## The rung `q = 3` of the ladder -/

/-- The first rung of the ladder is width one: `2 cos(π/3) = 1`. -/
theorem heckeWidth_three : RH.EisensteinPoint.heckeWidth 3 = 1 := by
  unfold RH.EisensteinPoint.heckeWidth
  norm_num [Real.cos_pi_div_three]

/-- **On the rung `q = 3`**, at even weight `k` and sign `(−1)^{k/2}`, Hecke's space is finite-dimensional of dimension
`k / 12`, or `k / 12 + 1` unless `k ≡ 2` modulo `12`. -/
theorem rank_heckeSpace_rung_three {k : ℕ} (hk : Even k) :
    Module.Finite ℂ (heckeSpace (RH.EisensteinPoint.heckeWidth 3) (k : ℝ) (levelOneSign k)) ∧
      Module.rank ℂ (heckeSpace (RH.EisensteinPoint.heckeWidth 3) (k : ℝ) (levelOneSign k)) =
        if k ≡ 2 [MOD 12] then k / 12 else k / 12 + 1 := by
  rw [heckeWidth_three]
  exact ⟨finite_heckeSpace_one hk, rank_heckeSpace_one hk⟩

end RH.HeckeDimension
