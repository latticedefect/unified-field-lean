import Vendor.Whole.Dec18.SethWilsonNotes.Seth.YMCentre.Toy2D.CharComplete

/-!
# Convolution square root of the normalized `SU(2)` Wilson weight (`YMCentre/Spectral/SU2ConvSqrt.lean`)

Module C of the 4D rectangular Wilson spectral realization packet (built solely on canonical
`YMCentre.Toy2D.CharComplete` and the unconditional `openSU2CharacterStatements`).
-/
set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section

namespace YMCentre.Spectral
open StatementsV3 MeasureTheory YMCentre.Toy2D
open YMCentre.Compactified (halfReTr)
variable {β : ℝ}

/-- Normalized `SU(2)` Wilson plaquette weight `exp(-β (1 - ½ Re tr U))`. -/
def normPlaqWeight (β : ℝ) (U : SUN 2) : ℝ := Real.exp (-β * (1 - halfReTr U))

theorem normPlaqWeight_eq (β : ℝ) (U : SUN 2) : normPlaqWeight β U = Real.exp (-β) * plaqWeight β U := by
  rw [normPlaqWeight, plaqWeight, ← Real.exp_add]; congr 1; ring
theorem normPlaqWeight_zero (U : SUN 2) : normPlaqWeight 0 U = 1 := by simp [normPlaqWeight]
theorem continuous_normPlaqWeight (β : ℝ) : Continuous (normPlaqWeight β) :=
  Real.continuous_exp.comp (continuous_const.mul (continuous_const.sub continuous_halfReTr))
theorem normPlaqWeight_conj (β : ℝ) (g U : SUN 2) : normPlaqWeight β (g * U * g⁻¹) = normPlaqWeight β U := by
  rw [normPlaqWeight, normPlaqWeight, halfReTr_conj]
private lemma chiK_inv' (k : ℕ) (U : SUN 2) : chiK k U⁻¹ = chiK k U := by rw [chiK, chiK, halfReTr_inv]

/-- Exact character convolution orthogonality on `SU(2)`. -/
theorem chiK_conv (k l : ℕ) (x y : SUN 2) :
    ∫ z, chiK k (x * z⁻¹) * chiK l (y * z⁻¹) ∂(sunHaar 2) =
      if k = l then chiK k (x * y⁻¹) / ((k : ℝ) + 1) else 0 := by
  set Q : SUN 2 := (x * y⁻¹)⁻¹ with hQ
  have hshift : ∫ z, chiK k (x * z⁻¹) * chiK l (y * z⁻¹) ∂(sunHaar 2) =
      ∫ z, chiK k (z * Q) * chiK l z ∂(sunHaar 2) := by
    rw [← integral_mul_right_eq_self (μ := sunHaar 2) (fun z => chiK k (x * z⁻¹) * chiK l (y * z⁻¹)) y]
    refine integral_congr_ae (ae_of_all _ fun z => ?_); dsimp only
    rw [show x * (z * y)⁻¹ = (z * Q)⁻¹ by rw [hQ]; group, show y * (z * y)⁻¹ = z⁻¹ by group, chiK_inv', chiK_inv']
  set F : SUN 2 → SUN 2 → ℝ := fun g z => chiK k (g * z * g⁻¹ * Q) * chiK l z with hF
  have h1 : ∀ g : SUN 2, ∫ z, F g z ∂(sunHaar 2) = ∫ z, chiK k (z * Q) * chiK l z ∂(sunHaar 2) := fun g => by
    rw [← integral_conj_invariant (fun z => chiK k (z * Q) * chiK l z) g]
    congr 1; ext z; simp only [hF, chiK_conj]
  have hFint : Integrable (Function.uncurry F) ((sunHaar 2).prod (sunHaar 2)) :=
    (((continuous_chiK k).comp (((continuous_fst.mul continuous_snd).mul continuous_fst.inv).mul
      continuous_const)).mul ((continuous_chiK l).comp continuous_snd)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
  calc ∫ z, chiK k (x * z⁻¹) * chiK l (y * z⁻¹) ∂(sunHaar 2)
      = ∫ z, chiK k (z * Q) * chiK l z ∂(sunHaar 2) := hshift
    _ = ∫ g, ∫ z, F g z ∂(sunHaar 2) ∂(sunHaar 2) := by simp [h1]
    _ = ∫ z, ∫ g, F g z ∂(sunHaar 2) ∂(sunHaar 2) := integral_integral_swap hFint
    _ = ∫ z, chiK k z * chiK l z * (chiK k Q / ((k : ℝ) + 1)) ∂(sunHaar 2) := by
        congr 1; ext z; simp only [hF]; rw [integral_mul_const, openSU2CharacterStatements.schur_junction]; ring
    _ = (∫ z, chiK k z * chiK l z ∂(sunHaar 2)) * (chiK k Q / ((k : ℝ) + 1)) := integral_mul_const _ _
    _ = if k = l then chiK k (x * y⁻¹) / ((k : ℝ) + 1) else 0 := by
        rw [char_orthonormal openSU2CharacterStatements, hQ, chiK_inv']; split_ifs <;> simp

/-- Character coefficients of the convolution square root of `plaqWeight β`. -/
def sqrtCoeff (β : ℝ) (k : ℕ) : ℝ := ((k : ℝ) + 1) * Real.sqrt (Zβ β * cHat β k)

private lemma sqrtCoeff_nonneg (β : ℝ) (k : ℕ) : 0 ≤ sqrtCoeff β k := by unfold sqrtCoeff; positivity
private lemma norm_sqrtCoeff_chiK_le (β : ℝ) (k : ℕ) (U : SUN 2) :
    ‖sqrtCoeff β k * chiK k U‖ ≤ sqrtCoeff β k * 3 ^ k := by
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sqrtCoeff_nonneg β k)]
  exact mul_le_mul_of_nonneg_left (abs_chiK_le k U) (sqrtCoeff_nonneg β k)

theorem summable_sqrtCoeff (hβ : 0 < β) : Summable fun k => sqrtCoeff β k * 3 ^ k := by
  refine Summable.of_nonneg_of_le (fun k => mul_nonneg (sqrtCoeff_nonneg β k) (by positivity))
    (fun k => le_of_sq_le_sq ?_ (by positivity))
    ((summable_geometric_of_lt_one (show (0 : ℝ) ≤ 1 / 2 by norm_num) (by norm_num)).mul_left
      (Real.sqrt (Zβ β * Real.exp (36 * β))))
  have hZ0 : 0 ≤ Zβ β := (Zβ_pos β).le
  have hk1 : (k : ℝ) + 1 ≠ 0 := by positivity
  have hpow : ((k : ℝ) + 1) ≤ 2 ^ k := by exact_mod_cast k.lt_two_pow_self
  have hf : ((k + 1).factorial : ℝ) = ((k : ℝ) + 1) * (k.factorial : ℝ) := by rw [Nat.factorial_succ]; push_cast; ring
  have hexp : (36 * β) ^ k / (k.factorial : ℝ) ≤ Real.exp (36 * β) :=
    Real.pow_div_factorial_le_exp (36 * β) (by positivity) k
  have hpe : (2 : ℝ) ^ k * (β / 2) ^ k * ((3 : ℝ) ^ k) ^ 2 = (36 * β) ^ k * ((1 / 2 : ℝ) ^ k) ^ 2 := by
    rw [pow_right_comm (3 : ℝ), pow_right_comm (1 / 2 : ℝ), ← mul_pow, ← mul_pow, ← mul_pow]; congr 1; ring
  rw [sqrtCoeff, mul_pow, mul_pow, Real.sq_sqrt (mul_nonneg hZ0 (cHat_pos hβ k).le),
    mul_pow, Real.sq_sqrt (mul_nonneg hZ0 (Real.exp_pos _).le)]
  calc ((k : ℝ) + 1) ^ 2 * (Zβ β * cHat β k) * ((3 : ℝ) ^ k) ^ 2
      ≤ ((k : ℝ) + 1) ^ 2 * (Zβ β * ((β / 2) ^ k / ((k + 1).factorial : ℝ))) * ((3 : ℝ) ^ k) ^ 2 := by
        gcongr; exact cHat_le_factorial hβ k
    _ = Zβ β * ((k : ℝ) + 1) * ((β / 2) ^ k * ((3 : ℝ) ^ k) ^ 2 / (k.factorial : ℝ)) := by
        rw [hf, show ((k : ℝ) + 1) ^ 2 * (Zβ β * ((β / 2) ^ k / (((k : ℝ) + 1) * (k.factorial : ℝ)))) *
            ((3 : ℝ) ^ k) ^ 2 = Zβ β * ((k : ℝ) + 1) * (((k : ℝ) + 1) * ((β / 2) ^ k * ((3 : ℝ) ^ k) ^ 2) /
            (((k : ℝ) + 1) * (k.factorial : ℝ))) by ring, mul_div_mul_left _ _ hk1]
    _ ≤ Zβ β * 2 ^ k * ((β / 2) ^ k * ((3 : ℝ) ^ k) ^ 2 / (k.factorial : ℝ)) := by gcongr
    _ = Zβ β * ((36 * β) ^ k / (k.factorial : ℝ)) * ((1 / 2 : ℝ) ^ k) ^ 2 := by
        rw [show Zβ β * 2 ^ k * ((β / 2) ^ k * ((3 : ℝ) ^ k) ^ 2 / (k.factorial : ℝ)) =
            Zβ β * ((2 ^ k * (β / 2) ^ k * ((3 : ℝ) ^ k) ^ 2) / (k.factorial : ℝ)) by ring, hpe]; ring
    _ ≤ Zβ β * Real.exp (36 * β) * ((1 / 2 : ℝ) ^ k) ^ 2 := by gcongr

/-- Convolution square-root kernel of `normPlaqWeight β` on `SU(2)` for all `β ≥ 0`. -/
def convSqrt (β : ℝ) (U : SUN 2) : ℝ :=
  if 0 < β then Real.exp (-β / 2) * ∑' k : ℕ, sqrtCoeff β k * chiK k U else 1

private lemma continuous_sqrtSeries (hβ : 0 < β) :
    Continuous fun U : SUN 2 => ∑' k : ℕ, sqrtCoeff β k * chiK k U :=
  continuous_tsum (fun k => continuous_const.mul (continuous_chiK k))
    (summable_sqrtCoeff hβ) (norm_sqrtCoeff_chiK_le β)

theorem continuous_convSqrt (β : ℝ) (hβ : 0 ≤ β) : Continuous (convSqrt β) := by
  rcases hβ.eq_or_lt with rfl | hβ
  · rw [show convSqrt 0 = fun _ => 1 from funext fun _ => by rw [convSqrt, if_neg (lt_irrefl 0)]]
    exact continuous_const
  · rw [show convSqrt β = fun U => Real.exp (-β / 2) * ∑' k : ℕ, sqrtCoeff β k * chiK k U from
      funext fun _ => by rw [convSqrt, if_pos hβ]]
    exact continuous_const.mul (continuous_sqrtSeries hβ)

theorem convSqrt_conj (β : ℝ) (g U : SUN 2) : convSqrt β (g * U * g⁻¹) = convSqrt β U := by
  simp only [convSqrt, chiK_conj]

private lemma integral_tsum_sunHaar {g : ℕ → SUN 2 → ℝ} {M : ℕ → ℝ}
    (hg : ∀ i, Continuous (g i)) (hM : Summable M) (hb : ∀ i z, ‖g i z‖ ≤ M i) :
    ∫ z, (∑' i, g i z) ∂(sunHaar 2) = ∑' i, ∫ z, g i z ∂(sunHaar 2) :=
  (integral_tsum_of_summable_integral_norm (fun i => integrable_sunHaar (hg i))
    (Summable.of_nonneg_of_le (fun _ => integral_nonneg fun _ => norm_nonneg _)
      (fun i => integral_norm_le_of_le (sunHaar 2) (hb i)) hM)).symm

theorem convSqrt_conv (β : ℝ) (hβ : 0 ≤ β) (x y : SUN 2) :
    ∫ z, convSqrt β (x * z⁻¹) * convSqrt β (y * z⁻¹) ∂(sunHaar 2) = normPlaqWeight β (x * y⁻¹) := by
  rcases hβ.eq_or_lt with rfl | hβ
  · simp [show ∀ U : SUN 2, convSqrt 0 U = 1 from fun _ => by rw [convSqrt, if_neg (lt_irrefl 0)],
      normPlaqWeight_zero]
  · set f : SUN 2 → ℝ := fun U => ∑' k : ℕ, sqrtCoeff β k * chiK k U with hf_def
    have hf_cont : Continuous f := continuous_sqrtSeries hβ
    have hf_abs : ∀ U : SUN 2, |f U| ≤ ∑' k : ℕ, sqrtCoeff β k * 3 ^ k := fun U => by
      have h := tsum_of_norm_bounded (summable_sqrtCoeff hβ).hasSum (fun k => norm_sqrtCoeff_chiK_le β k U)
      rwa [Real.norm_eq_abs] at h
    have hinv : ∀ u : SUN 2, Continuous fun z : SUN 2 => u * z⁻¹ := fun _ => continuous_const.mul continuous_inv
    have hpre : ∀ z : SUN 2, convSqrt β (x * z⁻¹) * convSqrt β (y * z⁻¹) =
        Real.exp (-β) * (f (x * z⁻¹) * f (y * z⁻¹)) := fun z => by
      have hexp : Real.exp (-β / 2) * Real.exp (-β / 2) = Real.exp (-β) := by rw [← Real.exp_add]; congr 1; ring
      have hcv : ∀ U : SUN 2, convSqrt β U = Real.exp (-β / 2) * f U := fun _ => by rw [convSqrt, if_pos hβ]
      rw [hcv, hcv]; linear_combination (f (x * z⁻¹) * f (y * z⁻¹)) * hexp
    simp_rw [hpre]; rw [integral_const_mul, normPlaqWeight_eq]; congr 1
    simp_rw [show ∀ z : SUN 2, f (x * z⁻¹) * f (y * z⁻¹) =
      ∑' k : ℕ, sqrtCoeff β k * chiK k (x * z⁻¹) * f (y * z⁻¹) from fun _ => by rw [hf_def, ← tsum_mul_right]]
    rw [integral_tsum_sunHaar (g := fun k z => sqrtCoeff β k * chiK k (x * z⁻¹) * f (y * z⁻¹))
      (fun k => (continuous_const.mul ((continuous_chiK k).comp (hinv x))).mul (hf_cont.comp (hinv y)))
      ((summable_sqrtCoeff hβ).mul_right (∑' l : ℕ, sqrtCoeff β l * 3 ^ l))
      (fun k z => by
        rw [norm_mul]
        exact mul_le_mul (norm_sqrtCoeff_chiK_le β k (x * z⁻¹))
          (by rw [Real.norm_eq_abs]; exact hf_abs (y * z⁻¹))
          (norm_nonneg _) (mul_nonneg (sqrtCoeff_nonneg β k) (by positivity)))]
    have hinner : ∀ k : ℕ, ∫ z, sqrtCoeff β k * chiK k (x * z⁻¹) * f (y * z⁻¹) ∂(sunHaar 2) =
        aW β k * chiK k (x * y⁻¹) := fun k => by
      simp_rw [show ∀ z : SUN 2, sqrtCoeff β k * chiK k (x * z⁻¹) * f (y * z⁻¹) =
          ∑' l : ℕ, (sqrtCoeff β k * sqrtCoeff β l) * (chiK k (x * z⁻¹) * chiK l (y * z⁻¹)) from
        fun _ => by rw [hf_def, ← tsum_mul_left]; exact tsum_congr fun _ => by ring]
      rw [integral_tsum_sunHaar (g := fun l z => (sqrtCoeff β k * sqrtCoeff β l) * (chiK k (x * z⁻¹) * chiK l (y * z⁻¹)))
        (fun l => continuous_const.mul (((continuous_chiK k).comp (hinv x)).mul ((continuous_chiK l).comp (hinv y))))
        ((summable_sqrtCoeff hβ).mul_left (sqrtCoeff β k * 3 ^ k))
        (fun l z => by
          rw [show (sqrtCoeff β k * sqrtCoeff β l) * (chiK k (x * z⁻¹) * chiK l (y * z⁻¹)) =
            (sqrtCoeff β k * chiK k (x * z⁻¹)) * (sqrtCoeff β l * chiK l (y * z⁻¹)) by ring, norm_mul]
          exact mul_le_mul (norm_sqrtCoeff_chiK_le β k (x * z⁻¹)) (norm_sqrtCoeff_chiK_le β l (y * z⁻¹))
            (norm_nonneg _) (mul_nonneg (sqrtCoeff_nonneg β k) (by positivity)))]
      simp_rw [integral_const_mul, chiK_conv]
      rw [tsum_eq_single k fun l hl => by simp [Ne.symm hl], if_pos rfl]
      have hsq : sqrtCoeff β k * sqrtCoeff β k / ((k : ℝ) + 1) = aW β k := by
        rw [sqrtCoeff, aW_eq]
        set r := Real.sqrt (Zβ β * cHat β k)
        have hr : r * r = Zβ β * cHat β k := Real.mul_self_sqrt (mul_nonneg (Zβ_pos β).le (cHat_pos hβ k).le)
        rw [show ((k : ℝ) + 1) * r * (((k : ℝ) + 1) * r) / ((k : ℝ) + 1) =
          ((k : ℝ) + 1) * (((k : ℝ) + 1) * (r * r)) / (((k : ℝ) + 1) * 1) by ring,
          mul_div_mul_left _ _ (by positivity), hr, div_one]; ring
      rw [← hsq]; ring
    simp_rw [hinner]; exact (hasSum_plaqWeight hβ (x * y⁻¹)).tsum_eq

end YMCentre.Spectral
