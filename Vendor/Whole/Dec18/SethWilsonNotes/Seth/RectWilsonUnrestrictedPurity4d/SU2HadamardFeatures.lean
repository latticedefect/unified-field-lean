import Vendor.Whole.Dec18.SethWilsonNotes.Seth.RectWilsonUnrestrictedPurity4d.FeatureKernelOp
import Vendor.Whole.Dec18.SethWilsonNotes.Seth.RectWilsonUnrestrictedPurity4d.UnrestrictedRectWilson
import Mathlib.Analysis.SpecialFunctions.Exponential
set_option autoImplicit false
set_option relaxedAutoImplicit false
/-! # Character-Expansion-Free Hadamard/Gram Feature Factorization of 4D `SU(2)` Wilson Transfer Kernel
Proves `wilsonFeatureData : FeatureData (uWilsonTransferKernel β Lsp)` for ALL `β ≥ 0` via the
exact Frobenius dot-product `uHalfReTr (u * v⁻¹) = ∑ c, frobCoord u c * frobCoord v c`, the power
series of `exp(β ∑ x_α y_α)` (`Fintype.sum_pow`), and gauge-slice Haar averaging `W = g₁⁻¹ * g₂`.
ZERO character expansion, ZERO Bessel functions, ZERO `YMCentre.Toy2D`, ZERO small-`β` bounds. -/
noncomputable section
open StatementsV3 MeasureTheory
open scoped Classical
namespace YMCentre.Unrestricted

/-- The 8 real Frobenius coordinates `(Re(U_{ij}), Im(U_{ij})) / √2` on `SUN 2`. -/
def frobCoord (U : SUN 2) (c : Fin 2 × Fin 2 × Bool) : ℝ :=
  (if c.2.2 then (U.1 c.1 c.2.1).re else (U.1 c.1 c.2.1).im) / Real.sqrt 2
theorem continuous_frobCoord (c : Fin 2 × Fin 2 × Bool) : Continuous fun U : SUN 2 => frobCoord U c := by
  have hval : Continuous fun U : SUN 2 => (U : Matrix (Fin 2) (Fin 2) ℂ) := continuous_subtype_val
  unfold frobCoord; split_ifs
  · exact (Complex.continuous_re.comp ((continuous_apply c.2.1).comp ((continuous_apply c.1).comp hval))).div_const _
  · exact (Complex.continuous_im.comp ((continuous_apply c.2.1).comp ((continuous_apply c.1).comp hval))).div_const _
theorem abs_frobCoord_le_one (U : SUN 2) (c : Fin 2 × Fin 2 × Bool) : |frobCoord U c| ≤ 1 := by
  have hunit := congrFun (congrFun (Matrix.mem_unitaryGroup_iff.mp U.2.1) c.1) c.1
  simp only [Matrix.mul_apply, Matrix.one_apply_eq, Matrix.star_apply] at hunit
  have hre := congrArg Complex.re hunit
  simp only [Complex.re_sum, Complex.one_re, Complex.mul_re, Complex.star_def, Complex.conj_re, Complex.conj_im, mul_neg, sub_neg_eq_add] at hre
  have hle : (U.1 c.1 c.2.1).re * (U.1 c.1 c.2.1).re + (U.1 c.1 c.2.1).im * (U.1 c.1 c.2.1).im ≤ 1 := by
    rw [← hre]
    exact Finset.single_le_sum (f := fun j : Fin 2 => (U.1 c.1 j).re * (U.1 c.1 j).re + (U.1 c.1 j).im * (U.1 c.1 j).im)
      (fun j _ => add_nonneg (mul_self_nonneg _) (mul_self_nonneg _)) (Finset.mem_univ c.2.1)
  have hr : |(U.1 c.1 c.2.1).re| ≤ 1 := by rw [← sq_le_sq₀ (abs_nonneg _) zero_le_one, sq_abs, one_pow]; nlinarith [mul_self_nonneg (U.1 c.1 c.2.1).im]
  have hi : |(U.1 c.1 c.2.1).im| ≤ 1 := by rw [← sq_le_sq₀ (abs_nonneg _) zero_le_one, sq_abs, one_pow]; nlinarith [mul_self_nonneg (U.1 c.1 c.2.1).re]
  have hsq2 : (1 : ℝ) ≤ Real.sqrt 2 := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by norm_num)
  unfold frobCoord; rw [abs_div, abs_of_pos (Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 2))]
  split_ifs <;> exact (div_le_one (Real.sqrt_pos.2 (by norm_num))).2 (by linarith)
theorem uHalfReTr_mul_inv_eq_frobDot (U V : SUN 2) :
    uHalfReTr (U * V⁻¹) = ∑ c : Fin 2 × Fin 2 × Bool, frobCoord U c * frobCoord V c := by
  have htr : uHalfReTr (U * V⁻¹) = (∑ i : Fin 2, ∑ j : Fin 2, ((U.1 i j).re * (V.1 i j).re + (U.1 i j).im * (V.1 i j).im)) / 2 := by
    unfold uHalfReTr; congr 1; rw [Submonoid.coe_mul, sun2_coe_inv V]
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.star_apply, Complex.re_sum, Complex.mul_re, Complex.star_def, Complex.conj_re, Complex.conj_im, mul_neg, sub_neg_eq_add]
  rw [htr, Fintype.sum_prod_type]; simp_rw [Fintype.sum_prod_type, Fintype.sum_bool, frobCoord]
  rw [Finset.sum_div]; refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_div]; refine Finset.sum_congr rfl fun j _ => ?_
  have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  simp only [↓reduceIte, Bool.false_eq_true]; field_simp; rw [h2]
/-- Finite coordinate index across all temporal plaquettes and 8 Frobenius coordinates. -/
abbrev FeatCoordIdx (Lsp : Fin 3 → ℕ) := USpatialSite Lsp × Fin 3 × (Fin 2 × Fin 2 × Bool)
/-- Gauge-transformed spatial link Frobenius coordinate `frobCoord (g x * U x j * (g (x + e_j))⁻¹) c`. -/
def sliceFrobCoord {Lsp : Fin 3 → ℕ} [∀ i, NeZero (Lsp i)] (U : USliceConfig Lsp) (g : UGaugeSlice Lsp) (α : FeatCoordIdx Lsp) : ℝ :=
  frobCoord (g α.1 * U α.1 α.2.1 * (g (uSpatialShift α.1 α.2.1))⁻¹) α.2.2

private lemma continuous_sliceFrobCoord {Lsp : Fin 3 → ℕ} [∀ i, NeZero (Lsp i)] (α : FeatCoordIdx Lsp) :
    Continuous fun p : USliceConfig Lsp × UGaugeSlice Lsp => sliceFrobCoord p.1 p.2 α :=
  (continuous_frobCoord α.2.2).comp ((((continuous_apply α.1).comp continuous_snd).mul
    ((continuous_apply α.2.1).comp ((continuous_apply α.1).comp continuous_fst))).mul
    (((continuous_apply (uSpatialShift α.1 α.2.1)).comp continuous_snd).inv))
private lemma continuous_sliceFrobCoord_gauge {Lsp : Fin 3 → ℕ} [∀ i, NeZero (Lsp i)] (U : USliceConfig Lsp) (α : FeatCoordIdx Lsp) :
    Continuous fun g : UGaugeSlice Lsp => sliceFrobCoord U g α :=
  (continuous_frobCoord α.2.2).comp ((((continuous_apply α.1).mul continuous_const).mul ((continuous_apply (uSpatialShift α.1 α.2.1)).inv)))
private lemma abs_sliceFrobCoord_le_one {Lsp : Fin 3 → ℕ} [∀ i, NeZero (Lsp i)] (U : USliceConfig Lsp) (g : UGaugeSlice Lsp) (α : FeatCoordIdx Lsp) :
    |sliceFrobCoord U g α| ≤ 1 := abs_frobCoord_le_one _ _
private lemma continuous_integral_gauge {Lsp : Fin 3 → ℕ} [∀ i, NeZero (Lsp i)]
    {f : USliceConfig Lsp → UGaugeSlice Lsp → ℝ} (hf : Continuous (Function.uncurry f)) :
    Continuous fun U => ∫ g, f U g ∂(uGaugeHaar Lsp) := by
  let h : C(USliceConfig Lsp × UGaugeSlice Lsp, ℝ) := ⟨Function.uncurry f, hf⟩
  exact continuous_of_dominated (bound := fun _ => ‖h‖)
    (fun U => (hf.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
    (fun U => Filter.Eventually.of_forall fun g => ContinuousMap.norm_coe_le_norm h (U, g))
    (integrable_const _) (Filter.Eventually.of_forall fun g => hf.comp (continuous_id.prodMk continuous_const))

/-- Raw continuous feature indexed by `p = ⟨k, τ⟩ : Σ k : ℕ, (Fin k → FeatCoordIdx Lsp)`. -/
def rawWilsonFeat (β : ℝ) (Lsp : Fin 3 → ℕ) [∀ i, NeZero (Lsp i)] (p : Σ k : ℕ, Fin k → FeatCoordIdx Lsp) : C(USliceConfig Lsp, ℝ) :=
  ⟨fun U => Real.exp (-((Fintype.card (USpatialSite Lsp × Fin 3) : ℝ) * β) / 2) *
      Real.sqrt (β ^ p.1 / (p.1.factorial : ℝ)) * uSpatialHalfWeight β Lsp U *
      ∫ g : UGaugeSlice Lsp, (∏ r : Fin p.1, sliceFrobCoord U g (p.2 r)) ∂(uGaugeHaar Lsp),
    ((continuous_const.mul (continuous_uSpatialHalfWeight β Lsp)).mul
      (continuous_integral_gauge (continuous_finsetProd _ fun r _ => continuous_sliceFrobCoord (p.2 r))))⟩

private lemma abs_uHalfReTr_le_one (U : SUN 2) : |uHalfReTr U| ≤ 1 := by
  have hunit := congrFun (congrFun (Matrix.mem_unitaryGroup_iff.mp U.2.1) 0) 0
  have hunit1 := congrFun (congrFun (Matrix.mem_unitaryGroup_iff.mp U.2.1) 1) 1
  simp only [Matrix.mul_apply, Matrix.one_apply_eq, Matrix.star_apply] at hunit hunit1
  have hre0 := congrArg Complex.re hunit; have hre1 := congrArg Complex.re hunit1
  simp only [Fin.sum_univ_two, Complex.add_re, Complex.one_re, Complex.mul_re, Complex.star_def, Complex.conj_re, Complex.conj_im, mul_neg, sub_neg_eq_add] at hre0 hre1
  have h0 : |(U.1 0 0).re| ≤ 1 := by rw [← sq_le_sq₀ (abs_nonneg _) zero_le_one, sq_abs, one_pow]; nlinarith [mul_self_nonneg (U.1 0 0).im, mul_self_nonneg (U.1 0 1).re, mul_self_nonneg (U.1 0 1).im]
  have h2 : |(U.1 1 1).re| ≤ 1 := by rw [← sq_le_sq₀ (abs_nonneg _) zero_le_one, sq_abs, one_pow]; nlinarith [mul_self_nonneg (U.1 1 1).im, mul_self_nonneg (U.1 1 0).re, mul_self_nonneg (U.1 1 0).im]
  unfold uHalfReTr; simp only [Matrix.trace, Matrix.diag, Fin.sum_univ_two, Complex.add_re]
  rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  exact (div_le_one (by norm_num)).2 ((abs_add_le _ _).trans (by linarith))

private lemma uSpatialHalfWeight_le_one {β : ℝ} (hβ : 0 ≤ β) (Lsp : Fin 3 → ℕ) [∀ i, NeZero (Lsp i)] (U : USliceConfig Lsp) :
    uSpatialHalfWeight β Lsp U ≤ 1 := by
  unfold uSpatialHalfWeight
  have hsum : 0 ≤ ∑ x : USpatialSite Lsp, ∑ i : Fin 3, ∑ j ∈ Finset.univ.filter (fun j : Fin 3 => i < j), (1 - uHalfReTr (uSpatialPlaq U x i j)) :=
    Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => by linarith [(abs_le.1 (abs_uHalfReTr_le_one (uSpatialPlaq U x i j))).2]
  exact (Real.exp_le_exp.2 (by nlinarith)).trans_eq Real.exp_zero

private lemma rawWilsonFeat_norm_sq_le {β : ℝ} (hβ : 0 ≤ β) (Lsp : Fin 3 → ℕ) [∀ i, NeZero (Lsp i)]
    (p : Σ k : ℕ, Fin k → FeatCoordIdx Lsp) :
    ‖rawWilsonFeat β Lsp p‖ ^ 2 ≤ Real.exp (-((Fintype.card (USpatialSite Lsp × Fin 3) : ℝ) * β)) * (β ^ p.1 / (p.1.factorial : ℝ)) := by
  set E := Real.exp (-((Fintype.card (USpatialSite Lsp × Fin 3) : ℝ) * β) / 2)
  set C := Real.sqrt (β ^ p.1 / (p.1.factorial : ℝ))
  have hle : ‖rawWilsonFeat β Lsp p‖ ≤ E * C := by
    rw [ContinuousMap.norm_le _ (by positivity)]
    intro U; change |E * C * uSpatialHalfWeight β Lsp U * ∫ g, (∏ r : Fin p.1, sliceFrobCoord U g (p.2 r)) ∂(uGaugeHaar Lsp)| ≤ E * C
    have hint_le : |∫ g : UGaugeSlice Lsp, (∏ r : Fin p.1, sliceFrobCoord U g (p.2 r)) ∂(uGaugeHaar Lsp)| ≤ 1 := by
      have hpt : ∀ g : UGaugeSlice Lsp, ‖∏ r : Fin p.1, sliceFrobCoord U g (p.2 r)‖ ≤ 1 := fun g => by
        rw [Real.norm_eq_abs, Finset.abs_prod]
        exact Finset.prod_le_one (fun _ _ => abs_nonneg _) fun r _ => abs_sliceFrobCoord_le_one U g (p.2 r)
      calc |∫ g, (∏ r : Fin p.1, sliceFrobCoord U g (p.2 r)) ∂(uGaugeHaar Lsp)|
          ≤ ∫ g, ‖∏ r : Fin p.1, sliceFrobCoord U g (p.2 r)‖ ∂(uGaugeHaar Lsp) := by rw [← Real.norm_eq_abs]; exact norm_integral_le_integral_norm _
        _ ≤ ∫ _ : UGaugeSlice Lsp, (1 : ℝ) ∂(uGaugeHaar Lsp) := integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => norm_nonneg _) (integrable_const _) (Filter.Eventually.of_forall hpt)
        _ = 1 := by simp
    have hu_pos : 0 < uSpatialHalfWeight β Lsp U := Real.exp_pos _
    rw [abs_mul, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _), abs_of_nonneg (Real.sqrt_nonneg _), abs_of_pos hu_pos]
    calc E * C * uSpatialHalfWeight β Lsp U * |∫ g, _ ∂_| ≤ E * C * 1 * 1 := by
          have h1 : E * C * uSpatialHalfWeight β Lsp U ≤ E * C * 1 := mul_le_mul_of_nonneg_left (uSpatialHalfWeight_le_one hβ Lsp U) (by positivity)
          exact mul_le_mul h1 hint_le (abs_nonneg _) (by positivity)
      _ = E * C := by ring
  calc ‖rawWilsonFeat β Lsp p‖ ^ 2 ≤ (E * C) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hle 2
    _ = (E * E) * (C * C) := by ring
    _ = Real.exp (-((Fintype.card (USpatialSite Lsp × Fin 3) : ℝ) * β)) * (β ^ p.1 / (p.1.factorial : ℝ)) := by
        rw [← Real.exp_add, show -((Fintype.card (USpatialSite Lsp × Fin 3) : ℝ) * β) / 2 + -((Fintype.card (USpatialSite Lsp × Fin 3) : ℝ) * β) / 2 = -((Fintype.card (USpatialSite Lsp × Fin 3) : ℝ) * β) by ring, Real.mul_self_sqrt (by positivity)]

private lemma summable_rawWilsonFeat_norm_sq {β : ℝ} (hβ : 0 ≤ β) (Lsp : Fin 3 → ℕ) [∀ i, NeZero (Lsp i)] :
    Summable fun p : Σ k : ℕ, Fin k → FeatCoordIdx Lsp => ‖rawWilsonFeat β Lsp p‖ ^ 2 := by
  let B : (Σ k : ℕ, Fin k → FeatCoordIdx Lsp) → ℝ := fun p =>
    Real.exp (-((Fintype.card (USpatialSite Lsp × Fin 3) : ℝ) * β)) * (β ^ p.1 / (p.1.factorial : ℝ))
  have hB : Summable B := by
    rw [summable_sigma_of_nonneg fun p => by dsimp only [B]; positivity]
    refine ⟨fun k => hasSum_fintype _ |>.summable, ?_⟩
    have hfib : (fun k : ℕ => ∑' _τ : Fin k → FeatCoordIdx Lsp, B ⟨k, _τ⟩) =
        fun k => Real.exp (-((Fintype.card (USpatialSite Lsp × Fin 3) : ℝ) * β)) * (((Fintype.card (FeatCoordIdx Lsp) : ℝ) * β) ^ k / (k.factorial : ℝ)) := funext fun k => by
      rw [tsum_fintype]; dsimp only [B]
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow, mul_pow]; ring
    rw [hfib]; exact (Real.summable_pow_div_factorial _).mul_left _
  exact Summable.of_nonneg_of_le (fun _ => sq_nonneg _) (rawWilsonFeat_norm_sq_le hβ Lsp) hB

private lemma uTempPlaq_prod_eq_exp_frob (β : ℝ) (Lsp : Fin 3 → ℕ) [∀ i, NeZero (Lsp i)]
    (U V : USliceConfig Lsp) (g₁ g₂ : UGaugeSlice Lsp) :
    (∏ x : USpatialSite Lsp, ∏ j : Fin 3, uNormPlaqWeight β (uTempPlaq U V (g₁⁻¹ * g₂) x j)) =
      Real.exp (-((Fintype.card (USpatialSite Lsp × Fin 3) : ℝ) * β)) *
        Real.exp (β * ∑ α : FeatCoordIdx Lsp, sliceFrobCoord U g₁ α * sliceFrobCoord V g₂ α) := by
  have hconj : ∀ x j, uHalfReTr (uTempPlaq U V (g₁⁻¹ * g₂) x j) =
      ∑ c : Fin 2 × Fin 2 × Bool, sliceFrobCoord U g₁ (x, j, c) * sliceFrobCoord V g₂ (x, j, c) := fun x j => by
    have heq : g₁ x * uTempPlaq U V (g₁⁻¹ * g₂) x j * (g₁ x)⁻¹ =
        (g₁ x * U x j * (g₁ (uSpatialShift x j))⁻¹) * (g₂ x * V x j * (g₂ (uSpatialShift x j))⁻¹)⁻¹ := by
      simp only [uTempPlaq, Pi.mul_apply, Pi.inv_apply, mul_inv_rev, inv_inv, mul_assoc, mul_inv_cancel, mul_one]
    rw [← uHalfReTr_conj (g₁ x), heq, uHalfReTr_mul_inv_eq_frobDot]; rfl
  simp_rw [uNormPlaqWeight, hconj, ← Real.exp_sum, ← Real.exp_add]
  congr 1; simp_rw [show ∀ a : ℝ, -β * (1 - a) = -β + β * a by intro a; ring, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Finset.mul_sum]
  have hcard : (Fintype.card (USpatialSite Lsp) : ℝ) * ((Fintype.card (Fin 3) : ℝ) * -β) = -((Fintype.card (USpatialSite Lsp × Fin 3) : ℝ) * β) := by
    simp only [Fintype.card_prod, Nat.cast_mul]; ring
  have hsum : (∑ x : USpatialSite Lsp, ∑ j : Fin 3, ∑ c : Fin 2 × Fin 2 × Bool, sliceFrobCoord U g₁ (x, j, c) * sliceFrobCoord V g₂ (x, j, c)) =
      ∑ α : FeatCoordIdx Lsp, sliceFrobCoord U g₁ α * sliceFrobCoord V g₂ α := by
    rw [Fintype.sum_prod_type]
    exact Finset.sum_congr rfl fun x _ => (Fintype.sum_prod_type fun y : Fin 3 × (Fin 2 × Fin 2 × Bool) => sliceFrobCoord U g₁ (x, y) * sliceFrobCoord V g₂ (x, y)).symm
  rw [hcard, hsum]

private lemma uTempPlaq_exp_frob_integral {β : ℝ} (hβ : 0 ≤ β) (Lsp : Fin 3 → ℕ) [∀ i, NeZero (Lsp i)] (U V : USliceConfig Lsp) :
    ∫ q : UGaugeSlice Lsp × UGaugeSlice Lsp, Real.exp (β * ∑ α : FeatCoordIdx Lsp, sliceFrobCoord U q.1 α * sliceFrobCoord V q.2 α) ∂((uGaugeHaar Lsp).prod (uGaugeHaar Lsp)) =
      ∑' k : ℕ, (β ^ k / (k.factorial : ℝ)) * ∑ τ : Fin k → FeatCoordIdx Lsp,
        (∫ g₁, (∏ r : Fin k, sliceFrobCoord U g₁ (τ r)) ∂(uGaugeHaar Lsp)) * (∫ g₂, (∏ r : Fin k, sliceFrobCoord V g₂ (τ r)) ∂(uGaugeHaar Lsp)) := by
  have : SecondCountableTopology (UGaugeSlice Lsp) := inferInstance; have : BorelSpace (UGaugeSlice Lsp) := inferInstance
  have hpow_series : ∀ q : UGaugeSlice Lsp × UGaugeSlice Lsp,
      Real.exp (β * ∑ α : FeatCoordIdx Lsp, sliceFrobCoord U q.1 α * sliceFrobCoord V q.2 α) =
        ∑' k : ℕ, (β ^ k / (k.factorial : ℝ)) * ∑ τ : Fin k → FeatCoordIdx Lsp, (∏ r : Fin k, sliceFrobCoord U q.1 (τ r)) * (∏ r : Fin k, sliceFrobCoord V q.2 (τ r)) := fun q => by
    rw [Real.exp_eq_exp_ℝ, congrFun NormedSpace.exp_eq_tsum_div _]; congr 1; ext k
    rw [mul_pow, Fintype.sum_pow]; simp_rw [Finset.prod_mul_distrib]; ring
  have hpair_int : ∀ k : ℕ, Integrable (fun q : UGaugeSlice Lsp × UGaugeSlice Lsp =>
      (β ^ k / (k.factorial : ℝ)) * ∑ τ : Fin k → FeatCoordIdx Lsp, (∏ r : Fin k, sliceFrobCoord U q.1 (τ r)) * (∏ r : Fin k, sliceFrobCoord V q.2 (τ r))) ((uGaugeHaar Lsp).prod (uGaugeHaar Lsp)) := fun k =>
    cont_int ((uGaugeHaar Lsp).prod (uGaugeHaar Lsp)) (continuous_const.mul (continuous_finsetSum _ fun τ _ =>
      (continuous_finsetProd _ fun r _ => (continuous_sliceFrobCoord_gauge U (τ r)).comp continuous_fst).mul
      (continuous_finsetProd _ fun r _ => (continuous_sliceFrobCoord_gauge V (τ r)).comp continuous_snd)))
  have hpair_norm : ∀ k : ℕ, ∫ q : UGaugeSlice Lsp × UGaugeSlice Lsp,
      ‖(β ^ k / (k.factorial : ℝ)) * ∑ τ : Fin k → FeatCoordIdx Lsp, (∏ r : Fin k, sliceFrobCoord U q.1 (τ r)) * (∏ r : Fin k, sliceFrobCoord V q.2 (τ r))‖ ∂((uGaugeHaar Lsp).prod (uGaugeHaar Lsp)) ≤
      (((Fintype.card (FeatCoordIdx Lsp) : ℝ) * β) ^ k / (k.factorial : ℝ)) := fun k => by
    have hpt : ∀ q : UGaugeSlice Lsp × UGaugeSlice Lsp,
        ‖(β ^ k / (k.factorial : ℝ)) * ∑ τ : Fin k → FeatCoordIdx Lsp, (∏ r : Fin k, sliceFrobCoord U q.1 (τ r)) * (∏ r : Fin k, sliceFrobCoord V q.2 (τ r))‖ ≤
        (((Fintype.card (FeatCoordIdx Lsp) : ℝ) * β) ^ k / (k.factorial : ℝ)) := fun q => by
      rw [norm_mul, Real.norm_of_nonneg (by positivity)]
      have hs : ‖∑ τ : Fin k → FeatCoordIdx Lsp, (∏ r : Fin k, sliceFrobCoord U q.1 (τ r)) * (∏ r : Fin k, sliceFrobCoord V q.2 (τ r))‖ ≤ (Fintype.card (FeatCoordIdx Lsp) : ℝ) ^ k := by
        calc ‖∑ τ : Fin k → FeatCoordIdx Lsp, _‖ ≤ ∑ τ : Fin k → FeatCoordIdx Lsp, ‖(∏ r : Fin k, sliceFrobCoord U q.1 (τ r)) * (∏ r : Fin k, sliceFrobCoord V q.2 (τ r))‖ := norm_sum_le _ _
          _ ≤ ∑ _τ : Fin k → FeatCoordIdx Lsp, (1 : ℝ) := Finset.sum_le_sum fun τ _ => by
              rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, Finset.abs_prod, Finset.abs_prod]
              exact mul_le_one₀ (Finset.prod_le_one (fun _ _ => abs_nonneg _) fun r _ => abs_sliceFrobCoord_le_one U q.1 (τ r)) (Finset.prod_nonneg fun _ _ => abs_nonneg _) (Finset.prod_le_one (fun _ _ => abs_nonneg _) fun r _ => abs_sliceFrobCoord_le_one V q.2 (τ r))
          _ = (Fintype.card (FeatCoordIdx Lsp) : ℝ) ^ k := by simp
      calc (β ^ k / (k.factorial : ℝ)) * ‖∑ τ, _‖ ≤ (β ^ k / (k.factorial : ℝ)) * (Fintype.card (FeatCoordIdx Lsp) : ℝ) ^ k := mul_le_mul_of_nonneg_left hs (by positivity)
        _ = (((Fintype.card (FeatCoordIdx Lsp) : ℝ) * β) ^ k / (k.factorial : ℝ)) := by rw [mul_pow]; ring
    exact (integral_mono (hpair_int k).norm (integrable_const _) hpt).trans_eq (by simp)
  simp_rw [hpow_series]
  rw [← integral_tsum_of_summable_integral_norm hpair_int (Summable.of_nonneg_of_le (fun _ => integral_nonneg fun _ => norm_nonneg _) hpair_norm (Real.summable_pow_div_factorial _))]
  congr 1; ext k
  have hτ_int : ∀ τ : Fin k → FeatCoordIdx Lsp, Integrable (fun q : UGaugeSlice Lsp × UGaugeSlice Lsp =>
      (∏ r : Fin k, sliceFrobCoord U q.1 (τ r)) * (∏ r : Fin k, sliceFrobCoord V q.2 (τ r))) ((uGaugeHaar Lsp).prod (uGaugeHaar Lsp)) := fun τ =>
    cont_int _ ((continuous_finsetProd _ fun r _ => (continuous_sliceFrobCoord_gauge U (τ r)).comp continuous_fst).mul
      (continuous_finsetProd _ fun r _ => (continuous_sliceFrobCoord_gauge V (τ r)).comp continuous_snd))
  rw [integral_const_mul, integral_finsetSum _ fun τ _ => hτ_int τ]
  congr 1; refine Finset.sum_congr rfl fun τ _ => integral_prod_mul (fun g₁ => ∏ r : Fin k, sliceFrobCoord U g₁ (τ r)) (fun g₂ => ∏ r : Fin k, sliceFrobCoord V g₂ (τ r))

private lemma uWilsonTransferKernel_eq_tsum_sigma {β : ℝ} (hβ : 0 ≤ β) (Lsp : Fin 3 → ℕ) [∀ i, NeZero (Lsp i)] (U V : USliceConfig Lsp) :
    uWilsonTransferKernel β Lsp (U, V) = ∑' p : Σ k : ℕ, Fin k → FeatCoordIdx Lsp, rawWilsonFeat β Lsp p U * rawWilsonFeat β Lsp p V := by
  have : SecondCountableTopology (UGaugeSlice Lsp) := inferInstance; have : BorelSpace (UGaugeSlice Lsp) := inferInstance
  have hhaar : ∫ W : UGaugeSlice Lsp, (∏ x, ∏ j, uNormPlaqWeight β (uTempPlaq U V W x j)) ∂(uGaugeHaar Lsp) =
      ∫ g₁ : UGaugeSlice Lsp, ∫ g₂ : UGaugeSlice Lsp, (∏ x, ∏ j, uNormPlaqWeight β (uTempPlaq U V (g₁⁻¹ * g₂) x j)) ∂(uGaugeHaar Lsp) ∂(uGaugeHaar Lsp) := by
    symm; simp_rw [fun g₁ : UGaugeSlice Lsp => integral_mul_left_eq_self (μ := uGaugeHaar Lsp) (fun W => ∏ x, ∏ j, uNormPlaqWeight β (uTempPlaq U V W x j)) g₁⁻¹]
    rw [integral_const, probReal_univ, one_smul]
  have hI_prod : Integrable (fun q : UGaugeSlice Lsp × UGaugeSlice Lsp => Real.exp (β * ∑ α : FeatCoordIdx Lsp, sliceFrobCoord U q.1 α * sliceFrobCoord V q.2 α)) ((uGaugeHaar Lsp).prod (uGaugeHaar Lsp)) :=
    cont_int _ (Real.continuous_exp.comp (continuous_const.mul (continuous_finsetSum _ fun α _ =>
      ((continuous_sliceFrobCoord_gauge U α).comp continuous_fst).mul ((continuous_sliceFrobCoord_gauge V α).comp continuous_snd))))
  have hsum_raw : Summable fun p : Σ k : ℕ, Fin k → FeatCoordIdx Lsp => rawWilsonFeat β Lsp p U * rawWilsonFeat β Lsp p V :=
    Summable.of_norm_bounded (summable_rawWilsonFeat_norm_sq hβ Lsp) fun p => by
      rw [norm_mul]
      calc ‖rawWilsonFeat β Lsp p U‖ * ‖rawWilsonFeat β Lsp p V‖ ≤ ‖rawWilsonFeat β Lsp p‖ * ‖rawWilsonFeat β Lsp p‖ :=
            mul_le_mul (ContinuousMap.norm_coe_le_norm _ U) (ContinuousMap.norm_coe_le_norm _ V) (norm_nonneg _) (norm_nonneg _)
        _ = ‖rawWilsonFeat β Lsp p‖ ^ 2 := (sq _).symm
  have hK : uWilsonTransferKernel β Lsp (U, V) =
      uSpatialHalfWeight β Lsp U * uSpatialHalfWeight β Lsp V * (Real.exp (-((Fintype.card (USpatialSite Lsp × Fin 3) : ℝ) * β)) *
        ∑' k : ℕ, (β ^ k / (k.factorial : ℝ)) * ∑ τ : Fin k → FeatCoordIdx Lsp,
          (∫ g₁, (∏ r : Fin k, sliceFrobCoord U g₁ (τ r)) ∂(uGaugeHaar Lsp)) * (∫ g₂, (∏ r : Fin k, sliceFrobCoord V g₂ (τ r)) ∂(uGaugeHaar Lsp))) := by
    dsimp only [uWilsonTransferKernel, ContinuousMap.coe_mk]; rw [hhaar]
    simp_rw [uTempPlaq_prod_eq_exp_frob, integral_const_mul]; rw [← integral_prod _ hI_prod, uTempPlaq_exp_frob_integral hβ Lsp U V]
  rw [hK, hsum_raw.tsum_sigma, ← tsum_mul_left, ← tsum_mul_left]
  congr 1; ext k; rw [tsum_fintype, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun τ _ => ?_
  dsimp only [rawWilsonFeat, ContinuousMap.coe_mk]
  have he : Real.exp (-((Fintype.card (USpatialSite Lsp × Fin 3) : ℝ) * β) / 2) * Real.exp (-((Fintype.card (USpatialSite Lsp × Fin 3) : ℝ) * β) / 2) =
      Real.exp (-((Fintype.card (USpatialSite Lsp × Fin 3) : ℝ) * β)) := by rw [← Real.exp_add]; congr 1; ring
  have hs : Real.sqrt (β ^ k / (k.factorial : ℝ)) * Real.sqrt (β ^ k / (k.factorial : ℝ)) = β ^ k / (k.factorial : ℝ) := Real.mul_self_sqrt (by positivity)
  rw [← he]; nth_rw 1 [← hs]; ring

/-- Unrestricted character-expansion-free `FeatureData` for `uWilsonTransferKernel β Lsp` (all `β ≥ 0`). -/
def wilsonFeatureData (β : ℝ) (hβ : 0 ≤ β) (Lsp : Fin 3 → ℕ) [∀ i, NeZero (Lsp i)] :
    FeatureData (uWilsonTransferKernel β Lsp) :=
  let enc := (Countable.exists_injective_nat (Σ k : ℕ, Fin k → FeatCoordIdx Lsp)).choose
  have henc : Function.Injective enc := (Countable.exists_injective_nat (Σ k : ℕ, Fin k → FeatCoordIdx Lsp)).choose_spec
  let ψ : ℕ → C(USliceConfig Lsp, ℝ) := fun n => if h : ∃ p, enc p = n then rawWilsonFeat β Lsp h.choose else 0
  have hψ_enc : ∀ p, ψ (enc p) = rawWilsonFeat β Lsp p := fun p => by
    dsimp only [ψ]; rw [dif_pos (show ∃ q, enc q = enc p from ⟨p, rfl⟩)]; congr 1; exact henc (Exists.choose_spec (show ∃ q, enc q = enc p from ⟨p, rfl⟩))
  have hψ_zero : ∀ n, n ∉ Set.range enc → ψ n = 0 := fun n hn => by dsimp only [ψ]; exact dif_neg fun h => hn ⟨h.choose, h.choose_spec⟩
  { ψ := ψ
    summable_norm_sq := (Function.Injective.summable_iff henc (f := fun n => ‖ψ n‖ ^ 2) fun n hn => by rw [hψ_zero n hn, norm_zero, zero_pow (by decide)]).1 (by simpa only [Function.comp_def, hψ_enc] using summable_rawWilsonFeat_norm_sq hβ Lsp)
    kernel_eq := fun U V => (uWilsonTransferKernel_eq_tsum_sigma hβ Lsp U V).trans
      (tsum_eq_tsum_of_ne_zero_bij (f := fun n => ψ n U * ψ n V) (g := fun p => rawWilsonFeat β Lsp p U * rawWilsonFeat β Lsp p V) (fun p => enc p.1) (fun _ _ h => Subtype.ext (henc h))
        (fun n hn => by by_contra hnr; exact hn (show ψ n U * ψ n V = 0 by rw [hψ_zero n fun ⟨p, hp⟩ => hnr ⟨⟨p, fun hp0 => hn (by change ψ n U * ψ n V = 0; rw [← hp, hψ_enc]; exact hp0)⟩, hp⟩, ContinuousMap.zero_apply, zero_mul]))
        (fun p => by rw [hψ_enc])).symm }
end YMCentre.Unrestricted
