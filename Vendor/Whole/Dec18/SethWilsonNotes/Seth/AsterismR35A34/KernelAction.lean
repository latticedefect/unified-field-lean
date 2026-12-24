import Vendor.Whole.Dec18.SethWilsonNotes.Seth.AsterismR35A34.KernelSpace

set_option autoImplicit false

open MeasureTheory StatementsV3
open scoped RealInnerProductSpace

noncomputable section
namespace R35.HaarKernel

def hsSq (k : K) : ℝ := ∫ I, ∫ O, k (I,O) ^ 2 ∂H ∂H

theorem hsSq_nonneg (k : K) : 0 ≤ hsSq k :=
  integral_nonneg fun _ => integral_nonneg fun _ => sq_nonneg _

def image (k : K) (f : L) : C(G, ℝ) :=
  ⟨fun I => ⟪embed (k.curry I), f⟫,
    (embed.continuous.comp k.curry.continuous).inner continuous_const⟩

theorem image_eq (k : K) (f : L) (I : G) :
    image k f I = ∫ O, k (I,O) * f O ∂H :=
  embed_inner (k.curry I) f

private theorem cs_sq (u v : L) : ‖⟪u, v⟫‖ ^ 2 ≤ ‖u‖ ^ 2 * ‖v‖ ^ 2 := by
  rw [← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (norm_inner_le_norm _ _) _

private theorem hs_bound (k : K) (f : L) : ‖embed (image k f)‖ ≤ Real.sqrt (hsSq k) * ‖f‖ := by
  apply le_of_sq_le_sq _ (by positivity)
  rw [embed_sq, mul_pow, Real.sq_sqrt (hsSq_nonneg k)]
  have hi : Continuous (fun I => ‖embed (k.curry I)‖ ^ 2) :=
    (embed.continuous.comp k.curry.continuous).norm.pow 2
  have he : hsSq k = ∫ I, ‖embed (k.curry I)‖ ^ 2 ∂H := by
    simp only [hsSq, embed_sq, ContinuousMap.curry_apply]
  rw [he, ← integral_mul_const]
  refine integral_mono (((image k f).continuous.pow 2).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _))
    ((hi.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)).mul_const _) ?_
  intro I
  change ⟪embed (k.curry I), f⟫ ^ 2 ≤ _
  simpa only [Real.norm_eq_abs, sq_abs] using cs_sq (embed (k.curry I)) f

def action (k : K) : L →L[ℝ] L :=
  LinearMap.mkContinuous ({
    toFun := fun f => embed (image k f)
    map_add' := by
      intro f g
      rw [← map_add]
      apply congrArg embed
      ext I
      exact inner_add_right (𝕜 := ℝ) (embed (k.curry I)) f g
    map_smul' := by
      intro c f
      change embed (image k (c • f)) = c • embed (image k f)
      rw [← map_smul]
      apply congrArg embed
      ext I
      exact inner_smul_right (embed (k.curry I)) f c
  } : L →ₗ[ℝ] L) (Real.sqrt (hsSq k)) (hs_bound k)

/-- The operator acts by the actual row integral on every square-integrable input. -/
theorem action_ae (k : K) (f : L) :
    ∀ᵐ I ∂H, action k f I = ∫ O, k (I,O) * f O ∂H := by
  simp_rw [← image_eq]
  exact (image k f).coeFn_toLp (p := 2) (𝕜 := ℝ) H

theorem action_bound (k : K) (f : L) : ‖action k f‖ ≤ Real.sqrt (hsSq k) * ‖f‖ :=
  hs_bound k f

theorem action_sub (k j : K) (f : L) : action (k - j) f = action k f - action j f := by
  change embed (image (k - j) f) = embed (image k f) - embed (image j f)
  rw [← map_sub]
  apply congrArg embed
  ext I
  change ⟪embed (k.curry I - j.curry I), f⟫ = ⟪embed (k.curry I), f⟫ - ⟪embed (j.curry I), f⟫
  rw [map_sub, inner_sub_left]

def eraseI (k : K) : K :=
  (∫ I, k.curry I ∂H).comp ContinuousMap.snd

def eraseO (k : K) : K :=
  (image k unit).comp ContinuousMap.fst

theorem eraseI_apply (k : K) (I O : G) : eraseI k (I,O) = ∫ t, k (t,O) ∂H :=
  ContinuousMap.integral_apply (μ := H) (k.curry.continuous.integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)) O

theorem eraseO_apply (k : K) (I O : G) : eraseO k (I,O) = ∫ t, k (I,t) ∂H := by
  change ⟪embed (k.curry I), unit⟫ = _
  rw [real_inner_comm]
  exact mean_embed _

theorem action_eraseI (k : K) (f : L) :
    action (eraseI k) f = lift (mean (action k f)) := by
  have h : mean (action k f) = ⟪embed (∫ I, k.curry I ∂H), f⟫ := by
    change mean (embed (image k f)) = _
    rw [mean_embed]
    change (∫ I, ⟪embed (k.curry I), f⟫ ∂H) = _
    have hi := k.curry.continuous.integrable_of_hasCompactSupport (μ := H)
      (HasCompactSupport.of_compactSpace _)
    simp_rw [real_inner_comm f]
    rw [integral_inner (embed.integrable_comp hi), embed.integral_comp_comm hi]
  change embed (image (eraseI k) f) = mean (action k f) • embed 1
  rw [← map_smul, h]
  apply congrArg embed
  ext I
  rw [ContinuousMap.smul_apply, ContinuousMap.one_apply, smul_eq_mul, mul_one]
  rfl

theorem action_eraseO (k : K) (f : L) :
    action (eraseO k) f = action k (lift (mean f)) := by
  apply congrArg embed
  ext I
  have he : (eraseO k).curry I = (image k unit I) • (1 : C(G, ℝ)) := by
    ext O
    rw [ContinuousMap.smul_apply, ContinuousMap.one_apply, smul_eq_mul, mul_one]
    rfl
  change ⟪embed ((eraseO k).curry I), f⟫ = ⟪embed (k.curry I), mean f • unit⟫
  rw [he, map_smul, real_inner_smul_left, inner_smul_right, mul_comm]
  rfl

end R35.HaarKernel
