import Vendor.Whole.Dec24.GravityLaw.ManyPoints.GreenTwo
import Vendor.Whole.Dec24.GravityLaw.ManyPoints.Coupled

/-!
# The modulus of a state does not have more energy than the state

* `weak_limit`: a bounded sequence of the form domain whose images converge has its limit in the form domain, with the same
  bound.
* `form_comp`: composing a state of the form domain with a `C¹` map of `ℂ` that does not increase distances and fixes `0`
  keeps it in the form domain and does not increase the form norm.
* `abs_form`, `conj_form`: so do the modulus and the complex conjugate; `abs_energy`, `conj_energy`: with the coupling.

On the proof path: a state of lowest energy can be taken nonnegative, the first step to its uniqueness.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace RH.GravityLaw.ManyPoints

open MeasureTheory Set UpperHalfPlane Filter RH.BilliardBound

open scoped Topology ENNReal NNReal ComplexConjugate Real InnerProductSpace

/-! ## 1. Limits of bounded sequences of the form domain -/

theorem weak_limit {Q K : Type*} [NormedAddCommGroup Q] [InnerProductSpace ℂ Q] [CompleteSpace Q] [NormedAddCommGroup K]
    [InnerProductSpace ℂ K] [CompleteSpace K] (A : Q →L[ℂ] K) (u : ℕ → Q) {C : ℝ} (hC : ∀ n, ‖u n‖ ≤ C) {x : K}
    (hx : Tendsto (fun n => A (u n)) atTop (𝓝 x)) : ∃ v, A v = x ∧ ‖v‖ ≤ C := by
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC 0)
  let U : Ultrafilter ℕ := hyperfilter ℕ
  have hU : (U : Filter ℕ) ≤ atTop := by rw [← Nat.cofinite_eq_atTop]; exact hyperfilter_le_cofinite
  have hb : ∀ v n, ‖⟪u n, v⟫_ℂ‖ ≤ C * ‖v‖ := fun v n =>
    (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right (hC n) (norm_nonneg _))
  have hex : ∀ v, ∃ z, Tendsto (fun n => ⟪u n, v⟫_ℂ) U (𝓝 z) := fun v => by
    obtain ⟨z, -, hz⟩ := (isCompact_closedBall (0 : ℂ) (C * ‖v‖)).ultrafilter_le_nhds (U.map fun n => ⟪u n, v⟫_ℂ)
      (le_principal_iff.2 (Eventually.of_forall (fun n => by rw [mem_closedBall_zero_iff]; exact hb v n) :
        ∀ᶠ n in (U : Filter ℕ), ⟪u n, v⟫_ℂ ∈ Metric.closedBall (0 : ℂ) (C * ‖v‖)))
    exact ⟨z, hz⟩
  choose ℓ hℓ using hex
  let L : Q →ₗ[ℂ] ℂ :=
    { toFun := ℓ
      map_add' := fun v w => tendsto_nhds_unique (hℓ (v + w)) (((hℓ v).add (hℓ w)).congr fun n => (inner_add_right _ _ _).symm)
      map_smul' := fun c v => tendsto_nhds_unique (hℓ (c • v)) (((hℓ v).const_mul c).congr fun n =>
        (inner_smul_right _ _ _).symm) }
  have hL : ∀ v, ‖L v‖ ≤ C * ‖v‖ := fun v => le_of_tendsto (hℓ v).norm (Eventually.of_forall fun n => hb v n)
  let v : Q := (InnerProductSpace.toDual ℂ Q).symm (L.mkContinuous C hL)
  have hv : ∀ w, ⟪v, w⟫_ℂ = ℓ w := fun w => InnerProductSpace.toDual_symm_apply
  refine ⟨v, ext_inner_right ℂ fun y => ?_, ?_⟩
  · rw [← ContinuousLinearMap.adjoint_inner_right, hv]
    refine tendsto_nhds_unique (hℓ _) ?_
    have h1 : Tendsto (fun n => ⟪A (u n), y⟫_ℂ) atTop (𝓝 ⟪x, y⟫_ℂ) := hx.inner tendsto_const_nhds
    exact (h1.mono_left hU).congr fun n => (ContinuousLinearMap.adjoint_inner_right _ _ _).symm
  · rw [LinearIsometryEquiv.norm_map]
    exact LinearMap.mkContinuous_norm_le _ hC0 _

variable {κ : Type*} (T : WaveSystem κ) {N : ℕ}

/-- A continuous map of the state space that sends the core to the form domain without increasing the form norm does so on
the whole form domain. -/
theorem form_map {Φ : HN N → HN N} (hΦ : Continuous Φ)
    (h : ∀ F : Core N, ∃ v : QN N, embN N v = Φ (cv none F) ∧ ‖v‖ ≤ ‖toQ F‖) (u : QN N) :
    ∃ v : QN N, embN N v = Φ (embN N u) ∧ ‖v‖ ≤ ‖u‖ := by
  obtain ⟨w, hw, hlim⟩ := mem_closure_iff_seq_limit.1 (dense_toQ (N := N) u)
  choose F hF using hw
  choose v hv1 hv2 using fun n => h (F n)
  have hx : Tendsto (fun n => embN N (v n)) atTop (𝓝 (Φ (embN N u))) := by
    refine ((hΦ.tendsto _).comp (((embN N).continuous.tendsto u).comp hlim)).congr fun n => ?_
    rw [hv1, Function.comp_apply, Function.comp_apply, ← hF n]
    rfl
  have key : ∀ η > 0, ∃ v' : QN N, embN N v' = Φ (embN N u) ∧ ‖v'‖ ≤ ‖u‖ + η := fun η hη => by
    obtain ⟨M, hM⟩ := eventually_atTop.1 (hlim.norm.eventually (gt_mem_nhds (lt_add_of_pos_right ‖u‖ hη)))
    refine weak_limit (embN N) (fun n => v (n + M)) (fun n => ?_) (hx.comp (tendsto_add_atTop_nat M))
    refine (hv2 _).trans ?_
    rw [hF]
    exact (hM (n + M) (Nat.le_add_left _ _)).le
  obtain ⟨v', h1, -⟩ := key 1 one_pos
  refine ⟨v', h1, le_of_forall_pos_le_add fun η hη => ?_⟩
  obtain ⟨v'', h2, h3⟩ := key η hη
  rwa [embN_injective (h1.trans h2.symm)]

/-! ## 2. Composition with a map that does not increase distances -/

theorem norm_deriv_comp_le {g : ℂ → ℂ} (hl : LipschitzWith 1 g) {f : ℝ → ℂ} {a b : ℂ} {x : ℝ} (hf : HasDerivAt f a x)
    (hgf : HasDerivAt (fun t => g (f t)) b x) : ‖b‖ ≤ ‖a‖ := by
  refine le_of_tendsto_of_tendsto hgf.tendsto_slope.norm hf.tendsto_slope.norm (Eventually.of_forall fun t => ?_)
  show ‖slope (fun t => g (f t)) x t‖ ≤ ‖slope f x t‖
  rw [slope_def_module, slope_def_module, norm_smul, norm_smul]
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
  have := hl.dist_le_mul (f t) (f x)
  rwa [dist_eq_norm, dist_eq_norm, NNReal.coe_one, one_mul] at this

section comp

variable {g : ℂ → ℂ} (hg : ContDiff ℝ 1 g) (hl : LipschitzWith 1 g) (h0 : g 0 = 0)
include hg hl h0

theorem norm_g_le (w : ℂ) : ‖g w‖ ≤ ‖w‖ := by
  have := hl.dist_le_mul w 0
  rwa [h0, dist_zero_right, dist_zero_right, NNReal.coe_one, one_mul] at this

theorem comp_comp_le {F : (Fin N → ℂ) → ℂ} (hF : ContDiffOn ℝ 1 F (upN N)) (c : Comp N) (z : Fin N → ℍ) :
    ‖comp (fun ζ => g (F ζ)) c z‖ ≤ ‖comp F c z‖ := by
  rcases c with _ | ⟨i, _ | _⟩
  · exact norm_g_le hg hl h0 _
  · have h1 := sl_contDiffOn hF (cz_mem z) i
    have h2 : ContDiffOn ℝ 1 (fun w => g (sl F (cz z) i w)) upper := hg.comp_contDiffOn h1
    show ‖((z i).im : ℂ) * _‖ ≤ ‖((z i).im : ℂ) * _‖
    rw [norm_mul, norm_mul]
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    exact norm_deriv_comp_le hl (hasDerivAt_py h1 (z i).im_pos _) (hasDerivAt_py h2 (z i).im_pos _)
  · have h1 := sl_contDiffOn hF (cz_mem z) i
    have h2 : ContDiffOn ℝ 1 (fun w => g (sl F (cz z) i w)) upper := hg.comp_contDiffOn h1
    show ‖((z i).im : ℂ) * _‖ ≤ ‖((z i).im : ℂ) * _‖
    rw [norm_mul, norm_mul]
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    exact norm_deriv_comp_le hl (hasDerivAt_px h1 (z i).im_pos _) (hasDerivAt_px h2 (z i).im_pos _)

theorem continuous_comp {F : (Fin N → ℂ) → ℂ} (hF : ContDiffOn ℝ 1 F (upN N)) (c : Comp N) : Continuous (comp F c) := by
  rcases c with _ | ⟨i, _ | _⟩
  · exact continuous_F hF
  · exact continuous_Dy hF i
  · exact continuous_Dx hF i

theorem isForm_comp {F : (Fin N → ℂ) → ℂ} (hF : IsCore F) : IsForm fun ζ => g (F ζ) where
  smooth := hg.comp_contDiffOn hF.c1
  walls i z hz := fun x y h1 h2 h3 h4 h5 => by
    show g (sl F (cz z) i _) = 0
    rw [hF.walls i z hz x y h1 h2 h3 h4 h5, h0]
  memc c := (hF.memc c).mono (continuous_comp hg hl h0 (hg.comp_contDiffOn hF.c1) c).aestronglyMeasurable
    (ae_of_all _ (comp_comp_le hg hl h0 hF.c1 c))

include T in
/-- On the core. -/
theorem form_comp_core (F : Core N) : ∃ v : QN N, embN N v = hl.compLp h0 (cv none F) ∧ ‖v‖ ≤ ‖toQ F‖ := by
  have hG := isForm_comp hg hl h0 F.2
  let X : GS N := WithLp.toLp 2 fun c => (hG.memc c).toLp _
  obtain ⟨v, h1, h2⟩ := mem_form_of_weak T X fun J i => green_two_core i hG (T.waveC J)
  refine ⟨v, h1.trans (Lp.ext ?_), h2.trans ?_⟩
  · filter_upwards [(hG.memc none).coeFn_toLp, hl.coeFn_compLp h0 (cv none F), cv_ae none F] with z a b c
    rw [b, Function.comp_apply, c]
    exact a
  · have h3 : ‖toQ F‖ = ‖gr F‖ := rfl
    rw [h3]
    refine le_of_sq_le_sq ?_ (norm_nonneg _)
    rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]
    refine Finset.sum_le_sum fun c _ => pow_le_pow_left₀ (norm_nonneg _) (Lp.norm_le_norm_of_ae_le ?_) 2
    filter_upwards [(hG.memc c).coeFn_toLp, cv_ae c F] with z a b
    show ‖((hG.memc c).toLp _ : HN N) z‖ ≤ ‖(cv c F : HN N) z‖
    rw [a, b]
    exact comp_comp_le hg hl h0 (IsCore.c1 F.2) c z

include T in
/-- **Composition with a `C¹` map of `ℂ` that does not increase distances and fixes `0`** does not increase the form
norm. -/
theorem form_comp (u : QN N) : ∃ v : QN N, embN N v = hl.compLp h0 (embN N u) ∧ ‖v‖ ≤ ‖u‖ :=
  form_map (hl.continuous_compLp h0) (form_comp_core T hg hl h0) u

end comp

/-! ## 3. The modulus and the conjugate -/

/-- `√(|w|² + δ²) − δ`. -/
def smoothAbs (δ : ℝ) (w : ℂ) : ℂ := ((√(‖w‖ ^ 2 + δ ^ 2) - δ : ℝ) : ℂ)

theorem sqrt_lip (δ : ℝ) {a b : ℝ} (hb : 0 ≤ b) : √(a ^ 2 + δ ^ 2) ≤ √(b ^ 2 + δ ^ 2) + |a - b| := by
  rw [Real.sqrt_le_left (by positivity)]
  have h1 : b ≤ √(b ^ 2 + δ ^ 2) := Real.le_sqrt_of_sq_le (by nlinarith [sq_nonneg δ])
  have h2 := Real.sq_sqrt (show 0 ≤ b ^ 2 + δ ^ 2 by positivity)
  have h3 := sq_abs (a - b)
  have h4 := le_abs_self (a - b)
  nlinarith [abs_nonneg (a - b), mul_le_mul_of_nonneg_right h1 (abs_nonneg (a - b)),
    mul_le_mul_of_nonneg_left h4 hb]

theorem lip_smoothAbs (δ : ℝ) : LipschitzWith 1 (smoothAbs δ) := by
  refine LipschitzWith.of_dist_le_mul fun a b => ?_
  rw [NNReal.coe_one, one_mul, smoothAbs, smoothAbs, dist_eq_norm, dist_eq_norm, ← Complex.ofReal_sub, Complex.norm_real,
    Real.norm_eq_abs]
  refine le_trans ?_ (abs_norm_sub_norm_le a b)
  have h1 := sqrt_lip δ (a := ‖a‖) (norm_nonneg b)
  have h2 := sqrt_lip δ (a := ‖b‖) (norm_nonneg a)
  rw [abs_sub_comm] at h2
  rw [abs_le]
  constructor <;> linarith

theorem smooth_smoothAbs {δ : ℝ} (hδ : 0 < δ) : ContDiff ℝ 1 (smoothAbs δ) := by
  have h1 : ContDiff ℝ 1 fun w : ℂ => ‖w‖ ^ 2 + δ ^ 2 := (contDiff_norm_sq ℝ).add contDiff_const
  exact Complex.ofRealCLM.contDiff.comp ((h1.sqrt fun w => by positivity).sub contDiff_const)

theorem smoothAbs_zero {δ : ℝ} (hδ : 0 < δ) : smoothAbs δ 0 = 0 := by simp [smoothAbs, Real.sqrt_sq hδ.le]

theorem smoothAbs_near {δ : ℝ} (hδ : 0 < δ) (w : ℂ) : ‖smoothAbs δ w - ((‖w‖ : ℝ) : ℂ)‖ ≤ δ := by
  rw [smoothAbs, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_le]
  have h1 : ‖w‖ ≤ √(‖w‖ ^ 2 + δ ^ 2) := Real.le_sqrt_of_sq_le (by nlinarith [sq_nonneg δ])
  have h2 : √(‖w‖ ^ 2 + δ ^ 2) ≤ ‖w‖ + δ := by
    rw [Real.sqrt_le_left (by positivity)]
    nlinarith [mul_nonneg (norm_nonneg w) hδ.le]
  constructor <;> linarith

theorem lip_abs : LipschitzWith 1 fun w : ℂ => ((‖w‖ : ℝ) : ℂ) := by
  refine LipschitzWith.of_dist_le_mul fun a b => ?_
  rw [NNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm, ← Complex.ofReal_sub, Complex.norm_real]
  exact abs_norm_sub_norm_le a b

/-- The modulus of a state. -/
def absV (F : HN N) : HN N := lip_abs.compLp (by simp) F

theorem absV_ae (F : HN N) : (absV F : (Fin N → ℍ) → ℂ) =ᵐ[muN N] fun z => ((‖F z‖ : ℝ) : ℂ) :=
  lip_abs.coeFn_compLp (by simp) F

theorem norm_absV (F : HN N) : ‖absV F‖ = ‖F‖ := by
  refine le_antisymm (Lp.norm_le_norm_of_ae_le ?_) (Lp.norm_le_norm_of_ae_le ?_) <;>
  · filter_upwards [absV_ae F] with z h
    rw [h, Complex.norm_real, norm_norm]

include T in
/-- **The modulus of a state of the form domain is in the form domain, with no larger form norm.** -/
theorem abs_form (u : QN N) : ∃ v : QN N, embN N v = absV (embN N u) ∧ ‖v‖ ≤ ‖u‖ := by
  let d : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1)
  have hd : ∀ n, 0 < d n := fun n => by positivity
  choose v hv1 hv2 using fun n => form_comp T (smooth_smoothAbs (hd n)) (lip_smoothAbs (d n)) (smoothAbs_zero (hd n)) u
  refine weak_limit (embN N) v hv2 ?_
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hb : ∀ n, ‖embN N (v n) - absV (embN N u)‖ ≤ (muN N univ).toReal ^ ((2 : ℝ≥0∞).toReal)⁻¹ * d n := fun n => by
    have := Lp.norm_le_of_ae_bound (f := embN N (v n) - absV (embN N u)) (hd n).le (by
      rw [hv1]
      filter_upwards [Lp.coeFn_sub ((lip_smoothAbs (d n)).compLp (smoothAbs_zero (hd n)) (embN N u)) (absV (embN N u)),
        (lip_smoothAbs (d n)).coeFn_compLp (smoothAbs_zero (hd n)) (embN N u), absV_ae (embN N u)] with z a b c
      rw [a, Pi.sub_apply, b, c]
      exact smoothAbs_near (hd n) _)
    exact this
  refine squeeze_zero (fun _ => norm_nonneg _) hb ?_
  have h1 : Tendsto d atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  simpa using h1.const_mul ((muN N univ).toReal ^ ((2 : ℝ≥0∞).toReal)⁻¹)

theorem lip_conj : LipschitzWith 1 fun w : ℂ => conj w := Complex.isometry_conj.lipschitz

/-- The complex conjugate of a state. -/
def conjV (F : HN N) : HN N := lip_conj.compLp (by simp) F

theorem conjV_ae (F : HN N) : (conjV F : (Fin N → ℍ) → ℂ) =ᵐ[muN N] fun z => conj (F z) := lip_conj.coeFn_compLp (by simp) F

include T in
/-- **The conjugate of a state of the form domain is in the form domain, with no larger form norm.** -/
theorem conj_form (u : QN N) : ∃ v : QN N, embN N v = conjV (embN N u) ∧ ‖v‖ ≤ ‖u‖ :=
  form_comp T Complex.conjCLE.contDiff lip_conj (by simp) u

/-- Two vectors of the form domain with the same modulus have the same coupling energy. -/
theorem coupling_eq_of_abs {u v : QN N} (h : ∀ᵐ z ∂muN N, ‖embN N v z‖ = ‖embN N u z‖) :
    ⟪v, coupOp N v⟫_ℂ = ⟪u, coupOp N u⟫_ℂ := by
  rw [inner_coupOp, inner_coupOp]
  refine integral_congr_ae ?_
  filter_upwards [h] with z hz
  rw [Complex.conj_mul', Complex.conj_mul', hz]

include T in
/-- **The modulus does not increase the energy, at every coupling.** -/
theorem abs_energy (ε : ℝ) (u : QN N) : ∃ v : QN N, embN N v = absV (embN N u) ∧
    (⟪v, formM N ε v⟫_ℂ).re ≤ (⟪u, formM N ε u⟫_ℂ).re := by
  obtain ⟨v, h1, h2⟩ := abs_form T u
  refine ⟨v, h1, ?_⟩
  rw [re_inner_pert, re_inner_pert, coupling_eq_of_abs (u := u) (v := v)]
  · have := pow_le_pow_left₀ (norm_nonneg _) h2 2
    linarith
  · rw [h1]
    filter_upwards [absV_ae (embN N u)] with z a
    rw [a, Complex.norm_real, norm_norm]

include T in
/-- The conjugate does not change the energy bound. -/
theorem conj_energy (ε : ℝ) (u : QN N) : ∃ v : QN N, embN N v = conjV (embN N u) ∧
    (⟪v, formM N ε v⟫_ℂ).re ≤ (⟪u, formM N ε u⟫_ℂ).re := by
  obtain ⟨v, h1, h2⟩ := conj_form T u
  refine ⟨v, h1, ?_⟩
  rw [re_inner_pert, re_inner_pert, coupling_eq_of_abs (u := u) (v := v)]
  · have := pow_le_pow_left₀ (norm_nonneg _) h2 2
    linarith
  · rw [h1]
    filter_upwards [conjV_ae (embN N u)] with z a
    rw [a, RCLike.norm_conj]

end RH.GravityLaw.ManyPoints
