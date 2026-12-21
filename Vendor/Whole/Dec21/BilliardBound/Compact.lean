import Vendor.Whole.Dec21.BilliardBound.Operator
import Vendor.Whole.Dec21.BilliardBound.Gradient

/-!
# The smoothing operator is compact on the table

* `grad_sq`: the energy of `psi f` is at most a constant times `‖f‖²`.
* `tail_sq`: `Y² ∫_{tile, y > Y} |psi f|² dμ ≤ C² ‖f‖²`. This is where the slice inequality of
  `RH.BilliardBound.mass_bound` enters: `psi f` vanishes on the walls, so high in the cusp it is controlled by its energy.
* `compact_gram`: for a continuous bounded `u` into a Hilbert space and a finite measure, `∫ |u⟩⟨u|` is a compact operator.
* `Pop_compact`: the square of the smoothing operator is compact. Below height `Y` it is such an integral, and what is left
  has norm at most `(C/Y)²`.

On the proof path: compactness gives the operator an eigenfunction and finite-dimensional eigenspaces; used in
`RH.BilliardBound.exists_wave`.
-/

set_option autoImplicit false

namespace RH.BilliardBound

open MeasureTheory Set UpperHalfPlane Topology Filter InnerProductSpace

open scoped ENNReal ComplexConjugate

/-! ## 1. Energy and the cusp -/

theorem coe_eq (z : ℍ) : (((z.re, z.im) : ℝ × ℝ).1 + ((z.re, z.im) : ℝ × ℝ).2 * Complex.I : ℂ) = z :=
  Complex.re_add_im (z : ℂ)

theorem grad_le {d : (ℂ → ℂ) → ℝ × ℝ → ℂ}
    (hop : ∀ F : ℍ → ℂ, LocInt F → ∀ p : ℝ × ℝ, 0 < p.2 →
      d (op Phi0 F) p = ∫ w : ℍ, F w * d (fun z => Phi0 (z, w)) p)
    (hle : ∀ (w : ℍ) (p : ℝ × ℝ), 0 < p.2 → p.2 * ‖d (fun z => Phi0 (z, w)) p‖ ≤ b1 (uu (p.1 + p.2 * Complex.I) w))
    (f : H) (z : ℍ) : ENNReal.ofReal z.im * ‖d (psi f) (z.re, z.im)‖ₑ ≤
      ∫⁻ w : ℍ, ENNReal.ofReal |b1 (uu z w)| * ‖E f w‖ₑ := by
  rw [psi, hop _ (locInt_E f) (z.re, z.im) z.im_pos]
  calc ENNReal.ofReal z.im * ‖∫ w : ℍ, E f w * d (fun z => Phi0 (z, w)) (z.re, z.im)‖ₑ
      ≤ ENNReal.ofReal z.im * ∫⁻ w : ℍ, ‖E f w * d (fun z => Phi0 (z, w)) (z.re, z.im)‖ₑ := by
        gcongr
        exact enorm_integral_le_lintegral_enorm _
    _ = ∫⁻ w : ℍ, ENNReal.ofReal z.im * ‖E f w * d (fun z => Phi0 (z, w)) (z.re, z.im)‖ₑ :=
        (lintegral_const_mul' _ _ ENNReal.ofReal_ne_top).symm
    _ ≤ ∫⁻ w : ℍ, ENNReal.ofReal |b1 (uu z w)| * ‖E f w‖ₑ := by
        refine lintegral_mono fun w => ?_
        have h := hle w (z.re, z.im) z.im_pos
        rw [coe_eq] at h
        rw [enorm_mul, mul_comm (‖E f w‖ₑ), ← mul_assoc]
        gcongr
        rw [← ofReal_norm, ← ENNReal.ofReal_mul z.im_pos.le]
        exact ENNReal.ofReal_le_ofReal (h.trans (le_abs_self _))

/-- **The energy of `psi f` is at most a constant times `‖f‖²`.** -/
theorem grad_sq : ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ f : H,
    ∫⁻ p in table, ENNReal.ofReal (‖px (psi f) p‖ ^ 2) ≤ C ^ 2 * ‖f‖ₑ ^ 2 ∧
    ∫⁻ p in table, ENNReal.ofReal (‖py (psi f) p‖ ^ 2) ≤ C ^ 2 * ‖f‖ₑ ^ 2 := by
  obtain ⟨C, hC, h⟩ := bound_tile b1_cut
  refine ⟨C, hC, fun f => ?_⟩
  have hs : ContDiffOn ℝ 1 (psi f) upper := by exact_mod_cast psi_smooth f 1
  have hf := h (E f) (measurable_E f) (odd_E f)
  rw [sq_E] at hf
  constructor
  · rw [lintegral_tile_grad (continuousOn_px hs)]
    refine le_trans (lintegral_mono fun z => ?_) hf
    gcongr
    exact grad_le (d := px) (fun F hF p hp => px_op good_Phi0 hF hp) (fun w p hp => px_Phi0_le w hp) f z
  · rw [lintegral_tile_grad (continuousOn_py hs)]
    refine le_trans (lintegral_mono fun z => ?_) hf
    gcongr
    exact grad_le (d := py) (fun F hF p hp => py_op good_Phi0 hF hp) (fun w p hp => py_Phi0_le w hp) f z

/-- The part of the tile above height `Y`. -/
def cusp (Y : ℝ) : Set ℍ := tile ∩ {z | Y < z.im}

theorem measurableSet_cusp (Y : ℝ) : MeasurableSet (cusp Y) :=
  measurableSet_tile.inter (measurableSet_lt measurable_const continuous_im.measurable)

/-- **High in the cusp `psi f` is small**: `Y² ∫_{tile, y > Y} |psi f|² dμ ≤ C² ‖f‖²`. -/
theorem tail_sq : ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ (f : H) (Y : ℝ), 0 < Y →
    ENNReal.ofReal (Y ^ 2) * ∫⁻ z in cusp Y, ‖psi f z‖ₑ ^ 2 ≤ C ^ 2 * ‖f‖ₑ ^ 2 := by
  obtain ⟨C, hC, h⟩ := grad_sq
  refine ⟨C, hC, fun f Y hY => ?_⟩
  have hs : ContDiffOn ℝ 1 (psi f) upper := by exact_mod_cast psi_smooth f 1
  refine le_trans ?_ ((mass_bound hs (psi_walls f)).trans (h f).1)
  let G : ℂ → ℝ≥0∞ := fun z => ENNReal.ofReal (Y ^ 2) * ({z : ℂ | Y < z.im}.indicator (fun z => ‖psi f z‖ₑ ^ 2) z)
  have hS : MeasurableSet {z : ℍ | Y < z.im} := measurableSet_lt measurable_const continuous_im.measurable
  have hmeas : Measurable fun z : ℍ => ({z : ℂ | Y < z.im}.indicator (fun z => ‖psi f z‖ₑ ^ 2) (z : ℂ)) :=
    ((psi_continuous f).measurable.enorm.pow_const 2).indicator hS
  have e : ENNReal.ofReal (Y ^ 2) * ∫⁻ z in cusp Y, ‖psi f z‖ₑ ^ 2 = ∫⁻ z : ℍ in tile, G z := by
    rw [lintegral_const_mul _ hmeas]
    congr 1
    rw [cusp, inter_comm, ← Measure.restrict_restrict hS, ← lintegral_indicator hS]
    rfl
  rw [e, lintegral_tile (hmeas.const_mul _)]
  refine setLIntegral_mono' measurableSet_table fun p hp => ?_
  have hy : 0 < p.2 := table_subset_upper hp
  have e2 : (p.1 + p.2 * Complex.I : ℂ).im = p.2 := by simp
  by_cases hYp : Y < p.2
  · have hm : (p.1 + p.2 * Complex.I : ℂ) ∈ {z : ℂ | Y < z.im} := by
      show Y < _; rw [e2]; exact hYp
    simp only [G]
    rw [indicator_of_mem hm, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity), ← ofReal_norm,
      ← ENNReal.ofReal_pow (norm_nonneg _), ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right ?_ (by positivity))
    have h1 : (p.2 ^ 2)⁻¹ * Y ^ 2 ≤ 1 := by
      rw [inv_mul_le_one₀ (by positivity)]
      exact pow_le_pow_left₀ hY.le hYp.le 2
    nlinarith [Real.pi_gt_three]
  · have hm : (p.1 + p.2 * Complex.I : ℂ) ∉ {z : ℂ | Y < z.im} := by
      intro h; exact hYp (by rw [← e2]; exact h)
    simp only [G]
    rw [indicator_of_notMem hm, mul_zero, mul_zero]
    exact bot_le

/-! ## 2. Evaluation of `psi` at a point -/

/-- Near a point, evaluation of `psi` is close in norm to evaluation at the point. -/
theorem psi_near (z₀ : ℍ) {ε : ℝ} (hε : 0 < ε) : ∀ᶠ z : ℍ in 𝓝 z₀, ∀ f : H, ‖psi f z - psi f z₀‖ ≤ ε * ‖f‖ := by
  have hK : IsCompact (Metric.closedBall z₀ 2) := isCompact_closedBall z₀ 2
  obtain ⟨c, hc, hcf⟩ := local_L1 hK
  have hcont : Continuous fun p : ℍ × ℍ => ‖Phi0 (p.1, p.2) - Phi0 (z₀, p.2)‖ := by
    have h1 : Continuous fun p : ℍ × ℍ => Phi0 (p.1, p.2) :=
      Complex.continuous_ofReal.comp (hb_cut.1.comp continuous_uu)
    exact (h1.sub (h1.comp (continuous_const.prodMk continuous_snd))).norm
  have hδ : 0 < ε / (c + 1) := by positivity
  have h1 : ∀ᶠ z : ℍ in 𝓝 z₀, ∀ w ∈ Metric.closedBall z₀ 2, ‖Phi0 (z, w) - Phi0 (z₀, w)‖ < ε / (c + 1) := by
    refine hK.eventually_forall_of_forall_eventually fun w _ => ?_
    refine hcont.continuousAt.eventually_lt continuousAt_const ?_
    simpa using hδ
  filter_upwards [h1, Metric.ball_mem_nhds z₀ one_pos] with z hz hzb f
  have hi := locInt_E f
  rw [psi, op, op, ← integral_sub (good_Phi0.integrable hi (coe_mem_upper z))
    (good_Phi0.integrable hi (coe_mem_upper z₀))]
  have e : ∫ w : ℍ, (E f w • Phi0 (z, w) - E f w • Phi0 (z₀, w)) =
      ∫ w in Metric.closedBall z₀ 2, (E f w • Phi0 (z, w) - E f w • Phi0 (z₀, w)) := by
    refine (setIntegral_eq_integral_of_forall_compl_eq_zero fun w hw => ?_).symm
    simp only [Phi0]
    rw [kernel_support hb_cut hzb hw, kernel_support hb_cut (by rw [dist_self]; exact one_pos) hw]
    simp
  rw [e]
  calc ‖∫ w in Metric.closedBall z₀ 2, (E f w • Phi0 (z, w) - E f w • Phi0 (z₀, w))‖
      ≤ ∫ w in Metric.closedBall z₀ 2, ‖E f w‖ * (ε / (c + 1)) := by
        refine norm_integral_le_of_norm_le ((hcf f).1.norm.mul_const _) ?_
        filter_upwards [ae_restrict_mem hK.measurableSet] with w hw
        rw [← smul_sub, norm_smul]
        exact mul_le_mul_of_nonneg_left (hz w hw).le (norm_nonneg _)
    _ = (∫ w in Metric.closedBall z₀ 2, ‖E f w‖) * (ε / (c + 1)) := integral_mul_const _ _
    _ ≤ (c * ‖f‖) * (ε / (c + 1)) := mul_le_mul_of_nonneg_right (hcf f).2 hδ.le
    _ ≤ ε * ‖f‖ := by
        have : c * (ε / (c + 1)) ≤ ε := by
          rw [mul_div_assoc', div_le_iff₀ (by positivity)]
          nlinarith
        nlinarith [norm_nonneg f]

theorem psi_bound (z : ℍ) : ∃ c : ℝ, ∀ f : H, ‖psi f z‖ ≤ c * ‖f‖ := by
  have hK : IsCompact (Metric.closedBall z 2) := isCompact_closedBall z 2
  obtain ⟨c, hc, hcf⟩ := local_L1 hK
  obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn (good_Phi0.continuous_right (coe_mem_upper z)).continuousOn
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM z (Metric.mem_closedBall_self (by norm_num)))
  refine ⟨c * M, fun f => ?_⟩
  have e : psi f z = ∫ w in Metric.closedBall z 2, E f w • Phi0 (z, w) := by
    refine (setIntegral_eq_integral_of_forall_compl_eq_zero fun w hw => ?_).symm
    simp only [Phi0]
    rw [kernel_support hb_cut (by rw [dist_self]; exact one_pos) hw]
    simp
  rw [e]
  calc ‖∫ w in Metric.closedBall z 2, E f w • Phi0 (z, w)‖
      ≤ ∫ w in Metric.closedBall z 2, ‖E f w‖ * M := by
        refine norm_integral_le_of_norm_le ((hcf f).1.norm.mul_const _) ?_
        filter_upwards [ae_restrict_mem hK.measurableSet] with w hw
        rw [norm_smul]
        exact mul_le_mul_of_nonneg_left (hM w hw) (norm_nonneg _)
    _ = (∫ w in Metric.closedBall z 2, ‖E f w‖) * M := integral_mul_const _ _
    _ ≤ (c * ‖f‖) * M := mul_le_mul_of_nonneg_right (hcf f).2 hM0
    _ = c * M * ‖f‖ := by ring

/-- Evaluation of `psi` at a point, as a functional on `H`. -/
noncomputable def ell (z : ℍ) : H →L[ℂ] ℂ :=
  LinearMap.mkContinuousOfExistsBound
    { toFun := fun f => psi f z
      map_add' := fun f g => psi_add f g z
      map_smul' := fun c f => psi_smul c f z } (psi_bound z)

theorem ell_apply (z : ℍ) (f : H) : ell z f = psi f z := rfl

theorem ell_continuous : Continuous ell := by
  rw [Metric.continuous_iff']
  intro z₀ ε hε
  filter_upwards [psi_near z₀ (half_pos hε)] with z hz
  rw [dist_eq_norm]
  refine lt_of_le_of_lt (ContinuousLinearMap.opNorm_le_bound _ (half_pos hε).le fun f => ?_) (half_lt_self hε)
  exact hz f

/-- The vector that represents evaluation of `psi` at `z`. -/
noncomputable def uvec (z : ℍ) : H := (toDual ℂ H).symm (ell z)

theorem uvec_inner (z : ℍ) (f : H) : inner ℂ (uvec z) f = psi f z := by
  rw [uvec, toDual_symm_apply, ell_apply]

theorem uvec_continuous : Continuous uvec := (toDual ℂ H).symm.continuous.comp ell_continuous

/-! ## 3. An integral of rank-one operators is compact -/

theorem compact_gram {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V] {u : ℍ → V}
    (hu : Continuous u) (ν : Measure ℍ) [IsFiniteMeasure ν] {M : ℝ} (hM : ∀ᵐ x ∂ν, ‖u x‖ ^ 2 ≤ M) :
    ∃ P : V →L[ℂ] V, IsCompactOperator P ∧
      ∀ v w, inner ℂ v (P w) = ∫ x, conj (inner ℂ (u x) v) * inner ℂ (u x) w ∂ν := by
  let S := compactOperator (RingHom.id ℂ) V V
  have hcl : IsClosed (S : Set (V →L[ℂ] V)) := isClosed_setOfPred_isCompactOperator
  have hmem : ∀ v : V, rankOne ℂ v v ∈ S := fun v => by
    rw [rankOne_def']
    exact (isCompactOperator_of_locallyCompactSpace_dom (innerSL ℂ v)).clm_comp
      (ContinuousLinearMap.toSpanSingleton ℂ v)
  have hc : Continuous fun x => rankOne ℂ (u x) (u x) :=
    ((ContinuousLinearMap.smulRightL ℂ V V).continuous.comp ((innerSL ℂ).continuous.comp hu)).clm_apply hu
  have hi : Integrable (fun x => rankOne ℂ (u x) (u x)) ν := by
    refine (integrable_const M).mono' hc.aestronglyMeasurable ?_
    filter_upwards [hM] with x hx
    rw [norm_rankOne, ← sq]; exact hx
  refine ⟨∫ x, rankOne ℂ (u x) (u x) ∂ν, ?_, fun v w => ?_⟩
  · have h0 : S.mkQL (∫ x, rankOne ℂ (u x) (u x) ∂ν) = 0 := by
      have : IsClosed (S : Set (V →L[ℂ] V)) := hcl
      rw [← ContinuousLinearMap.integral_comp_comm _ hi]
      refine integral_eq_zero_of_ae (ae_of_all _ fun x => ?_)
      exact (Submodule.Quotient.mk_eq_zero S).2 (hmem (u x))
    exact (Submodule.Quotient.mk_eq_zero S).1 h0
  · let test : (V →L[ℂ] V) →L[ℂ] ℂ := innerSL ℂ v ∘L ContinuousLinearMap.apply ℂ V w
    have e := test.integral_comp_comm hi
    calc inner ℂ v ((∫ x, rankOne ℂ (u x) (u x) ∂ν) w) = ∫ x, test (rankOne ℂ (u x) (u x)) ∂ν := e.symm
      _ = _ := integral_congr_ae (ae_of_all _ fun x => by
        show inner ℂ v (rankOne ℂ (u x) (u x) w) = _
        rw [rankOne_apply, inner_smul_right, mul_comm, ← inner_conj_symm])

/-! ## 4. Compactness -/

/-- The square of the smoothing operator. -/
noncomputable def Pop : H →L[ℂ] H := Kop ∘L Kop

theorem Pop_inner (f g : H) : inner ℂ f (Pop g) = ∫ z in tile, psi g z * conj (psi f z) := by
  show inner ℂ f (Kop (Kop g)) = _
  rw [← Kop_symm, inner_eq _ _ (Kop_ae f) (Kop_ae g)]

theorem Pop_symm : Pop.IsSymmetric := fun f g => by
  show inner ℂ (Kop (Kop f)) g = inner ℂ f (Kop (Kop g))
  rw [Kop_symm, Kop_symm]

theorem integrableOn_pair (f g : H) : IntegrableOn (fun z : ℍ => psi g z * conj (psi f z)) tile volume := by
  have h := (memLp_psi f).star.integrable_mul (memLp_psi g)
  refine h.congr (ae_of_all _ fun z => ?_)
  simp only [Pi.mul_apply, Pi.star_apply]
  rw [mul_comm]; rfl

/-- The square of the operator, cut at height `Y`, is compact, and what is left is small. -/
theorem Pop_near : ∃ C : ℝ, 0 ≤ C ∧ ∀ Y : ℝ, 0 < Y → ∃ P : H →L[ℂ] H, IsCompactOperator P ∧
    ‖Pop - P‖ ≤ (C / Y) ^ 2 := by
  obtain ⟨C, hC, h⟩ := tail_sq
  refine ⟨C.toReal, ENNReal.toReal_nonneg, fun Y hY => ?_⟩
  set S : Set ℍ := tile ∩ {z | z.im ≤ Y} with hS
  have hSm : MeasurableSet S := measurableSet_tile.inter (measurableSet_le continuous_im.measurable measurable_const)
  have hQ : IsCompact (ModularGroup.truncatedFundamentalDomain Y) := ModularGroup.isCompact_truncatedFundamentalDomain Y
  have hSQ : S ⊆ ModularGroup.truncatedFundamentalDomain Y := fun z hz =>
    ⟨ModularGroup.fdo_subset_fd (tile_subset_fdo hz.1), hz.2⟩
  have hfin : IsFiniteMeasure (volume.restrict S) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact (measure_mono hSQ).trans_lt hQ.measure_lt_top⟩
  obtain ⟨M, hM⟩ := hQ.exists_bound_of_continuousOn (f := fun z => ‖uvec z‖ ^ 2) (by
    exact (uvec_continuous.norm.pow 2).continuousOn)
  obtain ⟨P, hP, hPi⟩ := compact_gram uvec_continuous (volume.restrict S) (M := M) (by
    filter_upwards [ae_restrict_mem hSm] with z hz
    exact (le_abs_self _).trans (hM z (hSQ hz)))
  refine ⟨P, hP, ?_⟩
  -- the part above height `Y`
  have hsplit : tile = S ∪ cusp Y := by
    ext z
    simp only [hS, cusp, mem_union, mem_inter_iff, mem_ofPred_eq]
    constructor
    · intro hz
      rcases le_or_gt z.im Y with h1 | h1
      · exact Or.inl ⟨hz, h1⟩
      · exact Or.inr ⟨hz, h1⟩
    · rintro (h1 | h1) <;> exact h1.1
  have hdisj : Disjoint S (cusp Y) := disjoint_left.2 fun z h1 h2 =>
    absurd (show Y < z.im from h2.2) (not_lt.2 h1.2)
  have hdiff : ∀ f g : H, inner ℂ f ((Pop - P) g) = ∫ z in cusp Y, psi g z * conj (psi f z) := by
    intro f g
    have hint := integrableOn_pair f g
    set G : ℍ → ℂ := fun z => psi g z * conj (psi f z) with hG
    have e0 : ∫ z in tile, G z = (∫ z in S, G z) + ∫ z in cusp Y, G z := by
      rw [hsplit] at hint
      exact (congrArg (fun T : Set ℍ => ∫ z in T, G z) hsplit).trans
        (setIntegral_union hdisj (measurableSet_cusp Y) hint.left_of_union hint.right_of_union)
    have e1 : ∫ x in S, conj (inner ℂ (uvec x) f) * inner ℂ (uvec x) g = ∫ z in S, G z := by
      refine integral_congr_ae (ae_of_all _ fun x => ?_)
      simp only [uvec_inner, hG]
      ring
    rw [ContinuousLinearMap.sub_apply, inner_sub_right, Pop_inner, hPi, e1]
    refine (congrArg (fun c => c - ∫ z in S, G z) e0).trans ?_
    ring
  have hmem : ∀ f : H, MemLp (fun z : ℍ => psi f z) 2 (volume.restrict (cusp Y)) := fun f =>
    (memLp_psi f).mono_measure (Measure.restrict_mono inter_subset_left le_rfl)
  have hnorm : ∀ f : H, ‖(hmem f).toLp _‖ ≤ C.toReal / Y * ‖f‖ := by
    intro f
    have h1 := h f Y hY
    have h2 : (ENNReal.ofReal Y * ‖(hmem f).toLp _‖ₑ) ^ 2 ≤ (C * ‖f‖ₑ) ^ 2 := by
      rw [Lp.enorm_toLp, mul_pow, mul_pow, eLpNorm_sq, ← ENNReal.ofReal_pow hY.le]
      exact h1
    have h3 := ENNReal.toReal_mono (by finiteness) ((ENNReal.pow_le_pow_left_iff two_ne_zero).1 h2)
    rw [ENNReal.toReal_mul, ENNReal.toReal_mul, toReal_enorm, toReal_enorm, ENNReal.toReal_ofReal hY.le] at h3
    rw [div_mul_eq_mul_div, le_div_iff₀ hY]
    linarith
  have hbil : ∀ f g : H, ‖inner ℂ f ((Pop - P) g)‖ ≤ (C.toReal / Y) ^ 2 * (‖f‖ * ‖g‖) := by
    intro f g
    have e : inner ℂ f ((Pop - P) g) = inner ℂ ((hmem f).toLp _) ((hmem g).toLp _) := by
      rw [hdiff, L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [(hmem f).coeFn_toLp, (hmem g).coeFn_toLp] with z h1 h2
      rw [h1, h2]
      rfl
    rw [e]
    refine (norm_inner_le_norm _ _).trans ?_
    have hd : 0 ≤ C.toReal / Y := div_nonneg ENNReal.toReal_nonneg hY.le
    calc ‖(hmem f).toLp _‖ * ‖(hmem g).toLp _‖ ≤ (C.toReal / Y * ‖f‖) * (C.toReal / Y * ‖g‖) :=
          mul_le_mul (hnorm f) (hnorm g) (norm_nonneg _) (by positivity)
      _ = _ := by ring
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun g => ?_
  have h1 := hbil ((Pop - P) g) g
  rw [inner_self_eq_norm_sq_to_K, ← RCLike.ofReal_pow, RCLike.norm_ofReal, abs_of_nonneg (by positivity)] at h1
  rcases (norm_nonneg ((Pop - P) g)).eq_or_lt with h0 | h0
  · rw [← h0]; positivity
  · refine le_of_mul_le_mul_left ?_ h0
    nlinarith

/-- **The square of the smoothing operator is compact.** -/
theorem Pop_compact : IsCompactOperator Pop := by
  obtain ⟨C, hC, h⟩ := Pop_near
  choose P hP hn using fun n : ℕ => h ((n : ℝ) + 1) (by positivity)
  refine isCompactOperator_of_tendsto (l := atTop) (F := P) ?_ (Eventually.of_forall hP)
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have h0 : Tendsto (fun n : ℕ => (C / ((n : ℝ) + 1)) ^ 2) atTop (𝓝 0) := by
    have h1 : Tendsto (fun n : ℕ => C / ((n : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)
    simpa using h1.pow 2
  refine squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_) h0
  rw [norm_sub_rev]
  exact hn n

end RH.BilliardBound
