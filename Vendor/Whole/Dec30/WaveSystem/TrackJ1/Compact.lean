import Vendor.Whole.Dec30.WaveSystem.TrackJ1.Tail

/-!
# Wave system, Track J1, module 5: the square of the even smoothing operator is compact on the cusp forms

C2's step 4, second half, on the skeleton of the odd sector's `RH.BilliardBound.Pop_near` / `Pop_compact`: below height `Y` the
operator is an integral of rank-one operators over a set of finite area (`compact_gram`, used by name), above `Y` it is small
by the cuspidal tail bound (module 4). The one change from the odd sector: the tail bound holds only on `cusp`, so the operator
is first compressed by the projection `P_c` onto `cusp`; module 3 (`KopE_starProjection`) then removes the compression.

**Hits used by name** (found-table in module 1, `Decay.lean`).
* Module 4: **`tail_cusp`**. Module 3: **`KopE_mem_cusp`**, **`KopE_starProjection`**, `KopC`, `KopC_apply`.
* `Vendor/Whole/Dec21/BilliardBound/Compact.lean`: **`compact_gram`** (by name), `cusp` (the region), `measurableSet_cusp`,
  `coe_eq`; `psi_near`, `psi_bound`, `ell`, `uvec`, `Pop_near`, `Pop_compact` (templates: the evaluation lemmas are stated here once
  for any locally `L¹`-bounded family, `op_near_of_local`, `op_bound_of_local`, which the odd `E` with `local_L1` also satisfies).
* `Vendor/Whole/Dec21/BilliardBound/`: `kernel_support`, `hb_cut`, `good_Phi0`, `tile_subset_fdo`, `inner_eq`.
* `TrackC2/EvenExt.lean`: `EE`, `local_L1E`, `locInt_EE`, `psiE`, `psiE_add`, `psiE_smul`, `memLp_psiE`, `KopE`, `KopE_ae`,
  **`KopE_symm`**.
* Mathlib: `ModularGroup.isCompact_truncatedFundamentalDomain`, `Submodule.inner_starProjection_left_eq_right`,
  `Submodule.norm_starProjection_apply_le`, `isCompactOperator_of_tendsto`, `IsCompactOperator.comp_clm`,
  `IsCompactOperator.codRestrict`, `InnerProductSpace.toDual`.

## Here

* `op_near_of_local`, `op_bound_of_local`: for any family `A : H → (ℍ → ℂ)` with `∫_K |A f| ≤ c_K ‖f‖` on compact sets,
  evaluation of `op Φ₀ (A f)` at a point is a bounded functional, continuous in the point.
* `ellE z`, `uvecE z` (`⟪uvecE z, f⟫ = psiE f z`), `uvecE_continuous`.
* `QE = P_c ∘ KopE ∘ KopE ∘ P_c`, `QE_inner`, `QE_symm`.
* **`QE_near`**: `‖QE − P‖ ≤ (C/Y)²` with `P` compact, for every `Y ≥ 1`. **`QE_compact`**.
* `QE_eq`: `QE = KopE ∘ KopE ∘ P_c`. **`PopC_compact`**: `KopC ∘ KopC : cusp →L cusp` is compact.

## What is not here

The spectral consequences (module 6, `Spectral.lean`).
-/

set_option autoImplicit false

noncomputable section

namespace RH.WaveSystem.TrackJ1

open MeasureTheory Set Filter Topology InnerProductSpace
open UpperHalfPlane hiding I
open RH.BilliardBound (H tile op Phi0 hb_cut good_Phi0 kernel_support coe_mem_upper LocInt inner_eq compact_gram
  measurableSet_tile tile_subset_fdo measurableSet_cusp)
open RH.WaveSystem.TrackC2 (EE psiE KopE)
open scoped ENNReal ComplexConjugate

/-! ## 1. Evaluation of a smoothed family at a point -/

section Local

variable {A : H → ℍ → ℂ}
  (hA : ∀ K : Set ℍ, IsCompact K → ∃ c : ℝ, 0 ≤ c ∧ ∀ f : H, IntegrableOn (A f) K volume ∧ ∫ w in K, ‖A f w‖ ≤ c * ‖f‖)
include hA

/-- Near a point, evaluation of `op Φ₀ (A f)` is close to evaluation at the point, uniformly on the unit ball. -/
theorem op_near_of_local (z₀ : ℍ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ z : ℍ in 𝓝 z₀, ∀ f : H, ‖op Phi0 (A f) z - op Phi0 (A f) z₀‖ ≤ ε * ‖f‖ := by
  have hK : IsCompact (Metric.closedBall z₀ 2) := isCompact_closedBall z₀ 2
  obtain ⟨c, hc, hcf⟩ := hA _ hK
  have hloc : ∀ f : H, LocInt (A f) := fun f K hK' => ((hA K hK').choose_spec.2 f).1
  have hcont : Continuous fun p : ℍ × ℍ => ‖Phi0 (p.1, p.2) - Phi0 (z₀, p.2)‖ := by
    have h1 : Continuous fun p : ℍ × ℍ => Phi0 (p.1, p.2) :=
      Complex.continuous_ofReal.comp (hb_cut.1.comp RH.BilliardBound.continuous_uu)
    exact (h1.sub (h1.comp (continuous_const.prodMk continuous_snd))).norm
  have hδ : 0 < ε / (c + 1) := by positivity
  have h1 : ∀ᶠ z : ℍ in 𝓝 z₀, ∀ w ∈ Metric.closedBall z₀ 2, ‖Phi0 (z, w) - Phi0 (z₀, w)‖ < ε / (c + 1) := by
    refine hK.eventually_forall_of_forall_eventually fun w _ => ?_
    refine hcont.continuousAt.eventually_lt continuousAt_const ?_
    simpa using hδ
  filter_upwards [h1, Metric.ball_mem_nhds z₀ one_pos] with z hz hzb f
  have hi := hloc f
  rw [op, op, ← integral_sub (good_Phi0.integrable hi (coe_mem_upper z))
    (good_Phi0.integrable hi (coe_mem_upper z₀))]
  have e : ∫ w : ℍ, (A f w • Phi0 (z, w) - A f w • Phi0 (z₀, w)) =
      ∫ w in Metric.closedBall z₀ 2, (A f w • Phi0 (z, w) - A f w • Phi0 (z₀, w)) := by
    refine (setIntegral_eq_integral_of_forall_compl_eq_zero fun w hw => ?_).symm
    simp only [Phi0]
    rw [kernel_support hb_cut hzb hw, kernel_support hb_cut (by rw [dist_self]; exact one_pos) hw]
    simp
  rw [e]
  calc ‖∫ w in Metric.closedBall z₀ 2, (A f w • Phi0 (z, w) - A f w • Phi0 (z₀, w))‖
      ≤ ∫ w in Metric.closedBall z₀ 2, ‖A f w‖ * (ε / (c + 1)) := by
        refine norm_integral_le_of_norm_le ((hcf f).1.norm.mul_const _) ?_
        filter_upwards [ae_restrict_mem hK.measurableSet] with w hw
        rw [← smul_sub, norm_smul]
        exact mul_le_mul_of_nonneg_left (hz w hw).le (norm_nonneg _)
    _ = (∫ w in Metric.closedBall z₀ 2, ‖A f w‖) * (ε / (c + 1)) := integral_mul_const _ _
    _ ≤ (c * ‖f‖) * (ε / (c + 1)) := mul_le_mul_of_nonneg_right (hcf f).2 hδ.le
    _ ≤ ε * ‖f‖ := by
        have : c * (ε / (c + 1)) ≤ ε := by
          rw [mul_div_assoc', div_le_iff₀ (by positivity)]
          nlinarith
        nlinarith [norm_nonneg f]

/-- Evaluation of `op Φ₀ (A f)` at a point is bounded by a constant times `‖f‖`. -/
theorem op_bound_of_local (z : ℍ) : ∃ c : ℝ, ∀ f : H, ‖op Phi0 (A f) z‖ ≤ c * ‖f‖ := by
  have hK : IsCompact (Metric.closedBall z 2) := isCompact_closedBall z 2
  obtain ⟨c, hc, hcf⟩ := hA _ hK
  obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn (good_Phi0.continuous_right (coe_mem_upper z)).continuousOn
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM z (Metric.mem_closedBall_self (by norm_num)))
  refine ⟨c * M, fun f => ?_⟩
  have e : op Phi0 (A f) z = ∫ w in Metric.closedBall z 2, A f w • Phi0 (z, w) := by
    refine (setIntegral_eq_integral_of_forall_compl_eq_zero fun w hw => ?_).symm
    simp only [Phi0]
    rw [kernel_support hb_cut (by rw [dist_self]; exact one_pos) hw]
    simp
  rw [e]
  calc ‖∫ w in Metric.closedBall z 2, A f w • Phi0 (z, w)‖
      ≤ ∫ w in Metric.closedBall z 2, ‖A f w‖ * M := by
        refine norm_integral_le_of_norm_le ((hcf f).1.norm.mul_const _) ?_
        filter_upwards [ae_restrict_mem hK.measurableSet] with w hw
        rw [norm_smul]
        exact mul_le_mul_of_nonneg_left (hM w hw) (norm_nonneg _)
    _ = (∫ w in Metric.closedBall z 2, ‖A f w‖) * M := integral_mul_const _ _
    _ ≤ (c * ‖f‖) * M := mul_le_mul_of_nonneg_right (hcf f).2 hM0
    _ = c * M * ‖f‖ := by ring

end Local

/-! ## 2. The vector that evaluates `psiE` -/

theorem local_EE (K : Set ℍ) (hK : IsCompact K) :
    ∃ c : ℝ, 0 ≤ c ∧ ∀ f : H, IntegrableOn (EE f) K volume ∧ ∫ w in K, ‖EE f w‖ ≤ c * ‖f‖ :=
  RH.WaveSystem.TrackC2.local_L1E hK

/-- Evaluation of `psiE` at a point, as a functional on `H`. -/
def ellE (z : ℍ) : H →L[ℂ] ℂ :=
  LinearMap.mkContinuousOfExistsBound
    { toFun := fun f => psiE f z
      map_add' := fun f g => RH.WaveSystem.TrackC2.psiE_add f g z
      map_smul' := fun c f => RH.WaveSystem.TrackC2.psiE_smul c f z } (op_bound_of_local local_EE z)

theorem ellE_apply (z : ℍ) (f : H) : ellE z f = psiE f z := rfl

theorem ellE_continuous : Continuous ellE := by
  rw [Metric.continuous_iff']
  intro z₀ ε hε
  filter_upwards [op_near_of_local local_EE z₀ (half_pos hε)] with z hz
  rw [dist_eq_norm]
  refine lt_of_le_of_lt (ContinuousLinearMap.opNorm_le_bound _ (half_pos hε).le fun f => ?_) (half_lt_self hε)
  exact hz f

/-- The vector that represents evaluation of `psiE` at `z`. -/
def uvecE (z : ℍ) : H := (toDual ℂ H).symm (ellE z)

theorem uvecE_inner (z : ℍ) (f : H) : inner ℂ (uvecE z) f = psiE f z := by
  rw [uvecE, toDual_symm_apply, ellE_apply]

theorem uvecE_continuous : Continuous uvecE := (toDual ℂ H).symm.continuous.comp ellE_continuous

/-! ## 3. The compressed square -/

/-- **`P_c KopE² P_c`**, the square of the even smoothing operator compressed to the cusp forms. -/
def QE : H →L[ℂ] H :=
  RH.WaveSystem.cusp.starProjection ∘L KopE ∘L KopE ∘L RH.WaveSystem.cusp.starProjection

theorem QE_apply (f : H) : QE f =
    RH.WaveSystem.cusp.starProjection (KopE (KopE (RH.WaveSystem.cusp.starProjection f))) := rfl

theorem QE_inner (f g : H) : inner ℂ f (QE g) =
    ∫ z in tile, psiE (RH.WaveSystem.cusp.starProjection g) z * conj (psiE (RH.WaveSystem.cusp.starProjection f) z) := by
  rw [QE_apply, ← Submodule.inner_starProjection_left_eq_right, ← RH.WaveSystem.TrackC2.KopE_symm,
    inner_eq _ _ (RH.WaveSystem.TrackC2.KopE_ae _) (RH.WaveSystem.TrackC2.KopE_ae _)]

theorem QE_symm : (QE : H →L[ℂ] H).IsSymmetric := fun f g => by
  show inner ℂ (QE f) g = inner ℂ f (QE g)
  rw [QE_apply, QE_apply, Submodule.inner_starProjection_left_eq_right, RH.WaveSystem.TrackC2.KopE_symm,
    RH.WaveSystem.TrackC2.KopE_symm, Submodule.inner_starProjection_left_eq_right]

theorem integrableOn_pairE (f g : H) :
    IntegrableOn (fun z : ℍ => psiE g z * conj (psiE f z)) tile volume := by
  have h := (RH.WaveSystem.TrackC2.memLp_psiE f).star.integrable_mul (RH.WaveSystem.TrackC2.memLp_psiE g)
  refine h.congr (ae_of_all _ fun z => ?_)
  simp only [Pi.mul_apply, Pi.star_apply]
  rw [mul_comm]; rfl

/-- **Cut at height `Y ≥ 1`, the compressed square is compact up to `(C/Y)²`.** -/
theorem QE_near : ∃ C : ℝ, 0 ≤ C ∧ ∀ Y : ℝ, 1 ≤ Y → ∃ P : H →L[ℂ] H, IsCompactOperator P ∧
    ‖QE - P‖ ≤ (C / Y) ^ 2 := by
  obtain ⟨C, hC, h⟩ := tail_cusp
  refine ⟨C.toReal, ENNReal.toReal_nonneg, fun Y hY1 => ?_⟩
  have hY : 0 < Y := by linarith
  set Pc := RH.WaveSystem.cusp.starProjection with hPc
  set S : Set ℍ := tile ∩ {z | z.im ≤ Y} with hS
  have hSm : MeasurableSet S := measurableSet_tile.inter (measurableSet_le continuous_im.measurable measurable_const)
  have hQ : IsCompact (ModularGroup.truncatedFundamentalDomain Y) := ModularGroup.isCompact_truncatedFundamentalDomain Y
  have hSQ : S ⊆ ModularGroup.truncatedFundamentalDomain Y := fun z hz =>
    ⟨ModularGroup.fdo_subset_fd (tile_subset_fdo hz.1), hz.2⟩
  have hfin : IsFiniteMeasure (volume.restrict S) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact (measure_mono hSQ).trans_lt hQ.measure_lt_top⟩
  obtain ⟨M, hM⟩ := hQ.exists_bound_of_continuousOn (f := fun z => ‖uvecE z‖ ^ 2) (by
    exact (uvecE_continuous.norm.pow 2).continuousOn)
  have hu : Continuous fun z => Pc (uvecE z) := Pc.continuous.comp uvecE_continuous
  obtain ⟨P, hP, hPi⟩ := compact_gram hu (volume.restrict S) (M := M) (by
    filter_upwards [ae_restrict_mem hSm] with z hz
    have h1 : ‖Pc (uvecE z)‖ ^ 2 ≤ ‖uvecE z‖ ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) (Submodule.norm_starProjection_apply_le _ _) 2
    exact h1.trans ((le_abs_self _).trans (hM z (hSQ hz))))
  refine ⟨P, hP, ?_⟩
  have hsplit : tile = S ∪ RH.BilliardBound.cusp Y := by
    ext z
    simp only [hS, RH.BilliardBound.cusp, mem_union, mem_inter_iff, mem_ofPred_eq]
    constructor
    · intro hz
      rcases le_or_gt z.im Y with h1 | h1
      · exact Or.inl ⟨hz, h1⟩
      · exact Or.inr ⟨hz, h1⟩
    · rintro (h1 | h1) <;> exact h1.1
  have hdisj : Disjoint S (RH.BilliardBound.cusp Y) := disjoint_left.2 fun z h1 h2 =>
    absurd (show Y < z.im from h2.2) (not_lt.2 h1.2)
  have huv : ∀ (x : ℍ) (v : H), inner ℂ (Pc (uvecE x)) v = psiE (Pc v) x := fun x v => by
    rw [hPc, Submodule.inner_starProjection_left_eq_right, uvecE_inner]
  have hdiff : ∀ f g : H, inner ℂ f ((QE - P) g) =
      ∫ z in RH.BilliardBound.cusp Y, psiE (Pc g) z * conj (psiE (Pc f) z) := by
    intro f g
    have hint := integrableOn_pairE (Pc f) (Pc g)
    set G : ℍ → ℂ := fun z => psiE (Pc g) z * conj (psiE (Pc f) z) with hG
    have e0 : ∫ z in tile, G z = (∫ z in S, G z) + ∫ z in RH.BilliardBound.cusp Y, G z := by
      rw [hsplit] at hint
      exact (congrArg (fun T : Set ℍ => ∫ z in T, G z) hsplit).trans
        (setIntegral_union hdisj (measurableSet_cusp Y) hint.left_of_union hint.right_of_union)
    have e1 : ∫ x in S, conj (inner ℂ (Pc (uvecE x)) f) * inner ℂ (Pc (uvecE x)) g = ∫ z in S, G z := by
      refine integral_congr_ae (ae_of_all _ fun x => ?_)
      simp only [huv, hG]
      ring
    rw [ContinuousLinearMap.sub_apply, inner_sub_right, QE_inner, hPi, e1]
    refine (congrArg (fun c => c - ∫ z in S, G z) e0).trans ?_
    ring
  have hmem : ∀ f : H, MemLp (fun z : ℍ => psiE f z) 2 (volume.restrict (RH.BilliardBound.cusp Y)) := fun f =>
    (RH.WaveSystem.TrackC2.memLp_psiE f).mono_measure (Measure.restrict_mono inter_subset_left le_rfl)
  have hnorm : ∀ f : H, ‖(hmem (Pc f)).toLp _‖ ≤ C.toReal / Y * ‖f‖ := by
    intro f
    have h1 := h (Pc f) (Submodule.starProjection_apply_mem _ f) Y hY1
    have h2 : (ENNReal.ofReal Y * ‖(hmem (Pc f)).toLp _‖ₑ) ^ 2 ≤ (C * ‖Pc f‖ₑ) ^ 2 := by
      rw [Lp.enorm_toLp, mul_pow, mul_pow, RH.BilliardBound.eLpNorm_sq, ← ENNReal.ofReal_pow hY.le]
      exact h1
    have h3 := ENNReal.toReal_mono (by finiteness) ((ENNReal.pow_le_pow_left_iff two_ne_zero).1 h2)
    rw [ENNReal.toReal_mul, ENNReal.toReal_mul, toReal_enorm, toReal_enorm, ENNReal.toReal_ofReal hY.le] at h3
    have h4 : ‖Pc f‖ ≤ ‖f‖ := Submodule.norm_starProjection_apply_le _ f
    rw [div_mul_eq_mul_div, le_div_iff₀ hY]
    nlinarith [ENNReal.toReal_nonneg (a := C)]
  have hbil : ∀ f g : H, ‖inner ℂ f ((QE - P) g)‖ ≤ (C.toReal / Y) ^ 2 * (‖f‖ * ‖g‖) := by
    intro f g
    have e : inner ℂ f ((QE - P) g) = inner ℂ ((hmem (Pc f)).toLp _) ((hmem (Pc g)).toLp _) := by
      rw [hdiff, L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [(hmem (Pc f)).coeFn_toLp, (hmem (Pc g)).coeFn_toLp] with z h1 h2
      rw [h1, h2]
      rfl
    rw [e]
    refine (norm_inner_le_norm _ _).trans ?_
    have hd : 0 ≤ C.toReal / Y := div_nonneg ENNReal.toReal_nonneg hY.le
    calc ‖(hmem (Pc f)).toLp _‖ * ‖(hmem (Pc g)).toLp _‖ ≤ (C.toReal / Y * ‖f‖) * (C.toReal / Y * ‖g‖) :=
          mul_le_mul (hnorm f) (hnorm g) (norm_nonneg _) (by positivity)
      _ = _ := by ring
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun g => ?_
  have h1 := hbil ((QE - P) g) g
  rw [inner_self_eq_norm_sq_to_K, ← RCLike.ofReal_pow, RCLike.norm_ofReal, abs_of_nonneg (by positivity)] at h1
  rcases (norm_nonneg ((QE - P) g)).eq_or_lt with h0 | h0
  · rw [← h0]; positivity
  · refine le_of_mul_le_mul_left ?_ h0
    nlinarith

/-- **The compressed square of the even smoothing operator is compact.** -/
theorem QE_compact : IsCompactOperator QE := by
  obtain ⟨C, hC, h⟩ := QE_near
  choose P hP hn using fun n : ℕ => h ((n : ℝ) + 1) (by have := n.cast_nonneg (α := ℝ); linarith)
  refine isCompactOperator_of_tendsto (l := atTop) (F := P) ?_ (Eventually.of_forall hP)
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have h0 : Tendsto (fun n : ℕ => (C / ((n : ℝ) + 1)) ^ 2) atTop (𝓝 0) := by
    have h1 : Tendsto (fun n : ℕ => C / ((n : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)
    simpa using h1.pow 2
  refine squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_) h0
  rw [norm_sub_rev]
  exact hn n

/-! ## 4. Removing the compression -/

/-- `QE = KopE ∘ KopE ∘ P_c`: the cusp forms are invariant, so the outer projection does nothing. -/
theorem QE_eq (f : H) : QE f = KopE (KopE (RH.WaveSystem.cusp.starProjection f)) :=
  Submodule.starProjection_eq_self_iff.2
    (KopE_mem_cusp (KopE_mem_cusp (Submodule.starProjection_apply_mem _ f)))

/-- **The square of the even smoothing operator, on the cusp forms, is compact.** -/
theorem PopC_compact : IsCompactOperator (KopC ∘L KopC) := by
  have h1 : IsCompactOperator (QE ∘L RH.WaveSystem.cusp.subtypeL) := QE_compact.comp_clm _
  have hV : ∀ x : RH.WaveSystem.cusp, (QE ∘L RH.WaveSystem.cusp.subtypeL) x ∈ RH.WaveSystem.cusp := fun x =>
    Submodule.starProjection_apply_mem _ _
  have h2 : IsCompactOperator fun x : RH.WaveSystem.cusp => (⟨QE x, hV x⟩ : RH.WaveSystem.cusp) :=
    h1.codRestrict hV (Submodule.isClosed_orthogonal _)
  have e : (fun x : RH.WaveSystem.cusp => (⟨QE x, hV x⟩ : RH.WaveSystem.cusp)) = ⇑(KopC ∘L KopC) := by
    funext x
    apply Subtype.ext
    show QE (x : H) = KopE (KopE (x : H))
    rw [QE_eq, Submodule.starProjection_eq_self_iff.2 x.2]
  rw [← e]
  exact h2

end RH.WaveSystem.TrackJ1
