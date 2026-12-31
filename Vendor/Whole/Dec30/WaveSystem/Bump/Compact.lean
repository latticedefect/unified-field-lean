import Vendor.Whole.Dec30.WaveSystem.Bump.Cusp

/-!
# Bumps, module 3: the square of the smoothing operator of any bump is compact on the cusp forms

Track J1 (`Compact.lean`, `Spectral.lean`) for `hb`, copied for any bump: below height `Y` the compressed square
`QB b = P_c ∘ KopB b ∘ KopB b ∘ P_c` is an integral of rank-one operators over a set of finite area (`compact_gram`), above `Y`
it is small by `tail_cuspB`; so it is compact, and on the cusp forms every nonzero eigenspace of `KopB b²` is finite-dimensional,
and an eigenvector with a nonzero eigenvalue exists as soon as `KopB b` is not zero on a cusp form (`exists_eigen_in`).

| tree | names | what it is |
|---|---|---|
| `TrackJ1/Compact.lean` | `local_EE`; templates `op_near_of_local`, `op_bound_of_local`, `ellE`, `uvecE`, `QE`, `QE_near`, `QE_compact`, `QE_eq`, `PopC_compact` | evaluation of a smoothed family, the compressed square |
| `TrackJ1/Spectral.lean` | templates `PopC`, `finiteDimensional_eigenspace_PopC`, `exists_cusp_eigen` | the spectral consequences |
| `WaveBasis/Joint.lean` | `exists_eigen_in` | a compact symmetric operator nonzero on a closed invariant subspace has an eigenvector there |
| `BilliardBound/` | `compact_gram`, `kernel_support`, `tile_subset_fdo`, `measurableSet_tile`, `measurableSet_cusp`, `inner_eq`, `LocInt`, `op` | Gram compactness, the support of a cut-off kernel |
| Mathlib | `ContinuousLinearMap.finite_dimensional_eigenspace`, `isCompactOperator_of_tendsto`, `IsCompactOperator.codRestrict`, `ModularGroup.isCompact_truncatedFundamentalDomain`, `InnerProductSpace.toDual` | the compact self-adjoint spectral theorem |
| modules 1, 2 | `psiB`, `psiB_add`, `psiB_smul`, `memLp_psiB`, `KopB`, `KopB_ae`, `KopB_symm`, `KopB_mem_cusp`, `KopCB`, `tail_cuspB` | the operator of a bump on the cusp forms |

## Here

* `opB_near_of_local`, `opB_bound_of_local`: evaluation of `op (PhiB b) (A f)` at a point is a bounded functional, continuous in
  the point, for any family `A` bounded in `L¹` on compact sets.
* `ellB b z`, `uvecB b z` (`⟪uvecB b z, f⟫ = psiB b f z`), `uvecB_continuous`.
* `QB b`, `QB_symm`, **`QB_near`**, **`QB_compact`**, `QB_eq`, **`PopCB_compact`**.
* `PopCB b = KopCB b ∘ KopCB b`, `PopCB_symm`, **`finiteDimensional_eigenspace_PopCB`**, **`exists_cusp_eigenB`**.
-/

set_option autoImplicit false

noncomputable section

namespace RH.WaveSystem.Bump

open MeasureTheory Set Filter Topology InnerProductSpace
open UpperHalfPlane hiding I
open RH.BilliardBound (H tile op kernel_support coe_mem_upper LocInt inner_eq compact_gram measurableSet_tile
  tile_subset_fdo measurableSet_cusp)
open scoped ENNReal ComplexConjugate

variable {b : ℝ → ℝ} [hB : Bump b]

/-! ## 1. Evaluation of a smoothed family at a point -/

section Local

variable {A : H → ℍ → ℂ}
  (hA : ∀ K : Set ℍ, IsCompact K → ∃ c : ℝ, 0 ≤ c ∧ ∀ f : H, IntegrableOn (A f) K volume ∧ ∫ w in K, ‖A f w‖ ≤ c * ‖f‖)
include hA

/-- Near a point, evaluation of `op (PhiB b) (A f)` is close to evaluation at the point, uniformly on the unit ball. -/
theorem opB_near_of_local (z₀ : ℍ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ z : ℍ in 𝓝 z₀, ∀ f : H, ‖op (PhiB b) (A f) z - op (PhiB b) (A f) z₀‖ ≤ ε * ‖f‖ := by
  have hK : IsCompact (Metric.closedBall z₀ 2) := isCompact_closedBall z₀ 2
  obtain ⟨c, hc, hcf⟩ := hA _ hK
  have hloc : ∀ f : H, LocInt (A f) := fun f K hK' => ((hA K hK').choose_spec.2 f).1
  have hcont : Continuous fun p : ℍ × ℍ => ‖PhiB b (p.1, p.2) - PhiB b (z₀, p.2)‖ := by
    have h1 : Continuous fun p : ℍ × ℍ => PhiB b (p.1, p.2) :=
      Complex.continuous_ofReal.comp (hB.cut.1.comp RH.BilliardBound.continuous_uu)
    exact (h1.sub (h1.comp (continuous_const.prodMk continuous_snd))).norm
  have hδ : 0 < ε / (c + 1) := by positivity
  have h1 : ∀ᶠ z : ℍ in 𝓝 z₀, ∀ w ∈ Metric.closedBall z₀ 2, ‖PhiB b (z, w) - PhiB b (z₀, w)‖ < ε / (c + 1) := by
    refine hK.eventually_forall_of_forall_eventually fun w _ => ?_
    refine hcont.continuousAt.eventually_lt continuousAt_const ?_
    simpa using hδ
  filter_upwards [h1, Metric.ball_mem_nhds z₀ one_pos] with z hz hzb f
  have hi := hloc f
  rw [op, op, ← integral_sub ((good_PhiB b).integrable hi (coe_mem_upper z))
    ((good_PhiB b).integrable hi (coe_mem_upper z₀))]
  have e : ∫ w : ℍ, (A f w • PhiB b (z, w) - A f w • PhiB b (z₀, w)) =
      ∫ w in Metric.closedBall z₀ 2, (A f w • PhiB b (z, w) - A f w • PhiB b (z₀, w)) := by
    refine (setIntegral_eq_integral_of_forall_compl_eq_zero fun w hw => ?_).symm
    simp only [PhiB]
    rw [kernel_support hB.cut hzb hw, kernel_support hB.cut (by rw [dist_self]; exact one_pos) hw]
    simp
  rw [e]
  calc ‖∫ w in Metric.closedBall z₀ 2, (A f w • PhiB b (z, w) - A f w • PhiB b (z₀, w))‖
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

/-- Evaluation of `op (PhiB b) (A f)` at a point is bounded by a constant times `‖f‖`. -/
theorem opB_bound_of_local (z : ℍ) : ∃ c : ℝ, ∀ f : H, ‖op (PhiB b) (A f) z‖ ≤ c * ‖f‖ := by
  have hK : IsCompact (Metric.closedBall z 2) := isCompact_closedBall z 2
  obtain ⟨c, hc, hcf⟩ := hA _ hK
  obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn ((good_PhiB b).continuous_right (coe_mem_upper z)).continuousOn
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM z (Metric.mem_closedBall_self (by norm_num)))
  refine ⟨c * M, fun f => ?_⟩
  have e : op (PhiB b) (A f) z = ∫ w in Metric.closedBall z 2, A f w • PhiB b (z, w) := by
    refine (setIntegral_eq_integral_of_forall_compl_eq_zero fun w hw => ?_).symm
    simp only [PhiB]
    rw [kernel_support hB.cut (by rw [dist_self]; exact one_pos) hw]
    simp
  rw [e]
  calc ‖∫ w in Metric.closedBall z 2, A f w • PhiB b (z, w)‖
      ≤ ∫ w in Metric.closedBall z 2, ‖A f w‖ * M := by
        refine norm_integral_le_of_norm_le ((hcf f).1.norm.mul_const _) ?_
        filter_upwards [ae_restrict_mem hK.measurableSet] with w hw
        rw [norm_smul]
        exact mul_le_mul_of_nonneg_left (hM w hw) (norm_nonneg _)
    _ = (∫ w in Metric.closedBall z 2, ‖A f w‖) * M := integral_mul_const _ _
    _ ≤ (c * ‖f‖) * M := mul_le_mul_of_nonneg_right (hcf f).2 hM0
    _ = c * M * ‖f‖ := by ring

end Local

/-! ## 2. The vector that evaluates `psiB b` -/

variable (b) in
/-- Evaluation of `psiB b` at a point, as a functional on `H`. -/
def ellB (z : ℍ) : H →L[ℂ] ℂ :=
  LinearMap.mkContinuousOfExistsBound
    { toFun := fun f => psiB b f z
      map_add' := fun f g => psiB_add (b := b) f g z
      map_smul' := fun c f => psiB_smul (b := b) c f z }
    (opB_bound_of_local (b := b) RH.WaveSystem.TrackJ1.local_EE z)

theorem ellB_apply (z : ℍ) (f : H) : ellB b z f = psiB b f z := rfl

theorem ellB_continuous : Continuous (ellB b) := by
  rw [Metric.continuous_iff']
  intro z₀ ε hε
  filter_upwards [opB_near_of_local (b := b) RH.WaveSystem.TrackJ1.local_EE z₀ (half_pos hε)] with z hz
  rw [dist_eq_norm]
  refine lt_of_le_of_lt (ContinuousLinearMap.opNorm_le_bound _ (half_pos hε).le fun f => ?_) (half_lt_self hε)
  exact hz f

variable (b) in
/-- The vector that represents evaluation of `psiB b` at `z`. -/
def uvecB (z : ℍ) : H := (toDual ℂ H).symm (ellB b z)

theorem uvecB_inner (z : ℍ) (f : H) : inner ℂ (uvecB b z) f = psiB b f z := by
  rw [uvecB, toDual_symm_apply, ellB_apply]

theorem uvecB_continuous : Continuous (uvecB b) := (toDual ℂ H).symm.continuous.comp ellB_continuous

/-! ## 3. The compressed square -/

variable (b) in
/-- **`P_c KopB² P_c`**, the square of the smoothing operator of `b` compressed to the cusp forms. -/
def QB : H →L[ℂ] H :=
  RH.WaveSystem.cusp.starProjection ∘L KopB b ∘L KopB b ∘L RH.WaveSystem.cusp.starProjection

theorem QB_apply (f : H) : QB b f =
    RH.WaveSystem.cusp.starProjection (KopB b (KopB b (RH.WaveSystem.cusp.starProjection f))) := rfl

theorem QB_inner (f g : H) : inner ℂ f (QB b g) =
    ∫ z in tile, psiB b (RH.WaveSystem.cusp.starProjection g) z *
      conj (psiB b (RH.WaveSystem.cusp.starProjection f) z) := by
  rw [QB_apply, ← Submodule.inner_starProjection_left_eq_right, ← KopB_symm, inner_eq _ _ (KopB_ae _) (KopB_ae _)]

theorem QB_symm : (QB b : H →L[ℂ] H).IsSymmetric := fun f g => by
  show inner ℂ (QB b f) g = inner ℂ f (QB b g)
  rw [QB_apply, QB_apply, Submodule.inner_starProjection_left_eq_right, KopB_symm, KopB_symm,
    Submodule.inner_starProjection_left_eq_right]

theorem integrableOn_pairB (f g : H) :
    IntegrableOn (fun z : ℍ => psiB b g z * conj (psiB b f z)) tile volume := by
  have h := (memLp_psiB (b := b) f).star.integrable_mul (memLp_psiB (b := b) g)
  refine h.congr (ae_of_all _ fun z => ?_)
  simp only [Pi.mul_apply, Pi.star_apply]
  rw [mul_comm]; rfl

/-- **Cut at height `Y ≥ 1`, the compressed square is compact up to `(C/Y)²`.** -/
theorem QB_near : ∃ C : ℝ, 0 ≤ C ∧ ∀ Y : ℝ, 1 ≤ Y → ∃ P : H →L[ℂ] H, IsCompactOperator P ∧
    ‖QB b - P‖ ≤ (C / Y) ^ 2 := by
  obtain ⟨C, hC, h⟩ := tail_cuspB (b := b)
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
  obtain ⟨M, hM⟩ := hQ.exists_bound_of_continuousOn (f := fun z => ‖uvecB b z‖ ^ 2) (by
    exact (uvecB_continuous.norm.pow 2).continuousOn)
  have hu : Continuous fun z => Pc (uvecB b z) := Pc.continuous.comp uvecB_continuous
  obtain ⟨P, hP, hPi⟩ := compact_gram hu (volume.restrict S) (M := M) (by
    filter_upwards [ae_restrict_mem hSm] with z hz
    have h1 : ‖Pc (uvecB b z)‖ ^ 2 ≤ ‖uvecB b z‖ ^ 2 :=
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
  have huv : ∀ (x : ℍ) (v : H), inner ℂ (Pc (uvecB b x)) v = psiB b (Pc v) x := fun x v => by
    rw [hPc, Submodule.inner_starProjection_left_eq_right, uvecB_inner]
  have hdiff : ∀ f g : H, inner ℂ f ((QB b - P) g) =
      ∫ z in RH.BilliardBound.cusp Y, psiB b (Pc g) z * conj (psiB b (Pc f) z) := by
    intro f g
    have hint := integrableOn_pairB (b := b) (Pc f) (Pc g)
    set G : ℍ → ℂ := fun z => psiB b (Pc g) z * conj (psiB b (Pc f) z) with hG
    have e0 : ∫ z in tile, G z = (∫ z in S, G z) + ∫ z in RH.BilliardBound.cusp Y, G z := by
      rw [hsplit] at hint
      exact (congrArg (fun T : Set ℍ => ∫ z in T, G z) hsplit).trans
        (setIntegral_union hdisj (measurableSet_cusp Y) hint.left_of_union hint.right_of_union)
    have e1 : ∫ x in S, conj (inner ℂ (Pc (uvecB b x)) f) * inner ℂ (Pc (uvecB b x)) g = ∫ z in S, G z := by
      refine integral_congr_ae (ae_of_all _ fun x => ?_)
      simp only [huv, hG]
      ring
    rw [ContinuousLinearMap.sub_apply, inner_sub_right, QB_inner, hPi, e1]
    refine (congrArg (fun c => c - ∫ z in S, G z) e0).trans ?_
    ring
  have hmem : ∀ f : H, MemLp (fun z : ℍ => psiB b f z) 2 (volume.restrict (RH.BilliardBound.cusp Y)) := fun f =>
    (memLp_psiB f).mono_measure (Measure.restrict_mono inter_subset_left le_rfl)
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
  have hbil : ∀ f g : H, ‖inner ℂ f ((QB b - P) g)‖ ≤ (C.toReal / Y) ^ 2 * (‖f‖ * ‖g‖) := by
    intro f g
    have e : inner ℂ f ((QB b - P) g) = inner ℂ ((hmem (Pc f)).toLp _) ((hmem (Pc g)).toLp _) := by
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
  have h1 := hbil ((QB b - P) g) g
  rw [inner_self_eq_norm_sq_to_K, ← RCLike.ofReal_pow, RCLike.norm_ofReal, abs_of_nonneg (by positivity)] at h1
  rcases (norm_nonneg ((QB b - P) g)).eq_or_lt with h0 | h0
  · rw [← h0]; positivity
  · refine le_of_mul_le_mul_left ?_ h0
    nlinarith

/-- **The compressed square of the smoothing operator of any bump is compact.** -/
theorem QB_compact : IsCompactOperator (QB b) := by
  obtain ⟨C, hC, h⟩ := QB_near (b := b)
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

/-- `QB b = KopB b ∘ KopB b ∘ P_c`: the cusp forms are invariant, so the outer projection does nothing. -/
theorem QB_eq (f : H) : QB b f = KopB b (KopB b (RH.WaveSystem.cusp.starProjection f)) :=
  Submodule.starProjection_eq_self_iff.2
    (KopB_mem_cusp (KopB_mem_cusp (Submodule.starProjection_apply_mem _ f)))

/-- **The square of the smoothing operator of any bump, on the cusp forms, is compact.** -/
theorem PopCB_compact : IsCompactOperator (KopCB b ∘L KopCB b) := by
  have h1 : IsCompactOperator (QB b ∘L RH.WaveSystem.cusp.subtypeL) := QB_compact.comp_clm _
  have hV : ∀ x : RH.WaveSystem.cusp, (QB b ∘L RH.WaveSystem.cusp.subtypeL) x ∈ RH.WaveSystem.cusp := fun x =>
    Submodule.starProjection_apply_mem _ _
  have h2 : IsCompactOperator fun x : RH.WaveSystem.cusp => (⟨QB b x, hV x⟩ : RH.WaveSystem.cusp) :=
    h1.codRestrict hV (Submodule.isClosed_orthogonal _)
  have e : (fun x : RH.WaveSystem.cusp => (⟨QB b x, hV x⟩ : RH.WaveSystem.cusp)) = ⇑(KopCB b ∘L KopCB b) := by
    funext x
    apply Subtype.ext
    show QB b (x : H) = KopB b (KopB b (x : H))
    rw [QB_eq, Submodule.starProjection_eq_self_iff.2 x.2]
  rw [← e]
  exact h2

/-! ## 5. The spectral consequences -/

variable (b) in
/-- `KopB b²` on the cusp forms. -/
def PopCB : RH.WaveSystem.cusp →L[ℂ] RH.WaveSystem.cusp := KopCB b ∘L KopCB b

theorem PopCB_apply (v : RH.WaveSystem.cusp) : (PopCB b v : H) = KopB b (KopB b v) := rfl

theorem PopCB_symm : (PopCB b).IsSymmetric := fun x y => by
  show inner ℂ (KopB b (KopB b (x : H))) (y : H) = inner ℂ (x : H) (KopB b (KopB b (y : H)))
  rw [KopB_symm, KopB_symm]

/-- **Finite multiplicity**: for `μ ≠ 0` the eigenspace of `KopB b²` on the cusp forms is finite-dimensional. -/
theorem finiteDimensional_eigenspace_PopCB {μ : ℂ} (hμ : μ ≠ 0) :
    FiniteDimensional ℂ (Module.End.eigenspace (PopCB b).toLinearMap μ) :=
  ContinuousLinearMap.finite_dimensional_eigenspace PopCB_compact μ hμ

/-- **An eigenvector exists** as soon as `KopB b` is not zero on some cusp form (`exists_eigen_in`, by name). -/
theorem exists_cusp_eigenB {f : H} (hf : f ∈ RH.WaveSystem.cusp) (hK : KopB b f ≠ 0) :
    ∃ (μ : ℂ) (x : H), μ ≠ 0 ∧ x ∈ RH.WaveSystem.cusp ∧ x ≠ 0 ∧ KopB b (KopB b x) = μ • x := by
  have hQf : QB b f ≠ 0 := by
    intro h
    apply hK
    rw [QB_eq, Submodule.starProjection_eq_self_iff.2 hf] at h
    have h1 : inner ℂ (KopB b f) (KopB b f) = 0 := by
      rw [KopB_symm, h, inner_zero_right]
    exact inner_self_eq_zero.1 h1
  have hN : IsClosed ((RH.WaveSystem.cusp : Submodule ℂ H) : Set H) := Submodule.isClosed_orthogonal _
  have hPN : ∀ v ∈ RH.WaveSystem.cusp, QB b v ∈ RH.WaveSystem.cusp := fun v _ => by
    rw [QB_apply]; exact Submodule.starProjection_apply_mem _ _
  obtain ⟨μ, x, hμ, hx, hx0, he⟩ :=
    RH.GravityLaw.WaveBasis.exists_eigen_in (P := QB b) (N := RH.WaveSystem.cusp) QB_compact QB_symm hN hPN hf hQf
  refine ⟨μ, x, hμ, hx, hx0, ?_⟩
  rwa [QB_eq, Submodule.starProjection_eq_self_iff.2 hx] at he

end RH.WaveSystem.Bump
