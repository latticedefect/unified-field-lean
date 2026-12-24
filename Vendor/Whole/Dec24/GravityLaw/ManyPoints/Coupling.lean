import Vendor.Whole.Dec24.GravityLaw.ManyPoints.Geometry

/-!
# The lattice coupling of neighbouring points

The points of space sit on a circle, `i` next to `finRotate N i` (`i + 1` modulo `N`). `gap i z = d(z_i, z_{i+1})` is the
hyperbolic distance of the values at neighbouring points and `coupling z = ∑_i d(z_i, z_{i+1})²`, the discretisation of
`|∂_θ z|²`.

* `coupling_core`, `coupling_bound`: `∫ d(z_i, z_{i+1})² |u|² ≤ (‖∇_i u‖² + ‖∇_{i+1} u‖²)/(2π²)` on the form domain: the
  distance grows at the cusp, and the height there is controlled by the energy.
* `couple i`: multiplication by `d(z_i, z_{i+1})`, bounded from the form domain to the state space.
* `coupOp N`: the operator of the form `∫ coupling |u|²` on the form domain; `inner_coupOp`.
* `coupOp_le`: `∫ coupling |u|² ≤ (1/π²) ∑_i ‖∇_i u‖²`, with the same constant for every number of points.

On the proof path: the coupling is a relatively bounded perturbation of the energy form of `N` points, uniformly in `N`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace RH.GravityLaw.ManyPoints

open MeasureTheory Set UpperHalfPlane Filter RH.BilliardBound

open scoped Topology ENNReal ComplexConjugate Real InnerProductSpace

variable {N : ℕ}

/-- The hyperbolic distance of the values at the point `i` and at the next point of the circle. -/
def gap (i : Fin N) (z : Fin N → ℍ) : ℝ := dist (z i) (z (finRotate N i))

/-- **The lattice coupling** `∑_i d(z_i, z_{i+1})²`, indices modulo `N`. -/
def coupling (z : Fin N → ℍ) : ℝ := ∑ i, gap i z ^ 2

theorem continuous_gap (i : Fin N) : Continuous (gap i : (Fin N → ℍ) → ℝ) :=
  (continuous_apply i).dist (continuous_apply _)

theorem gap_nonneg (i : Fin N) (z : Fin N → ℍ) : 0 ≤ gap i z := dist_nonneg

theorem enorm_sq_Lp (f : HN N) : ‖f‖ₑ ^ 2 = ∫⁻ z, ‖f z‖ₑ ^ 2 ∂muN N := by rw [Lp.enorm_def, eLpNorm_sq]

theorem enorm_sq_cv (c : Comp N) (F : Core N) : ‖cv c F‖ₑ ^ 2 = ∫⁻ z, ‖comp F.1 c z‖ₑ ^ 2 ∂muN N := by
  rw [enorm_sq_Lp]
  refine lintegral_congr_ae ?_
  filter_upwards [cv_ae c F] with z h
  rw [h]

/-- The bound of the coupling of two neighbours by the energy, on the core. -/
theorem coupling_core (F : Core N) (i : Fin N) :
    ∫⁻ z, (‖gap i z‖ₑ * ‖F.1 (cz z)‖ₑ) ^ 2 ∂muN N ≤ ENNReal.ofReal (1 / (2 * π ^ 2)) *
      (‖cv (some (i, true)) F‖ₑ ^ 2 + ‖cv (some (finRotate N i, true)) F‖ₑ ^ 2) := by
  have hc : IsCore F.1 := F.2
  have hm : ∀ k : Fin N, Measurable fun z : Fin N → ℍ => (ENNReal.ofReal (z k).im * ‖F.1 (cz z)‖ₑ) ^ 2 := fun k =>
    ((ENNReal.measurable_ofReal.comp (continuous_im.measurable.comp (measurable_pi_apply k))).mul
      (continuous_F hc.c1).measurable.enorm).pow_const 2
  have h1 : ∫⁻ z, (‖gap i z‖ₑ * ‖F.1 (cz z)‖ₑ) ^ 2 ∂muN N ≤
      ∫⁻ z, (2 * (ENNReal.ofReal (z i).im * ‖F.1 (cz z)‖ₑ) ^ 2 +
        2 * (ENNReal.ofReal (z (finRotate N i)).im * ‖F.1 (cz z)‖ₑ) ^ 2) ∂muN N := by
    refine lintegral_mono_ae ?_
    filter_upwards [ae_mem_tile N] with z hz
    have h2 := dist_sq_le (hz i) (hz (finRotate N i))
    have e : ‖gap i z‖ₑ ^ 2 ≤ 2 * ENNReal.ofReal (z i).im ^ 2 + 2 * ENNReal.ofReal (z (finRotate N i)).im ^ 2 := by
      rw [← ofReal_norm, Real.norm_of_nonneg (gap_nonneg i z), ← ENNReal.ofReal_pow (gap_nonneg i z),
        ← ENNReal.ofReal_pow (z i).im_pos.le, ← ENNReal.ofReal_pow (z (finRotate N i)).im_pos.le,
        show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by simp, ← ENNReal.ofReal_mul (by norm_num),
        ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_add (by positivity) (by positivity)]
      exact ENNReal.ofReal_le_ofReal h2
    rw [mul_pow, mul_pow, mul_pow]
    calc _ ≤ (2 * ENNReal.ofReal (z i).im ^ 2 + 2 * ENNReal.ofReal (z (finRotate N i)).im ^ 2) *
          ‖F.1 (cz z)‖ₑ ^ 2 := by gcongr
      _ = _ := by ring
  refine h1.trans ?_
  rw [lintegral_add_left ((hm i).const_mul 2), lintegral_const_mul _ (hm i), lintegral_const_mul _ (hm _), ← mul_add]
  have h3 : ∀ k, ∫⁻ z, (ENNReal.ofReal (z k).im * ‖F.1 (cz z)‖ₑ) ^ 2 ∂muN N ≤
      ENNReal.ofReal (1 / (4 * π ^ 2)) * ‖cv (some (k, true)) F‖ₑ ^ 2 := fun k => by
    have h4 := mass_core hc k
    have h5 : ‖cv (some (k, true)) F‖ₑ ^ 2 = ∫⁻ z, ‖Dx k F.1 z‖ₑ ^ 2 ∂muN N := enorm_sq_cv _ F
    rw [← h5] at h4
    have h6 : ENNReal.ofReal (1 / (4 * π ^ 2)) * ENNReal.ofReal (4 * π ^ 2) = 1 := by
      rw [← ENNReal.ofReal_mul (by positivity), one_div_mul_cancel (by positivity), ENNReal.ofReal_one]
    calc _ = ENNReal.ofReal (1 / (4 * π ^ 2)) *
          (ENNReal.ofReal (4 * π ^ 2) * ∫⁻ z, (ENNReal.ofReal (z k).im * ‖F.1 (cz z)‖ₑ) ^ 2 ∂muN N) := by
            rw [← mul_assoc, h6, one_mul]
      _ ≤ _ := by gcongr
  have h7 : ENNReal.ofReal (1 / (2 * π ^ 2)) = 2 * ENNReal.ofReal (1 / (4 * π ^ 2)) := by
    rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by simp, ← ENNReal.ofReal_mul (by norm_num)]
    congr 1
    field_simp
    norm_num
  rw [h7, mul_assoc, mul_add (ENNReal.ofReal _)]
  exact mul_le_mul' le_rfl (add_le_add (h3 i) (h3 _))

/-- **The coupling of two neighbours is bounded by the energy**, on the form domain. -/
theorem coupling_bound (u : QN N) (i : Fin N) :
    ∫⁻ z, (‖gap i z‖ₑ * ‖embN N u z‖ₑ) ^ 2 ∂muN N ≤ ENNReal.ofReal (1 / (2 * π ^ 2)) *
      (‖(u : GS N) (some (i, true))‖ₑ ^ 2 + ‖(u : GS N) (some (finRotate N i, true))‖ₑ ^ 2) := by
  obtain ⟨v, hv, hlim⟩ := mem_closure_iff_seq_limit.1 (dense_toQ (N := N) u)
  choose F hF using hv
  have hcomp : ∀ c : Comp N, Tendsto (fun n => cv c (F n)) atTop (𝓝 ((u : GS N) c)) := fun c => by
    have h1 : Continuous fun w : QN N => (w : GS N) c :=
      (PiLp.proj 2 (fun _ : Comp N => HN N) c : GS N →L[ℂ] HN N).continuous.comp continuous_subtype_val
    refine ((h1.tendsto u).comp hlim).congr fun n => ?_
    show ((v n : QN N) : GS N) c = _
    rw [← hF n, toQ_apply]
  have hmeas : TendstoInMeasure (muN N) (fun n => (cv none (F n) : (Fin N → ℍ) → ℂ)) atTop (embN N u) :=
    tendstoInMeasure_of_tendsto_Lp (hcomp none)
  obtain ⟨φ, hφ, hae⟩ := hmeas.exists_seq_tendsto_ae
  have hgm : Measurable fun z : Fin N → ℍ => ‖gap i z‖ₑ := (continuous_gap i).measurable.enorm
  have hae2 : ∀ᵐ z ∂muN N, ∀ n, (cv none (F (φ n)) : (Fin N → ℍ) → ℂ) z = (F (φ n)).1 (cz z) :=
    ae_all_iff.2 fun n => cv_ae none (F (φ n))
  have step1 : ∫⁻ z, (‖gap i z‖ₑ * ‖embN N u z‖ₑ) ^ 2 ∂muN N =
      ∫⁻ z, liminf (fun n => (‖gap i z‖ₑ * ‖(F (φ n)).1 (cz z)‖ₑ) ^ 2) atTop ∂muN N := by
    refine lintegral_congr_ae ?_
    filter_upwards [hae, hae2] with z h1 h2
    refine (Tendsto.liminf_eq ?_).symm
    have h3 : Tendsto (fun n => ‖(F (φ n)).1 (cz z)‖ₑ) atTop (𝓝 ‖embN N u z‖ₑ) := by
      simp only [← h2]; exact h1.enorm
    exact ((ENNReal.continuous_pow 2).tendsto _).comp (ENNReal.Tendsto.const_mul h3 (Or.inr enorm_ne_top))
  rw [step1]
  refine (lintegral_liminf_le fun n =>
    (hgm.mul (continuous_F (IsCore.c1 (F (φ n)).2)).measurable.enorm).pow_const 2).trans ?_
  have hR : Tendsto (fun n => ENNReal.ofReal (1 / (2 * π ^ 2)) *
      (‖cv (some (i, true)) (F (φ n))‖ₑ ^ 2 + ‖cv (some (finRotate N i, true)) (F (φ n))‖ₑ ^ 2)) atTop
      (𝓝 (ENNReal.ofReal (1 / (2 * π ^ 2)) *
        (‖(u : GS N) (some (i, true))‖ₑ ^ 2 + ‖(u : GS N) (some (finRotate N i, true))‖ₑ ^ 2))) := by
    have k : ∀ c, Tendsto (fun n => ‖cv c (F (φ n))‖ₑ ^ 2) atTop (𝓝 (‖(u : GS N) c‖ₑ ^ 2)) := fun c =>
      ((ENNReal.continuous_pow 2).tendsto _).comp (((hcomp c).comp hφ.tendsto_atTop).enorm)
    exact ENNReal.Tendsto.const_mul ((k _).add (k _)) (Or.inr ENNReal.ofReal_ne_top)
  rw [← hR.liminf_eq]
  exact liminf_le_liminf (Eventually.of_forall fun n => coupling_core (F (φ n)) i)

/-! ## The coupling as an operator on the form domain -/

theorem memLp_couple (u : QN N) (i : Fin N) :
    MemLp (fun z => ((gap i z : ℝ) : ℂ) * embN N u z) 2 (muN N) := by
  have hm : AEStronglyMeasurable (fun z => ((gap i z : ℝ) : ℂ) * embN N u z) (muN N) :=
    (Complex.continuous_ofReal.comp (continuous_gap i)).aestronglyMeasurable.mul (Lp.aestronglyMeasurable _)
  refine ⟨hm, lt_top_iff_ne_top.2 fun htop => ?_⟩
  have e := eLpNorm_sq (fun z => ((gap i z : ℝ) : ℂ) * embN N u z) (muN N)
  rw [htop, ENNReal.top_pow two_ne_zero] at e
  have h := coupling_bound u i
  have e2 : ∫⁻ z, ‖((gap i z : ℝ) : ℂ) * embN N u z‖ₑ ^ 2 ∂muN N =
      ∫⁻ z, (‖gap i z‖ₑ * ‖embN N u z‖ₑ) ^ 2 ∂muN N := by
    refine lintegral_congr fun z => ?_
    rw [enorm_mul]
    congr 2
    rw [← ofReal_norm, ← ofReal_norm, Complex.norm_real]
  rw [← e2, ← e] at h
  refine absurd (top_le_iff.1 h) (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.add_ne_top.2 ⟨?_, ?_⟩)) <;>
    exact ENNReal.pow_ne_top enorm_ne_top

/-- `u ↦ d(z_i, z_{i+1}) u` on the form domain. -/
def coupleL (i : Fin N) : QN N →ₗ[ℂ] HN N where
  toFun u := (memLp_couple u i).toLp _
  map_add' u v := by
    rw [← MemLp.toLp_add]
    refine MemLp.toLp_congr _ _ ?_
    rw [map_add]
    filter_upwards [Lp.coeFn_add (embN N u) (embN N v)] with z h
    rw [h]
    simp only [Pi.add_apply]
    ring
  map_smul' c u := by
    rw [RingHom.id_apply, ← MemLp.toLp_const_smul]
    refine MemLp.toLp_congr _ _ ?_
    rw [map_smul]
    filter_upwards [Lp.coeFn_smul c (embN N u)] with z h
    rw [h]
    simp only [Pi.smul_apply, smul_eq_mul]
    ring

theorem coupleL_ae (u : QN N) (i : Fin N) :
    (coupleL i u : (Fin N → ℍ) → ℂ) =ᵐ[muN N] fun z => ((gap i z : ℝ) : ℂ) * embN N u z :=
  (memLp_couple u i).coeFn_toLp

theorem norm_coupleL_sq (u : QN N) (i : Fin N) : ‖coupleL i u‖ ^ 2 ≤ 1 / (2 * π ^ 2) *
    (‖(u : GS N) (some (i, true))‖ ^ 2 + ‖(u : GS N) (some (finRotate N i, true))‖ ^ 2) := by
  have h := coupling_bound u i
  have e2 : ‖coupleL i u‖ₑ ^ 2 = ∫⁻ z, (‖gap i z‖ₑ * ‖embN N u z‖ₑ) ^ 2 ∂muN N := by
    rw [enorm_sq_Lp]
    refine lintegral_congr_ae ?_
    filter_upwards [coupleL_ae u i] with z hz
    rw [hz, enorm_mul]
    congr 2
    rw [← ofReal_norm, ← ofReal_norm, Complex.norm_real]
  rw [← e2] at h
  simp only [← ofReal_norm] at h
  rw [← ENNReal.ofReal_pow (norm_nonneg _), ← ENNReal.ofReal_pow (norm_nonneg _),
    ← ENNReal.ofReal_pow (norm_nonneg _), ← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_mul (by positivity)] at h
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 h

theorem sum_dx_le (u : QN N) : ∑ i, ‖(u : GS N) (some (i, true))‖ ^ 2 ≤ ‖u‖ ^ 2 - ‖embN N u‖ ^ 2 := by
  rw [norm_QN', add_sub_cancel_left]
  exact Finset.sum_le_sum fun i _ => le_add_of_nonneg_right (by positivity)

/-- `u ↦ d(z_i, z_{i+1}) u` as a bounded operator from the form domain to the state space. -/
def couple (i : Fin N) : QN N →L[ℂ] HN N := (coupleL i).mkContinuous 1 fun u => by
  rw [one_mul]
  refine le_of_sq_le_sq ?_ (norm_nonneg _)
  have h1 := norm_coupleL_sq u i
  have h2 := sum_dx_le u
  have h3 : ∀ k, ‖(u : GS N) (some (k, true))‖ ^ 2 ≤ ‖u‖ ^ 2 := fun k => by
    have := Finset.single_le_sum (f := fun i => ‖(u : GS N) (some (i, true))‖ ^ 2) (fun _ _ => by positivity)
      (Finset.mem_univ k)
    simp only at this
    nlinarith [sq_nonneg ‖embN N u‖]
  have h4 : 1 / (2 * π ^ 2) ≤ 1 / 2 := by
    rw [div_le_div_iff_of_pos_left one_pos (by positivity) two_pos]
    nlinarith [Real.pi_gt_three]
  have h5 := h3 i
  have h6 := h3 (finRotate N i)
  have h7 : 0 ≤ ‖(u : GS N) (some (i, true))‖ ^ 2 + ‖(u : GS N) (some (finRotate N i, true))‖ ^ 2 := by positivity
  nlinarith [mul_le_mul_of_nonneg_right h4 h7]

theorem couple_ae (u : QN N) (i : Fin N) :
    (couple i u : (Fin N → ℍ) → ℂ) =ᵐ[muN N] fun z => ((gap i z : ℝ) : ℂ) * embN N u z := coupleL_ae u i

/-- The operator of the form `∫ (∑_i d(z_i, z_{i+1})²) |u|²` on the form domain. -/
def coupOp (N : ℕ) : QN N →L[ℂ] QN N := ∑ i, ContinuousLinearMap.adjoint (couple i) ∘L couple i

theorem coupOp_isPositive (N : ℕ) : (coupOp N).IsPositive :=
  ContinuousLinearMap.isPositive_sum _ fun i _ => ContinuousLinearMap.isPositive_adjoint_comp_self (couple i)

theorem inner_coupOp_sum (u v : QN N) : ⟪u, coupOp N v⟫_ℂ = ∑ i, ⟪couple i u, couple i v⟫_ℂ := by
  rw [coupOp, sum_apply, inner_sum]
  exact Finset.sum_congr rfl fun i _ => by
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_right]

/-- **The form of the coupling**: `⟪u, coupOp v⟫ = ∫ (∑_i d(z_i, z_{i+1})²) ū v`. -/
theorem inner_coupOp (u v : QN N) :
    ⟪u, coupOp N v⟫_ℂ = ∫ z, ((coupling z : ℝ) : ℂ) * (conj (embN N u z) * embN N v z) ∂muN N := by
  have h1 : ∀ i, ⟪couple i u, couple i v⟫_ℂ =
      ∫ z, ((gap i z ^ 2 : ℝ) : ℂ) * (conj (embN N u z) * embN N v z) ∂muN N := fun i => by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [couple_ae u i, couple_ae v i] with z a b
    rw [a, b, RCLike.inner_apply, map_mul, Complex.conj_ofReal]
    push_cast
    ring
  have h2 : ∀ i, Integrable (fun z => ((gap i z ^ 2 : ℝ) : ℂ) * (conj (embN N u z) * embN N v z)) (muN N) := fun i => by
    refine ((memLp_couple u i).star.integrable_mul (memLp_couple v i)).congr (ae_of_all _ fun z => ?_)
    show conj (((gap i z : ℝ) : ℂ) * embN N u z) * (((gap i z : ℝ) : ℂ) * embN N v z) = _
    rw [map_mul, Complex.conj_ofReal]
    push_cast
    ring
  rw [inner_coupOp_sum]
  simp only [h1]
  rw [← integral_finsetSum _ fun i _ => h2 i]
  refine integral_congr_ae (ae_of_all _ fun z => ?_)
  simp only [coupling]
  rw [← Finset.sum_mul]
  push_cast
  rfl

/-- **The coupling is bounded by the energy, uniformly in the number of points**:
`∫ (∑_i d(z_i, z_{i+1})²) |u|² ≤ (1/π²) ∑_i ‖∇_i u‖²`. -/
theorem coupOp_le (u : QN N) : (⟪u, coupOp N u⟫_ℂ).re ≤ 1 / π ^ 2 * (‖u‖ ^ 2 - ‖embN N u‖ ^ 2) := by
  have h1 : (⟪u, coupOp N u⟫_ℂ).re = ∑ i, ‖couple i u‖ ^ 2 := by
    rw [inner_coupOp_sum, Complex.re_sum]
    exact Finset.sum_congr rfl fun i _ => inner_self_eq_norm_sq (𝕜 := ℂ) _
  rw [h1]
  have h2 : ∑ i, ‖couple i u‖ ^ 2 ≤ ∑ i, 1 / (2 * π ^ 2) *
      (‖(u : GS N) (some (i, true))‖ ^ 2 + ‖(u : GS N) (some (finRotate N i, true))‖ ^ 2) :=
    Finset.sum_le_sum fun i _ => norm_coupleL_sq u i
  refine h2.trans ?_
  rw [← Finset.mul_sum, Finset.sum_add_distrib,
    Equiv.sum_comp (finRotate N) (fun i => ‖(u : GS N) (some (i, true))‖ ^ 2)]
  have h3 := sum_dx_le u
  calc _ = 1 / π ^ 2 * ∑ i, ‖(u : GS N) (some (i, true))‖ ^ 2 := by field_simp; ring
    _ ≤ _ := by gcongr

end RH.GravityLaw.ManyPoints
