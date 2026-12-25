import Vendor.Whole.Dec24.OpenaiLawBridge.Group
import Vendor.Whole.Dec18.SethWilsonNotes.Seth.YMCentre.Toy2D.WeylClass
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral

/-!
# One link of `SU(2)` near the identity

* `sz g`: the submission's normalized chord `YM.Gauge.chord` of `g ∈ SU(2)`, through `suEquiv`. `sz g ² = 2 plaq g`.
* `sz_comm_le`: a commutator is quadratically small, `sz [g, h] ≤ 3 sz g sz h`.
* `linkInt_le`: `∫ exp(-plaq/ε²) ≤ 2π √(π³) ε³`.
* `ball_le`, `ball_ge`: the Haar measure of `sz ≤ r` lies between `r³/(6π³)` (for `r ≤ 1`) and `4π √(π³) r³`.

Used by name: `YM.Gauge.chord_price`, `chord_triangle`, `chord_inv`, `chord_conj`, `mul_frob_eq`, `frob_mul_eq`
(`Ports/OpenaiYm`), `suEquiv`, `price_suEquiv_eq_plaq`, `weyl_class_native`.
-/

set_option autoImplicit false

namespace RH.FixedBox

open MeasureTheory StatementsV3 Filter RH.TransferOperator RH.OpenaiLawBridge YangMills.SpecialUnitary
open YMCentre.Compactified (halfReTr)
open scoped Matrix.Norms.Frobenius

/-- The normalized chord of an element of `SU(2)`. -/
noncomputable def sz (g : SUN 2) : ℝ := (suGauge 1).chord (suEquiv 1 g)

theorem sz_sq (g : SUN 2) : sz g ^ 2 = 2 * plaq 2 g := (suGauge 1).chord_price _

theorem sz_nonneg (g : SUN 2) : 0 ≤ sz g := (suGauge 1).chord_nonneg _

theorem sz_one : sz 1 = 0 := by unfold sz; rw [map_one, YM.Gauge.chord_one]

theorem sz_mul_le (g h : SUN 2) : sz (g * h) ≤ sz g + sz h := by
  unfold sz; rw [map_mul]; exact (suGauge 1).chord_triangle _ _

theorem sz_inv (g : SUN 2) : sz g⁻¹ = sz g := by unfold sz; rw [map_inv, YM.Gauge.chord_inv]

theorem sz_conj (g h : SUN 2) : sz (g * h * g⁻¹) = sz h := by
  unfold sz; rw [map_mul, map_mul, map_inv, YM.Gauge.chord_conj]

theorem continuous_sz : Continuous sz := (suGauge 1).continuous_chord.comp (suEquiv 1).continuous

/-- A factor in the middle costs its size. -/
theorem sz_mid_le (x u y : SUN 2) : sz (x * u * y) ≤ sz (x * y) + sz u := by
  have e : x * u * y = (x * u * x⁻¹) * (x * y) := by group
  rw [e]
  exact (sz_mul_le _ _).trans (by rw [sz_conj, add_comm])

/-- **A commutator is quadratically small.** -/
theorem comm_le (G : YM.Gauge) (u v : G.El) :
    G.chord (u * v * u⁻¹ * v⁻¹) ≤ 2 * Real.sqrt G.repDim * (G.chord u * G.chord v) := by
  have hd : 0 < Real.sqrt G.repDim := Real.sqrt_pos.2 (by exact_mod_cast G.dimPos)
  have e1 : G.mat (u * v * u⁻¹ * v⁻¹) - 1 =
      ((G.mat u - 1) * (G.mat v - 1) - (G.mat v - 1) * (G.mat u - 1)) * G.mat (v * u)⁻¹ := by
    have h1 : (G.mat u - 1) * (G.mat v - 1) - (G.mat v - 1) * (G.mat u - 1) = G.mat u * G.mat v - G.mat v * G.mat u := by
      noncomm_ring
    have h2 : G.mat v * G.mat u * G.mat (v * u)⁻¹ = 1 := by
      rw [← G.mat_mul, ← G.mat_mul, mul_inv_cancel, G.mat_one]
    rw [h1, sub_mul, h2, ← G.mat_mul, ← G.mat_mul]
    congr 2
    group
  have e2 : ‖G.mat (u * v * u⁻¹ * v⁻¹) - 1‖ ≤ 2 * (‖G.mat u - 1‖ * ‖G.mat v - 1‖) := by
    rw [e1, YM.Gauge.frob_mul_eq _ _ (G.mat_mul_star _)]
    have h1 := norm_sub_le ((G.mat u - 1) * (G.mat v - 1)) ((G.mat v - 1) * (G.mat u - 1))
    have h2 := norm_mul_le (G.mat u - 1) (G.mat v - 1)
    have h3 := norm_mul_le (G.mat v - 1) (G.mat u - 1)
    linarith [mul_comm ‖G.mat u - 1‖ ‖G.mat v - 1‖]
  unfold YM.Gauge.chord
  rw [div_le_iff₀ hd]
  refine e2.trans (le_of_eq ?_)
  field_simp

theorem sz_comm_le (g h : SUN 2) : sz (g * h * g⁻¹ * h⁻¹) ≤ 3 * (sz g * sz h) := by
  have h1 := comm_le (suGauge 1) (suEquiv 1 g) (suEquiv 1 h)
  have e : sz (g * h * g⁻¹ * h⁻¹) = (suGauge 1).chord (suEquiv 1 g * suEquiv 1 h * (suEquiv 1 g)⁻¹ * (suEquiv 1 h)⁻¹) := by
    unfold sz; rw [map_mul, map_mul, map_mul, map_inv, map_inv]
  rw [e]
  refine h1.trans (mul_le_mul_of_nonneg_right ?_ (mul_nonneg (sz_nonneg g) (sz_nonneg h)))
  have h2 : Real.sqrt ((suGauge 1).repDim : ℝ) ≤ 3 / 2 := by
    have : ((suGauge 1).repDim : ℝ) = 2 := by
      show (((1 : ℕ) + 1 : ℕ) : ℝ) = 2
      norm_num
    rw [this, Real.sqrt_le_left (by norm_num)]
    norm_num
  linarith

/-! ## The integral of the weight of one plaquette -/

theorem plaq_two (g : SUN 2) : plaq 2 g = 1 - halfReTr g := by
  unfold plaq halfReTr; norm_num

theorem one_sub_cos_ge {θ : ℝ} (h0 : 0 ≤ θ) (h1 : θ ≤ Real.pi) : 2 / Real.pi ^ 2 * θ ^ 2 ≤ 1 - Real.cos θ := by
  linarith [Real.cos_le_one_sub_mul_cos_sq (x := θ) (by rw [abs_of_nonneg h0]; exact h1)]

theorem linkInt_le {ε : ℝ} (hε : 0 < ε) :
    ∫ g, Real.exp (-(1 / ε ^ 2 * plaq 2 g)) ∂sunHaar 2 ≤ 2 * Real.pi * Real.sqrt (Real.pi ^ 3) * ε ^ 3 := by
  have hpi := Real.pi_pos
  set s : ℝ := 2 / (Real.pi ^ 2 * ε ^ 2) with hs
  have hs0 : 0 < s := by positivity
  have h1 : ∫ g, Real.exp (-(1 / ε ^ 2 * plaq 2 g)) ∂sunHaar 2 =
      2 / Real.pi * ∫ θ in (0 : ℝ)..Real.pi, Real.exp (-(1 / ε ^ 2 * (1 - Real.cos θ))) * Real.sin θ ^ 2 := by
    simp only [plaq_two]
    exact YMCentre.Toy2D.weyl_class_native (fun x => Real.exp (-(1 / ε ^ 2 * (1 - x)))) (by fun_prop)
  have hG : Integrable fun θ : ℝ => Real.exp (-(s / 2) * θ ^ 2) := integrable_exp_neg_mul_sq (by positivity)
  have h2 : ∫ θ in (0 : ℝ)..Real.pi, Real.exp (-(1 / ε ^ 2 * (1 - Real.cos θ))) * Real.sin θ ^ 2 ≤
      ∫ θ in (0 : ℝ)..Real.pi, 2 / s * Real.exp (-(s / 2) * θ ^ 2) := by
    refine intervalIntegral.integral_mono_on hpi.le (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _) fun θ hθ => ?_
    have e1 : Real.exp (-(1 / ε ^ 2 * (1 - Real.cos θ))) ≤ Real.exp (-(s * θ ^ 2)) := by
      refine Real.exp_le_exp.2 (neg_le_neg ?_)
      calc s * θ ^ 2 = 1 / ε ^ 2 * (2 / Real.pi ^ 2 * θ ^ 2) := by rw [hs]; field_simp
        _ ≤ _ := mul_le_mul_of_nonneg_left (one_sub_cos_ge hθ.1 hθ.2) (by positivity)
    have e2 : Real.sin θ ^ 2 ≤ θ ^ 2 := by
      rw [← sq_abs (Real.sin θ), ← sq_abs θ]
      exact pow_le_pow_left₀ (abs_nonneg _) Real.abs_sin_le_abs 2
    have e3 : θ ^ 2 ≤ 2 / s * Real.exp (s / 2 * θ ^ 2) := by
      have := Real.add_one_le_exp (s / 2 * θ ^ 2)
      calc θ ^ 2 = 2 / s * (s / 2 * θ ^ 2) := by field_simp
        _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    calc _ ≤ Real.exp (-(s * θ ^ 2)) * (2 / s * Real.exp (s / 2 * θ ^ 2)) :=
          mul_le_mul e1 (e2.trans e3) (sq_nonneg _) (Real.exp_pos _).le
      _ = 2 / s * (Real.exp (-(s * θ ^ 2)) * Real.exp (s / 2 * θ ^ 2)) := by ring
      _ = _ := by rw [← Real.exp_add]; congr 2; ring
  have h3 : ∫ θ in (0 : ℝ)..Real.pi, 2 / s * Real.exp (-(s / 2) * θ ^ 2) ≤ 2 / s * Real.sqrt (Real.pi / (s / 2)) := by
    rw [intervalIntegral.integral_const_mul, ← integral_gaussian, intervalIntegral.integral_of_le hpi.le]
    exact mul_le_mul_of_nonneg_left
      (setIntegral_le_integral hG (Eventually.of_forall fun _ => (Real.exp_pos _).le)) (by positivity)
  have h4 : Real.sqrt (Real.pi / (s / 2)) = Real.sqrt (Real.pi ^ 3) * ε := by
    have : Real.pi / (s / 2) = Real.pi ^ 3 * ε ^ 2 := by rw [hs]; field_simp
    rw [this, Real.sqrt_mul (by positivity), Real.sqrt_sq hε.le]
  rw [h1]
  calc _ ≤ 2 / Real.pi * (2 / s * (Real.sqrt (Real.pi ^ 3) * ε)) :=
        mul_le_mul_of_nonneg_left (by rw [← h4]; exact h2.trans h3) (by positivity)
    _ = _ := by rw [hs]; field_simp

/-! ## The measure of a ball -/

/-- The ball `sz ≤ r`. -/
def ball (r : ℝ) : Set (SUN 2) := {g | sz g ≤ r}

theorem isClosed_ball (r : ℝ) : IsClosed (ball r) := isClosed_le continuous_sz continuous_const

theorem integrable_link {f : SUN 2 → ℝ} (hf : Continuous f) : Integrable f (sunHaar 2) :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

theorem ball_le {r : ℝ} (hr : 0 < r) :
    (sunHaar 2).real (ball r) ≤ 4 * Real.pi * Real.sqrt (Real.pi ^ 3) * r ^ 3 := by
  have h1 : (sunHaar 2).real (ball r) ≤ ∫ g, 2 * Real.exp (-(1 / r ^ 2 * plaq 2 g)) ∂sunHaar 2 := by
    rw [← integral_indicator_one (isClosed_ball r).measurableSet]
    refine integral_mono ((integrable_const (1 : ℝ)).indicator (isClosed_ball r).measurableSet)
      (integrable_link (continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul (continuous_plaq 2)).neg)))
      fun g => ?_
    by_cases hg : g ∈ ball r
    · rw [Set.indicator_of_mem hg]
      have h2 : sz g ^ 2 ≤ r ^ 2 := pow_le_pow_left₀ (sz_nonneg g) hg 2
      rw [sz_sq] at h2
      have h3 : 1 / r ^ 2 * plaq 2 g ≤ 1 / 2 := by
        rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]; linarith
      have h4 := Real.add_one_le_exp (-(1 / r ^ 2 * plaq 2 g))
      simp only [Pi.one_apply]
      linarith
    · rw [Set.indicator_of_notMem hg]
      positivity
  rw [integral_const_mul] at h1
  linarith [linkInt_le hr]

theorem ball_ge {r : ℝ} (hr : 0 < r) (hr1 : r ≤ 1) : 1 / (6 * Real.pi ^ 3) * r ^ 3 ≤ (sunHaar 2).real (ball r) := by
  have hpi := Real.pi_pos
  have hpi3 := Real.pi_gt_three
  set f : ℝ → ℝ := fun x => max 0 (1 - 4 / r ^ 2 * (1 - x)) with hf
  have hfc : Continuous f := by fun_prop
  have h1 : ∫ g, f (halfReTr g) ∂sunHaar 2 ≤ (sunHaar 2).real (ball r) := by
    rw [← integral_indicator_one (isClosed_ball r).measurableSet]
    have hc : Continuous halfReTr := by
      have : halfReTr = fun g => 1 - plaq 2 g := by funext g; rw [plaq_two]; ring
      rw [this]; exact continuous_const.sub (continuous_plaq 2)
    refine integral_mono (integrable_link (hfc.comp hc))
      ((integrable_const (1 : ℝ)).indicator (isClosed_ball r).measurableSet) fun g => ?_
    have h0 := plaq_nonneg 2 g
    have e : 1 - halfReTr g = plaq 2 g := (plaq_two g).symm
    show max 0 (1 - 4 / r ^ 2 * (1 - halfReTr g)) ≤ _
    rw [e]
    by_cases hg : g ∈ ball r
    · rw [Set.indicator_of_mem hg]
      exact max_le zero_le_one (by have : 0 ≤ 4 / r ^ 2 * plaq 2 g := by positivity
                                   simp only [Pi.one_apply]; linarith)
    · rw [Set.indicator_of_notMem hg]
      refine max_le le_rfl ?_
      have h2 : r ^ 2 < sz g ^ 2 := pow_lt_pow_left₀ (not_le.1 hg) hr.le two_ne_zero
      rw [sz_sq] at h2
      have : 1 ≤ 4 / r ^ 2 * plaq 2 g := by
        rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]; linarith
      linarith
  rw [YMCentre.Toy2D.weyl_class_native f hfc] at h1
  refine le_trans ?_ h1
  have hsub : r / 2 ≤ Real.pi := by linarith
  have hcont : Continuous fun θ => f (Real.cos θ) * Real.sin θ ^ 2 := by fun_prop
  have h2 : ∫ θ in (0 : ℝ)..(r / 2), 1 / 2 * (2 / Real.pi * θ) ^ 2 ≤
      ∫ θ in (0 : ℝ)..Real.pi, f (Real.cos θ) * Real.sin θ ^ 2 := by
    refine le_trans (intervalIntegral.integral_mono_on (by linarith) (Continuous.intervalIntegrable (by fun_prop) _ _)
      (hcont.intervalIntegrable _ _) fun θ hθ => ?_)
      (intervalIntegral.integral_mono_interval le_rfl (by linarith) hsub
        (Eventually.of_forall fun θ => mul_nonneg (le_max_left _ _) (sq_nonneg _)) (hcont.intervalIntegrable _ _))
    have hs := Real.mul_le_sin hθ.1 (by linarith [hθ.2] : θ ≤ Real.pi / 2)
    have hs0 : 0 ≤ 2 / Real.pi * θ := mul_nonneg (by positivity) hθ.1
    have hcos := Real.one_sub_sq_div_two_le_cos (x := θ)
    have h3 : θ ^ 2 ≤ (r / 2) ^ 2 := pow_le_pow_left₀ hθ.1 hθ.2 2
    have h4 : 4 / r ^ 2 * (1 - Real.cos θ) ≤ 1 / 2 := by
      rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]; nlinarith
    refine mul_le_mul (le_max_of_le_right (by linarith)) (pow_le_pow_left₀ hs0 hs 2) (sq_nonneg _) (le_max_left _ _)
  have h5 : ∫ θ in (0 : ℝ)..(r / 2), 1 / 2 * (2 / Real.pi * θ) ^ 2 = r ^ 3 / (12 * Real.pi ^ 2) := by
    have e : (fun θ : ℝ => 1 / 2 * (2 / Real.pi * θ) ^ 2) = fun θ => 2 / Real.pi ^ 2 * θ ^ 2 := by
      funext θ; field_simp
    rw [e, intervalIntegral.integral_const_mul, integral_pow]
    field_simp; norm_num; ring
  rw [h5] at h2
  calc _ = 2 / Real.pi * (r ^ 3 / (12 * Real.pi ^ 2)) := by field_simp; norm_num
    _ ≤ _ := mul_le_mul_of_nonneg_left h2 (by positivity)

end RH.FixedBox

#print axioms RH.FixedBox.sz_comm_le
#print axioms RH.FixedBox.linkInt_le
#print axioms RH.FixedBox.ball_le
#print axioms RH.FixedBox.ball_ge
