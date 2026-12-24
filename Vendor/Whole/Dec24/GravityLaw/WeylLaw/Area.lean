import Vendor.Whole.Dec24.GravityLaw.WeylLaw.Waves
import Vendor.Whole.Nov17.YmGapNewer.LadderGap

/-!
# The hyperbolic area of the tile is `π/6`

* `area_tile`: `∫ dx dy/y²` over `0 < x < ½`, `x² + y² > 1` is `∫₀^{1/2} dx/√(1 − x²) = arcsin(½) = π/6`, as the measure of
  the tile in `ℍ`.
* `area_eq_lim_triArea`: it is the limit of the area `π/6 − θ` of the triangles with angles `π/2, π/3, θ`
  (`LadderGap.gaussBonnet_triangle`) as `θ → 0`.

On the proof path: the leading constant `area/(4π)` of Weyl's law on the tile, and the finiteness that puts bounded
functions in `L²(tile)`.
-/

set_option autoImplicit false

namespace RH.GravityLaw.WeylLaw

open MeasureTheory Set RH.BilliardBound UpperHalfPlane

open scoped ENNReal Real

theorem lint_inv_sq {c : ℝ} (hc : 0 < c) : ∫⁻ y in Ioi c, ENNReal.ofReal (y ^ 2)⁻¹ = ENNReal.ofReal (1 / c) := by
  have e : ∀ y ∈ Ioi c, (y ^ 2)⁻¹ = y ^ (-2 : ℝ) := fun y hy => by
    rw [Real.rpow_neg (hc.trans hy).le]; norm_num
  have hi : IntegrableOn (fun y : ℝ => (y ^ 2)⁻¹) (Ioi c) :=
    (integrableOn_Ioi_rpow_of_lt (by norm_num : (-2 : ℝ) < -1) hc).congr_fun (fun y hy => (e y hy).symm) measurableSet_Ioi
  rw [← ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun y => by positivity), setIntegral_congr_fun measurableSet_Ioi e,
    integral_Ioi_rpow_of_lt (by norm_num) hc]
  congr 1
  rw [show (-2 : ℝ) + 1 = -1 by norm_num, Real.rpow_neg_one]
  field_simp

theorem continuousAt_inv_sqrt {t : ℝ} (h : 0 < 1 - t ^ 2) : ContinuousAt (fun x : ℝ => 1 / √(1 - x ^ 2)) t := by
  have h1 : ContinuousAt (fun x : ℝ => √(1 - x ^ 2)) t := by fun_prop
  exact continuousAt_const.div h1 (Real.sqrt_pos.2 h).ne'

theorem int_arcsin {x : ℝ} (h0 : 0 ≤ x) (h1 : x < 1) : ∫ t in (0 : ℝ)..x, 1 / √(1 - t ^ 2) = Real.arcsin x := by
  have hI : ∀ t ∈ uIcc 0 x, -1 < t ∧ t < 1 := fun t ht => by
    rw [uIcc_of_le h0] at ht; exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := Real.arcsin)
    (fun t ht => Real.hasDerivAt_arcsin (hI t ht).1.ne' (hI t ht).2.ne), Real.arcsin_zero, sub_zero]
  refine ContinuousOn.intervalIntegrable fun t ht => ContinuousAt.continuousWithinAt ?_
  have : 0 < 1 - t ^ 2 := by nlinarith [(hI t ht).1, (hI t ht).2]
  exact continuousAt_inv_sqrt this

theorem arcsin_half : Real.arcsin (1 / 2) = π / 6 := by
  rw [← Real.sin_pi_div_six, Real.arcsin_sin (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])]

/-- **The hyperbolic area of the tile is `π/6`.** -/
theorem area_tile : (volume : Measure ℍ) tile = ENNReal.ofReal (π / 6) := by
  have h1 := lintegral_tile (G := fun _ => 1) measurable_const
  simp only [mul_one, lintegral_const, Measure.restrict_apply MeasurableSet.univ, univ_inter, one_mul] at h1
  rw [h1, ← lintegral_indicator measurableSet_table, Measure.volume_eq_prod,
    lintegral_prod _ (measurable_dens.indicator measurableSet_table).aemeasurable]
  have e : ∀ x : ℝ, ∫⁻ y, table.indicator (fun p : ℝ × ℝ => ENNReal.ofReal (p.2 ^ 2)⁻¹) (x, y) =
      (Ioo (0 : ℝ) (1 / 2)).indicator (fun x => ENNReal.ofReal (1 / √(1 - x ^ 2))) x := by
    intro x
    by_cases hx : x ∈ Ioo (0 : ℝ) (1 / 2)
    · have hp : 0 < 1 - x ^ 2 := by nlinarith [hx.1, hx.2]
      rw [indicator_of_mem hx, ← lint_inv_sq (Real.sqrt_pos.2 hp), ← lintegral_indicator measurableSet_Ioi]
      refine lintegral_congr fun y => ?_
      by_cases hy : y ∈ Ioi √(1 - x ^ 2)
      · rw [indicator_of_mem hy, indicator_of_mem (mem_table_y.2 ⟨hx, hy⟩)]
      · rw [indicator_of_notMem hy, indicator_of_notMem fun h => hy (mem_table_y.1 h).2]
    · rw [indicator_of_notMem hx]
      have : ∀ y : ℝ, table.indicator (fun p : ℝ × ℝ => ENNReal.ofReal (p.2 ^ 2)⁻¹) (x, y) = 0 := fun y =>
        indicator_of_notMem (fun h => hx (mem_table_y.1 h).1) _
      simp only [this, lintegral_zero]
  simp_rw [e]
  rw [lintegral_indicator measurableSet_Ioo, ← arcsin_half, ← int_arcsin (by norm_num) (by norm_num),
    intervalIntegral.integral_of_le (by norm_num), integral_Ioc_eq_integral_Ioo,
    ofReal_integral_eq_lintegral_ofReal ?_ (ae_of_all _ fun x => by positivity)]
  have hc : ContinuousOn (fun x : ℝ => 1 / √(1 - x ^ 2)) (Icc 0 (1 / 2)) := fun t ht => by
    have : 0 < 1 - t ^ 2 := by nlinarith [ht.1, ht.2]
    exact (continuousAt_inv_sqrt this).continuousWithinAt
  exact hc.integrableOn_Icc.mono_set Ioo_subset_Icc_self

theorem area_tile_real : (volume : Measure ℍ).real tile = π / 6 := by
  rw [Measure.real, area_tile, ENNReal.toReal_ofReal (by positivity)]

instance : IsFiniteMeasure ((volume : Measure ℍ).restrict tile) :=
  ⟨by rw [Measure.restrict_apply_univ, area_tile]; exact ENNReal.ofReal_lt_top⟩

/-- **The area of the tile is the limit of the Gauss–Bonnet areas** of the triangles with angles `π/2, π/3, θ`, `θ → 0`. -/
theorem area_eq_lim_triArea :
    Filter.Tendsto LadderGap.triArea (nhdsWithin 0 (Ioi 0)) (nhds ((volume : Measure ℍ).real tile)) := by
  rw [area_tile_real]
  have h : Filter.Tendsto (fun θ : ℝ => π / 6 - θ) (nhdsWithin 0 (Ioi 0)) (nhds (π / 6)) := by
    have : ContinuousWithinAt (fun θ : ℝ => π / 6 - θ) (Ioi 0) 0 := by fun_prop
    simpa [ContinuousWithinAt] using this
  refine h.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT (by positivity : (0 : ℝ) < π / 6)] with θ hθ
  exact (LadderGap.gaussBonnet_triangle hθ.1 hθ.2).symm

end RH.GravityLaw.WeylLaw
