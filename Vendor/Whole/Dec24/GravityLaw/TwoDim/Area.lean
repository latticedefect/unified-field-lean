import Vendor.Whole.Dec24.GravityLaw.TwoDim.Geodesic
import Vendor.Whole.Dec21.BilliardBound.ReflectionGroup
import Vendor.FLT.Definitions.Def_AutomorphicForm_FundamentalDomainExactVolume

/-!
# The area of the billiard's tile, from the metric

* `areaForm g = √|det g|`, `metricArea g S` its integral over `S`.
* `metricArea_toCoord`: for `(dx² + dy²)/(κ y²)` it is `1/κ` times Mathlib's invariant measure of the upper half-plane.
* `metricArea_triangle`: the triangle of `LadderGap.gaussBonnet_triangle` with angles `π/2, π/3, θ` has area `(π/6 − θ)/κ`.
* `metricArea_tile`: Hartnoll–Yang's tile has area `π/6` in curvature `−1`.
* `iUnion_triRegion`: the tile is the union of those triangles over `0 < θ < π/6`; `triArea_tendsto_tile`: their areas tend
  to the tile's as `θ → 0`, the cusp.

On the proof path: the phase space of the billiard has finite volume, computed from the metric whose geodesics are its
free motion.
-/

set_option autoImplicit false

noncomputable section

namespace RH.GravityLaw.TwoDim

open Filter Topology LadderGap MeasureTheory
open RH.BilliardBound (tile table mem_table_y)
open scoped ENNReal NNReal

/-! ## 1. The area form -/

/-- The area density `√|det g|` of a metric. -/
def areaForm {n : ℕ} (g : MetricField n) (p : Coord n) : ℝ := √|(g p).det|

/-- The area of a set in a metric: the integral of the area density. -/
def metricArea {n : ℕ} (g : MetricField n) (S : Set (Coord n)) : ℝ≥0∞ := ∫⁻ p in S, ENNReal.ofReal (areaForm g p)

/-- The area density of `(dx² + dy²)/(κ y²)` is `1/(κ y²)`, `LadderGap.halfPlaneFactor`. -/
theorem areaForm_halfPlane {κ : ℝ} (hκ : 0 < κ) (p : Coord 2) :
    areaForm (halfPlane κ) p = halfPlaneFactor κ (p 0, p 1) := by
  have h : 0 ≤ halfPlaneFactor κ (p 0, p 1) := by unfold halfPlaneFactor; positivity
  rw [areaForm, halfPlane, conformal_det, abs_of_nonneg (sq_nonneg _)]
  exact Real.sqrt_sq h

/-- The points of `ℝ²` whose coordinate pair is in `T`. -/
def coordSet (T : Set (ℝ × ℝ)) : Set (Coord 2) := {p | (p 0, p 1) ∈ T}

theorem metricArea_coordSet {κ : ℝ} (hκ : 0 < κ) (T : Set (ℝ × ℝ)) :
    metricArea (halfPlane κ) (coordSet T) = ∫⁻ q in T, ENNReal.ofReal (halfPlaneFactor κ q) := by
  have h := (volume_preserving_finTwoArrow ℝ).setLIntegral_comp_preimage_emb
    MeasurableEquiv.finTwoArrow.measurableEmbedding (fun q => ENNReal.ofReal (halfPlaneFactor κ q)) T
  rw [← h]
  simp only [metricArea, areaForm_halfPlane hκ]
  rfl

theorem ofReal_factor {κ : ℝ} (hκ : 0 < κ) (q : ℝ × ℝ) :
    ENNReal.ofReal (halfPlaneFactor κ q) = ENNReal.ofReal κ⁻¹ * (((1 / ‖q.2‖₊) ^ 2 : ℝ≥0) : ℝ≥0∞) := by
  have e : halfPlaneFactor κ q = κ⁻¹ * (((1 / ‖q.2‖₊) ^ 2 : ℝ≥0) : ℝ) := by
    push_cast
    rw [Real.norm_eq_abs, div_pow, sq_abs, one_pow, halfPlaneFactor, one_div, one_div, mul_inv]
  rw [e, ENNReal.ofReal_mul (inv_nonneg.2 hκ.le), ENNReal.ofReal_coe_nnreal]

theorem image_toCoord (S : Set UpperHalfPlane) :
    toCoord '' S = coordSet (Complex.measurableEquivRealProd '' (UpperHalfPlane.coe '' S)) := by
  ext p
  constructor
  · rintro ⟨z, hz, rfl⟩
    exact ⟨z, ⟨z, hz, rfl⟩, rfl⟩
  · rintro ⟨_, ⟨z, hz, rfl⟩, h⟩
    refine ⟨z, hz, ?_⟩
    have h0 : z.re = p 0 := congrArg Prod.fst h
    have h1 : z.im = p 1 := congrArg Prod.snd h
    rw [toCoord, h0, h1, eta2]

/-- **The metric's area is Mathlib's invariant measure of the upper half-plane**, up to the factor `1/κ`. -/
theorem metricArea_toCoord {κ : ℝ} (hκ : 0 < κ) (S : Set UpperHalfPlane) :
    metricArea (halfPlane κ) (toCoord '' S) = ENNReal.ofReal κ⁻¹ * volume S := by
  rw [image_toCoord, metricArea_coordSet hκ, UpperHalfPlane.volume_eq_lintegral,
    ← Complex.volume_preserving_equiv_real_prod.setLIntegral_comp_emb
      Complex.measurableEquivRealProd.measurableEmbedding]
  simp only [ofReal_factor hκ]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  rfl

/-! ## 2. The tile -/

theorem image_tile : Complex.measurableEquivRealProd '' (UpperHalfPlane.coe '' tile) = table := by
  ext q
  constructor
  · rintro ⟨_, ⟨z, ⟨h1, h2, h3⟩, rfl⟩, rfl⟩
    rw [Complex.normSq_apply] at h3
    exact ⟨h1, h2, z.im_pos, by simpa [sq] using h3⟩
  · rintro ⟨h1, h2, h3, h4⟩
    refine ⟨⟨q.1, q.2⟩, ⟨⟨⟨q.1, q.2⟩, h3⟩, ⟨h1, h2, ?_⟩, rfl⟩, rfl⟩
    show 1 < Complex.normSq ⟨q.1, q.2⟩
    rw [Complex.normSq_mk]
    linarith [sq q.1, sq q.2]

/-- The tile in coordinates is Hartnoll–Yang's table. -/
theorem toCoord_tile : toCoord '' tile = coordSet table := by rw [image_toCoord, image_tile]

theorem lintegral_Ioi_density {c : ℝ} (hc : 0 < c) :
    ∫⁻ y in Set.Ioi c, (((1 / ‖y‖₊) ^ 2 : ℝ≥0) : ℝ≥0∞) = ENNReal.ofReal c⁻¹ := by
  rw [setLIntegral_congr Ioi_ae_eq_Ici]
  exact FLT.FundamentalDomainExactVolume.setLIntegral_Ici_density hc

theorem integral_arc : ∫ x in (0 : ℝ)..(1 / 2), (√(1 - x ^ 2))⁻¹ = Real.pi / 6 := by
  have hb : ∀ x ∈ Set.uIcc (0 : ℝ) (1 / 2), 0 ≤ x ∧ x ≤ 1 / 2 := fun x hx => by
    rwa [Set.uIcc_of_le (by norm_num)] at hx
  have hd : ∀ x ∈ Set.uIcc (0 : ℝ) (1 / 2), HasDerivAt Real.arcsin (√(1 - x ^ 2))⁻¹ x := fun x hx => by
    obtain ⟨h0, h1⟩ := hb x hx
    simpa [one_div] using Real.hasDerivAt_arcsin (x := x) (by linarith) (by linarith)
  have hc : ContinuousOn (fun x : ℝ => (√(1 - x ^ 2))⁻¹) (Set.uIcc 0 (1 / 2)) :=
    (Continuous.sqrt (by fun_prop)).continuousOn.inv₀ fun x hx => by
      obtain ⟨h0, h1⟩ := hb x hx
      exact (Real.sqrt_pos.2 (by nlinarith)).ne'
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hc.intervalIntegrable, Real.arcsin_zero, sub_zero,
    ← Real.sin_pi_div_six]
  exact Real.arcsin_sin (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])

/-- The integral of the invariant density over the table. -/
theorem lintegral_table_density :
    ∫⁻ q in table, (((1 / ‖q.2‖₊) ^ 2 : ℝ≥0) : ℝ≥0∞) = ENNReal.ofReal (Real.pi / 6) := by
  have hm : Measurable fun q : ℝ × ℝ => (((1 / ‖q.2‖₊) ^ 2 : ℝ≥0) : ℝ≥0∞) := by fun_prop
  have hT := RH.BilliardBound.measurableSet_table
  have hpos : ∀ x ∈ Set.Ioo (0 : ℝ) (1 / 2), 0 < √(1 - x ^ 2) := fun x hx =>
    Real.sqrt_pos.2 (by nlinarith [hx.1, hx.2])
  have key : ∀ x : ℝ, ∫⁻ y, table.indicator (fun q : ℝ × ℝ => (((1 / ‖q.2‖₊) ^ 2 : ℝ≥0) : ℝ≥0∞)) (x, y) =
      (Set.Ioo (0 : ℝ) (1 / 2)).indicator (fun x => ENNReal.ofReal (√(1 - x ^ 2))⁻¹) x := by
    intro x
    by_cases hx : x ∈ Set.Ioo (0 : ℝ) (1 / 2)
    · rw [Set.indicator_of_mem hx, ← lintegral_Ioi_density (hpos x hx), ← lintegral_indicator measurableSet_Ioi]
      congr 1
      funext y
      by_cases hy : √(1 - x ^ 2) < y
      · rw [Set.indicator_of_mem (mem_table_y.2 ⟨hx, hy⟩), Set.indicator_of_mem (Set.mem_Ioi.2 hy)]
      · rw [Set.indicator_of_notMem fun h => hy (mem_table_y.1 h).2, Set.indicator_of_notMem fun h => hy (Set.mem_Ioi.1 h)]
    · have h0 : (fun y => table.indicator (fun q : ℝ × ℝ => (((1 / ‖q.2‖₊) ^ 2 : ℝ≥0) : ℝ≥0∞)) (x, y)) = fun _ => 0 :=
        funext fun y => Set.indicator_of_notMem (fun h => hx (mem_table_y.1 h).1) _
      rw [h0, lintegral_zero, Set.indicator_of_notMem hx]
  rw [← lintegral_indicator hT, Measure.volume_eq_prod, lintegral_prod _ (hm.indicator hT).aemeasurable]
  simp only [key]
  rw [lintegral_indicator measurableSet_Ioo, setLIntegral_congr Ioo_ae_eq_Ioc,
    ← ofReal_integral_eq_lintegral_ofReal]
  · rw [← intervalIntegral.integral_of_le (by norm_num), integral_arc]
  · have hc : ContinuousOn (fun x : ℝ => (√(1 - x ^ 2))⁻¹) (Set.Icc 0 (1 / 2)) :=
      (Continuous.sqrt (by fun_prop)).continuousOn.inv₀ fun x hx =>
        (Real.sqrt_pos.2 (by nlinarith [hx.1, hx.2])).ne'
    exact (hc.integrableOn_compact isCompact_Icc).mono_set Set.Ioc_subset_Icc_self
  · exact Eventually.of_forall fun x => inv_nonneg.2 (Real.sqrt_nonneg _)

/-- **The area of Hartnoll–Yang's tile in the metric `(dx² + dy²)/(κ y²)` is `π/(6κ)`.** -/
theorem metricArea_tile_kappa {κ : ℝ} (hκ : 0 < κ) :
    metricArea (halfPlane κ) (toCoord '' tile) = ENNReal.ofReal (Real.pi / 6 / κ) := by
  rw [toCoord_tile, metricArea_coordSet hκ]
  simp only [ofReal_factor hκ]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_table_density,
    ← ENNReal.ofReal_mul (inv_nonneg.2 hκ.le)]
  congr 1
  ring

/-- **The area of the tile is `π/6`**, from the metric `(dx² + dy²)/y²` of curvature `−1`. -/
theorem metricArea_tile : metricArea (halfPlane 1) (toCoord '' tile) = ENNReal.ofReal (Real.pi / 6) := by
  rw [metricArea_tile_kappa one_pos, div_one]

/-- The tile's volume in Mathlib's invariant measure, the measure of the billiard's `L²`. -/
theorem volume_tile : volume tile = ENNReal.ofReal (Real.pi / 6) := by
  rw [← metricArea_tile, metricArea_toCoord one_pos]; simp

/-! ## 3. The triangles fill the tile -/

/-- **Gauss–Bonnet, from the metric's area form**: the triangle with angles `π/2`, `π/3`, `θ` has area `(π/6 − θ)/κ`. -/
theorem metricArea_triangle {κ : ℝ} (hκ : 0 < κ) {θ : ℝ} (hθ : 0 < θ) (hθ6 : θ < Real.pi / 6) :
    metricArea (halfPlane κ) (coordSet (triRegion θ)) = ENNReal.ofReal ((Real.pi / 6 - θ) / κ) := by
  have h1 := triArea_eq_setIntegral hθ hθ6
  have hi : Integrable (fun q : ℝ × ℝ => 1 / q.2 ^ 2) (volume.restrict (triRegion θ)) := by
    refine Integrable.of_integral_ne_zero ?_
    rw [← h1]; exact (triArea_pos hθ hθ6).ne'
  have e : ∀ q : ℝ × ℝ, halfPlaneFactor κ q = κ⁻¹ * (1 / q.2 ^ 2) := fun q => by unfold halfPlaneFactor; ring
  rw [metricArea_coordSet hκ]
  simp only [e]
  rw [← ofReal_integral_eq_lintegral_ofReal (hi.const_mul _)
    (Eventually.of_forall fun q => by positivity), integral_const_mul, ← h1, gaussBonnet_triangle hθ hθ6]
  congr 1
  ring

theorem cos_triPhi_lt {θ : ℝ} (hθ : 0 < θ) (hθ6 : θ < Real.pi / 6) : Real.cos (triPhi θ) < 1 / 2 := by
  obtain ⟨h1, h2⟩ := tri_phi_bounds hθ hθ6
  rw [← Real.cos_pi_div_three]
  exact Real.cos_lt_cos_of_nonneg_of_le_pi_div_two (by linarith [Real.pi_pos]) h2.le h1

/-- Each triangle lies in the table. -/
theorem triRegion_subset {θ : ℝ} (hθ : 0 < θ) (hθ6 : θ < Real.pi / 6) : triRegion θ ⊆ table := by
  rintro ⟨x, y⟩ ⟨⟨hx0, hx1⟩, hy0, -⟩
  exact mem_table_y.2 ⟨⟨hx0, lt_of_le_of_lt hx1 (cos_triPhi_lt hθ hθ6)⟩, hy0⟩

theorem tendsto_triPhi : Tendsto triPhi (𝓝[>] 0) (𝓝 (Real.pi / 3)) := by
  have hc : ContinuousAt triPhi 0 := by
    unfold triPhi
    refine Real.continuous_arcsin.continuousAt.comp (continuousAt_const.div (by fun_prop) ?_)
    simp
  have h0 : triPhi 0 = Real.pi / 3 := by
    unfold triPhi
    rw [Real.cos_zero, mul_one, ← Real.sin_pi_div_three]
    exact Real.arcsin_sin (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
  rw [← h0]
  exact hc.tendsto.mono_left nhdsWithin_le_nhds

theorem eventually_small : ∀ᶠ θ in 𝓝[>] (0 : ℝ), 0 < θ ∧ θ < Real.pi / 6 := by
  have h : (0 : ℝ) < Real.pi / 6 := by positivity
  exact Ioo_mem_nhdsGT h

/-- The third side goes off to infinity as the angle at the cusp closes. -/
theorem tendsto_triRad : Tendsto triRad (𝓝[>] 0) atTop := by
  have h1 : Tendsto (fun θ => Real.sin (triPhi θ)) (𝓝[>] 0) (𝓝 (√3 / 2)) := by
    rw [← Real.sin_pi_div_three]
    exact (Real.continuous_sin.tendsto _).comp tendsto_triPhi
  have h2 : Tendsto (fun θ => Real.sin (triPsi θ)) (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have h3 : Tendsto triPsi (𝓝[>] 0) (𝓝 0) := by
        have h4 := tendsto_triPhi.sub_const (Real.pi / 3)
        rw [sub_self] at h4
        exact h4
      have h5 := (Real.continuous_sin.tendsto 0).comp h3
      rw [Real.sin_zero] at h5
      exact h5
    · filter_upwards [eventually_small] with θ hθ
      exact (tri_facts hθ.1 hθ.2).2.2.1
  exact h1.pos_mul_atTop (by positivity) (tendsto_inv_nhdsGT_zero.comp h2)

/-- A point of the table is in every triangle whose angle at the cusp is small enough. -/
theorem eventually_mem_triRegion {q : ℝ × ℝ} (hq : q ∈ table) : ∀ᶠ θ in 𝓝[>] (0 : ℝ), q ∈ triRegion θ := by
  obtain ⟨x, y⟩ := q
  obtain ⟨⟨hx0, hx1⟩, hy⟩ := mem_table_y.1 hq
  have hy0 : 0 < y := lt_of_le_of_lt (Real.sqrt_nonneg _) hy
  have hcos : Tendsto (fun θ => Real.cos (triPhi θ)) (𝓝[>] 0) (𝓝 (1 / 2)) := by
    rw [← Real.cos_pi_div_three]
    exact (Real.continuous_cos.tendsto _).comp tendsto_triPhi
  have hcos0 : Tendsto Real.cos (𝓝[>] 0) (𝓝 1) := by
    simpa using (Real.continuous_cos.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
  have hlim : Tendsto (fun θ => triRad θ * (2 * (Real.cos θ * (Real.cos (triPhi θ) - x)))) (𝓝[>] 0) atTop :=
    tendsto_triRad.atTop_mul_pos (C := 2 * (1 * (1 / 2 - x))) (by linarith)
      ((hcos0.mul (hcos.sub_const x)).const_mul 2)
  filter_upwards [eventually_small, hcos.eventually (lt_mem_nhds hx1), hlim.eventually_ge_atTop (x ^ 2 + y ^ 2 - 1)]
    with θ hθ h1 h2
  refine ⟨⟨hx0, h1.le⟩, hy, ?_⟩
  obtain ⟨-, -, hsψ, hr, hc, -⟩ := tri_facts hθ.1 hθ.2
  have hrs : triRad θ * Real.sin (triPsi θ) = Real.sin (triPhi θ) := by
    unfold triRad; exact div_mul_cancel₀ _ hsψ.ne'
  have h3 := Real.sin_sq_add_cos_sq (triPhi θ)
  have h4 := Real.sin_sq_add_cos_sq (triPsi θ)
  have e : triRad θ ^ 2 - (Real.cos (triPhi θ) - triCen θ) ^ 2 = 1 - Real.cos (triPhi θ) ^ 2 := by
    rw [hc]
    linear_combination (-(triRad θ) ^ 2) * h4 + (triRad θ * Real.sin (triPsi θ) + Real.sin (triPhi θ)) * hrs + h3
  have hcen : triCen θ = -(triRad θ * Real.cos θ) := rfl
  refine Real.le_sqrt_of_sq_le ?_
  have e2 : triRad θ ^ 2 - (x - triCen θ) ^ 2 =
      1 - x ^ 2 + triRad θ * (2 * (Real.cos θ * (Real.cos (triPhi θ) - x))) := by
    rw [hcen] at e ⊢
    linear_combination e
  show y ^ 2 ≤ triRad θ ^ 2 - (x - triCen θ) ^ 2
  rw [e2]
  linarith

/-- **The tile is the union of the triangles** with angles `π/2`, `π/3`, `θ`, `0 < θ < π/6`. -/
theorem iUnion_triRegion :
    toCoord '' tile = ⋃ θ ∈ Set.Ioo (0 : ℝ) (Real.pi / 6), coordSet (triRegion θ) := by
  rw [toCoord_tile]
  ext p
  simp only [Set.mem_iUnion, exists_prop]
  constructor
  · intro hp
    obtain ⟨θ, h1, h2⟩ := (eventually_small.and (eventually_mem_triRegion hp)).exists
    exact ⟨θ, h1, h2⟩
  · rintro ⟨θ, h1, h2⟩
    exact triRegion_subset h1.1 h1.2 h2

/-- **Gauss–Bonnet in the limit of the cusp**: the area `triArea θ = π/6 − θ` of the triangle tends, as `θ → 0`, to the
metric's area of the tile. -/
theorem triArea_tendsto_tile :
    Tendsto triArea (𝓝[>] 0) (𝓝 (metricArea (halfPlane 1) (toCoord '' tile)).toReal) := by
  rw [metricArea_tile, ENNReal.toReal_ofReal (by positivity)]
  have h : Tendsto (fun θ : ℝ => Real.pi / 6 - θ) (𝓝[>] 0) (𝓝 (Real.pi / 6)) := by
    simpa using ((continuous_const.sub continuous_id).tendsto (0 : ℝ)).mono_left
      (nhdsWithin_le_nhds (s := Set.Ioi 0)) (f := fun θ : ℝ => Real.pi / 6 - θ)
  refine h.congr' ?_
  filter_upwards [eventually_small] with θ hθ
  exact (gaussBonnet_triangle hθ.1 hθ.2).symm

/-- On the ladder: the areas of the `(2,3,n)` triangles tend to the tile's as `n → ∞`. -/
theorem triArea_ladder_tendsto_tile :
    Tendsto (fun n : ℕ => triArea (Real.pi / n)) atTop
      (𝓝 (metricArea (halfPlane 1) (toCoord '' tile)).toReal) := by
  refine triArea_tendsto_tile.comp (tendsto_nhdsWithin_iff.2 ⟨tendsto_const_div_atTop_nhds_zero_nat _, ?_⟩)
  filter_upwards [eventually_gt_atTop 0] with n hn
  have : (0 : ℝ) < n := by exact_mod_cast hn
  exact div_pos Real.pi_pos this

end RH.GravityLaw.TwoDim
