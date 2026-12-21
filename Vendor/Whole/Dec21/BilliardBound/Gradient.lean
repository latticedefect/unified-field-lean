import Vendor.Whole.Dec21.BilliardBound.EnergyBound
import Vendor.Whole.Dec21.BilliardBound.ReflectionGroup

/-!
# The hyperbolic area of the tile in the coordinates of the table

* `lintegral_tile`: `∫_tile G dμ = ∫_table G(x + iy)/y² dx dy`.
* `lintegral_tile_grad`: the energy density of the table is `(y |∂ψ|)²` for the hyperbolic area.

On the proof path: it carries the bounds of the smoothing operator to the energy of `RH.BilliardBound.energy_bound`; used
in `RH.BilliardBound.exists_wave`.
-/

set_option autoImplicit false

namespace RH.BilliardBound

open MeasureTheory Set UpperHalfPlane Topology Filter

open scoped ENNReal

theorem image_tile : UpperHalfPlane.coe '' tile = Complex.measurableEquivRealProd ⁻¹' table := by
  ext z
  constructor
  · rintro ⟨w, ⟨h1, h2, h3⟩, rfl⟩
    refine ⟨h1, h2, w.im_pos, ?_⟩
    rw [Complex.normSq_apply] at h3
    show 1 < (w : ℂ).re ^ 2 + (w : ℂ).im ^ 2
    nlinarith
  · rintro ⟨h1, h2, h3, h4⟩
    refine ⟨⟨z, h3⟩, ⟨h1, h2, ?_⟩, rfl⟩
    rw [Complex.normSq_apply]
    have h5 : 1 < z.re ^ 2 + z.im ^ 2 := h4
    show 1 < z.re * z.re + z.im * z.im
    nlinarith

/-- **An integral over the tile in the coordinates of the table.** -/
theorem lintegral_tile {G : ℂ → ℝ≥0∞} (hG : Measurable fun z : ℍ => G z) :
    ∫⁻ z : ℍ in tile, G z = ∫⁻ p in table, ENNReal.ofReal (p.2 ^ 2)⁻¹ * G (p.1 + p.2 * Complex.I) := by
  have h0 : Measurable fun z : ℍ => NNReal.mk z.im z.im_pos.le := (continuous_im.subtype_mk _).measurable
  have hm : Measurable fun z : ℍ => (((1 / NNReal.mk z.im z.im_pos.le) ^ 2 : NNReal) : ℝ≥0∞) :=
    ((measurable_const.div h0).pow_const 2).coe_nnreal_ennreal
  have mp : MeasurePreserving UpperHalfPlane.coe ((volume.comap UpperHalfPlane.coe).restrict tile)
      (volume.restrict (UpperHalfPlane.coe '' tile)) := by
    have h : MeasurePreserving UpperHalfPlane.coe (volume.comap UpperHalfPlane.coe)
        (volume.restrict (range UpperHalfPlane.coe)) := ⟨measurable_coe, measurableEmbedding_coe.map_comap _⟩
    have h2 := h.restrict_image_emb measurableEmbedding_coe tile
    rwa [Measure.restrict_restrict_of_subset (image_subset_range _ _)] at h2
  have e1 : ∫⁻ z : ℍ in tile, G z = ∫⁻ z in UpperHalfPlane.coe '' tile, ENNReal.ofReal (z.im ^ 2)⁻¹ * G z := by
    rw [← mp.lintegral_comp_emb measurableEmbedding_coe, volume_def, restrict_withDensity measurableSet_tile,
      lintegral_withDensity_eq_lintegral_mul _ hm hG]
    refine lintegral_congr fun w => ?_
    simp only [Pi.mul_apply]
    congr 1
    rw [ENNReal.ofReal, coe_im]
    congr 1
    ext
    rw [Real.coe_toNNReal _ (by positivity)]
    simp
  have e2 := (Complex.volume_preserving_equiv_real_prod.setLIntegral_comp_preimage_emb
    Complex.measurableEquivRealProd.measurableEmbedding
    (fun p : ℝ × ℝ => ENNReal.ofReal (p.2 ^ 2)⁻¹ * G (p.1 + p.2 * Complex.I)) table)
  rw [e1, image_tile, ← e2]
  refine lintegral_congr fun z => ?_
  simp only [Complex.measurableEquivRealProd_apply, Complex.re_add_im]

/-- The square of a derivative over the table is the square of `y` times it over the tile. -/
theorem lintegral_tile_grad {D : ℝ × ℝ → ℂ} (hD : ContinuousOn D {p | 0 < p.2}) :
    ∫⁻ p in table, ENNReal.ofReal (‖D p‖ ^ 2) =
      ∫⁻ z : ℍ in tile, (ENNReal.ofReal z.im * ‖D (z.re, z.im)‖ₑ) ^ 2 := by
  have hc : Continuous fun z : ℍ => D (z.re, z.im) := by
    rw [← continuousOn_univ]
    exact hD.comp (continuous_re.prodMk continuous_im).continuousOn fun z _ => z.im_pos
  have hG : Measurable fun z : ℍ => (ENNReal.ofReal (z : ℂ).im * ‖D ((z : ℂ).re, (z : ℂ).im)‖ₑ) ^ 2 :=
    ((ENNReal.measurable_ofReal.comp continuous_im.measurable).mul hc.measurable.enorm).pow_const 2
  refine Eq.trans ?_ (lintegral_tile (G := fun z : ℂ => (ENNReal.ofReal z.im * ‖D (z.re, z.im)‖ₑ) ^ 2) hG).symm
  refine setLIntegral_congr_fun measurableSet_table fun p hp => ?_
  have hy : 0 < p.2 := table_subset_upper hp
  have e1 : (p.1 + p.2 * Complex.I : ℂ).re = p.1 := by simp
  have e2 : (p.1 + p.2 * Complex.I : ℂ).im = p.2 := by simp
  simp only [e1, e2]
  rw [mul_pow, ← mul_assoc, ← ENNReal.ofReal_pow hy.le, ← ENNReal.ofReal_mul (by positivity),
    inv_mul_cancel₀ (by positivity), ENNReal.ofReal_one, one_mul, ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]

end RH.BilliardBound
