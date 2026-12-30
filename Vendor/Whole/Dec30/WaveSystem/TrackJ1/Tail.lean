import Vendor.Whole.Dec30.WaveSystem.TrackJ1.CuspInvariant
import Vendor.Whole.Dec30.WaveSystem.TrackC2.Wirtinger

/-!
# Wave system, Track J1, module 4: high in the cusp a smoothed cusp form is small

C2's step 4, first half: the even counterpart of the odd sector's `RH.BilliardBound.tail_sq`. The odd sector controls `psi f`
high in the cusp by its energy because `psi f` vanishes on the walls (Dirichlet, `mass_bound`). An even function does not
vanish on the walls; what replaces the wall condition is the zero constant term (module 3, `psiE_ct_zero`) and Wirtinger's
inequality in its Neumann form (C2's `wirtinger_half`): above height `1` the table's slice is the whole half period `(0, ½)`.

**Hits used by name** (found-table in module 1, `Decay.lean`).
* Module 3: **`psiE_ct_zero`** (`f ∈ cusp → ∫₀^{½} psiE f (x + iy) dx = 0` for every `y > 0`).
* `TrackC2/Wirtinger.lean`: **`wirtinger_half`**. `TrackC2/EvenExt.lean`: **`gradE_sq`**, `psiE`, `psiE_smooth`,
  `psiE_continuous`.
* `Vendor/Whole/Dec21/BilliardBound/`: `table`, `lintegral_table`, `lintegral_tile`, `table_subset_upper`, `measurableSet_table`,
  `px`, `hasDerivAt_px`, `continuousOn_px`, `mem_upper`, `aemeasurable_table`, `continuousOn_normSq`, `continuousOn_pxSq`,
  `cusp` (the region `tile ∩ {y > Y}`); `tail_sq` is the template of `tail_cusp` (the wall step replaced by `mass_bound_even`).

## Here

* `slice_even`: at a height `y` where the slice `(0, ½)` of `ψ` has mean zero, `4π² ∫|ψ|² ≤ ∫|∂ₓψ|²` on the slice.
* **`mass_bound_even`**: if every slice above height `1` has mean zero, `∫_{table, y > 1} 4π² |ψ|² dx dy ≤ ∫_table |∂ₓψ|² dx dy`.
* **`mass_above_one`**: for `f ∈ cusp`, `∫_{table, y > 1} 4π² |psiE f|² dx dy ≤ C² ‖f‖²`, the flat (unweighted) mass above
  height `1`: the analytic content of the tree's named field `EvenCoeffL2` for `psiE f` on half a period.
* **`tail_cusp`**: `∃ C, ∀ f ∈ cusp, ∀ Y ≥ 1, Y² ∫_{tile, y > Y} |psiE f|² dμ ≤ C² ‖f‖²`.

## What is not here

Compactness (module 5). Heights `Y < 1` (not needed: the compact part of module 5 takes everything below `Y`). The passage from
`mass_above_one` (and `gradE_sq`'s `∂ᵧ` half) to `EvenCoeffL2 (psiE f)` itself: Bessel's inequality per Fourier coefficient,
the reflection `x ↦ 1 − x` to the full period, and `dI = ∂ᵧ`.
-/

set_option autoImplicit false

noncomputable section

namespace RH.WaveSystem.TrackJ1

open MeasureTheory Set Filter Complex
open UpperHalfPlane hiding I
open RH.BilliardBound (H tile table upper px lintegral_table lintegral_tile table_subset_upper measurableSet_table
  hasDerivAt_px continuousOn_px mem_upper aemeasurable_table continuousOn_normSq continuousOn_pxSq)
open RH.WaveSystem.TrackD1 (cpt coe_cpt)
open RH.WaveSystem.TrackC2 (psiE)
open scoped ENNReal Topology Real

/-- **Wirtinger on one slice**: if `∫₀^{½} ψ(x + iy) dx = 0` then `4π² ∫₀^{½} |ψ|² ≤ ∫₀^{½} |∂ₓψ|²`. -/
theorem slice_even {ψ : ℂ → ℂ} (h : ContDiffOn ℝ 1 ψ upper) {y : ℝ} (hy : 0 < y)
    (h0 : ∫ x in Ioo (0 : ℝ) (1 / 2), ψ (x + y * I) = 0) :
    ∫⁻ x in Ioo (0 : ℝ) (1 / 2), ENNReal.ofReal (4 * π ^ 2 * ‖ψ (x + y * I)‖ ^ 2) ≤
      ∫⁻ x in Ioo (0 : ℝ) (1 / 2), ENNReal.ofReal (‖px ψ (x, y)‖ ^ 2) := by
  have hcont : Continuous fun x : ℝ => ψ (x + y * I) := by
    rw [← continuousOn_univ]
    exact h.continuousOn.comp (by fun_prop) fun x _ => mem_upper hy
  have hpx : ContinuousOn (fun x : ℝ => px ψ (x, y)) (Icc 0 (1 / 2)) :=
    (continuousOn_px h).comp (by fun_prop) fun x _ => hy
  have hmem : MemLp (fun x => px ψ (x, y)) 2 (volume.restrict (Ioo (0 : ℝ) (1 / 2))) := by
    obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hpx
    have : IsFiniteMeasure (volume.restrict (Ioo (0 : ℝ) (1 / 2))) :=
      ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioo]; exact ENNReal.ofReal_lt_top⟩
    refine MemLp.of_bound ((hpx.mono Ioo_subset_Icc_self).aestronglyMeasurable measurableSet_Ioo) M ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx using hM x (Ioo_subset_Icc_self hx)
  have hw := RH.WaveSystem.TrackC2.wirtinger_half (f := fun x : ℝ => ψ (x + y * I)) (f' := fun x => px ψ (x, y))
    hcont.continuousOn (fun x _ => hasDerivAt_px h hy x) hmem h0
  have e1 : ∫⁻ x in Ioo (0 : ℝ) (1 / 2), ENNReal.ofReal (4 * π ^ 2 * ‖ψ (x + y * I)‖ ^ 2) =
      ENNReal.ofReal (4 * π ^ 2) * ∫⁻ x in Ioo (0 : ℝ) (1 / 2), ‖ψ (x + y * I)‖ₑ ^ 2 := by
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_congr fun x => ?_
    rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
  have e2 : ∫⁻ x in Ioo (0 : ℝ) (1 / 2), ENNReal.ofReal (‖px ψ (x, y)‖ ^ 2) =
      ∫⁻ x in Ioo (0 : ℝ) (1 / 2), ‖px ψ (x, y)‖ₑ ^ 2 := by
    refine lintegral_congr fun x => ?_
    rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
  rw [e1, e2]
  exact hw

/-- **The even mass bound**: if every slice above height `1` has mean zero,
`∫_{table, y > 1} 4π² |ψ|² dx dy ≤ ∫_table |∂ₓψ|² dx dy`. -/
theorem mass_bound_even {ψ : ℂ → ℂ} (h : ContDiffOn ℝ 1 ψ upper)
    (h0 : ∀ y : ℝ, 1 < y → ∫ x in Ioo (0 : ℝ) (1 / 2), ψ (x + y * I) = 0) :
    ∫⁻ p in table, {p : ℝ × ℝ | 1 < p.2}.indicator
        (fun p => ENNReal.ofReal (4 * π ^ 2 * ‖ψ (p.1 + p.2 * I)‖ ^ 2)) p ≤
      ∫⁻ p in table, ENNReal.ofReal (‖px ψ p‖ ^ 2) := by
  have hS : MeasurableSet {p : ℝ × ℝ | 1 < p.2} := measurableSet_lt measurable_const measurable_snd
  rw [lintegral_table ((aemeasurable_table ((continuousOn_normSq h).const_mul (4 * π ^ 2))).indicator hS),
    lintegral_table (aemeasurable_table (continuousOn_pxSq h))]
  refine setLIntegral_mono' measurableSet_Ioi fun y hy => ?_
  have hy0 : 0 < y := hy
  by_cases h1 : 1 < y
  · have hs : √(1 - y ^ 2) = 0 := Real.sqrt_eq_zero_of_nonpos (by nlinarith)
    have e : ∀ x : ℝ, {p : ℝ × ℝ | 1 < p.2}.indicator
        (fun p => ENNReal.ofReal (4 * π ^ 2 * ‖ψ (p.1 + p.2 * I)‖ ^ 2)) (x, y) =
        ENNReal.ofReal (4 * π ^ 2 * ‖ψ (x + y * I)‖ ^ 2) := fun x =>
      indicator_of_mem (show (x, y) ∈ {p : ℝ × ℝ | 1 < p.2} from h1) _
    simp_rw [e, hs]
    exact slice_even h hy0 (h0 y h1)
  · have e : ∀ x : ℝ, {p : ℝ × ℝ | 1 < p.2}.indicator
        (fun p => ENNReal.ofReal (4 * π ^ 2 * ‖ψ (p.1 + p.2 * I)‖ ^ 2)) (x, y) = 0 := fun x =>
      indicator_of_notMem (show (x, y) ∉ {p : ℝ × ℝ | 1 < p.2} from h1) _
    simp_rw [e, lintegral_zero]
    exact bot_le

/-- **A smoothed cusp form has finite flat `L²` mass above height `1`**: for `f ∈ cusp`,
`∫_{table, y > 1} 4π² |psiE f|² dx dy ≤ C² ‖f‖²` (no weight `y⁻²`). This is the analytic input of the tree's named field
`EvenCoeffL2` (`Vendor/Whole/Dec25/NoEscape/LevelEven.lean`) for the function `psiE f`, on half a period. -/
theorem mass_above_one : ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ f : H, f ∈ RH.WaveSystem.cusp →
    ∫⁻ p in table, {p : ℝ × ℝ | 1 < p.2}.indicator
        (fun p => ENNReal.ofReal (4 * π ^ 2 * ‖psiE f (p.1 + p.2 * I)‖ ^ 2)) p ≤ C ^ 2 * ‖f‖ₑ ^ 2 := by
  obtain ⟨C, hC, h⟩ := RH.WaveSystem.TrackC2.gradE_sq
  refine ⟨C, hC, fun f hf => ?_⟩
  have hs : ContDiffOn ℝ 1 (psiE f) upper := by exact_mod_cast RH.WaveSystem.TrackC2.psiE_smooth f 1
  have h0 : ∀ y : ℝ, 1 < y → ∫ x in Ioo (0 : ℝ) (1 / 2), psiE f (x + y * I) = 0 := by
    intro y hy1
    have hy : 0 < y := by linarith
    rw [← psiE_ct_zero hf hy]
    refine setIntegral_congr_fun measurableSet_Ioo fun x _ => ?_
    simp only [coe_cpt hy]
  exact (mass_bound_even hs h0).trans (h f).1

/-- **High in the cusp a smoothed cusp form is small**: `Y² ∫_{tile, y > Y} |psiE f|² dμ ≤ C² ‖f‖²` for every `f ∈ cusp` and
`Y ≥ 1`. -/
theorem tail_cusp : ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ f : H, f ∈ RH.WaveSystem.cusp → ∀ Y : ℝ, 1 ≤ Y →
    ENNReal.ofReal (Y ^ 2) * ∫⁻ z in RH.BilliardBound.cusp Y, ‖psiE f z‖ₑ ^ 2 ≤ C ^ 2 * ‖f‖ₑ ^ 2 := by
  obtain ⟨C, hC, h⟩ := RH.WaveSystem.TrackC2.gradE_sq
  refine ⟨C, hC, fun f hf Y hY => ?_⟩
  have hY0 : 0 < Y := by linarith
  have hs : ContDiffOn ℝ 1 (psiE f) upper := by exact_mod_cast RH.WaveSystem.TrackC2.psiE_smooth f 1
  have h0 : ∀ y : ℝ, 1 < y → ∫ x in Ioo (0 : ℝ) (1 / 2), psiE f (x + y * I) = 0 := by
    intro y hy1
    have hy : 0 < y := by linarith
    rw [← psiE_ct_zero hf hy]
    refine setIntegral_congr_fun measurableSet_Ioo fun x _ => ?_
    simp only [coe_cpt hy]
  refine le_trans ?_ ((mass_bound_even hs h0).trans (h f).1)
  let G : ℂ → ℝ≥0∞ := fun z => ENNReal.ofReal (Y ^ 2) * ({z : ℂ | Y < z.im}.indicator (fun z => ‖psiE f z‖ₑ ^ 2) z)
  have hS : MeasurableSet {z : ℍ | Y < z.im} := measurableSet_lt measurable_const continuous_im.measurable
  have hmeas : Measurable fun z : ℍ => ({z : ℂ | Y < z.im}.indicator (fun z => ‖psiE f z‖ₑ ^ 2) (z : ℂ)) :=
    ((RH.WaveSystem.TrackC2.psiE_continuous f).measurable.enorm.pow_const 2).indicator hS
  have e : ENNReal.ofReal (Y ^ 2) * ∫⁻ z in RH.BilliardBound.cusp Y, ‖psiE f z‖ₑ ^ 2 = ∫⁻ z : ℍ in tile, G z := by
    rw [lintegral_const_mul _ hmeas]
    congr 1
    rw [RH.BilliardBound.cusp, inter_comm, ← Measure.restrict_restrict hS, ← lintegral_indicator hS]
    rfl
  rw [e, lintegral_tile (hmeas.const_mul _)]
  refine setLIntegral_mono' measurableSet_table fun p hp => ?_
  have hy : 0 < p.2 := table_subset_upper hp
  have e2 : (p.1 + p.2 * Complex.I : ℂ).im = p.2 := by simp
  by_cases hYp : Y < p.2
  · have hm : (p.1 + p.2 * Complex.I : ℂ) ∈ {z : ℂ | Y < z.im} := by
      show Y < _; rw [e2]; exact hYp
    have hm1 : p ∈ {p : ℝ × ℝ | 1 < p.2} := show 1 < p.2 by linarith
    simp only [G]
    rw [indicator_of_mem hm, indicator_of_mem hm1, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity),
      ← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _), ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right ?_ (by positivity))
    have h1 : (p.2 ^ 2)⁻¹ * Y ^ 2 ≤ 1 := by
      rw [inv_mul_le_one₀ (by positivity)]
      exact pow_le_pow_left₀ hY0.le hYp.le 2
    nlinarith [Real.pi_gt_three]
  · have hm : (p.1 + p.2 * Complex.I : ℂ) ∉ {z : ℂ | Y < z.im} := by
      intro hc; exact hYp (by rw [← e2]; exact hc)
    simp only [G]
    rw [indicator_of_notMem hm, mul_zero, mul_zero]
    exact bot_le

end RH.WaveSystem.TrackJ1
