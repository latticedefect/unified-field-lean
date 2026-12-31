import Vendor.Whole.Dec30.WaveSystem.Bump.EvenExt

/-!
# Bumps, module 2: the smoothing operator of any bump keeps the cusp forms, and is small high in the cusp

Track J1 (`CuspInvariant.lean`, `Tail.lean`) proved for `hb` that `KopE` maps `cusp` to `cusp` and that a smoothed cusp form
is small high in the cusp. Track K2's first module (`KernelCT.lean`) had already written the constant-term step for any `Cut`
kernel (`opk_ct_zero`) and for any even representative (`mem_cusp_of_rep`); here they are used by name for the kernel of a
bump, and J1's tail bound is copied with C2's energy bound replaced by `gradB_sq`.

| tree | names | what it is |
|---|---|---|
| `TrackK2/KernelCT.lean` | `opk_ct_zero`, `mem_cusp_of_rep` | no constant term in, none out, for any `Cut` kernel; a cusp form from an even representative |
| `TrackJ1/CuspInvariant.lean` | `ct_full_eq`, `instCompleteCusp`, `instHasOrthogonalProjectionCusp`; templates `psiE_ct_zero`, `KopE_mem_cusp`, `KopC`, `KopE_starProjection` | a full period is two half periods; the cusp is closed |
| `TrackJ1/Tail.lean` | `mass_bound_even`; templates `mass_above_one`, `tail_cusp` | Wirtinger on each slice of mean zero |
| `ClassicalLimit/PointPair.lean` | `opk` | the operator of a point-pair profile |
| `Plancherel.lean`, `TrackD1` | `cusp`, `cpt`, `coe_cpt` | the cusp forms; `x + iy` as a point of `ℍ` |
| `BilliardBound/` | `table`, `upper`, `px`, `op`, `lintegral_tile`, `table_subset_upper`, `cusp` (the region `tile ∩ {y > Y}`) | the table |
| module 1 | `psiB`, `psiB_even`, `psiB_smooth`, `psiB_continuous`, `KopB`, `KopB_ae`, `EE_KopB`, `KopB_symm`, `gradB_sq` | the operator of a bump |

## Here

* `opB_eq_opk`, **`psiB_ct_line`** (`∫₀¹ psiB b f (x + iy) dx = 0` for `f ∈ cusp`, every `y > 0`), `psiB_ct_zero` (half period).
* **`KopB_mem_cusp`**, `KopCB : cusp →L[ℂ] cusp`, `KopCB_symm`, **`KopB_starProjection`**.
* `mass_above_oneB`, **`tail_cuspB`**: `Y² ∫_{tile, y > Y} |psiB b f|² ≤ C² ‖f‖²` for `f ∈ cusp`, `Y ≥ 1`.
-/

set_option autoImplicit false

noncomputable section

namespace RH.WaveSystem.Bump

open MeasureTheory Set Filter Complex
open UpperHalfPlane hiding I
open RH.BilliardBound (H tile table upper px op lintegral_tile table_subset_upper)
open RH.GravityLaw.ClassicalLimit (opk)
open RH.WaveSystem.TrackD1 (cpt coe_cpt)
open RH.WaveSystem.TrackC2 (EvenF EE)
open scoped ENNReal Topology Real

variable {b : ℝ → ℝ}

theorem opB_eq_opk (F : ℍ → ℂ) (z : ℍ) : op (PhiB b) F z = opk b F z := by
  simp only [op, opk, PhiB, smul_eq_mul]

variable [hB : Bump b]

/-! ## 1. No constant term in, none out -/

/-- **A smoothed cusp form has no constant term at any height**: `∫₀¹ psiB b f (x + iy) dx = 0` for `f ∈ cusp`, `y > 0`. -/
theorem psiB_ct_line {f : H} (hf : f ∈ RH.WaveSystem.cusp) {y : ℝ} (hy : 0 < y) :
    ∫ x in (0 : ℝ)..1, psiB b f (cpt x y) = 0 := by
  refine (intervalIntegral.integral_congr fun x _ => ?_).trans (RH.WaveSystem.TrackK2.opk_ct_zero hB.cut hf hy)
  exact opB_eq_opk (EE f) (cpt x y)

/-- The same on half a period. -/
theorem psiB_ct_zero {f : H} (hf : f ∈ RH.WaveSystem.cusp) {y : ℝ} (hy : 0 < y) :
    ∫ x in Ioo (0 : ℝ) (1 / 2), psiB b f (cpt x y) = 0 := by
  have h := RH.WaveSystem.TrackJ1.ct_full_eq (psiB_even (b := b) f) hy
  beta_reduce at h
  rw [psiB_ct_line hf hy] at h
  exact (mul_eq_zero.1 h.symm).resolve_left two_ne_zero

/-- **The smoothing operator of any bump maps cusp forms to cusp forms.** -/
theorem KopB_mem_cusp {f : H} (hf : f ∈ RH.WaveSystem.cusp) : KopB b f ∈ RH.WaveSystem.cusp := by
  refine RH.WaveSystem.TrackK2.mem_cusp_of_rep (psiB_continuous (b := b) f).measurable (psiB_even (b := b) f)
    (EE_KopB f) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
  exact psiB_ct_zero hf hy

variable (b) in
/-- **`KopB b` on the cuspidal subspace.** -/
def KopCB : RH.WaveSystem.cusp →L[ℂ] RH.WaveSystem.cusp :=
  ((KopB b).comp RH.WaveSystem.cusp.subtypeL).codRestrict RH.WaveSystem.cusp fun v => KopB_mem_cusp v.2

theorem KopCB_apply (v : RH.WaveSystem.cusp) : (KopCB b v : H) = KopB b v := rfl

theorem KopCB_symm : (KopCB b).IsSymmetric := fun x y => KopB_symm (b := b) x y

/-- **`KopB b` commutes with the projection onto the cusp forms.** -/
theorem KopB_starProjection (f : H) :
    KopB b (RH.WaveSystem.cusp.starProjection f) = RH.WaveSystem.cusp.starProjection (KopB b f) := by
  set c := RH.WaveSystem.cusp
  have hu : f - c.starProjection f ∈ cᗮ := c.sub_starProjection_mem_orthogonal f
  have hKu : KopB b (f - c.starProjection f) ∈ cᗮ := by
    rw [Submodule.mem_orthogonal]
    intro v hv
    rw [← KopB_symm]
    exact Submodule.inner_right_of_mem_orthogonal (KopB_mem_cusp hv) hu
  have e : KopB b f = KopB b (c.starProjection f) + KopB b (f - c.starProjection f) := by
    rw [← map_add, add_sub_cancel]
  rw [e, map_add, Submodule.starProjection_eq_self_iff.2 (KopB_mem_cusp (c.starProjection_apply_mem f)),
    (Submodule.starProjection_apply_eq_zero_iff c).2 hKu, add_zero]

/-! ## 2. High in the cusp -/

theorem slice_zeroB {f : H} (hf : f ∈ RH.WaveSystem.cusp) :
    ∀ y : ℝ, 1 < y → ∫ x in Ioo (0 : ℝ) (1 / 2), psiB b f (x + y * I) = 0 := by
  intro y hy1
  have hy : 0 < y := by linarith
  rw [← psiB_ct_zero (b := b) hf hy]
  refine setIntegral_congr_fun measurableSet_Ioo fun x _ => ?_
  simp only [coe_cpt hy]

/-- For `f ∈ cusp`, `∫_{table, y > 1} 4π² |psiB b f|² dx dy ≤ C² ‖f‖²` (no weight). -/
theorem mass_above_oneB : ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ f : H, f ∈ RH.WaveSystem.cusp →
    ∫⁻ p in table, {p : ℝ × ℝ | 1 < p.2}.indicator
        (fun p => ENNReal.ofReal (4 * π ^ 2 * ‖psiB b f (p.1 + p.2 * I)‖ ^ 2)) p ≤ C ^ 2 * ‖f‖ₑ ^ 2 := by
  obtain ⟨C, hC, h⟩ := gradB_sq (b := b)
  refine ⟨C, hC, fun f hf => ?_⟩
  have hs : ContDiffOn ℝ 1 (psiB b f) upper := by exact_mod_cast psiB_smooth f 1
  exact (RH.WaveSystem.TrackJ1.mass_bound_even hs (slice_zeroB hf)).trans (h f).1

/-- **High in the cusp a smoothed cusp form is small**: `Y² ∫_{tile, y > Y} |psiB b f|² dμ ≤ C² ‖f‖²` for `f ∈ cusp`,
`Y ≥ 1`. -/
theorem tail_cuspB : ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ f : H, f ∈ RH.WaveSystem.cusp → ∀ Y : ℝ, 1 ≤ Y →
    ENNReal.ofReal (Y ^ 2) * ∫⁻ z in RH.BilliardBound.cusp Y, ‖psiB b f z‖ₑ ^ 2 ≤ C ^ 2 * ‖f‖ₑ ^ 2 := by
  obtain ⟨C, hC, h⟩ := gradB_sq (b := b)
  refine ⟨C, hC, fun f hf Y hY => ?_⟩
  have hY0 : 0 < Y := by linarith
  have hs : ContDiffOn ℝ 1 (psiB b f) upper := by exact_mod_cast psiB_smooth f 1
  refine le_trans ?_ ((RH.WaveSystem.TrackJ1.mass_bound_even hs (slice_zeroB hf)).trans (h f).1)
  let G : ℂ → ℝ≥0∞ := fun z => ENNReal.ofReal (Y ^ 2) * ({z : ℂ | Y < z.im}.indicator (fun z => ‖psiB b f z‖ₑ ^ 2) z)
  have hS : MeasurableSet {z : ℍ | Y < z.im} := measurableSet_lt measurable_const continuous_im.measurable
  have hmeas : Measurable fun z : ℍ => ({z : ℂ | Y < z.im}.indicator (fun z => ‖psiB b f z‖ₑ ^ 2) (z : ℂ)) :=
    ((psiB_continuous f).measurable.enorm.pow_const 2).indicator hS
  have e : ENNReal.ofReal (Y ^ 2) * ∫⁻ z in RH.BilliardBound.cusp Y, ‖psiB b f z‖ₑ ^ 2 = ∫⁻ z : ℍ in tile, G z := by
    rw [lintegral_const_mul _ hmeas]
    congr 1
    rw [RH.BilliardBound.cusp, inter_comm, ← Measure.restrict_restrict hS, ← lintegral_indicator hS]
    rfl
  rw [e, lintegral_tile (hmeas.const_mul _)]
  refine setLIntegral_mono' RH.BilliardBound.measurableSet_table fun p hp => ?_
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

end RH.WaveSystem.Bump
