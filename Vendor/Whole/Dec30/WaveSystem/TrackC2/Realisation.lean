import Vendor.Whole.Dec30.WaveSystem.TrackC2.MSAbstract
import Vendor.Whole.Dec30.WaveSystem.TrackC2.MSKernel
import Vendor.Whole.Dec21.BilliardBound.Compact
import Vendor.Whole.Dec24.GravityLaw.WaveBasis.Laplacian
import Vendor.Whole.Dec24.GravityLaw.WeylLaw.Area
import Vendor.Nov07.EisensteinRung

/-!
# The Maass–Selberg realisation by the truncated Eisenstein series

Track C2 of the wave system, layer L2b: **`maassSelbergRealisation`**, `RH.EisensteinRung.MaassSelbergRealisation T` for every
`T ≥ 1`, realised in `H = L²(tile)` by `√2 · Λ^T E(·, s)`, the truncated Eisenstein series `truncEis T s`.

**Tree hits used by name.**

| file | name | statement |
|---|---|---|
| `Definitions/Def_RH_Rung_EisensteinRung.lean` | `MaassSelbergRealisation`, `msKernel` | the target |
| `Vendor/Nov07/EisensteinRung.lean` | `ms_line_nonneg_vendored` | the consumer: `MaassSelbergRealisation T`, `T > 0` ⇒ the line inequality |
| `Vendor/Whole/Dec21/BilliardBound/Operator.lean` | `H`, `inner_eq` | `L²(tile)`; its inner product as `∫_tile G F̄` |
| `Vendor/Whole/Dec21/BilliardBound/Compact.lean` | `coe_eq` | `z = z.re + i z.im` |
| `Vendor/Whole/Dec24/GravityLaw/WaveBasis/Laplacian.lean` | `RH.GravityLaw.WaveBasis.integral_tile` | `∫_tile G dμ = ∫_table y⁻² G(x + iy) dx dy` |
| `Vendor/Whole/Dec24/GravityLaw/WeylLaw/Area.lean` | `RH.GravityLaw.WeylLaw.area_tile` | the tile has area `π/6` |
| `Vendor/Whole/Dec30/WaveSystem/EisensteinLine.lean` | `completedZeta_ne_zero_of_one_le_re` | `Λ(2s) ≠ 0` for `Re s > ½` |
| `TrackC2/EisWave.lean`, `MSAbstract.lean`, `MSKernel.lean`, `Truncation.lean` | `wave_Es`, `ms_abstract`, `wr_ctE`, `lamT`, `bounded_lamT` | |

**The factor of the tile.** The tile is half of the `SL₂(ℤ)` domain (area `π/6` against `π/3`), and the `W`-invariant integrand
gives half the integral over the `SL₂(ℤ)` domain: `⟪Λ^T E_t, Λ^T E_s⟫_{L²(tile)} = ½ msKernel T s t` (`inner_truncEis`). So the
realising vectors are `U s = √2 · truncEis T s`.

**Here.**
* `truncC T s w = E(w, s) − 1_{Im w > T} (y^s + φ(s) y^{1−s})`, `memLp_truncC`: it is in `L²(tile)` (bounded on a set of finite
  area); **`truncEis T s : H`**, the truncated Eisenstein series, for `T ≥ 1`, `Re s > ½`, `Im s > 0` (`0` elsewhere).
* **`inner_truncEis`**: `⟪truncEis T t, truncEis T s⟫ = ½ msKernel T s t`.
* **`maassSelbergRealisation`**: `∀ T ≥ 1, MaassSelbergRealisation T`.
* **`ms_line_nonneg`**: the consumer's line inequality, now unconditional for `T ≥ 1`.

**What it teaches.** The Maass–Selberg kernel is a Gram kernel of actual vectors: the truncated Eisenstein series of the space of
lattices, cut at height `T`, are square-integrable on the table, and their inner products are read off the cusp alone. So
positivity of `‖Λ^T E(·, σ + ir)‖²` as `σ → ½⁺` becomes the line inequality of `ms_line_nonneg_vendored` with no hypothesis: on
the critical line, `2 log T + 4 Re Λ'/Λ(1 + 2ir)` plus a bounded oscillation is nonnegative.

**What is not here.** Heights `0 < T < 1` (the table is not a half strip below height `1`); the continuous spectrum
(Roelcke–Selberg, layer 2c).
-/

set_option autoImplicit false

noncomputable section

namespace RH.WaveSystem.TrackC2

open Complex MeasureTheory Set Filter
open UpperHalfPlane hiding I
open scoped Topology Real ComplexConjugate
open RH.BilliardBound (H tile table upper measurableSet_tile inner_eq coe_eq)

/-! ## 1. The region -/

theorem region_ne {s : ℂ} (hs : 1 / 2 < s.re) (hs' : 0 < s.im) :
    s ≠ 0 ∧ s ≠ 1 / 2 ∧ s ≠ 1 ∧ completedRiemannZeta (2 * s) ≠ 0 := by
  refine ⟨fun h => by rw [h] at hs'; simp at hs', fun h => by rw [h] at hs'; simp at hs',
    fun h => by rw [h] at hs'; simp at hs', RH.WaveSystem.completedZeta_ne_zero_of_one_le_re ?_⟩
  simp only [Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat, zero_mul, sub_zero]
  linarith

theorem wave_of_region {s : ℂ} (hs : 1 / 2 < s.re) (hs' : 0 < s.im) :
    Wave (Es s) (s * (1 - s)) (ctE s) (ctE' s) :=
  wave_Es (region_ne hs hs').1 (region_ne hs hs').2.1 (region_ne hs hs').2.2.1 (region_ne hs hs').2.2.2

/-! ## 2. The truncated Eisenstein series in `L²(tile)` -/

/-- `Λ^T E(w, s) = E(w, s) − 1_{Im w > T} (y^s + φ(s) y^{1−s})`. -/
def truncC (T : ℝ) (s : ℂ) (w : ℂ) : ℂ := Es s w - if T < w.im then ctE s w.im else 0

theorem truncC_pt (T : ℝ) (s : ℂ) (p : ℝ × ℝ) : truncC T s (p.1 + p.2 * I) = lamT T (Es s) (ctE s) p := by
  have h2 : ((p.1 : ℂ) + (p.2 : ℂ) * I).im = p.2 := by simp
  simp only [truncC, lamT, h2, fv, above, Set.indicator_apply, Set.mem_setOf_eq]

theorem truncC_coe (T : ℝ) (s : ℂ) (z : ℍ) : truncC T s z = lamT T (Es s) (ctE s) (z.re, z.im) := by
  rw [← coe_eq z, truncC_pt]

theorem mem_table_of_tile {z : ℍ} (hz : z ∈ tile) : (z.re, z.im) ∈ table := by
  refine ⟨hz.1, hz.2.1, z.im_pos, ?_⟩
  have := hz.2.2
  rw [Complex.normSq_apply] at this
  show 1 < z.re ^ 2 + z.im ^ 2
  have e1 : (z : ℂ).re = z.re := rfl
  have e2 : (z : ℂ).im = z.im := rfl
  rw [e1, e2] at this
  nlinarith

theorem volume_tile_ne_top : (volume : Measure ℍ) tile ≠ ⊤ := by
  rw [RH.GravityLaw.WeylLaw.area_tile]; exact ENNReal.ofReal_ne_top

/-- **The truncated Eisenstein series is square-integrable on the tile**: it is bounded and the tile has finite area. -/
theorem memLp_truncC {s : ℂ} (hw : Wave (Es s) (s * (1 - s)) (ctE s) (ctE' s)) {T : ℝ} (hT : 1 ≤ T) :
    MemLp (fun z : ℍ => truncC T s z) 2 ((volume : Measure ℍ).restrict tile) := by
  obtain ⟨M, hM⟩ := bounded_lamT hw hT
  haveI : IsFiniteMeasure ((volume : Measure ℍ).restrict tile) := isFiniteMeasure_restrict.2 volume_tile_ne_top
  refine MemLp.of_bound ?_ M ?_
  · have hc : Continuous fun z : ℍ => Es s z := by
      rw [← continuousOn_univ]
      exact hw.cont.comp continuous_coe.continuousOn fun z _ => z.im_pos
    have him : Measurable fun z : ℍ => (z : ℂ).im := (Complex.continuous_im.comp continuous_coe).measurable
    have hm : Measurable fun z : ℍ => (if T < (z : ℂ).im then ctE s (z : ℂ).im else 0) :=
      Measurable.ite (measurableSet_lt measurable_const him) ((measurable_ctE s).comp him) measurable_const
    exact (hc.measurable.sub hm).aestronglyMeasurable
  · filter_upwards [ae_restrict_mem measurableSet_tile] with z hz
    rw [truncC_coe]
    exact hM _ (mem_table_of_tile hz)

open Classical in
/-- **The truncated Eisenstein series** `Λ^T E(·, s)` as an element of `L²(tile)`, for `T ≥ 1`, `Re s > ½`, `Im s > 0`
(`0` elsewhere). -/
def truncEis (T : ℝ) (s : ℂ) : H :=
  if h : 1 ≤ T ∧ 1 / 2 < s.re ∧ 0 < s.im then (memLp_truncC (wave_of_region h.2.1 h.2.2) h.1).toLp _ else 0

theorem truncEis_ae {T : ℝ} (hT : 1 ≤ T) {s : ℂ} (hs : 1 / 2 < s.re) (hs' : 0 < s.im) :
    (truncEis T s : ℍ → ℂ) =ᵐ[volume.restrict tile] fun z => truncC T s z := by
  rw [truncEis, dif_pos ⟨hT, hs, hs'⟩]
  exact MemLp.coeFn_toLp _

/-! ## 3. Maass–Selberg -/

/-- **The Gram kernel of the truncated Eisenstein series on the tile** is half the Maass–Selberg kernel. -/
theorem inner_truncEis {T : ℝ} (hT : 1 ≤ T) {s t : ℂ} (hs : 1 / 2 < s.re) (hs' : 0 < s.im) (ht : 1 / 2 < t.re)
    (ht' : 0 < t.im) : inner ℂ (truncEis T t) (truncEis T s) = (1 / 2) * RH.EisensteinRung.msKernel T s t := by
  rw [inner_eq _ _ (truncEis_ae hT ht ht') (truncEis_ae hT hs hs'),
    RH.GravityLaw.WaveBasis.integral_tile (fun w => truncC T s w * conj (truncC T t w))]
  simp_rw [truncC_pt]
  change ∫ p in table, dens T (Es s) (Es t) (ctE s) (ctE t) p = _
  have h1 : s - conj t ≠ 0 := by
    intro h
    have := congrArg Complex.im h
    simp only [Complex.sub_im, Complex.conj_im, Complex.zero_im] at this
    linarith
  have h2 : s + conj t - 1 ≠ 0 := by
    intro h
    have := congrArg Complex.re h
    simp only [Complex.sub_re, Complex.add_re, Complex.conj_re, Complex.one_re, Complex.zero_re] at this
    linarith
  have hne : s * (1 - s) - conj (t * (1 - t)) ≠ 0 := by
    have e : s * (1 - s) - conj (t * (1 - t)) = -((s - conj t) * (s + conj t - 1)) := by
      simp only [map_mul, map_sub, map_one]; ring
    rw [e, neg_ne_zero]
    exact mul_ne_zero h1 h2
  have hms := ms_abstract (wave_of_region hs hs') (wave_of_region ht ht') hT
  rw [wr_ctE (by linarith) h1 h2] at hms
  exact mul_left_cancel₀ hne hms

/-- **The Maass–Selberg realisation at every height `T ≥ 1`**, by the truncated Eisenstein series `√2 · Λ^T E(·, s)` in
`L²(tile)`. -/
theorem maassSelbergRealisation (T : ℝ) (hT : 1 ≤ T) : RH.EisensteinRung.MaassSelbergRealisation T := by
  refine ⟨H, inferInstance, inferInstance, fun s => ((Real.sqrt 2 : ℝ) : ℂ) • truncEis T s,
    fun s t hs hs' ht ht' => ?_⟩
  rw [inner_smul_left, inner_smul_right, inner_truncEis hT hs hs' ht ht', Complex.conj_ofReal]
  have h2 : ((Real.sqrt 2 : ℝ) : ℂ) * ((Real.sqrt 2 : ℝ) : ℂ) = 2 := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]; norm_num
  linear_combination ((1 / 2) * RH.EisensteinRung.msKernel T s t) * h2

open RH.TriangleGeometric.Scattering (Lam phi) in
/-- **The Maass–Selberg line inequality, unconditionally**, at every height `T ≥ 1` and every `r > 0`:
`0 ≤ 2 log T + 4 Re Λ'/Λ(1 + 2ir) + Re[(φ̄ T^{2ir} − φ T^{−2ir})/(2ir)]`, `φ = φ(½ + ir)`. -/
theorem ms_line_nonneg {T : ℝ} (hT : 1 ≤ T) {r : ℝ} (hr : 0 < r) :
    0 ≤ 2 * Real.log T + 4 * (logDeriv Lam (1 + 2 * r * I)).re
      + ((conj (phi ((1 / 2 : ℂ) + r * I)) * (T : ℂ) ^ (2 * r * I)
          - phi ((1 / 2 : ℂ) + r * I) * (T : ℂ) ^ (-(2 * r * I))) / (2 * r * I)).re :=
  RH.EisensteinRung.ms_line_nonneg_vendored (by linarith) (maassSelbergRealisation T hT) hr

end RH.WaveSystem.TrackC2
