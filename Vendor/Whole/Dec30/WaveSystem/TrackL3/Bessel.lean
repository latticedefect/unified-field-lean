import Vendor.Whole.Dec30.WaveSystem.TrackL3.Bound

/-!
# Track L3, module 6: the Bessel step

Wave plan, section "L6: Selberg's even count", step 3 (L6c). Found-table: `Uniform.lean`.

**Tree hits used by name here.** `RH.BilliardBound.inner_eq` (the inner product of `L²(tile)` as `∫_tile g conj f`),
`TrackC2.truncC`, `TrackC2.Es_coe`, `RH.WaveSystem.eisCont`; module 2: `truncLine`, `truncLine_ae`,
`norm_truncLine_sq_real`; module 5: `integral_norm_truncLine_sq_le`, `intervalIntegrable_norm_truncLine_sq`. Mathlib:
`Orthonormal.sum_inner_products_le` (Bessel), `MeasureTheory.Measure.ae_ne`.

**Here.** Fix `a ≥ 1`.
* `pairE f s = ∫_tile E(z, s) conj f(z) dμ(z)`, the pairing `⟪f, E(·, s)⟫` of `f ∈ L²(tile)` with the untruncated Eisenstein
  series (which is not in `L²`); `BelowHeight a f`: `f = 0` a.e. on the part of the tile above height `a`.
* **`pairE_eq_inner`**: for `f` below height `a` and `t ≠ 0`, `⟪f, E(·, ½ + it)⟫ = ⟪f, Λ^a E(·, ½ + it)⟫`: the truncation only
  changes the series above height `a`.
* **`bessel_truncLine`**: for an orthonormal family `(f_i)` below height `a`, `Σ_i |⟪f_i, E(·, ½ + it)⟫|² ≤ ‖Λ^a E(·, ½ + it)‖²`;
  `bessel_line`: `≤ log a + 2 Re Λ′/Λ(1 + 2it) + ½ Re osc`.
* **`integral_bessel_le`**: one `C` (depending only on `a`) with, for every `T ≥ 8` and every finite orthonormal family below
  height `a` whose `t ↦ Σ_i |⟪f_i, E(·, ½ + it)⟫|²` is integrable on `[−T, T]`,
  `∫_{−T}^{T} Σ_i |⟪f_i, E(·, ½ + it)⟫|² dt ≤ C T log T`.

**What it teaches.** Below the truncation height the Eisenstein series and its truncation are the same function, so every
family of modes living there sees the continuous spectrum only through one vector `Λ^a E(·, ½ + it)` per `t`, of norm
`≪ log t` on average: the continuous spectrum can carry at most `≪ T log T` of an orthonormal family up to energy `T²`.
-/

set_option autoImplicit false

noncomputable section

namespace RH.WaveSystem.TrackL3

open Complex MeasureTheory Set Filter
open UpperHalfPlane hiding I
open scoped ComplexConjugate InnerProductSpace
open RH.BilliardBound (H tile inner_eq)
open RH.WaveSystem.TrackC2 (Es ctE truncC)
open RH.TriangleGeometric.Scattering (Lam)

/-- The pairing `⟪f, E(·, s)⟫ = ∫_tile E(z, s) conj f(z) dμ(z)` of `f ∈ L²(tile)` with the Eisenstein series. -/
def pairE (f : H) (s : ℂ) : ℂ := ∫ z in tile, RH.WaveSystem.eisCont z s * conj ((f : ℍ → ℂ) z)

/-- `f` vanishes (a.e.) on the part of the tile above height `a`. -/
def BelowHeight (a : ℝ) (f : H) : Prop := ∀ᵐ z ∂(volume.restrict tile), a < z.im → (f : ℍ → ℂ) z = 0

/-- **Below height `a` the truncation changes nothing**: `⟪f, E(·, ½ + it)⟫ = ⟪f, Λ^a E(·, ½ + it)⟫`. -/
theorem pairE_eq_inner {a : ℝ} (ha : 1 ≤ a) {t : ℝ} (ht : t ≠ 0) {f : H} (hf : BelowHeight a f) :
    pairE f ((1 / 2 : ℂ) + t * I) = ⟪f, truncLine a t⟫_ℂ := by
  rw [inner_eq f (truncLine a t) Filter.EventuallyEq.rfl (truncLine_ae ha ht), pairE]
  refine integral_congr_ae ?_
  filter_upwards [hf] with z hz
  by_cases h : a < z.im
  · rw [hz h, map_zero, mul_zero, mul_zero]
  · have h' : ¬ a < (z : ℂ).im := by rwa [UpperHalfPlane.coe_im]
    simp only [truncC, if_neg h', sub_zero, RH.WaveSystem.TrackC2.Es_coe]

/-- **Bessel against the truncated Eisenstein series**: for an orthonormal family `(f_i)` below height `a`,
`Σ_i |⟪f_i, E(·, ½ + it)⟫|² ≤ ‖Λ^a E(·, ½ + it)‖²`. -/
theorem bessel_truncLine {a : ℝ} (ha : 1 ≤ a) {t : ℝ} (ht : t ≠ 0) {ι : Type*} (s : Finset ι) {f : ι → H}
    (hon : Orthonormal ℂ f) (hf : ∀ i, BelowHeight a (f i)) :
    ∑ i ∈ s, ‖pairE (f i) ((1 / 2 : ℂ) + t * I)‖ ^ 2 ≤ ‖truncLine a t‖ ^ 2 := by
  simp_rw [pairE_eq_inner ha ht (hf _)]
  exact hon.sum_inner_products_le (truncLine a t)

/-- Bessel with Maass–Selberg on the line: `Σ_i |⟪f_i, E(·, ½ + it)⟫|² ≤ log a + 2 Re Λ′/Λ(1 + 2it) + ½ Re osc`. -/
theorem bessel_line {a : ℝ} (ha : 1 ≤ a) {t : ℝ} (ht : t ≠ 0) {ι : Type*} (s : Finset ι) {f : ι → H}
    (hon : Orthonormal ℂ f) (hf : ∀ i, BelowHeight a (f i)) :
    ∑ i ∈ s, ‖pairE (f i) ((1 / 2 : ℂ) + t * I)‖ ^ 2 ≤
      Real.log a + 2 * (logDeriv Lam (1 + 2 * t * I)).re + (1 / 2) * (osc a t).re :=
  (bessel_truncLine ha ht s hon hf).trans (norm_truncLine_sq_real ha ht).le

/-- **The integrated Bessel bound**: one `C`, depending only on `a`, with, for every `T ≥ 8` and every finite orthonormal family
below height `a` whose `t ↦ Σ_i |⟪f_i, E(·, ½ + it)⟫|²` is integrable on `[−T, T]`:
`∫_{−T}^{T} Σ_i |⟪f_i, E(·, ½ + it)⟫|² dt ≤ C T log T`. -/
theorem integral_bessel_le {a : ℝ} (ha : 1 ≤ a) : ∃ C : ℝ, ∀ T : ℝ, 8 ≤ T → ∀ {ι : Type} (s : Finset ι) (f : ι → H),
    Orthonormal ℂ f → (∀ i, BelowHeight a (f i)) →
    IntervalIntegrable (fun t : ℝ => ∑ i ∈ s, ‖pairE (f i) ((1 / 2 : ℂ) + t * I)‖ ^ 2) volume (-T) T →
    ∫ t in (-T)..T, ∑ i ∈ s, ‖pairE (f i) ((1 / 2 : ℂ) + t * I)‖ ^ 2 ≤ C * T * Real.log T := by
  obtain ⟨C, hC⟩ := integral_norm_truncLine_sq_le ha
  refine ⟨C, fun T hT ι s f hon hf hint => ?_⟩
  obtain ⟨hi, hb⟩ := hC T hT
  refine le_trans ?_ hb
  refine intervalIntegral.integral_mono_ae (by linarith) hint hi ?_
  filter_upwards [MeasureTheory.Measure.ae_ne volume (0 : ℝ)] with t ht
  exact bessel_truncLine ha ht s hon hf

end RH.WaveSystem.TrackL3
