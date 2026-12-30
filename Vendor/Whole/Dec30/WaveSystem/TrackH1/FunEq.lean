import Vendor.Whole.Dec30.WaveSystem.TrackB.Translation
import Vendor.Nov02.BKBoundary

/-!
# Wave system, layer L5, Track H1, module 2: the exponential functional equation on a half-line

**Hits used by name** (found-table in module 1).
* `TrackB/Translation.lean`: **`ae_comp_sub`** (a.e. statements pull back along `u ↦ u − t`).
* `Vendor/Nov02/BKBoundary.lean`: **`RH.BerryKeating.Boundary.not_memLp_of_ge_one`** (norm `≥ 1` on a set of infinite measure
  is not `L²`).
* Mathlib: `Measure.ae_ae_comm` (Fubini for a.e. statements), `MeasurableSet.imp`, `measurableSet_eq_fun`,
  `Measure.exists_mem_of_measure_ne_zero_of_ae`, `Measure.measurePreserving_sub_left`, `Real.volume_Iio`.

## Here

* **`exists_const_of_shift`**: if `f` is measurable and, for every `τ ≥ 0`, `f(u − τ) = e^{μτ} f(u)` for a.e. `u < 0`, then
  `f(u) = C e^{−μu}` for a.e. `u < 0`. Proof: the hypothesis holds for a.e. `(τ, u)` in the quadrant, so by Fubini
  (`ae_ae_comm`) there is `u₀ < 0` with `f(u₀ − τ) = e^{μτ} f(u₀)` for a.e. `τ ≥ 0`: `f = C e^{−μv}` a.e. on `v ≤ u₀`. The
  hypothesis at the one shift `τ = −u₀` carries this to all of `u < 0`. No derivative and no test function: the
  du Bois-Reymond route (`dbr`) is not needed.
* **`re_neg_of_memLp`**: if `f ∈ L²(ℝ)` and `f = C e^{−μu}` a.e. on `u < 0` with `C ≠ 0`, then `Re μ < 0` (for `Re μ ≥ 0`,
  `|e^{−μu}| ≥ 1` on `u < 0`, which has infinite measure).

## What is not here

The surface (module 3 applies both lemmas to `f = outRep x` for an eigenvector `x` of `Z`).
-/

set_option autoImplicit false

noncomputable section

namespace RH.WaveSystem.TrackH1

open MeasureTheory Set Filter Complex

/-- **The exponential functional equation on `u < 0`.** If `f` is measurable and, for every `τ ≥ 0`,
`f(u − τ) = e^{μτ} f(u)` for a.e. `u < 0`, then `f = C e^{−μu}` a.e. on `u < 0`. -/
theorem exists_const_of_shift {f : ℝ → ℂ} (hf : Measurable f) {μ : ℂ}
    (h : ∀ τ : ℝ, 0 ≤ τ → ∀ᵐ u ∂(volume : Measure ℝ), u < 0 → f (u - τ) = cexp (μ * τ) * f u) :
    ∃ C : ℂ, ∀ᵐ u ∂(volume : Measure ℝ), u < 0 → f u = C * cexp (-(μ * u)) := by
  -- the statement in the two variables `(τ, u)`
  let p : ℝ → ℝ → Prop := fun τ u => 0 ≤ τ → u < 0 → f (u - τ) = cexp (μ * τ) * f u
  have hmeas : MeasurableSet {q : ℝ × ℝ | p q.1 q.2} := by
    refine MeasurableSet.imp (measurableSet_le measurable_const measurable_fst) ?_
    refine MeasurableSet.imp (measurableSet_lt measurable_snd measurable_const) ?_
    exact measurableSet_eq_fun (hf.comp (measurable_snd.sub measurable_fst))
      ((Complex.measurable_exp.comp (measurable_const.mul (Complex.measurable_ofReal.comp measurable_fst))).mul
        (hf.comp measurable_snd))
  have h1 : ∀ᵐ τ ∂(volume : Measure ℝ), ∀ᵐ u ∂(volume : Measure ℝ), p τ u := by
    refine ae_of_all _ fun τ => ?_
    by_cases hτ : 0 ≤ τ
    · filter_upwards [h τ hτ] with u hu _ using hu
    · exact ae_of_all _ fun u h0 => absurd h0 hτ
  have h2 : ∀ᵐ u ∂(volume : Measure ℝ), ∀ᵐ τ ∂(volume : Measure ℝ), p τ u := (Measure.ae_ae_comm hmeas).1 h1
  -- a good point `u₀ < 0`
  obtain ⟨u₀, hu₀, hgood⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae (s := Iio (0 : ℝ))
    (by rw [Real.volume_Iio]; exact ENNReal.top_ne_zero) (ae_restrict_of_ae h2)
  have hu₀' : u₀ < 0 := hu₀
  set C : ℂ := cexp (μ * u₀) * f u₀ with hC
  -- on `v ≤ u₀`: `f v = e^{μ(u₀ − v)} f(u₀) = C e^{−μv}`
  have h3 : ∀ᵐ v ∂(volume : Measure ℝ), v ≤ u₀ → f v = C * cexp (-(μ * v)) := by
    have h4 := (volume.measurePreserving_sub_left u₀).quasiMeasurePreserving.ae hgood
    filter_upwards [h4] with v hv hvle
    have e := hv (by linarith) hu₀'
    rw [sub_sub_cancel] at e
    rw [e, hC, mul_assoc, mul_comm (f u₀), ← mul_assoc, ← Complex.exp_add]
    congr 2
    push_cast
    ring
  -- all of `u < 0`, by the hypothesis at `τ = −u₀`
  refine ⟨C, ?_⟩
  filter_upwards [h (-u₀) (by linarith), TrackB.ae_comp_sub (-u₀) h3] with u hu4 hu5 hu
  have e1 := hu4 hu
  have e2 := hu5 (by linarith)
  have e3 : cexp (-(μ * ((u - -u₀ : ℝ) : ℂ))) = cexp (μ * ((-u₀ : ℝ) : ℂ)) * cexp (-(μ * (u : ℂ))) := by
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  apply mul_left_cancel₀ (Complex.exp_ne_zero (μ * ((-u₀ : ℝ) : ℂ)))
  rw [← e1, e2, e3]
  ring

/-- **Exponentials growing to the left are not `L²`**: if `f ∈ L²(ℝ)` and `f = C e^{−μu}` a.e. on `u < 0` with `C ≠ 0`, then
`Re μ < 0`. -/
theorem re_neg_of_memLp {f : ℝ → ℂ} (hf : MemLp f 2 volume) {μ C : ℂ} (hC : C ≠ 0)
    (h : ∀ᵐ u ∂(volume : Measure ℝ), u < 0 → f u = C * cexp (-(μ * u))) : μ.re < 0 := by
  by_contra hμ
  push Not at hμ
  have hm : MemLp (fun u : ℝ => cexp (-(μ * u))) 2 (volume.restrict (Iio 0)) := by
    have h1 : MemLp (fun u => C⁻¹ * f u) 2 (volume.restrict (Iio 0)) := (hf.const_mul C⁻¹).restrict (Iio 0)
    refine h1.ae_eq ?_
    filter_upwards [ae_restrict_mem measurableSet_Iio, ae_restrict_of_ae h] with u hu hfu
    rw [hfu hu, ← mul_assoc, inv_mul_cancel₀ hC, one_mul]
  refine RH.BerryKeating.Boundary.not_memLp_of_ge_one (U := Iio 0) subset_rfl measurableSet_Iio Real.volume_Iio
    (fun u hu => ?_) hm
  have hu' : u < 0 := hu
  rw [Complex.norm_exp]
  apply Real.one_le_exp
  have e : (-(μ * (u : ℂ))).re = -(μ.re * u) := by simp [Complex.mul_re]
  rw [e]
  nlinarith

end RH.WaveSystem.TrackH1
