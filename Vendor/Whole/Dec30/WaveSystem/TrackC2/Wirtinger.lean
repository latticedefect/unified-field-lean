import Vendor.Whole.Dec24.GravityLaw.WeylLaw.Parseval

/-!
# Wirtinger's inequality for the Neumann problem on an interval

Track C2 of the wave system, layer L2a, step 3: the zero-mean slice inequality that replaces the Dirichlet slice inequality
`RH.BilliardBound.slice_lintegral` in the cusp of the even sector.

**Tree hits used by name.**

| file | name | statement |
|---|---|---|
| `Vendor/Whole/Dec24/GravityLaw/WeylLaw/Parseval.lean` | `Pars`, `pars_cos`, `pars_sin`, `by_parts`, `wt`, `cs`, `sn` | Parseval for `cos(mπ(x−a)/h)` and `sin(mπ(x−a)/h)` on `(a, a+h)`; `∫ u′ sin = −(mπ/h) ∫ u cos` |
| `Vendor/Whole/Dec21/BilliardBound/Slice.lean` | `slice_lintegral` | the Dirichlet version (`f = 0` at one end), `c ≤ (π/(b−a))²`: read, a template only |

**Here.** **`wirtinger`**: for `f` continuous on `[a, a + h]`, differentiable inside with `f′ ∈ L²`, and `∫_a^{a+h} f = 0`,
`(π/h)² ∫ |f|² ≤ ∫ |f′|²`. **`wirtinger_half`**: on `(0, ½)`, `4π² ∫ |f|² ≤ ∫ |f′|²`. No boundary condition on `f`: the cosines
are the Neumann basis, and the zero mean removes the constant mode.

**What is not here.** Its use in the cusp tail bound of `KopE` (step 4, not done).
-/

set_option autoImplicit false

namespace RH.WaveSystem.TrackC2

open MeasureTheory Set Real RH.GravityLaw.WeylLaw

open scoped ENNReal

/-- **Wirtinger's inequality, Neumann form.** -/
theorem wirtinger {a h : ℝ} (hh : 0 < h) {f f' : ℝ → ℂ} (hf : ContinuousOn f (Icc a (a + h)))
    (hd : ∀ x ∈ Ioo a (a + h), HasDerivAt f (f' x) x) (hf' : MemLp f' 2 (volume.restrict (Ioo a (a + h))))
    (h0 : ∫ x in Ioo a (a + h), f x = 0) :
    ENNReal.ofReal ((π / h) ^ 2) * ∫⁻ x in Ioo a (a + h), ‖f x‖ₑ ^ 2 ≤ ∫⁻ x in Ioo a (a + h), ‖f' x‖ₑ ^ 2 := by
  haveI : IsFiniteMeasure (volume.restrict (Ioo a (a + h))) := by
    refine isFiniteMeasure_restrict.2 ?_
    rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top
  have hfm : MemLp f 2 (volume.restrict (Ioo a (a + h))) := by
    obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hf
    refine MemLp.of_bound ((hf.mono Ioo_subset_Icc_self).aestronglyMeasurable measurableSet_Ioo) M ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx using hM x (Ioo_subset_Icc_self hx)
  have hi' : IntegrableOn f' (Ioo a (a + h)) := hf'.integrable one_le_two
  rw [pars_cos hh f hfm, pars_sin hh f' hf', ← ENNReal.tsum_mul_left]
  refine ENNReal.tsum_le_tsum fun m => ?_
  have hbp := by_parts hh (s := ∅) countable_empty hf (fun x hx => hd x hx.1) hi' m
  rw [hbp, enorm_mul, mul_pow]
  dsimp only
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · have : ∫ x in Ioo a (a + h), f x * (cs a h 0 x : ℂ) = 0 := by
      simp only [cs, Nat.cast_zero, zero_mul, zero_div, Real.cos_zero, Complex.ofReal_one, mul_one]
      exact h0
    rw [this]
    simp
  · have hB : ENNReal.ofReal ((π / h) ^ 2) ≤ ‖-(((m * π / h : ℝ)) : ℂ)‖ₑ ^ 2 := by
      rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _)]
      refine ENNReal.ofReal_le_ofReal ?_
      rw [norm_neg, Complex.norm_real, Real.norm_eq_abs, sq_abs]
      have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
      have : π / h ≤ m * π / h := by
        rw [mul_div_assoc]
        exact le_mul_of_one_le_left (by positivity) hm1
      exact pow_le_pow_left₀ (by positivity) this 2
    calc ENNReal.ofReal ((π / h) ^ 2) * (ENNReal.ofReal (wt h m) * ‖∫ x in Ioo a (a + h), f x * (cs a h m x : ℂ)‖ₑ ^ 2)
        = ENNReal.ofReal (wt h m) * (ENNReal.ofReal ((π / h) ^ 2) *
            ‖∫ x in Ioo a (a + h), f x * (cs a h m x : ℂ)‖ₑ ^ 2) := by ring
      _ ≤ ENNReal.ofReal (wt h m) * (‖-(((m * π / h : ℝ)) : ℂ)‖ₑ ^ 2 *
            ‖∫ x in Ioo a (a + h), f x * (cs a h m x : ℂ)‖ₑ ^ 2) := by gcongr

/-- **Wirtinger's inequality on half a period**: `4π² ∫₀^{½} |f|² ≤ ∫₀^{½} |f′|²` for zero-mean `f`. -/
theorem wirtinger_half {f f' : ℝ → ℂ} (hf : ContinuousOn f (Icc 0 (1 / 2)))
    (hd : ∀ x ∈ Ioo (0 : ℝ) (1 / 2), HasDerivAt f (f' x) x) (hf' : MemLp f' 2 (volume.restrict (Ioo (0 : ℝ) (1 / 2))))
    (h0 : ∫ x in Ioo (0 : ℝ) (1 / 2), f x = 0) :
    ENNReal.ofReal (4 * π ^ 2) * ∫⁻ x in Ioo (0 : ℝ) (1 / 2), ‖f x‖ₑ ^ 2 ≤ ∫⁻ x in Ioo (0 : ℝ) (1 / 2), ‖f' x‖ₑ ^ 2 := by
  have e : (0 : ℝ) + 1 / 2 = 1 / 2 := by norm_num
  have h := wirtinger (a := 0) (h := 1 / 2) (by norm_num) (f := f) (f' := f') (by rwa [e]) (by rwa [e])
    (by rwa [e]) (by rwa [e])
  rw [e] at h
  have h4 : (π / (1 / 2)) ^ 2 = 4 * π ^ 2 := by ring
  rwa [h4] at h

end RH.WaveSystem.TrackC2
