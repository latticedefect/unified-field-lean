import Vendor.Whole.Jan01.ShrinkingPair.Holonomy
import Mathlib.Analysis.Calculus.LogDeriv
import Mathlib.Analysis.Complex.CauchyIntegral

/-!
# The gravitational field of a function: bodies at its zeros

`RH.ShrinkingPair.SideBySide` has any number of bodies side by side at the speed of light, an exact solution of Einstein's equations, with the field `Σ −8 μ_j log|ζ − a_j|`. Such a sum is the logarithm of one function. Here the function comes first.

* `zeroField f`: the field `−8 log |f(ζ)|` of an entire function `f`. **`force_zeroField`**: its force is `−8 f′/f`.
* **`empty_off_zeros`**: space is empty, in Einstein's exact equations, wherever `f` is not zero. So the bodies are the zeros of `f`, also when there are infinitely many.
* **`zeroField_prod`**: for a product of powers of `ζ − a_j` it is the field of `RH.ShrinkingPair.SideBySide.bodies`, with the multiplicities as energies.
* **`still_iff`**: off the zeros, a body at rest stays at rest exactly where `f′ = 0`: there the pulls of all the zeros cancel.

**What it teaches.** The places where such a field is dark are the zeros of the derivative.

**Triviality check.** `empty_off_zeros` is the tree's `empty_iff_holomorphic` with `f′/f` holomorphic, and `still_iff` is the tree's `fall_iff`, as `rest_iff_dark` is for finitely many bodies. New is that the field is that of any entire function.
-/

set_option autoImplicit false

noncomputable section

namespace RH.NightSpace.ZeroField

open Filter Topology RH.GravityLaw RH.GravityLaw.Calculus RH.GravityLaw.MyersPerryVacuum RH.GravityLaw.KerrGeodesic
open RH.ShrinkingPair.SideBySide RH.ShrinkingPair.Holonomy

/-- **The field of a function**: `−8 log |f(ζ)|`, the same at all times. -/
def zeroField (f : ℂ → ℂ) (w : ℝ × ℂ) : ℝ := -8 * Real.log ‖f w.2‖

variable {f : ℂ → ℂ}

theorem hasFDerivAt_zeroField {u : ℝ} {ζ : ℂ} (hf : DifferentiableAt ℂ f ζ) (h0 : f ζ ≠ 0) :
    DifferentiableAt ℝ (zeroField f) (u, ζ) ∧ ∀ d : ℝ × ℂ, fderiv ℝ (zeroField f) (u, ζ) d = -8 * (logDeriv f ζ * d.2).re := by
  have h1 : HasFDerivAt (fun w : ℝ × ℂ => f w.2)
      (((ContinuousLinearMap.toSpanSingleton ℂ (deriv f ζ)).restrictScalars ℝ).comp (ContinuousLinearMap.snd ℝ ℝ ℂ)) (u, ζ) :=
    HasFDerivAt.comp (g := f) (u, ζ) (hf.hasDerivAt.hasFDerivAt.restrictScalars ℝ) hasFDerivAt_snd
  have h2 := (HasFDerivAt.comp (g := fun ζ : ℂ => Real.log ‖ζ‖) (u, ζ) (log_fderiv h0).1.hasFDerivAt h1).const_mul (-8 : ℝ)
  refine ⟨h2.differentiableAt, fun d => ?_⟩
  have e : fderiv ℝ (zeroField f) (u, ζ) = _ := h2.fderiv
  rw [e]
  show -8 * fderiv ℝ (fun ζ : ℂ => Real.log ‖ζ‖) (f ζ) (d.2 • deriv f ζ) = _
  rw [(log_fderiv h0).2, logDeriv_apply, smul_eq_mul]
  congr 2; ring

/-- **The force of the field of `f` is `−8 f′/f`.** -/
theorem force_zeroField {u : ℝ} {ζ : ℂ} (hf : DifferentiableAt ℂ f ζ) (h0 : f ζ ≠ 0) : force (zeroField f) (u, ζ) = -8 * logDeriv f ζ := by
  obtain ⟨-, h⟩ := hasFDerivAt_zeroField (u := u) hf h0
  rw [force, h, h]
  apply Complex.ext <;> simp

/-- Everywhere off the zeros of `f`. -/
def offZeros (f : ℂ → ℂ) : Set (ℝ × ℂ) := {w | f w.2 ≠ 0}

theorem isOpen_offZeros (hf : Differentiable ℂ f) : IsOpen (offZeros f) := isOpen_ne_fun (hf.continuous.comp continuous_snd) continuous_const

theorem smooth_zeroField (hf : Differentiable ℂ f) : ∀ w ∈ offZeros f, ContDiffAt ℝ 2 (zeroField f) w := fun w hw => by
  have h1 : ContDiffAt ℝ 2 (fun w : ℝ × ℂ => f w.2) w := ((hf.contDiff (n := 2)).restrict_scalars ℝ).contDiffAt.comp w contDiffAt_snd
  exact contDiffAt_const.mul (((contDiffAt_norm ℝ hw).comp w h1).log (norm_ne_zero_iff.2 hw))

/-- **Empty space off the zeros**: Einstein's vacuum equations hold exactly, in the field of an entire function, wherever the function is not zero. -/
theorem empty_off_zeros (hf : Differentiable ℂ f) : IsVacuum (beam (zeroField f)) (see ⁻¹' offZeros f) := fun p hp => by
  refine (empty_iff_holomorphic (isOpen_offZeros hf) (smooth_zeroField hf) hp).2 ?_
  have h0 : f (see p).2 ≠ 0 := hp
  have e : (fun ζ => force (zeroField f) ((see p).1, ζ)) =ᶠ[𝓝 (see p).2] fun ζ => -8 * (deriv f ζ / f ζ) := by
    filter_upwards [hf.continuous.continuousAt.eventually_ne h0] with ζ hζ
    rw [force_zeroField (hf ζ) hζ, logDeriv_apply]
  refine DifferentiableAt.congr_of_eventuallyEq ?_ e
  exact ((hf.analyticAt _).deriv.differentiableAt.div (hf _) h0).const_mul _

/-- **Finitely many bodies are the field of a product**: the places are the zeros and the energies the multiplicities. -/
theorem zeroField_prod {ι : Type*} (s : Finset ι) (a : ι → ℂ) (m : ι → ℕ) {w : ℝ × ℂ} (hw : w ∈ off s a) :
    zeroField (fun ζ => ∏ j ∈ s, (ζ - a j) ^ m j) w = bodies s (fun j _ => (m j : ℝ)) a w := by
  have h : ∀ j ∈ s, ‖w.2 - a j‖ ^ m j ≠ 0 := fun j hj => pow_ne_zero _ (norm_ne_zero_iff.2 (sub_ne_zero.2 (hw j hj)))
  simp only [zeroField, bodies, norm_prod, norm_pow]
  rw [Real.log_prod h, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => by rw [Real.log_pow]; ring

/-- **A body at rest stays at rest exactly where the derivative is zero.** -/
theorem still_iff (hf : Differentiable ℂ f) {b : ℂ} (h0 : f b ≠ 0) : IsGeodesic (beam (zeroField f)) (still b) ↔ deriv f b = 0 := by
  have hd := fun t : ℝ => hasFDerivAt_zeroField (u := t) (hf b) h0
  have hg : against (![1, 0, 0, 0] : Coord 4) = 1 := by simp [against]
  have hc : ∀ t : ℝ, zeroField f (t, b) = zeroField f (0, b) := fun t => rfl
  have key : IsGeodesic (beam (zeroField f)) (still b) ↔ ∀ t, ∀ l, 1 / 2 * fderiv ℝ (zeroField f) (t, b) (see (Pi.single l 1)) = 0 := by
    refine forall_congr' fun t => ?_
    have h' : DifferentiableAt ℝ (zeroField f) (see (still b t)) := by rw [see_still]; exact (hd t).1
    refine (fall_iff h' (twice_still b t)).trans (forall_congr' fun l => ?_)
    simp only [see_still, vel_still, hg, hc, one_pow, mul_one]
    exact ⟨fun h => h.unique (hasDerivAt_const t _), fun h => by rw [h]; exact hasDerivAt_const t _⟩
  have z : deriv f b = 0 ↔ logDeriv f b = 0 := by rw [logDeriv_apply, div_eq_zero_iff, or_iff_left h0]
  rw [key, z]
  constructor
  · intro h
    have h2 := h 0 2
    have h3 := h 0 3
    rw [see_2, (hd 0).2] at h2
    rw [see_3, (hd 0).2] at h3
    simp at h2 h3
    exact Complex.ext h2 h3
  · intro h t l
    rw [(hd t).2, h, zero_mul, Complex.zero_re, mul_zero, mul_zero]

end RH.NightSpace.ZeroField

#print axioms RH.NightSpace.ZeroField.force_zeroField
#print axioms RH.NightSpace.ZeroField.empty_off_zeros
#print axioms RH.NightSpace.ZeroField.zeroField_prod
#print axioms RH.NightSpace.ZeroField.still_iff
