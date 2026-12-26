import Vendor.Whole.Dec24.GravityLaw.MyersPerryVacuum.HorizonFunction
import Vendor.Whole.Nov07.KerrComplexTime

/-!
# The temperature of a Myers–Perry hole, from its metric, for any spins

Tom, 2026-12-25: "keep chasing this, do the complex time for the holes".

The tree had the rates of rotation of a Myers–Perry horizon from the metric (`mpOm`, `omega_unique`), and its surface gravity `κ` as Myers and Perry's formula for equal spins
(`mpKappa`). Here `κ` comes from the metric, for any spins in any number `n` of planes.

At the horizon `r₀` the direction of time is `χ = ∂_t + Σ Ωᵢ ∂_φᵢ`. A little outside, its length gives the rate of a clock, `N² = −g(χ, χ)`, and `g_rr` the length of a step
outward. Light moving straight out has `dr/dt = N/√g_rr`, and near the horizon that is `2κ (r − r₀)`.

* `kap μ a r = (Π − μr)'/(2Π)`, `Π = ∏ (r² + aᵢ²)`.
* `generator_length`: the exact length of `χ` at every radius, with the fixed rates of the horizon.
* **`lapse_rate`**: `N²` leaves `0` at the rate `2κF`; `radial_rate`: `1/g_rr` leaves `0` at the rate `2κ/F`. Here `F` depends on the latitude.
* **`temperature_from_metric`**: `N²/(g_rr (r − r₀)²) → (2κ)²`. **`F` has gone**: the surface gravity is the same at every latitude, and there is one for all the planes of rotation
  together. (For this family this is the zeroth law of black holes.)
* `kap_kerr`: with one plane it is the tree's `κ₊` of Kerr. `kap_pos`: it is positive at a horizon that `Π − μr` leaves with a positive slope.

**Triviality check.** `temperature_from_metric` has content: the latitude drops out of a quotient of two components in both of which it stands, for unequal spins.

What is not here: that `κ/2π` is a temperature is Hawking's theorem; the tree has the factor for Kerr's waves (`Bogoliubov.lean`), not for these holes.
-/

set_option autoImplicit false

noncomputable section

namespace RH.HoleComplexTime

open RH.GravityLaw RH.GravityLaw.MyersPerryVacuum RH.QueensKerr
open Filter Topology

variable {n : ℕ}

/-- The surface gravity `(Π − μ r)'/(2Π)`. -/
def kap (μ : ℝ) (a : Fin n → ℝ) (r : ℝ) : ℝ := deriv (horizonFn μ a) r / (2 * ∏ i, (r ^ 2 + a i ^ 2))

/-! ## 1. The length of the horizon's direction of time -/

/-- **The exact length of `∂_t + Σ Ωᵢ ∂_φᵢ`** at the radius `r`, for any rates `Ω`, through their differences from the rates `mpOm a r` of that radius. -/
theorem generator_length (μ : ℝ) (a Ω : Fin n → ℝ) {r : ℝ} (hr : r ≠ 0) {m : Fin n → ℝ} {α : ℝ} (hu : ∑ i, m i ^ 2 + α ^ 2 = 1) :
    -myersPerry n μ a r m 1 0 (fun _ => 0) 0 Ω =
      horizonFn μ a r * ((mpF a r m + 2 * ∑ i, (Ω i - mpOm a r i) * (a i * m i ^ 2)) / ∏ i, (r ^ 2 + a i ^ 2)) -
        ∑ i, (Ω i - mpOm a r i) * ((Ω i - mpOm a r i) * ((r ^ 2 + a i ^ 2) * m i ^ 2)) -
          (∑ i, (Ω i - mpOm a r i) * (a i * m i ^ 2)) *
            ((∑ i, (Ω i - mpOm a r i) * (a i * m i ^ 2)) * (μ * r / ((∏ i, (r ^ 2 + a i ^ 2)) * mpF a r m))) := by
  have hP := fun j => (quadPos hr (a j)).ne'
  have hF := (mpF_pos (a := a) hr hu).ne'
  have hQ := prod_ne a hr
  have e4 : ∑ i, a i ^ 2 * m i ^ 2 / (r ^ 2 + a i ^ 2) = 1 - mpF a r m := by rw [mpF]; ring
  have e1 : ∑ i, a i * m i ^ 2 * Ω i = -(1 - mpF a r m) + ∑ i, (Ω i - mpOm a r i) * (a i * m i ^ 2) := by
    rw [← e4, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by have := hP i; rw [mpOm]; field_simp; ring
  have e2 : ∑ i, (r ^ 2 + a i ^ 2) * ((0 : ℝ) ^ 2 + m i ^ 2 * Ω i ^ 2) = (1 - mpF a r m) - 2 * ∑ i, (Ω i - mpOm a r i) * (a i * m i ^ 2) +
      ∑ i, (Ω i - mpOm a r i) * ((Ω i - mpOm a r i) * ((r ^ 2 + a i ^ 2) * m i ^ 2)) := by
    rw [← e4, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by have := hP i; rw [mpOm]; field_simp; ring
  rw [myersPerry, e1, e2, e4, horizonFn]
  generalize ∑ i, (Ω i - mpOm a r i) * (a i * m i ^ 2) = X
  generalize ∑ i, (Ω i - mpOm a r i) * ((Ω i - mpOm a r i) * ((r ^ 2 + a i ^ 2) * m i ^ 2)) = Y
  generalize (∏ i, (r ^ 2 + a i ^ 2)) = Q at *
  rw [show 1 - (1 - mpF a r m) = mpF a r m by ring]
  generalize mpF a r m = F at *
  field_simp
  ring

/-! ## 2. The two rates at the horizon -/

/-- A factor that vanishes at `x` needs only the continuity of the other. -/
theorem hasDerivAt_zero_mul {f g : ℝ → ℝ} {f' x : ℝ} (hf : HasDerivAt f f' x) (h0 : f x = 0) (hg : ContinuousAt g x) :
    HasDerivAt (fun y => f y * g y) (f' * g x) x := by
  rw [hasDerivAt_iff_tendsto_slope] at hf ⊢
  refine (hf.mul (hg.tendsto.mono_left nhdsWithin_le_nhds)).congr fun y => ?_
  rw [slope_def_field, slope_def_field, h0]
  ring

theorem horizonFn_hasDerivAt (μ : ℝ) (a : Fin n → ℝ) (r : ℝ) : HasDerivAt (horizonFn μ a) (deriv (horizonFn μ a) r) r := by
  have h : Differentiable ℝ (horizonFn μ a) :=
    ((contDiff_Pi a 1).differentiable (by norm_num)).sub (differentiable_id.const_mul μ)
  exact (h r).hasDerivAt

theorem mpF_continuousAt (a m : Fin n → ℝ) {r : ℝ} (hr : r ≠ 0) : ContinuousAt (fun r => mpF a r m) r := by
  unfold mpF
  refine continuousAt_const.sub (tendsto_finset_sum _ fun i _ => ?_)
  exact continuousAt_const.div (by fun_prop) (quadPos hr (a i)).ne'

theorem mpOm_differentiableAt (a : Fin n → ℝ) {r : ℝ} (hr : r ≠ 0) (i : Fin n) : DifferentiableAt ℝ (fun r => mpOm a r i) r := by
  unfold mpOm
  exact (differentiableAt_const _).div (by fun_prop) (quadPos hr (a i)).ne'

/-- **The clock of the horizon's direction starts at the rate `2κF`**: `N² = −g(χ, χ)` has the derivative `2κF` at the horizon. -/
theorem lapse_rate (μ : ℝ) (a : Fin n → ℝ) {r₀ : ℝ} (hr : r₀ ≠ 0) (hh : horizonFn μ a r₀ = 0) {m : Fin n → ℝ} {α : ℝ}
    (hu : ∑ i, m i ^ 2 + α ^ 2 = 1) :
    HasDerivAt (fun r => -myersPerry n μ a r m 1 0 (fun _ => 0) 0 (mpOm a r₀)) (2 * kap μ a r₀ * mpF a r₀ m) r₀ := by
  have hQ := prod_ne a hr
  have hF := (mpF_pos (a := a) hr hu).ne'
  have cP : ContinuousAt (fun r => ∏ i, (r ^ 2 + a i ^ 2)) r₀ := (contDiff_Pi a 0).continuous.continuousAt
  have cF := mpF_continuousAt a m hr
  have dδ : ∀ i, HasDerivAt (fun r => mpOm a r₀ i - mpOm a r i) (-deriv (fun r => mpOm a r i) r₀) r₀ := fun i =>
    ((mpOm_differentiableAt a hr i).hasDerivAt.const_sub _)
  have cδ : ∀ i, ContinuousAt (fun r => mpOm a r₀ i - mpOm a r i) r₀ := fun i => (dδ i).continuousAt
  have dX : HasDerivAt (fun r => ∑ i, (mpOm a r₀ i - mpOm a r i) * (a i * m i ^ 2)) (∑ i, -deriv (fun r => mpOm a r i) r₀ * (a i * m i ^ 2)) r₀ :=
    HasDerivAt.fun_sum fun i _ => (dδ i).mul_const _
  have X0 : ∑ i, (mpOm a r₀ i - mpOm a r₀ i) * (a i * m i ^ 2) = 0 := Finset.sum_eq_zero fun i _ => by rw [sub_self, zero_mul]
  have g1 : ContinuousAt (fun r => (mpF a r m + 2 * ∑ i, (mpOm a r₀ i - mpOm a r i) * (a i * m i ^ 2)) / ∏ i, (r ^ 2 + a i ^ 2)) r₀ :=
    (cF.add ((by fun_prop : ContinuousAt (fun _ : ℝ => (2 : ℝ)) r₀).mul dX.continuousAt)).div cP hQ
  have g3 : ContinuousAt (fun r => (∑ i, (mpOm a r₀ i - mpOm a r i) * (a i * m i ^ 2)) *
      (μ * r / ((∏ i, (r ^ 2 + a i ^ 2)) * mpF a r m))) r₀ :=
    dX.continuousAt.mul ((by fun_prop : ContinuousAt (fun r => μ * r) r₀).div (cP.mul cF) (mul_ne_zero hQ hF))
  have h1 := hasDerivAt_zero_mul (horizonFn_hasDerivAt μ a r₀) hh g1
  have h2 : HasDerivAt (fun r => ∑ i, (mpOm a r₀ i - mpOm a r i) * ((mpOm a r₀ i - mpOm a r i) * ((r ^ 2 + a i ^ 2) * m i ^ 2))) (∑ _i : Fin n, 0) r₀ := by
    refine HasDerivAt.fun_sum fun i _ => ?_
    have h := hasDerivAt_zero_mul (dδ i) (sub_self _) ((cδ i).mul (by fun_prop : ContinuousAt (fun r => (r ^ 2 + a i ^ 2) * m i ^ 2) r₀))
    refine h.congr_deriv ?_
    simp
  have h3 := hasDerivAt_zero_mul dX X0 g3
  refine (((h1.fun_sub h2).fun_sub h3).congr_of_eventuallyEq ?_).congr_deriv ?_
  · filter_upwards [isOpen_ne.mem_nhds hr] with r hr'
    exact generator_length μ a (mpOm a r₀) hr' hu
  · simp only [X0, mul_zero, add_zero, zero_mul, Finset.sum_const_zero, sub_zero, kap]
    field_simp

/-- **The step outward**: `1/g_rr` has the derivative `2κ/F` at the horizon. -/
theorem radial_rate (μ : ℝ) (a : Fin n → ℝ) {r₀ : ℝ} (hr : r₀ ≠ 0) (hh : horizonFn μ a r₀ = 0) {m : Fin n → ℝ} {α : ℝ}
    (hu : ∑ i, m i ^ 2 + α ^ 2 = 1) :
    HasDerivAt (fun r => (myersPerry n μ a r m 0 1 (fun _ => 0) 0 fun _ => 0)⁻¹) (2 * kap μ a r₀ / mpF a r₀ m) r₀ := by
  have hQ := prod_ne a hr
  have hF := (mpF_pos (a := a) hr hu).ne'
  have cP : ContinuousAt (fun r => ∏ i, (r ^ 2 + a i ^ 2)) r₀ := (contDiff_Pi a 0).continuous.continuousAt
  have g1 : ContinuousAt (fun r => ((∏ i, (r ^ 2 + a i ^ 2)) * mpF a r m)⁻¹) r₀ :=
    (cP.mul (mpF_continuousAt a m hr)).inv₀ (mul_ne_zero hQ hF)
  have h1 := hasDerivAt_zero_mul (horizonFn_hasDerivAt μ a r₀) hh g1
  refine (h1.congr_of_eventuallyEq (Eventually.of_forall fun r => ?_)).congr_deriv ?_
  · have e : myersPerry n μ a r m 0 1 (fun _ => 0) 0 (fun _ => 0) = (∏ i, (r ^ 2 + a i ^ 2)) * mpF a r m / horizonFn μ a r := by
      simp [myersPerry, mpF, horizonFn]
    rw [e, inv_div, div_eq_mul_inv]
  · rw [kap]
    field_simp

/-- **The temperature from the metric.** Straight out from the horizon the square of the speed of light, `N²/g_rr`, starts as `(2κ (r − r₀))²`, at every latitude and for any
spins. -/
theorem temperature_from_metric (μ : ℝ) (a : Fin n → ℝ) {r₀ : ℝ} (hr : r₀ ≠ 0) (hh : horizonFn μ a r₀ = 0) {m : Fin n → ℝ} {α : ℝ}
    (hu : ∑ i, m i ^ 2 + α ^ 2 = 1) :
    Tendsto (fun r => -myersPerry n μ a r m 1 0 (fun _ => 0) 0 (mpOm a r₀) *
      (myersPerry n μ a r m 0 1 (fun _ => 0) 0 fun _ => 0)⁻¹ / (r - r₀) ^ 2) (𝓝[≠] r₀) (𝓝 ((2 * kap μ a r₀) ^ 2)) := by
  have hF := (mpF_pos (a := a) hr hu).ne'
  have h1 := hasDerivAt_iff_tendsto_slope.1 (lapse_rate μ a hr hh hu)
  have h2 := hasDerivAt_iff_tendsto_slope.1 (radial_rate μ a hr hh hu)
  have z1 : -myersPerry n μ a r₀ m 1 0 (fun _ => 0) 0 (mpOm a r₀) = 0 := by
    rw [myersPerry_generator μ a hr hu, hh]; simp
  have z2 : (myersPerry n μ a r₀ m 0 1 (fun _ => 0) 0 fun _ => 0)⁻¹ = 0 := by
    have hh' : ∏ i, (r₀ ^ 2 + a i ^ 2) - μ * r₀ = 0 := hh
    simp [myersPerry, hh']
  have h := h1.mul h2
  have e : 2 * kap μ a r₀ * mpF a r₀ m * (2 * kap μ a r₀ / mpF a r₀ m) = (2 * kap μ a r₀) ^ 2 := by field_simp
  rw [e] at h
  refine h.congr fun r => ?_
  rw [slope_def_field, slope_def_field, z1, z2, sub_zero, sub_zero, div_mul_div_comm, pow_two]

/-! ## 3. Kerr -/

/-- **With one plane it is Kerr's `κ₊`.** -/
theorem kap_kerr {M a : ℝ} : kap (2 * M) (fun _ : Fin 1 => a) (RH.KerrComplexTime.rp M a) = RH.KerrComplexTime.kp M a := by
  have h : HasDerivAt (horizonFn (2 * M) fun _ : Fin 1 => a) (2 * RH.KerrComplexTime.rp M a - 2 * M) (RH.KerrComplexTime.rp M a) := by
    have h1 := (((hasDerivAt_pow 2 (RH.KerrComplexTime.rp M a)).add_const (a ^ 2)).fun_sub ((hasDerivAt_id' (RH.KerrComplexTime.rp M a)).const_mul (2 * M)))
    refine (h1.congr_of_eventuallyEq (Eventually.of_forall fun r => ?_)).congr_deriv ?_
    · simp [horizonFn]
    · simp
  rw [kap, h.deriv, RH.KerrComplexTime.kp]
  have e : 2 * RH.KerrComplexTime.rp M a - 2 * M = RH.KerrComplexTime.rp M a - RH.KerrComplexTime.rm M a := by
    unfold RH.KerrComplexTime.rp RH.KerrComplexTime.rm; ring
  rw [e]
  simp

theorem kap_pos {μ : ℝ} {a : Fin n → ℝ} {r : ℝ} (hr : r ≠ 0) (h : 0 < deriv (horizonFn μ a) r) : 0 < kap μ a r :=
  div_pos h (mul_pos two_pos (Finset.prod_pos fun i _ => quadPos hr (a i)))

end RH.HoleComplexTime

#print axioms RH.HoleComplexTime.generator_length
#print axioms RH.HoleComplexTime.lapse_rate
#print axioms RH.HoleComplexTime.radial_rate
#print axioms RH.HoleComplexTime.temperature_from_metric
#print axioms RH.HoleComplexTime.kap_kerr
#print axioms RH.HoleComplexTime.kap_pos
