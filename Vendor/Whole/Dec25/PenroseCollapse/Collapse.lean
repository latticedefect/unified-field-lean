import Vendor.Whole.Dec25.HoleComplexTime.PenroseMean
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.LinearAlgebra.SesquilinearForm.Basic
import Mathlib.LinearAlgebra.Finsupp.LinearCombination

/-!
# Penrose's collapse of the wave function by gravity: the energy is the square of a distance

Tom, 2026-12-25: "proving penroses wacky ideas", "starts on Penrose's gravity collapse of the wavefunction".

**Penrose (1996), Diósi (1987).** A body in a superposition of two places is in a superposition of two space-times, and Penrose proposes that it falls into one of them after about `ħ/E_G`, with `E_G` the
gravitational self-energy of the difference of the two distributions of mass. Sources differ by a constant factor (`½`, `1`, `4π`); here `E_G = G ∬ (ρ − ρ')(ρ − ρ')/distance`, factor `1`. For points this is
infinite; the bodies here are Plummer's: a mass seen through `1/√(d² + ε²)`, with `ε` its size.

* **`energy_nonneg`**, **`energy_pos`**: for any number of masses, in any arrangement, in a space of any dimension, `E_G ≥ 0`, and `E_G = 0` only if the two arrangements are the same. So in his
  proposal every superposition of two different arrangements has a finite life.
* **`energy_triangle`**: `√E_G` obeys the triangle inequality. **Penrose's rate is the square of a distance between arrangements of mass.** (With the other sign of the force it is the Coulomb metric of
  density fitting in quantum chemistry.)
* `two_places`: one body at the distance `d` from itself has `E_G = 2Gm²(1/ε − 1/√(d² + ε²))`. `two_places_mono`, `two_places_lt`, `two_places_le`: it grows with the distance, stays below `2Gm²/ε`, and
  is at most `Gm²d²/ε³`.
* **`below_rest_energy`**, **`slower_than_compton`**: if the body is not smaller than its Schwarzschild radius, `ε ≥ 2Gm/c²`, then `E_G < mc²`, and its life is longer than `ħ/mc²`, the tick of its own
  mass. `planck_scale`: for a body of the size of its Compton length `2Gm²/ε = 2 (m/m_P)² mc²`.
* **Place and spin.** Kerr's hole is a mass at the complex place `ia` (Newman and Janis; `RH.PenroseTwistor.complex_distance`). The energy extends to complex places through `(z − w̄)² + ε²` and stays
  positive (`spin_psd`). For a body of mass `M` and size `ε = 2M` (`G = c = 1`): **`place_cost`**: two places at the distance `d` cost `M(1 − 1/√(1 + (d/2M)²))`; **`spin_cost`**: the two spins `±a` cost
  `M(1/√(1 − (a/M)²) − 1) = M(γ − 1)`, the kinetic energy at the speed `a/M`. `spin_cost_horizons`: it is `M r₋/√(M² − a²)`, infinite at full spin.

**Triviality check.** `energy_nonneg` is the positivity of Coulomb's kernel, known; it is proved here from Gaussians, and `energy_pos` from the independence of characters. `below_rest_energy` is
`1/ε ≤ c²/2Gm` in the formula: its content is that Penrose's energy and the bound on the size of a body meet at `mc²` with the factor `1`; with another factor the bound is that factor times `mc²`.
`spin_cost` rests on two choices, the complex place and the size `2M`; it is a formula of that model.

What is not here: that the wave function collapses. This is Penrose's hypothesis, and the simplest form of Diósi's version of it, without a free length, is excluded by experiment (Donadi and others, Nature
Physics 2021). No Schrödinger equation, no derivation of `ħ/E_G`, no general relativity in `E_G`.
-/

set_option autoImplicit false

noncomputable section

namespace RH.PenroseCollapse

open MeasureTheory Set Filter
open scoped Real

/-! ## 1. Gaussians are positive -/

section Gauss

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]

theorem integrable_gauss {b : ℝ} (hb : 0 < b) : Integrable fun v : V => Real.exp (-b * ‖v‖ ^ 2) := by
  refine Integrable.of_integral_ne_zero ?_
  rw [GaussianFourier.integral_rexp_neg_mul_sq_norm hb]
  have := Real.pi_pos
  positivity

theorem gauss_const_pos {b : ℝ} (hb : 0 < b) : 0 < ∫ v : V, Real.exp (-b * ‖v‖ ^ 2) := by
  rw [GaussianFourier.integral_rexp_neg_mul_sq_norm hb]
  have := Real.pi_pos
  positivity

/-- The product of the two Gaussians of `x` and `y` is a Gaussian about the middle, times `e^{−t‖x − y‖²}`. -/
theorem gauss_product (t : ℝ) (x y z : V) : Real.exp (-(2 * t) * ‖x - z‖ ^ 2) * Real.exp (-(2 * t) * ‖y - z‖ ^ 2) =
    Real.exp (-t * ‖x - y‖ ^ 2) * Real.exp (-(4 * t) * ‖z - (2⁻¹ : ℝ) • (x + y)‖ ^ 2) := by
  have h := parallelogram_law_with_norm ℝ (x - z) (y - z)
  have e1 : x - z - (y - z) = x - y := by abel
  have e2 : z - (2⁻¹ : ℝ) • (x + y) = (-(2⁻¹) : ℝ) • (x - z + (y - z)) := by
    module
  have e3 : ‖z - (2⁻¹ : ℝ) • (x + y)‖ ^ 2 = ‖x - z + (y - z)‖ ^ 2 / 4 := by
    rw [e2, norm_smul, mul_pow, Real.norm_eq_abs, abs_neg, abs_of_pos (by norm_num)]
    ring
  rw [← Real.exp_add, ← Real.exp_add, e3]
  congr 1
  rw [e1] at h
  linear_combination t * h

/-- The sum of Gaussians about the points of `s`, with the weights `c`. -/
def bump (s : Finset V) (c : V → ℝ) (t : ℝ) (z : V) : ℝ := ∑ x ∈ s, c x * Real.exp (-(2 * t) * ‖x - z‖ ^ 2)

theorem bump_sq (s : Finset V) (c : V → ℝ) (t : ℝ) (z : V) :
    bump s c t z ^ 2 = ∑ x ∈ s, ∑ y ∈ s, c x * c y * Real.exp (-t * ‖x - y‖ ^ 2) * Real.exp (-(4 * t) * ‖z - (2⁻¹ : ℝ) • (x + y)‖ ^ 2) := by
  rw [sq, bump, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
  rw [mul_assoc (c x * c y), ← gauss_product]
  ring

theorem integrable_term (t : ℝ) (ht : 0 < t) (k : ℝ) (m : V) : Integrable fun z : V => k * Real.exp (-(4 * t) * ‖z - m‖ ^ 2) :=
  ((integrable_gauss (V := V) (b := 4 * t) (by positivity)).comp_sub_right m).const_mul k

theorem integrable_bump_sq (s : Finset V) (c : V → ℝ) {t : ℝ} (ht : 0 < t) : Integrable fun z => bump s c t z ^ 2 := by
  simp only [bump_sq]
  exact integrable_finsetSum _ fun x _ => integrable_finsetSum _ fun y _ => integrable_term t ht _ _

/-- The integral of the square of the sum is the quadratic form of `e^{−t‖x − y‖²}`. -/
theorem integral_bump_sq (s : Finset V) (c : V → ℝ) {t : ℝ} (ht : 0 < t) :
    ∫ z, bump s c t z ^ 2 = (∑ x ∈ s, ∑ y ∈ s, c x * c y * Real.exp (-t * ‖x - y‖ ^ 2)) * ∫ v : V, Real.exp (-(4 * t) * ‖v‖ ^ 2) := by
  simp only [bump_sq]
  rw [integral_finsetSum _ fun x _ => integrable_finsetSum _ fun y _ => integrable_term t ht _ _, Finset.sum_mul]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [integral_finsetSum _ fun y _ => integrable_term t ht _ _, Finset.sum_mul]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [integral_const_mul, integral_sub_right_eq_self (fun v : V => Real.exp (-(4 * t) * ‖v‖ ^ 2))]

theorem gauss_psd (s : Finset V) (c : V → ℝ) {t : ℝ} (ht : 0 < t) : 0 ≤ ∑ x ∈ s, ∑ y ∈ s, c x * c y * Real.exp (-t * ‖x - y‖ ^ 2) := by
  have h := integral_bump_sq s c ht
  have h0 : 0 ≤ ∫ z, bump s c t z ^ 2 := integral_nonneg fun z => sq_nonneg _
  rw [h] at h0
  exact nonneg_of_mul_nonneg_left h0 (gauss_const_pos (by positivity))

/-- The character `z ↦ e^{⟨x, z⟩}`. -/
def character (x : V) : Multiplicative V →* ℝ where
  toFun z := Real.exp (inner ℝ x z.toAdd)
  map_one' := by simp
  map_mul' z w := by rw [toAdd_mul, inner_add_right, Real.exp_add]

theorem character_injective (r : ℝ) (hr : r ≠ 0) : Function.Injective fun x : V => character (r • x) := by
  intro x y h
  have h1 : ∀ z : V, inner ℝ (r • x) z = inner ℝ (r • y) z := fun z => Real.exp_injective (congrArg (fun f : Multiplicative V →* ℝ => f (Multiplicative.ofAdd z)) h)
  exact smul_right_injective V hr (ext_inner_right ℝ h1)

/-- **A sum of Gaussians about different points is not zero.** -/
theorem gauss_strict (s : Finset V) (c : V → ℝ) {t : ℝ} (ht : 0 < t) (h : ∑ x ∈ s, ∑ y ∈ s, c x * c y * Real.exp (-t * ‖x - y‖ ^ 2) = 0) : ∀ x ∈ s, c x = 0 := by
  have h1 := integral_bump_sq s c ht
  rw [h, zero_mul] at h1
  have h2 := (integral_eq_zero_iff_of_nonneg (fun z => sq_nonneg (bump s c t z)) (integrable_bump_sq s c ht)).1 h1
  have hc : Continuous fun z => bump s c t z ^ 2 := by unfold bump; fun_prop
  have h3 : (fun z => bump s c t z ^ 2) = 0 := (Continuous.ae_eq_iff_eq volume hc continuous_const).1 h2
  have h4 : ∀ z, bump s c t z = 0 := fun z => pow_eq_zero_iff two_ne_zero |>.1 (congrFun h3 z)
  have h5 : ∀ z : V, ∑ x ∈ s, (c x * Real.exp (-(2 * t) * ‖x‖ ^ 2)) * Real.exp (inner ℝ ((4 * t) • x) z) = 0 := by
    intro z
    have e : bump s c t z = Real.exp (-(2 * t) * ‖z‖ ^ 2) * ∑ x ∈ s, (c x * Real.exp (-(2 * t) * ‖x‖ ^ 2)) * Real.exp (inner ℝ ((4 * t) • x) z) := by
      rw [bump, Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      have k : Real.exp (-(2 * t) * ‖x - z‖ ^ 2) = Real.exp (-(2 * t) * ‖z‖ ^ 2) * (Real.exp (-(2 * t) * ‖x‖ ^ 2) * Real.exp (inner ℝ ((4 * t) • x) z)) := by
        rw [← Real.exp_add, ← Real.exp_add, norm_sub_sq_real, real_inner_smul_left]
        congr 1
        ring
      rw [k]
      ring
    exact (mul_eq_zero.1 (e.symm.trans (h4 z))).resolve_left (Real.exp_pos _).ne'
  have hli : LinearIndependent ℝ fun x : V => (⇑(character ((4 * t) • x)) : Multiplicative V → ℝ) :=
    (linearIndependent_monoidHom (Multiplicative V) ℝ).comp _ (character_injective (4 * t) (by positivity))
  have h6 := linearIndependent_iff'.1 hli s (fun x => c x * Real.exp (-(2 * t) * ‖x‖ ^ 2)) (by
    funext z
    simpa [Finset.sum_apply, character] using h5 z.toAdd)
  intro x hx
  exact (mul_eq_zero.1 (h6 x hx)).resolve_right (Real.exp_pos _).ne'

end Gauss

/-! ## 2. From Gaussians to one over the distance -/

theorem root_integral {S : ℝ} (hS : 0 < S) : ∫ t in Ioi (0 : ℝ), t ^ ((1 / 2 : ℝ) - 1) * Real.exp (-(S * t)) = √π * (1 / √S) := by
  rw [Real.integral_rpow_mul_exp_neg_mul_Ioi (by norm_num) hS, Real.Gamma_one_half_eq, ← Real.sqrt_eq_rpow, Real.sqrt_div zero_le_one, Real.sqrt_one]
  ring

theorem root_integrable {S : ℝ} (hS : 0 < S) : IntegrableOn (fun t : ℝ => t ^ ((1 / 2 : ℝ) - 1) * Real.exp (-(S * t))) (Ioi 0) := by
  refine Integrable.of_integral_ne_zero ?_
  rw [root_integral hS]
  have := Real.pi_pos
  positivity

section Sum

variable {ι : Type*}

/-- The quadratic form of `1/√S` is an integral of the quadratic forms of `e^{−St}`. -/
theorem form_integral (s : Finset ι) (c : ι → ℝ) (S : ι → ι → ℝ) (hS : ∀ x ∈ s, ∀ y ∈ s, 0 < S x y) :
    √π * ∑ x ∈ s, ∑ y ∈ s, c x * c y * (1 / √(S x y)) =
      ∫ t in Ioi (0 : ℝ), t ^ ((1 / 2 : ℝ) - 1) * ∑ x ∈ s, ∑ y ∈ s, c x * c y * Real.exp (-(S x y * t)) := by
  have e : ∀ t : ℝ, t ^ ((1 / 2 : ℝ) - 1) * ∑ x ∈ s, ∑ y ∈ s, c x * c y * Real.exp (-(S x y * t)) =
      ∑ x ∈ s, ∑ y ∈ s, c x * c y * (t ^ ((1 / 2 : ℝ) - 1) * Real.exp (-(S x y * t))) := by
    intro t
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun y _ => by ring
  simp only [e]
  rw [integral_finsetSum _ fun x hx => integrable_finsetSum _ fun y hy => (root_integrable (hS x hx y hy)).const_mul _, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x hx => ?_
  rw [integral_finsetSum _ fun y hy => (root_integrable (hS x hx y hy)).const_mul _, Finset.mul_sum]
  refine Finset.sum_congr rfl fun y hy => ?_
  rw [integral_const_mul, root_integral (hS x hx y hy)]
  ring

theorem form_integrable (s : Finset ι) (c : ι → ℝ) (S : ι → ι → ℝ) (hS : ∀ x ∈ s, ∀ y ∈ s, 0 < S x y) :
    IntegrableOn (fun t : ℝ => t ^ ((1 / 2 : ℝ) - 1) * ∑ x ∈ s, ∑ y ∈ s, c x * c y * Real.exp (-(S x y * t))) (Ioi 0) := by
  have e : (fun t : ℝ => t ^ ((1 / 2 : ℝ) - 1) * ∑ x ∈ s, ∑ y ∈ s, c x * c y * Real.exp (-(S x y * t))) =
      fun t : ℝ => ∑ x ∈ s, ∑ y ∈ s, c x * c y * (t ^ ((1 / 2 : ℝ) - 1) * Real.exp (-(S x y * t))) := by
    funext t
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun y _ => by ring
  rw [e]
  exact integrable_finsetSum _ fun x hx => integrable_finsetSum _ fun y hy => (root_integrable (hS x hx y hy)).const_mul _

theorem form_nonneg (s : Finset ι) (c : ι → ℝ) (S : ι → ι → ℝ) (hS : ∀ x ∈ s, ∀ y ∈ s, 0 < S x y)
    (h : ∀ t : ℝ, 0 < t → 0 ≤ ∑ x ∈ s, ∑ y ∈ s, c x * c y * Real.exp (-(S x y * t))) : 0 ≤ ∑ x ∈ s, ∑ y ∈ s, c x * c y * (1 / √(S x y)) := by
  have hp : 0 < √π := Real.sqrt_pos.2 Real.pi_pos
  refine nonneg_of_mul_nonneg_right ?_ hp
  rw [form_integral s c S hS]
  exact setIntegral_nonneg measurableSet_Ioi fun t ht => mul_nonneg (Real.rpow_nonneg (le_of_lt ht) _) (h t ht)

theorem form_zero (s : Finset ι) (c : ι → ℝ) (S : ι → ι → ℝ) (hS : ∀ x ∈ s, ∀ y ∈ s, 0 < S x y)
    (h : ∀ t : ℝ, 0 < t → 0 ≤ ∑ x ∈ s, ∑ y ∈ s, c x * c y * Real.exp (-(S x y * t))) (h0 : ∑ x ∈ s, ∑ y ∈ s, c x * c y * (1 / √(S x y)) = 0) :
    ∃ t : ℝ, 0 < t ∧ ∑ x ∈ s, ∑ y ∈ s, c x * c y * Real.exp (-(S x y * t)) = 0 := by
  have h1 := form_integral s c S hS
  rw [h0, mul_zero] at h1
  have hnn : 0 ≤ᵐ[volume.restrict (Ioi (0 : ℝ))] fun t : ℝ => t ^ ((1 / 2 : ℝ) - 1) * ∑ x ∈ s, ∑ y ∈ s, c x * c y * Real.exp (-(S x y * t)) :=
    (ae_restrict_mem measurableSet_Ioi).mono fun t ht => mul_nonneg (Real.rpow_nonneg (le_of_lt ht) _) (h t ht)
  have h2 := (integral_eq_zero_iff_of_nonneg_ae hnn (form_integrable s c S hS)).1 h1.symm
  have : (ae (volume.restrict (Ioi (0 : ℝ)))).NeBot := by
    rw [ae_neBot, Ne, Measure.restrict_eq_zero, Real.volume_Ioi]
    exact ENNReal.top_ne_zero
  obtain ⟨t, k1, k2⟩ := (h2.and (ae_restrict_mem measurableSet_Ioi)).exists
  exact ⟨t, k2, (mul_eq_zero.1 k1).resolve_left (Real.rpow_pos_of_pos k2 _).ne'⟩

end Sum

/-! ## 3. Penrose's energy -/

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]

/-- Newton's potential of a body of size `ε` (Plummer): `1/√(‖x − y‖² + ε²)`. -/
def pot (ε : ℝ) (x y : V) : ℝ := 1 / √(‖x - y‖ ^ 2 + ε ^ 2)

/-- The energy of one distribution of mass in the field of another, for finitely many masses. -/
def form (ε : ℝ) : (V →₀ ℝ) →ₗ[ℝ] (V →₀ ℝ) →ₗ[ℝ] ℝ := Finsupp.linearCombination ℝ fun x => Finsupp.linearCombination ℝ fun y => pot ε x y

theorem form_apply (ε : ℝ) (ρ σ : V →₀ ℝ) : form ε ρ σ = ∑ x ∈ ρ.support, ∑ y ∈ σ.support, ρ x * σ y * pot ε x y := by
  rw [form, Finsupp.linearCombination_apply, Finsupp.sum, LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [LinearMap.smul_apply, Finsupp.linearCombination_apply, Finsupp.sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  simp only [smul_eq_mul]
  ring

theorem exp_form (ε t : ℝ) (ρ : V →₀ ℝ) : ∑ x ∈ ρ.support, ∑ y ∈ ρ.support, ρ x * ρ y * Real.exp (-((‖x - y‖ ^ 2 + ε ^ 2) * t)) =
    Real.exp (-(ε ^ 2 * t)) * ∑ x ∈ ρ.support, ∑ y ∈ ρ.support, ρ x * ρ y * Real.exp (-t * ‖x - y‖ ^ 2) := by
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  have e : -((‖x - y‖ ^ 2 + ε ^ 2) * t) = -(ε ^ 2 * t) + -t * ‖x - y‖ ^ 2 := by ring
  rw [e, Real.exp_add]
  ring

theorem self_nonneg {ε : ℝ} (hε : 0 < ε) (ρ : V →₀ ℝ) : 0 ≤ form ε ρ ρ := by
  rw [form_apply]
  refine form_nonneg ρ.support ρ (fun x y => ‖x - y‖ ^ 2 + ε ^ 2) (fun x _ y _ => by positivity) fun t ht => ?_
  rw [exp_form]
  exact mul_nonneg (Real.exp_pos _).le (gauss_psd _ _ ht)

theorem self_eq_zero {ε : ℝ} (hε : 0 < ε) {ρ : V →₀ ℝ} (h : form ε ρ ρ = 0) : ρ = 0 := by
  rw [form_apply] at h
  obtain ⟨t, ht, k⟩ := form_zero ρ.support ρ (fun x y => ‖x - y‖ ^ 2 + ε ^ 2) (fun x _ y _ => by positivity)
    (fun t ht => by rw [exp_form]; exact mul_nonneg (Real.exp_pos _).le (gauss_psd _ _ ht)) h
  rw [exp_form] at k
  have k' := gauss_strict _ _ ht ((mul_eq_zero.1 k).resolve_left (Real.exp_pos _).ne')
  ext x
  by_contra hx
  exact hx (k' x (Finsupp.mem_support_iff.2 hx))

theorem form_comm (ε : ℝ) (ρ σ : V →₀ ℝ) : form ε ρ σ = form ε σ ρ := by
  rw [form_apply, form_apply, Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
  rw [pot, pot, norm_sub_rev]
  ring

/-- **Penrose's energy** of the superposition of two arrangements of mass: the self-energy of their difference. -/
def energy (G ε : ℝ) (ρ σ : V →₀ ℝ) : ℝ := G * form ε (ρ - σ) (ρ - σ)

/-- **It is never negative.** -/
theorem energy_nonneg {G ε : ℝ} (hG : 0 ≤ G) (hε : 0 < ε) (ρ σ : V →₀ ℝ) : 0 ≤ energy G ε ρ σ := mul_nonneg hG (self_nonneg hε _)

/-- **It is positive for any two different arrangements.** -/
theorem energy_pos {G ε : ℝ} (hG : 0 < G) (hε : 0 < ε) {ρ σ : V →₀ ℝ} (h : ρ ≠ σ) : 0 < energy G ε ρ σ := by
  refine mul_pos hG (lt_of_le_of_ne (self_nonneg hε _) fun k => h ?_)
  exact sub_eq_zero.1 (self_eq_zero hε k.symm)

theorem energy_comm (G ε : ℝ) (ρ σ : V →₀ ℝ) : energy G ε ρ σ = energy G ε σ ρ := by
  unfold energy
  rw [← neg_sub σ ρ]
  simp only [map_neg, LinearMap.neg_apply, neg_neg]

/-- **Its square root is a distance**: the triangle inequality. -/
theorem energy_triangle {G ε : ℝ} (hG : 0 ≤ G) (hε : 0 < ε) (ρ σ τ : V →₀ ℝ) : √(energy G ε ρ τ) ≤ √(energy G ε ρ σ) + √(energy G ε σ τ) := by
  have hu := energy_nonneg hG hε ρ σ
  have hv := energy_nonneg hG hε σ τ
  have cs := LinearMap.BilinForm.apply_mul_apply_le_of_forall_zero_le (form (V := V) ε) (self_nonneg hε) (ρ - σ) (σ - τ)
  rw [form_comm ε (σ - τ) (ρ - σ)] at cs
  have e : energy G ε ρ τ = energy G ε ρ σ + energy G ε σ τ + 2 * (G * form ε (ρ - σ) (σ - τ)) := by
    have e1 : ρ - τ = (ρ - σ) + (σ - τ) := by abel
    unfold energy
    rw [e1]
    simp only [map_add, LinearMap.add_apply]
    rw [form_comm ε (σ - τ) (ρ - σ)]
    ring
  have hx : G * form ε (ρ - σ) (σ - τ) ≤ √(energy G ε ρ σ) * √(energy G ε σ τ) := by
    rw [← Real.sqrt_mul hu]
    refine Real.le_sqrt_of_sq_le ?_
    unfold energy
    nlinarith [mul_le_mul_of_nonneg_left cs (mul_nonneg hG hG)]
  refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
  rw [e, add_sq, Real.sq_sqrt hu, Real.sq_sqrt hv]
  linarith

/-! ## 4. One body in two places -/

variable {G ε m : ℝ}

/-- **One body at the distance `d` from itself**: `E_G = 2Gm²(1/ε − 1/√(d² + ε²))`. -/
theorem two_places (hε : 0 < ε) (G m : ℝ) (x y : V) :
    energy G ε (Finsupp.single x m) (Finsupp.single y m) = 2 * G * m ^ 2 * (1 / ε - 1 / √(‖x - y‖ ^ 2 + ε ^ 2)) := by
  have s : ∀ a b : V, form ε (Finsupp.single a m) (Finsupp.single b m) = m ^ 2 * pot ε a b := by
    intro a b
    rw [form, Finsupp.linearCombination_single, LinearMap.smul_apply, Finsupp.linearCombination_single]
    simp only [smul_eq_mul]
    ring
  have p : ∀ a : V, pot ε a a = 1 / ε := by
    intro a
    rw [pot, sub_self, norm_zero, zero_pow two_ne_zero, zero_add, Real.sqrt_sq hε.le]
  unfold energy
  simp only [map_sub, LinearMap.sub_apply]
  rw [s, s, s, s, p, p, pot, pot, norm_sub_rev y x]
  ring

theorem two_places_lt (hG : 0 < G) (hε : 0 < ε) (hm : 0 < m) (x y : V) : energy G ε (Finsupp.single x m) (Finsupp.single y m) < 2 * G * m ^ 2 / ε := by
  rw [two_places hε]
  have : 0 < 1 / √(‖x - y‖ ^ 2 + ε ^ 2) := by positivity
  have h2 : 0 < 2 * G * m ^ 2 := by positivity
  rw [div_eq_mul_one_div (2 * G * m ^ 2) ε]
  exact mul_lt_mul_of_pos_left (by linarith) h2

/-- It grows with the distance. -/
theorem two_places_mono (hG : 0 < G) (hε : 0 < ε) (hm : 0 < m) {x y x' y' : V} (h : ‖x - y‖ < ‖x' - y'‖) :
    energy G ε (Finsupp.single x m) (Finsupp.single y m) < energy G ε (Finsupp.single x' m) (Finsupp.single y' m) := by
  rw [two_places hε, two_places hε]
  have h1 : ‖x - y‖ ^ 2 < ‖x' - y'‖ ^ 2 := pow_lt_pow_left₀ h (norm_nonneg _) two_ne_zero
  have h2 : √(‖x - y‖ ^ 2 + ε ^ 2) < √(‖x' - y'‖ ^ 2 + ε ^ 2) := Real.sqrt_lt_sqrt (by positivity) (by linarith)
  have h3 := one_div_lt_one_div_of_lt (Real.sqrt_pos.2 (by positivity)) h2
  exact mul_lt_mul_of_pos_left (by linarith) (by positivity)

/-- For small distances it is at most `Gm²d²/ε³`. -/
theorem two_places_le (hG : 0 < G) (hε : 0 < ε) (m : ℝ) (x y : V) : energy G ε (Finsupp.single x m) (Finsupp.single y m) ≤ G * m ^ 2 * ‖x - y‖ ^ 2 / ε ^ 3 := by
  rw [two_places hε]
  set d := ‖x - y‖ ^ 2 with hd
  have hd0 : 0 ≤ d := sq_nonneg _
  set s := √(d + ε ^ 2) with hs
  have hs2 : s ^ 2 = d + ε ^ 2 := Real.sq_sqrt (by positivity)
  have hsε : ε ≤ s := Real.le_sqrt_of_sq_le (by linarith)
  have hs0 : 0 < s := hε.trans_le hsε
  have key : 1 / ε - 1 / s ≤ d / (2 * ε ^ 3) := by
    have e : 1 / ε - 1 / s = d / (ε * s * (s + ε)) := by
      field_simp
      linear_combination hs2
    rw [e]
    refine div_le_div_of_nonneg_left hd0 (by positivity) ?_
    have : ε * ε * (ε + ε) ≤ ε * s * (s + ε) := by gcongr
    linarith
  calc 2 * G * m ^ 2 * (1 / ε - 1 / s) ≤ 2 * G * m ^ 2 * (d / (2 * ε ^ 3)) := mul_le_mul_of_nonneg_left key (by positivity)
    _ = G * m ^ 2 * d / ε ^ 3 := by field_simp

/-- **A body that is not smaller than its Schwarzschild radius has less than its rest energy to lose.** -/
theorem below_rest_energy {c : ℝ} (hG : 0 < G) (hm : 0 < m) (hc : 0 < c) (hε : 2 * G * m / c ^ 2 ≤ ε) (x y : V) :
    energy G ε (Finsupp.single x m) (Finsupp.single y m) < m * c ^ 2 := by
  have hr : 0 < 2 * G * m / c ^ 2 := by positivity
  have hε0 := hr.trans_le hε
  refine (two_places_lt hG hε0 hm x y).trans_le ?_
  rw [div_le_iff₀ hε0]
  have := mul_le_mul_of_nonneg_left hε (by positivity : 0 ≤ m * c ^ 2)
  calc 2 * G * m ^ 2 = m * c ^ 2 * (2 * G * m / c ^ 2) := by field_simp
    _ ≤ m * c ^ 2 * ε := this

/-- **So Penrose's lifetime `ħ/E_G` is longer than `ħ/mc²`**, the tick of the body's own mass. -/
theorem slower_than_compton {c ħ : ℝ} (hG : 0 < G) (hm : 0 < m) (hc : 0 < c) (hħ : 0 < ħ) (hε : 2 * G * m / c ^ 2 ≤ ε) {x y : V} (h : x ≠ y) :
    ħ / (m * c ^ 2) < ħ / energy G ε (Finsupp.single x m) (Finsupp.single y m) := by
  have hε0 : 0 < ε := lt_of_lt_of_le (by positivity) hε
  have hne : (Finsupp.single x m : V →₀ ℝ) ≠ Finsupp.single y m := fun k => h (Finsupp.single_left_injective hm.ne' k)
  exact div_lt_div_of_pos_left hħ (energy_pos hG hε0 hne) (below_rest_energy hG hm hc hε x y)

/-- At the size of the Compton length `ħ/mc` the bound `2Gm²/ε` is `2(m/m_P)² mc²`, with Planck's mass `m_P² = ħc/G`. -/
theorem planck_scale {c ħ : ℝ} (hG : 0 < G) (hm : 0 < m) (hc : 0 < c) (hħ : 0 < ħ) : 2 * G * m ^ 2 / (ħ / (m * c)) = 2 * (m ^ 2 / (ħ * c / G)) * (m * c ^ 2) := by
  field_simp

/-! ## 5. Place and spin -/

/-- **The energy stays positive at imaginary places**: the kernel `1/√(ε² − (a + b)²)` of the spins `|a| < ε/2`. -/
theorem spin_psd (hε : 0 < ε) (s : Finset ℝ) (hs : ∀ a ∈ s, |a| < ε / 2) (c : ℝ → ℝ) : 0 ≤ ∑ a ∈ s, ∑ b ∈ s, c a * c b * (1 / √(ε ^ 2 - (a + b) ^ 2)) := by
  have hS : ∀ a ∈ s, ∀ b ∈ s, 0 < ε ^ 2 - (a + b) ^ 2 := by
    intro a ha b hb
    have h1 := abs_lt.1 (hs a ha)
    have h2 := abs_lt.1 (hs b hb)
    nlinarith
  refine form_nonneg s c (fun a b => ε ^ 2 - (a + b) ^ 2) hS fun t ht => ?_
  have h := gauss_psd s (fun a => c a * Real.exp (2 * t * a ^ 2)) ht
  have e : ∑ a ∈ s, ∑ b ∈ s, c a * c b * Real.exp (-((ε ^ 2 - (a + b) ^ 2) * t)) =
      Real.exp (-(ε ^ 2 * t)) * ∑ a ∈ s, ∑ b ∈ s, c a * Real.exp (2 * t * a ^ 2) * (c b * Real.exp (2 * t * b ^ 2)) * Real.exp (-t * ‖a - b‖ ^ 2) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    have k : Real.exp (-((ε ^ 2 - (a + b) ^ 2) * t)) = Real.exp (-(ε ^ 2 * t)) * (Real.exp (2 * t * a ^ 2) * Real.exp (2 * t * b ^ 2) * Real.exp (-t * ‖a - b‖ ^ 2)) := by
      rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add, Real.norm_eq_abs, sq_abs]
      congr 1
      ring
    rw [k]
    ring
  rw [e]
  exact mul_nonneg (Real.exp_pos _).le h

/-- The square of the distance of two complex places along the axis, softened by the size: `(z − w̄)² + ε²`. -/
def sep (ε : ℝ) (z w : ℂ) : ℂ := (z - (starRingEnd ℂ) w) ^ 2 + (ε : ℂ) ^ 2

/-- Penrose's energy (`G = 1`) of a mass `m` at the complex places `z` and `w`, where the three separations are real. -/
def cost (ε m : ℝ) (z w : ℂ) : ℝ := m ^ 2 * (1 / √(sep ε z z).re + 1 / √(sep ε w w).re - 2 * (1 / √(sep ε z w).re))

theorem sep_real (ε x y : ℝ) : sep ε x y = (((x - y) ^ 2 + ε ^ 2 : ℝ) : ℂ) := by
  rw [sep, Complex.conj_ofReal]
  push_cast
  ring

theorem sep_spin (ε a b : ℝ) : sep ε (Complex.I * a) (Complex.I * b) = ((ε ^ 2 - (a + b) ^ 2 : ℝ) : ℂ) := by
  rw [sep, map_mul, Complex.conj_I, Complex.conj_ofReal]
  push_cast
  linear_combination ((a : ℂ) + b) ^ 2 * Complex.I_sq

/-- At real places it is Penrose's energy. -/
theorem cost_real (hε : 0 < ε) (m x y : ℝ) : cost ε m x y = energy 1 ε (Finsupp.single x m) (Finsupp.single y m) := by
  rw [two_places hε, cost, sep_real, sep_real, sep_real, Complex.ofReal_re, Complex.ofReal_re, Complex.ofReal_re, sub_self, sub_self, zero_pow two_ne_zero, zero_add,
    Real.sqrt_sq hε.le, Real.norm_eq_abs, sq_abs]
  ring

variable {M a : ℝ}

/-- **Two places of a body of mass `M` and size `2M`** at the distance `d`: `M(1 − 1/√(1 + (d/2M)²))`. -/
theorem place_cost (hM : 0 < M) (d : ℝ) : cost (2 * M) M 0 d = M * (1 - 1 / √(1 + (d / (2 * M)) ^ 2)) := by
  have h := cost_real (ε := 2 * M) (by positivity) M 0 d
  rw [Complex.ofReal_zero] at h
  rw [h, two_places (by positivity)]
  have e : ‖(0 : ℝ) - d‖ ^ 2 + (2 * M) ^ 2 = (2 * M) ^ 2 * (1 + (d / (2 * M)) ^ 2) := by
    rw [zero_sub, norm_neg, Real.norm_eq_abs, sq_abs]
    field_simp
    ring
  have hp : 0 < √(1 + (d / (2 * M)) ^ 2) := Real.sqrt_pos.2 (by positivity)
  rw [e, Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]
  field_simp

/-- **Its two spins `±a`**: `M(1/√(1 − (a/M)²) − 1)`, the kinetic energy `M(γ − 1)` at the speed `a/M`. -/
theorem spin_cost (h : a < M) (ha : 0 < a) : cost (2 * M) M (Complex.I * a) (Complex.I * (-a : ℝ)) = M * (1 / √(1 - (a / M) ^ 2) - 1) := by
  have hM := ha.trans h
  have h1 : 0 < 1 - (a / M) ^ 2 := by
    have : a / M < 1 := (div_lt_one hM).2 h
    have h0 : 0 < a / M := by positivity
    nlinarith
  rw [cost, sep_spin, sep_spin, sep_spin, Complex.ofReal_re, Complex.ofReal_re, Complex.ofReal_re]
  have e1 : (2 * M) ^ 2 - (a + a) ^ 2 = (2 * M) ^ 2 * (1 - (a / M) ^ 2) := by field_simp; ring
  have e2 : (2 * M) ^ 2 - (-a + -a) ^ 2 = (2 * M) ^ 2 * (1 - (a / M) ^ 2) := by field_simp; ring
  have e3 : (2 * M) ^ 2 - (a + -a) ^ 2 = (2 * M) ^ 2 := by ring
  have hp := Real.sqrt_pos.2 h1
  rw [e1, e2, e3, Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]
  field_simp
  ring

/-- It is `M r₋/√(M² − a²)`, infinite at full spin. -/
theorem spin_cost_horizons (h : a < M) (ha : 0 < a) :
    cost (2 * M) M (Complex.I * a) (Complex.I * (-a : ℝ)) = M * RH.KerrComplexTime.rm M a / RH.KerrComplexTime.D M a := by
  have hM := ha.trans h
  have hD := RH.KerrComplexTime.D_pos h ha.le
  have e : √(1 - (a / M) ^ 2) = RH.KerrComplexTime.D M a / M := by
    have k : 1 - (a / M) ^ 2 = (M ^ 2 - a ^ 2) / M ^ 2 := by field_simp
    rw [k, Real.sqrt_div' _ (by positivity), Real.sqrt_sq hM.le]
    rfl
  rw [spin_cost h ha, e]
  unfold RH.KerrComplexTime.rm
  field_simp

end RH.PenroseCollapse

#print axioms RH.PenroseCollapse.gauss_psd
#print axioms RH.PenroseCollapse.gauss_strict
#print axioms RH.PenroseCollapse.energy_nonneg
#print axioms RH.PenroseCollapse.energy_pos
#print axioms RH.PenroseCollapse.energy_comm
#print axioms RH.PenroseCollapse.energy_triangle
#print axioms RH.PenroseCollapse.two_places
#print axioms RH.PenroseCollapse.two_places_lt
#print axioms RH.PenroseCollapse.two_places_mono
#print axioms RH.PenroseCollapse.two_places_le
#print axioms RH.PenroseCollapse.below_rest_energy
#print axioms RH.PenroseCollapse.slower_than_compton
#print axioms RH.PenroseCollapse.planck_scale
#print axioms RH.PenroseCollapse.spin_psd
#print axioms RH.PenroseCollapse.cost_real
#print axioms RH.PenroseCollapse.place_cost
#print axioms RH.PenroseCollapse.spin_cost
#print axioms RH.PenroseCollapse.spin_cost_horizons
