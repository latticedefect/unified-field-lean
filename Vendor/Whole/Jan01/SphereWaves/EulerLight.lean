import Vendor.Whole.Dec24.GravityLaw.Calculus.Partial
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Cotangent

/-!
# The Euler factor of a prime is the field of one charge, and its poles are light in a closed universe

An Euler factor `1/(1 − a q^{−s} + q^{1−2s})` with `|a| ≤ 2√q` names a class of points of the three-sphere, those at the height `x₀ = a/(2√q)` over the equator: the class of Frobenius in `SU(2)` (`class_iff`).

* **`euler_charge`**: for real `s` the factor is `1/|r x − 1|²`, with `x` in the class and `r = √q q^{−s}`. **`charge_harmonic`**: `1/|y − 1|²` solves Laplace's equation in four dimensions: it is the field of a charge that sits at the point 1.
  So the factor is the field of that charge, felt at the point of Frobenius moved in or out by `r`.
* `critical_sphere`: the critical line `s = ½` is the sphere itself, `s > ½` its inside. **`kelvin`**: the inversion `y ↦ y/|y|²` in this sphere, which changes `s` into `1 − s`, keeps the field up to `|y|²`: the factor's own functional equation.
* `front`: the points that light from 1 reaches in the time `τ` are those with `x₀ = cos τ`. **`pole_is_arrival`**: at `s = ½ + it` the factor has a pole exactly when light that left the point 1 reaches the class of Frobenius in the time `t log q`.
* `two_rays`: the wave there is made of two rays, one from each side of the sphere.

**What was there.** The angles of the poles are `RH.ChemicalPotential.pole_line`; `RH.PrimePlaquette.hasSum_return` is the sum over the characters, which here is the sum over the scalar waves of `modes_count`, one for every frequency;
`RH.TrappedLight.frequency_is_light` has the same frequencies as light around a hole. The time and the light cone on the sphere are in `cone` of Emad Mostaque's `EightGeometry` (https://github.com/emad-ii/physics). The charge, the inversion and the join with the
Euler factor are ours.

**Triviality check.** `pole_is_arrival` is `1 − 2 cos θ z + z² = 2z (cos τ − cos θ)`, and says no more about the zeros of an `L`-function than `pole_line` does. What is more than the algebra is `charge_harmonic` with `kelvin`: the two sides of the critical line are the
inside and the outside of a sphere, and the functional equation of each factor is the symmetry of a field in four dimensions, where the power of `|y|` that the inversion needs is the square.
-/

set_option autoImplicit false

noncomputable section

namespace RH.SphereWaves

open RH.GravityLaw RH.GravityLaw.Calculus Filter Topology

/-- The square of the distance to the point 1 of the sphere. -/
def toOne (y : Coord 4) : ℝ := (y 0 - 1) ^ 2 + y 1 ^ 2 + y 2 ^ 2 + y 3 ^ 2

/-- **The field of a charge at the point 1**, in four dimensions. -/
def charge (y : Coord 4) : ℝ := (toOne y)⁻¹

/-- The way from the point 1. -/
def off (i : Fin 4) (y : Coord 4) : ℝ := y i - if i = 0 then 1 else 0

theorem toOne_off (y : Coord 4) : toOne y = ∑ i, off i y ^ 2 := by simp [toOne, off, Fin.sum_univ_four]

theorem off_diff (i : Fin 4) (y : Coord 4) : DifferentiableAt ℝ (off i) y := (differentiableAt_apply i y).sub_const _

theorem off_partial (i j : Fin 4) (y : Coord 4) : coordPartial i (off j) y = if i = j then 1 else 0 := by
  show coordPartial i (fun q : Coord 4 => q j - if j = 0 then 1 else 0) y = _
  rw [coordPartial_sub (differentiableAt_apply j y) (differentiableAt_const _), coordPartial_coord, coordPartial_const, sub_zero]

theorem toOne_diff (y : Coord 4) : DifferentiableAt ℝ toOne y := by unfold toOne; fun_prop

theorem toOne_partial (i : Fin 4) (y : Coord 4) : coordPartial i toOne y = 2 * off i y := by
  have d := fun j => (off_diff j y).fun_pow 2
  have e : toOne = fun q => off 0 q ^ 2 + off 1 q ^ 2 + off 2 q ^ 2 + off 3 q ^ 2 := by funext q; rw [toOne_off, Fin.sum_univ_four]
  rw [e, coordPartial_add (((d 0).fun_add (d 1)).fun_add (d 2)) (d 3), coordPartial_add ((d 0).fun_add (d 1)) (d 2), coordPartial_add (d 0) (d 1)]
  simp only [coordPartial_pow (off_diff _ y), off_partial]
  fin_cases i <;> simp

/-- **The field of the charge solves Laplace's equation**, away from the charge. -/
theorem charge_harmonic {y : Coord 4} (h : toOne y ≠ 0) : ∑ i, coordPartial i (coordPartial i charge) y = 0 := by
  have near : ∀ᶠ q in 𝓝 y, toOne q ≠ 0 := (toOne_diff y).continuousAt.eventually_ne h
  have one : ∀ i, coordPartial i charge =ᶠ[𝓝 y] fun q => -(2 * off i q) / toOne q ^ 2 := fun i => near.mono fun q hq => by
    show coordPartial i (fun q => (toOne q)⁻¹) q = _
    rw [coordPartial_inv (toOne_diff q) hq, toOne_partial]
  have two : ∀ i, coordPartial i (coordPartial i charge) y = -2 / toOne y ^ 2 + 8 * off i y ^ 2 / toOne y ^ 3 := fun i => by
    rw [RH.GravityLaw.Calculus.coordPartial_congr (one i), coordPartial_div ((off_diff i y).const_mul 2).fun_neg ((toOne_diff y).fun_pow 2) (pow_ne_zero 2 h), coordPartial_neg, coordPartial_const_mul, off_partial, if_pos rfl,
      coordPartial_pow (toOne_diff y), toOne_partial]
    field_simp; push_cast; ring
  simp only [two]
  rw [Finset.sum_add_distrib, ← Finset.sum_div, ← Finset.sum_div, ← Finset.mul_sum, ← toOne_off]
  simp; field_simp; ring

/-! ## The point of Frobenius -/

/-- **Ramanujan's bound says that there is such a point**: the height `a/(2√q)` is met on the sphere exactly when `|a| ≤ 2√q`. -/
theorem class_iff {q a : ℝ} (hq : 0 < q) : (∃ x : Fin 4 → ℝ, ∑ i, x i ^ 2 = 1 ∧ x 0 = a / (2 * √q)) ↔ |a| ≤ 2 * √q := by
  have h2 : 0 < 2 * √q := by positivity
  have k : |a| ≤ 2 * √q ↔ (a / (2 * √q)) ^ 2 ≤ 1 := by rw [sq_le_one_iff_abs_le_one, abs_div, abs_of_pos h2, div_le_one h2]
  rw [k]
  constructor
  · rintro ⟨x, h1, h0⟩
    rw [← h0, ← h1]; exact Finset.single_le_sum (f := fun i => x i ^ 2) (fun i _ => sq_nonneg _) (Finset.mem_univ 0)
  · intro h
    exact ⟨![a / (2 * √q), √(1 - (a / (2 * √q)) ^ 2), 0, 0], by simp [Fin.sum_univ_four, Real.sq_sqrt (sub_nonneg.2 h)], rfl⟩

theorem toOne_ray {x : Fin 4 → ℝ} (h : ∑ i, x i ^ 2 = 1) (r : ℝ) : toOne (r • x) = 1 - 2 * r * x 0 + r ^ 2 := by
  rw [Fin.sum_univ_four] at h
  simp only [toOne, Pi.smul_apply, smul_eq_mul]; linear_combination r ^ 2 * h

/-- **The Euler factor is the field of the charge at the point of Frobenius**, moved along its ray by `r = √q q^{−s}`. -/
theorem euler_charge {q a : ℝ} (hq : 0 < q) {x : Fin 4 → ℝ} (h1 : ∑ i, x i ^ 2 = 1) (h0 : x 0 = a / (2 * √q)) (s : ℝ) :
    (1 - a * q ^ (-s) + q * (q ^ (-s)) ^ 2)⁻¹ = charge ((√q * q ^ (-s)) • x) := by
  have h : √q ≠ 0 := (Real.sqrt_pos.2 hq).ne'
  rw [charge, toOne_ray h1, h0, mul_pow, Real.sq_sqrt hq.le]
  congr 2; field_simp

/-- **The critical line is the sphere**: the point lies on it for `s = ½`, inside for `s > ½` and outside for `s < ½`. -/
theorem critical_sphere {q : ℝ} (hq : 1 < q) (s : ℝ) : √q * q ^ (-s) = q ^ (1 / 2 - s) ∧ (q ^ (1 / 2 - s) = 1 ↔ s = 1 / 2) ∧ (q ^ (1 / 2 - s) < 1 ↔ 1 / 2 < s) := by
  have h0 : 0 < q := by linarith
  refine ⟨by rw [Real.sqrt_eq_rpow, ← Real.rpow_add h0]; rfl, ?_, ?_⟩
  · rw [Real.rpow_def_of_pos h0, Real.exp_eq_one_iff, mul_eq_zero, or_iff_right (Real.log_pos hq).ne']; exact ⟨fun h => by linarith, fun h => by linarith⟩
  · rw [Real.rpow_lt_one_iff_of_pos h0]
    exact ⟨fun h => by rcases h with h | h <;> linarith [h.1, h.2], fun h => Or.inl ⟨hq, by linarith⟩⟩

/-- **The inversion in the sphere** keeps the field up to the square of the distance, and on the ray of Frobenius it changes `s` into `1 − s`. -/
theorem kelvin {y : Coord 4} (h : ∑ i, y i ^ 2 ≠ 0) : charge ((∑ i, y i ^ 2)⁻¹ • y) = (∑ i, y i ^ 2) * charge y := by
  have e : toOne y = (∑ i, y i ^ 2) * toOne ((∑ i, y i ^ 2)⁻¹ • y) := by
    set n := ∑ i, y i ^ 2 with hn
    rw [Fin.sum_univ_four] at hn
    simp only [toOne, Pi.smul_apply, smul_eq_mul]
    field_simp
    linear_combination (1 - n) * hn
  rw [charge, charge, e, mul_inv, mul_inv_cancel_left₀ h]

theorem kelvin_line {q : ℝ} (hq : 0 < q) (s : ℝ) : (q ^ (1 / 2 - s))⁻¹ = q ^ (1 / 2 - (1 - s)) := by rw [← Real.rpow_neg hq.le]; congr 1; ring

/-! ## Light -/

/-- **The front of light**: from the point 1 it goes along great circles, and after the time `τ` it is at the points of height `cos τ`. -/
theorem front {x : Fin 4 → ℝ} (h1 : ∑ i, x i ^ 2 = 1) (τ : ℝ) :
    (∃ v : Fin 4 → ℝ, ∑ i, v i ^ 2 = 1 ∧ v 0 = 0 ∧ x = Real.cos τ • Pi.single 0 1 + Real.sin τ • v) ↔ x 0 = Real.cos τ := by
  constructor
  · rintro ⟨v, -, h0, rfl⟩; simp [h0]
  · intro h
    rw [Fin.sum_univ_four] at h1
    have cs := Real.sin_sq_add_cos_sq τ
    by_cases hs : Real.sin τ = 0
    · have z : x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2 = 0 := by rw [h] at h1; rw [hs] at cs; linear_combination h1 - cs
      have z1 : x 1 = 0 := by nlinarith [sq_nonneg (x 1), sq_nonneg (x 2), sq_nonneg (x 3)]
      have z2 : x 2 = 0 := by nlinarith [sq_nonneg (x 1), sq_nonneg (x 2), sq_nonneg (x 3)]
      have z3 : x 3 = 0 := by nlinarith [sq_nonneg (x 1), sq_nonneg (x 2), sq_nonneg (x 3)]
      refine ⟨![0, 1, 0, 0], by simp [Fin.sum_univ_four], rfl, funext fun i => ?_⟩
      fin_cases i <;> simp [hs, h, z1, z2, z3]
    · refine ⟨![0, x 1 / Real.sin τ, x 2 / Real.sin τ, x 3 / Real.sin τ], ?_, rfl, funext fun i => ?_⟩
      · simp [Fin.sum_univ_four]; field_simp; rw [h] at h1; linear_combination h1 - cs
      · fin_cases i <;> simp [h] <;> field_simp

/-- On the critical line the factor is `2 e^{−iτ} (cos τ − x₀)`, with the time `τ = t log q`. -/
theorem factor_line {q : ℝ} (hq : 0 < q) (a t : ℝ) :
    1 - a * (q : ℂ) ^ (-(1 / 2 + t * Complex.I)) + q * ((q : ℂ) ^ (-(1 / 2 + t * Complex.I))) ^ 2 =
      2 * Complex.exp (-(t * Real.log q * Complex.I)) * ((Real.cos (t * Real.log q) - a / (2 * √q) : ℝ) : ℂ) := by
  have h : (√q : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.2 hq).ne'
  have hs : (√q : ℂ) ^ 2 = q := by exact_mod_cast Real.sq_sqrt hq.le
  have q0 : (q : ℂ) ≠ 0 := by exact_mod_cast hq.ne'
  set z := (q : ℂ) ^ (-(1 / 2 + t * Complex.I)) with hz
  set E := Complex.exp (-(t * Real.log q * Complex.I)) with hE
  have e : (√q : ℂ) * z = E := by
    rw [hz, neg_add, Complex.cpow_add _ _ q0, hE, Complex.cpow_neg, show (q : ℂ) ^ (1 / 2 : ℂ) = √q by rw [Real.sqrt_eq_rpow, Complex.ofReal_cpow hq.le]; norm_num, ← mul_assoc, mul_inv_cancel₀ h, one_mul,
      Complex.cpow_def_of_ne_zero q0, ← Complex.ofReal_log hq.le]
    congr 1; ring
  have c : 2 * E * Complex.cos (t * Real.log q) = 1 + E ^ 2 := by
    have : Complex.exp (t * Real.log q * Complex.I) * E = 1 := by rw [hE, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
    rw [Complex.cos, neg_mul, ← hE]; linear_combination this
  have z' : z = E / √q := by rw [← e]; field_simp
  push_cast
  rw [mul_sub, c, ← e, z']
  rw [show (√q : ℂ) * (E / √q) = E by field_simp]
  have : (q : ℂ) * (E / √q) ^ 2 = E ^ 2 := by rw [div_pow, hs]; field_simp
  rw [this]; field_simp; ring

/-- **A pole of the Euler factor is the arrival of light.** Let `x` be in the class of Frobenius. At `s = ½ + it` the factor has a pole exactly when light that left the point 1 of the sphere is at `x` after the time `t log q`. -/
theorem pole_is_arrival {q : ℝ} (hq : 0 < q) {a : ℝ} {x : Fin 4 → ℝ} (h1 : ∑ i, x i ^ 2 = 1) (h0 : x 0 = a / (2 * √q)) (t : ℝ) :
    1 - a * (q : ℂ) ^ (-(1 / 2 + t * Complex.I)) + q * ((q : ℂ) ^ (-(1 / 2 + t * Complex.I))) ^ 2 = 0 ↔
      ∃ v : Fin 4 → ℝ, ∑ i, v i ^ 2 = 1 ∧ v 0 = 0 ∧ x = Real.cos (t * Real.log q) • Pi.single 0 1 + Real.sin (t * Real.log q) • v := by
  rw [front h1, factor_line hq, mul_eq_zero, or_iff_right (mul_ne_zero two_ne_zero (Complex.exp_ne_zero _)), Complex.ofReal_eq_zero, sub_eq_zero, h0, eq_comm]

/-- **The wave from the point 1 is two rays**, that run round the sphere from its two sides: `sin θ/(cos τ − cos θ) = ½ (cot ((θ − τ)/2) + cot ((θ + τ)/2))`. -/
theorem two_rays {θ τ : ℝ} (h1 : Real.sin ((θ - τ) / 2) ≠ 0) (h2 : Real.sin ((θ + τ) / 2) ≠ 0) :
    Real.sin θ / (Real.cos τ - Real.cos θ) = (Real.cot ((θ - τ) / 2) + Real.cot ((θ + τ) / 2)) / 2 := by
  set A := (θ - τ) / 2 with hA
  set B := (θ + τ) / 2 with hB
  have e1 : Real.sin θ = Real.sin A * Real.cos B + Real.cos A * Real.sin B := by rw [← Real.sin_add, hA, hB]; congr 1; ring
  have e2 : Real.cos τ - Real.cos θ = 2 * (Real.sin A * Real.sin B) := by
    rw [show τ = B - A by rw [hA, hB]; ring, show θ = A + B by rw [hA, hB]; ring, Real.cos_sub, Real.cos_add]; ring
  rw [e1, e2, Real.cot_eq_cos_div_sin, Real.cot_eq_cos_div_sin]; field_simp; ring

end RH.SphereWaves
