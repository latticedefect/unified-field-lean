import Vendor.Whole.Jan01.OneLagrangian.Limit
import Vendor.Whole.Jan01.ThesisCh12.Maxwell
import Vendor.Whole.Dec31.CascadeBoxes.LorentzForce

/-!
# The charge itself: the same angle gives the Lorentz force, and light pays for it

`Limit.lean` varies the potential and gets Maxwell's equation. Here the path of the charge is varied, with the same potential and the same field.

* **`angle_is_action`**: the angle that the electron takes along a way is `∫ u · A dt` over it. That is the light term of a charge's Lagrangian `½ m g(u, u) + q u · A`. So the action on the ways and the action of a path have one and the same coupling.
* **`lorentz`**: the Euler–Lagrange equations of that Lagrangian are `m u'_μ = q F_μν u^ν`, the Lorentz force, with the field `F` of `maxwell`. It holds for any constant signs of the metric. In space and time, with `E` and `B`, it is `RH.CascadeBoxes.hamilton_iff_lorentz`.
* **`mass_stays`**: along such a path `g(u, u)` never changes (`RH.CascadeBoxes.mass_kept`).
* **`light_pays`**: where Maxwell's equation holds with the charge as its source and the charge obeys the Lorentz force, the stress of light loses, place by place, just the momentum that the charge gains. It is `RH.ThesisCh12.Maxwell.maxwell_div` read on both equations, in real time.
-/

set_option autoImplicit false

noncomputable section

namespace RH.OneLagrangian

open Matrix Filter Topology RH.GravityLaw
attribute [-instance] Classical.decEq Classical.propDecidable

variable {A : Coord 4 → Coord 4}

/-- **The angle of a way is the light term of a charge's action over it.** -/
theorem angle_is_action (A : Coord 4 → Coord 4) (hA : Continuous A) (a : ℝ) (y : Coord 4) (v : Way) : phase A a y v = ∫ t in (0 : ℝ)..a, ∑ m, vec v m * A (y + t • vec v) m := by
  have i : ∀ m, IntervalIntegrable (fun t : ℝ => vec v m * A (y + t • vec v) m) MeasureTheory.volume 0 a := fun m =>
    (continuous_const.mul ((continuous_apply m).comp (hA.comp (by fun_prop)))).intervalIntegrable _ _
  rw [intervalIntegral.integral_finsetSum fun m _ => i m, phase, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  have h := intervalIntegral.mul_integral_comp_mul_right (a := 0) (b := 1) (f := fun t : ℝ => A (y + t • vec v) m) a
  rw [zero_mul, one_mul] at h
  rw [intervalIntegral.integral_const_mul, ← h, vec]; ring

/-- **The Lagrangian of a charge**: its motion, with the signs `g` of the metric, and its angle. -/
def lagr (g : Fin 4 → ℝ) (m q : ℝ) (A : Coord 4 → Coord 4) (x u : Coord 4) : ℝ := m / 2 * ∑ i, g i * u i ^ 2 + q * ∑ i, u i * A x i

theorem lagr_speed (g : Fin 4 → ℝ) (m q : ℝ) (x u : Coord 4) (i : Fin 4) : coordPartial i (fun w => lagr g m q A x w) u = m * g i * u i + q * A x i := by
  have p : ∀ j, HasFDerivAt (fun w : Coord 4 => w j) (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) j) u := fun j => hasFDerivAt_apply j u
  have h := ((HasFDerivAt.fun_sum (u := Finset.univ) fun j _ => ((p j).pow 2).const_mul (g j)).const_mul (m / 2)).add ((HasFDerivAt.fun_sum (u := Finset.univ) fun j _ => (p j).mul_const (A x j)).const_mul q)
  rw [coordPartial, show (fun w => lagr g m q A x w) = (fun w => m / 2 * ∑ j, g j * w j ^ 2) + fun w => q * ∑ j, w j * A x j from rfl]
  rw [HasFDerivAt.fderiv (by exact h)]
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, ContinuousLinearMap.sum_apply, ContinuousLinearMap.proj_apply, smul_eq_mul, Pi.single_apply]
  simp
  ring

theorem lagr_place (g : Fin 4 → ℝ) (m q : ℝ) {x : Coord 4} (hA : DifferentiableAt ℝ A x) (u : Coord 4) (i : Fin 4) : coordPartial i (fun z => lagr g m q A z u) x = q * ∑ j, u j * coordPartial i (fun z => A z j) x := by
  have c : ∀ j, HasFDerivAt (fun z => A z j) (fderiv ℝ (fun z => A z j) x) x := fun j => ((differentiableAt_pi.1 hA) j).hasFDerivAt
  have h := ((HasFDerivAt.fun_sum (u := Finset.univ) fun j _ => (c j).const_mul (u j)).const_mul q).const_add (m / 2 * ∑ i, g i * u i ^ 2)
  rw [coordPartial, show (fun z => lagr g m q A z u) = fun z => m / 2 * ∑ i, g i * u i ^ 2 + q * ∑ j, u j * A z j from rfl, h.fderiv]
  simp only [ContinuousLinearMap.smul_apply, ContinuousLinearMap.sum_apply, smul_eq_mul, coordPartial]

/-- **Vary the path: the Lorentz force.** A path obeys the Euler–Lagrange equations of the charge's Lagrangian exactly if `m g_i u_i' = q Σ_j F_ij u_j`, with the field `F` of Maxwell's equation. -/
theorem lorentz {g : Fin 4 → ℝ} (hg : ∀ i, g i ≠ 0) {m : ℝ} (hm : m ≠ 0) (q : ℝ) {x u : ℝ → Coord 4} (hA : ∀ t, DifferentiableAt ℝ A (x t)) (hx : ∀ t, HasDerivAt x (u t) t) :
    (∀ t i, HasDerivAt (fun s => coordPartial i (fun w => lagr g m q A (x s) w) (u s)) (coordPartial i (fun z => lagr g m q A z (u t)) (x t)) t) ↔
      ∀ t i, HasDerivAt (fun s => u s i) (q / (m * g i) * ∑ j, field A i j (x t) * u t j) t := by
  have along : ∀ t i, HasDerivAt (fun s => A (x s) i) (∑ j, u t j * coordPartial j (fun z => A z i) (x t)) t := fun t i => by
    have h := ((differentiableAt_pi.1 (hA t)) i).hasFDerivAt.comp_hasDerivAt t (hx t)
    refine h.congr_deriv ?_
    conv_lhs => rw [vec_sum (u t)]
    simp only [map_sum, map_smul, smul_eq_mul, coordPartial]
  refine forall_congr' fun t => forall_congr' fun i => ?_
  simp only [lagr_speed]
  rw [lagr_place g m q (hA t)]
  have gi := hg i
  have mg : m * g i ≠ 0 := mul_ne_zero hm (hg i)
  have F : ∑ j, field A i j (x t) * u t j = ∑ j, u t j * coordPartial i (fun z => A z j) (x t) - ∑ j, u t j * coordPartial j (fun z => A z i) (x t) := by
    rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun j _ => by rw [field]; ring
  constructor
  · intro h
    have k := (h.sub ((along t i).const_mul q)).const_mul (m * g i)⁻¹
    refine (k.congr_of_eventuallyEq (Eventually.of_forall fun s => ?_)).congr_deriv ?_
    · simp only [Pi.sub_apply]; field_simp; ring
    · rw [F]; field_simp
  · intro h
    have k := (h.const_mul (m * g i)).add ((along t i).const_mul q)
    refine k.congr_deriv ?_
    rw [F]; field_simp; ring

/-- **The force never changes the mass.** -/
theorem mass_stays {g : Fin 4 → ℝ} (hg : ∀ i, g i ≠ 0) {m : ℝ} (q : ℝ) {x u : ℝ → Coord 4}
    (h : ∀ t i, HasDerivAt (fun s => u s i) (q / (m * g i) * ∑ j, field A i j (x t) * u t j) t) (s t : ℝ) : ∑ i, g i * u s i ^ 2 = ∑ i, g i * u t i ^ 2 := by
  have k := RH.CascadeBoxes.mass_kept (diagonal g) (diagonal_transpose g) (F := fun t => Matrix.of fun i j => q / (m * g i) * field A i j (x t)) (u := u) (fun t => by
    ext i j
    rw [transpose_apply, Matrix.neg_apply, diagonal_mul, diagonal_mul, Matrix.of_apply, Matrix.of_apply]
    have a := hg i; have b := hg j
    rw [show field A j i (x t) = -field A i j (x t) by rw [field, field]; ring]
    by_cases hm : m = 0
    · simp [hm]
    · field_simp) (fun t => hasDerivAt_pi.2 fun i => (h t i).congr_deriv (by
        rw [mulVec, dotProduct, Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by rw [Matrix.of_apply]; ring)) s t
  have e : ∀ r, u r ⬝ᵥ (diagonal g *ᵥ u r) = ∑ i, g i * u r i ^ 2 := fun r => by
    rw [dotProduct]; exact Finset.sum_congr rfl fun i _ => by rw [mulVec_diagonal]; ring
  rwa [e, e] at k

open RH.ThesisCh12.Maxwell in
/-- **Light pays for the force.** Let the field at a point obey `dF = 0` and Maxwell's equation with a charge `q` of the velocity `u` as its source, and the charge the Lorentz force. Then the stress of light loses just what the momentum of the charge gains. In real time, with the signs `−, +, +, +`. -/
theorem light_pays (f : Fin 6 → ℝ) (d : Fin 4 → Fin 6 → ℝ) {m q : ℝ} {u a : Fin 4 → ℝ}
    (hM : ∀ ρ, ∑ μ, e μ * Dt d μ μ ρ = -(q * (e ρ * u ρ))) (hL : ∀ ν, m * (e ν * a ν) = q * ∑ ρ, asym f ν ρ * u ρ) (ν : Fin 4) :
    ∑ μ, e μ * dT (asym f) (Dt d) 1 0 μ μ ν = -(m * (e ν * a ν)) := by
  have h := maxwell_div f d 1 0 ν
  simp only [Pi.zero_apply, zero_mul, one_mul, zero_add, mul_zero, sub_zero, hM] at h
  rw [h, hL, Finset.mul_sum, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun ρ _ => ?_
  have s : e ρ * e ρ = 1 := by fin_cases ρ <;> simp [e]
  linear_combination (-(asym f ν ρ * q * u ρ)) * s

end RH.OneLagrangian

#print axioms RH.OneLagrangian.angle_is_action
#print axioms RH.OneLagrangian.lorentz
#print axioms RH.OneLagrangian.mass_stays
#print axioms RH.OneLagrangian.light_pays
