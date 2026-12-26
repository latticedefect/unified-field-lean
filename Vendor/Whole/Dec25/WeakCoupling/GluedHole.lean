import Vendor.Whole.Dec25.WeakCoupling.StarLimit
import Vendor.Whole.Dec25.HoleComplexTime.Temperature

/-!
# Gluing plaquettes on a link builds the Myers–Perry hole, one plane at a time

Tom, 2026-11-16: "a plaquette is the Myers–Perry black hole at d = 8? 7/2 which is 3.5 and the number of spin axes is its holonomy"; 2026-12-25: "its the same thing",
"the gluing of the plaquettes is building the higher dimension blackhole". ym_gap's `PlaquetteCell` has the counts of the first and leaves the identity open.

A Myers–Perry hole in `2n + 2` dimensions turns in `n` planes, with the spins `aᵢ`. At its horizon `r` read each plane as one plaquette of SU(2),
`Uᵢ = (r + i aᵢ)/√(r² + aᵢ²)` (`plane`). Then, for any spins in any number of planes:

* **`temperature_is_plaquettes`**: `κ r + ½ = ∑ᵢ (½tr Uᵢ)²`, with the surface gravity `κ` that comes from the metric (`temperature_from_metric`).
* **`area_is_plaquettes`**: `Π/r²ⁿ = ∏ᵢ (½tr Uᵢ)⁻²`, `Π = ∏ (r² + aᵢ²)`, the area of the horizon over that of the unit sphere. `rate_is_plaquette`: the rate of
  turning of a plane is `r Ωᵢ = −(½tr Uᵢ) c₁(Uᵢ)`.
* **`glue_plane`**: gluing on one more plaquette `U` goes from `D` to `D + 2` dimensions; it adds `(½tr U)²` to `κ r` and divides the area by `(½tr U)²`.
* **`every_glue_is_a_hole`**: any `n` plaquettes of SU(2) with positive trace, at any radius, are the planes of such a hole; `κ > 0` there exactly when `∑ (½tr Pᵢ)² > ½`.
* **`area_is_action`**: at a fixed radius the logarithm of the area is Wilson's action of the plaquettes, `2 ∑ (1 - ½tr Uᵢ)`, up to the factor `1/(½tr Uᵢ)`: the two agree to
  leading order when the plaquettes are close to one.
* **`drop_limit_is_hole`**: at a link of the `d`-dimensional lattice `d - 1` planes meet; the limit `2/(d-1)` of the drop is `2/(κ r + ½)` of the hole without spin with
  those planes, in `2d` dimensions. For `d = 4` that is three planes and eight dimensions, the cell of the 16 November reading.

**What the hole does not see** (`hole_is_blind`): each plaquette may be turned by its own rotation, and the hole is the same. It keeps the traces and forgets how the plaquettes
lie to each other. That is exactly what the drop is made of: the test function of `StarGluing` and `FullLink` is a commutator of two plaquettes. So the hole is the glued
plaquettes at rest, and it stands still under the Ricci flow (`HoleQuasicrystal.stands_still`); the flipping is what is added to it.

**Triviality check.** With `cos ψᵢ = r/√(r² + aᵢ²)` the first two are `∑ cos² ψᵢ` and `∏ 1/cos² ψᵢ`: a change of variables in the logarithmic derivative of `Π`. What is not by
construction is that the `κ` and the `Ωᵢ` of the actual vacuum metric are these class functions of plaquettes, one term for each plane with nothing mixed, and that the area is an action.
`drop_limit_is_hole` compares two counts of planes, no more.

What is not here: a statement that the state of the lattice gauge theory is a hole, or any dynamics that carries one to the other; odd dimensions; a hole for plaquettes with trace `≤ 0`.
-/

set_option autoImplicit false

noncomputable section

namespace RH.SharedLink

open MeasureTheory StatementsV3 YMCentre.Toy2D Filter Topology Finset
open RH.GravityLaw.MyersPerryVacuum (horizonFn mpOm)
open RH.HoleComplexTime (kap horizonFn_hasDerivAt)

variable {n : ℕ}

/-! ### A plane of rotation as a plaquette -/

lemma sq_pos {r : ℝ} (hr : r ≠ 0) (a : ℝ) : 0 < r ^ 2 + a ^ 2 := by positivity

/-- The plaquette of a plane that turns with the spin `a` at the horizon `r`. -/
def plane (r : ℝ) (hr : r ≠ 0) (a : ℝ) : SUN 2 :=
  su2 (r / √(r ^ 2 + a ^ 2)) (a / √(r ^ 2 + a ^ 2)) 0 0 (by
    have h := sq_pos hr a
    rw [div_pow, div_pow, Real.sq_sqrt h.le]; field_simp; ring)

lemma c0_plane (r : ℝ) (hr : r ≠ 0) (a : ℝ) : c0 (plane r hr a) = r / √(r ^ 2 + a ^ 2) := rfl
lemma c1_plane (r : ℝ) (hr : r ≠ 0) (a : ℝ) : c1 (plane r hr a) = a / √(r ^ 2 + a ^ 2) := rfl

lemma c0_plane_sq (r : ℝ) (hr : r ≠ 0) (a : ℝ) : c0 (plane r hr a) ^ 2 = r ^ 2 / (r ^ 2 + a ^ 2) := by
  rw [c0_plane, div_pow, Real.sq_sqrt (sq_pos hr a).le]

/-! ### Temperature, rates and area -/

lemma deriv_horizonFn (μ : ℝ) (a : Fin n → ℝ) {r : ℝ} (hr : r ≠ 0) :
    deriv (horizonFn μ a) r = (∏ i, (r ^ 2 + a i ^ 2)) * ∑ i, 2 * r / (r ^ 2 + a i ^ 2) - μ := by
  have h1 : ∀ i ∈ (univ : Finset (Fin n)), HasDerivAt (fun x : ℝ => x ^ 2 + a i ^ 2) (2 * r) r := fun i _ => by
    simpa using (hasDerivAt_pow 2 r).add_const (a i ^ 2)
  have h2 := (HasDerivAt.fun_finsetProd h1).fun_sub ((hasDerivAt_id' r).const_mul μ)
  have h3 : deriv (horizonFn μ a) r = _ := h2.deriv
  rw [h3, mul_one, mul_sum]
  congr 1
  refine sum_congr rfl fun i _ => ?_
  have hi := (sq_pos hr (a i)).ne'
  rw [← mul_prod_erase univ (fun j => r ^ 2 + a j ^ 2) (mem_univ i), smul_eq_mul]
  field_simp

/-- **The temperature of the hole is a sum over its plaquettes**: `κ r + ½ = ∑ (½tr Uᵢ)²`. -/
theorem temperature_is_plaquettes (μ : ℝ) (a : Fin n → ℝ) {r : ℝ} (hr : r ≠ 0) (hh : horizonFn μ a r = 0) :
    kap μ a r * r + 1 / 2 = ∑ i, c0 (plane r hr (a i)) ^ 2 := by
  have hP : (∏ i, (r ^ 2 + a i ^ 2)) ≠ 0 := (prod_pos fun i _ => sq_pos hr (a i)).ne'
  have hμ : μ * r = ∏ i, (r ^ 2 + a i ^ 2) := by unfold horizonFn at hh; linarith
  have e : ∑ i, c0 (plane r hr (a i)) ^ 2 = r / 2 * ∑ i, 2 * r / (r ^ 2 + a i ^ 2) := by
    rw [mul_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [c0_plane_sq]; ring
  rw [e, kap, deriv_horizonFn μ a hr]
  set P := ∏ i, (r ^ 2 + a i ^ 2)
  set S := ∑ i, 2 * r / (r ^ 2 + a i ^ 2)
  have : (P * S - μ) / (2 * P) * r = r / 2 * S - μ * r / (2 * P) := by field_simp
  rw [this, hμ]
  field_simp; ring

/-- The rate of turning of a plane is read from its plaquette. -/
theorem rate_is_plaquette (a : Fin n → ℝ) {r : ℝ} (hr : r ≠ 0) (i : Fin n) :
    r * mpOm a r i = -(c0 (plane r hr (a i)) * c1 (plane r hr (a i))) := by
  have h := sq_pos hr (a i)
  rw [c0_plane, c1_plane, mpOm, div_mul_div_comm, Real.mul_self_sqrt h.le]
  ring

/-- **The area of the horizon is a product over its plaquettes.** -/
theorem area_is_plaquettes (a : Fin n → ℝ) {r : ℝ} (hr : r ≠ 0) :
    (∏ i, (r ^ 2 + a i ^ 2)) / r ^ (2 * n) = ∏ i, (c0 (plane r hr (a i)) ^ 2)⁻¹ := by
  have e : r ^ (2 * n) = ∏ _i : Fin n, r ^ 2 := by simp [pow_mul]
  rw [e, ← prod_div_distrib]
  refine prod_congr rfl fun i _ => ?_
  rw [c0_plane_sq, inv_div]

/-- **Gluing on one more plaquette**: two more dimensions, `(½tr U)²` more temperature, the area over `(½tr U)²`. -/
theorem glue_plane (μ μ' : ℝ) (a : Fin n → ℝ) (b : ℝ) {r : ℝ} (hr : r ≠ 0) (hh : horizonFn μ a r = 0)
    (hh' : horizonFn μ' (Fin.cons b a : Fin (n + 1) → ℝ) r = 0) :
    kap μ' (Fin.cons b a : Fin (n + 1) → ℝ) r * r = kap μ a r * r + c0 (plane r hr b) ^ 2 ∧
      (∏ i, (r ^ 2 + (Fin.cons b a : Fin (n + 1) → ℝ) i ^ 2)) / r ^ (2 * (n + 1)) =
        ((∏ i, (r ^ 2 + a i ^ 2)) / r ^ (2 * n)) / c0 (plane r hr b) ^ 2 := by
  constructor
  · have h1 := temperature_is_plaquettes μ a hr hh
    have h2 := temperature_is_plaquettes μ' (Fin.cons b a : Fin (n + 1) → ℝ) hr hh'
    rw [Fin.sum_univ_succ] at h2
    simp only [Fin.cons_zero, Fin.cons_succ] at h2
    linarith
  · rw [area_is_plaquettes _ hr, area_is_plaquettes _ hr, Fin.prod_univ_succ]
    simp only [Fin.cons_zero, Fin.cons_succ]
    rw [mul_comm, div_eq_mul_inv]

/-! ### Every glue is a hole -/

/-- The spin of the plane that a plaquette `P` is, at the horizon `r`. -/
def spinOf (r : ℝ) (P : SUN 2) : ℝ := r * √(1 - c0 P ^ 2) / c0 P

lemma spinOf_sq {r : ℝ} {P : SUN 2} (hP : 0 < c0 P) : r ^ 2 + spinOf r P ^ 2 = (r / c0 P) ^ 2 := by
  have h : 0 ≤ 1 - c0 P ^ 2 := by nlinarith [sum_sq P, sq_nonneg (c1 P), sq_nonneg (c2 P), sq_nonneg (c3 P)]
  rw [spinOf, div_pow, mul_pow, Real.sq_sqrt h, div_pow]
  field_simp; ring

lemma c0_plane_spinOf {r : ℝ} (hr : 0 < r) {P : SUN 2} (hP : 0 < c0 P) : c0 (plane r hr.ne' (spinOf r P)) = c0 P := by
  rw [c0_plane, spinOf_sq hP, Real.sqrt_sq (by positivity)]
  field_simp

/-- **Any plaquettes of positive trace, glued, are a Myers–Perry hole**: the horizon is at the chosen radius, its planes have the traces of the plaquettes, and it is warm
exactly when the squares of the half traces add to more than `½`. -/
theorem every_glue_is_a_hole {r : ℝ} (hr : 0 < r) (P : Fin n → SUN 2) (hP : ∀ i, 0 < c0 (P i)) :
    ∃ μ : ℝ, horizonFn μ (fun i => spinOf r (P i)) r = 0 ∧ (∀ i, c0 (plane r hr.ne' (spinOf r (P i))) = c0 (P i)) ∧
      kap μ (fun i => spinOf r (P i)) r * r + 1 / 2 = ∑ i, c0 (P i) ^ 2 ∧
      (0 < kap μ (fun i => spinOf r (P i)) r ↔ 1 / 2 < ∑ i, c0 (P i) ^ 2) := by
  have hh : horizonFn ((∏ i, (r ^ 2 + spinOf r (P i) ^ 2)) / r) (fun i => spinOf r (P i)) r = 0 := by
    unfold horizonFn; field_simp; ring
  have ht := temperature_is_plaquettes _ _ hr.ne' hh
  simp only [c0_plane_spinOf hr (hP _)] at ht
  refine ⟨_, hh, fun i => c0_plane_spinOf hr (hP i), ht, ?_⟩
  rw [← ht]
  constructor
  · intro h; linarith [mul_pos h hr]
  · intro h; exact (mul_pos_iff_of_pos_right hr).mp (by linarith)

/-- **What the hole does not see**: each plaquette turned by its own rotation gives the same hole. -/
theorem hole_is_blind (r : ℝ) (P g : SUN 2) : spinOf r (g * P * g⁻¹) = spinOf r P := by
  have h : c0 (g * P * g⁻¹) = c0 P := by
    simp only [c1_mul, c2_mul, c0_mul, c3_mul, c0_inv, c1_inv, c2_inv, c3_inv]
    linear_combination c0 P * sum_sq g
  rw [spinOf, spinOf, h]

/-! ### The area is an action -/

/-- **At a fixed radius the logarithm of the area is Wilson's action of the plaquettes**, from below exactly and from above up to `1/(½tr U)`. -/
theorem area_is_action (a : Fin n → ℝ) {r : ℝ} (hr : 0 < r) :
    2 * ∑ i, (1 - c0 (plane r hr.ne' (a i))) ≤ Real.log ((∏ i, (r ^ 2 + a i ^ 2)) / r ^ (2 * n)) ∧
      Real.log ((∏ i, (r ^ 2 + a i ^ 2)) / r ^ (2 * n)) ≤ 2 * ∑ i, (1 - c0 (plane r hr.ne' (a i))) / c0 (plane r hr.ne' (a i)) := by
  have hc : ∀ i, 0 < c0 (plane r hr.ne' (a i)) := fun i => by rw [c0_plane]; have := sq_pos hr.ne' (a i); positivity
  have e : Real.log ((∏ i, (r ^ 2 + a i ^ 2)) / r ^ (2 * n)) = 2 * ∑ i, -Real.log (c0 (plane r hr.ne' (a i))) := by
    rw [area_is_plaquettes _ hr.ne', Real.log_prod fun i _ => (inv_pos.mpr (pow_pos (hc i) 2)).ne', mul_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [Real.log_inv, Real.log_pow]; push_cast; ring
  rw [e]
  constructor
  · refine mul_le_mul_of_nonneg_left (sum_le_sum fun i _ => ?_) two_pos.le
    linarith [Real.log_le_sub_one_of_pos (hc i)]
  · refine mul_le_mul_of_nonneg_left (sum_le_sum fun i _ => ?_) two_pos.le
    have h := Real.one_sub_inv_le_log_of_pos (hc i)
    have : (1 - c0 (plane r hr.ne' (a i))) / c0 (plane r hr.ne' (a i)) = (c0 (plane r hr.ne' (a i)))⁻¹ - 1 := by have := (hc i).ne'; field_simp
    rw [this]; linarith

/-! ### The link of the lattice -/

/-- **The limit of the drop at a link of the `d`-dimensional lattice, read on the hole with the link's `d - 1` planes**, in `2d` dimensions, without spin. -/
theorem drop_limit_is_hole {d : ℕ} (hd : 2 ≤ d) {O : Type*} [MeasurableSpace O] {ν : Measure O} [IsProbabilityMeasure ν]
    {A : O → Fin (2 * (d - 1)) → SUN 2} (hA : MeasurePreserving A ν (Measure.pi fun _ => sunHaar 2)) {t : Fin (2 * (d - 1)) → ℝ}
    (ht : ∑ j, t j = 0) (ht2 : ∑ j, t j ^ 2 = 2) {μ r : ℝ} (hr : r ≠ 0) (hh : horizonFn μ (fun _ : Fin (d - 1) => 0) r = 0) :
    Tendsto (fun β => starDrop ν A β t) atTop (𝓝 (2 / (kap μ (fun _ : Fin (d - 1) => 0) r * r + 1 / 2))) := by
  have h := tendsto_starDrop_dim hd hA ht ht2
  have e : kap μ (fun _ : Fin (d - 1) => 0) r * r + 1 / 2 = (d : ℝ) - 1 := by
    rw [temperature_is_plaquettes μ _ hr hh]
    simp only [c0_plane_sq]
    have h1 : r ^ 2 / (r ^ 2 + 0 ^ 2) = 1 := by rw [zero_pow two_ne_zero, add_zero]; exact div_self (pow_ne_zero 2 hr)
    rw [h1, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one, Nat.cast_sub (by omega)]; simp
  rwa [e]

end RH.SharedLink

end
