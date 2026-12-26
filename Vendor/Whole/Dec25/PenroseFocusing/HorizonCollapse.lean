import Vendor.Whole.Dec24.GravityLaw.Horizon.Ingoing
import Vendor.Whole.Dec24.GravityLaw.Horizon.AreaLaw
import Vendor.Whole.Dec25.PenroseFocusing.Focusing

/-!
# At the horizon one number flips, collapses and breaks the lens

Tom, 2026-12-25: "what we see as a blackhole is collapse of the geometry the flipping and collapse of 4d spacetime to 2D spacetime.. the projection is down the light cone lens is broken".

The Kerr metric in ingoing coordinates `(v, r, θ, φ̃)` (`RH.GravityLaw.Horizon.kerrIn`), which cross the horizon. `Δ = r² − 2Mr + a²`, `Σ = r² + a² cos²θ`. Take the surface of all points at one radius `r`.

* **The flip.** `shell_det`: the determinant of its metric is `−Δ Σ sin²θ`. **`time_in_shell_iff`**: some direction in it is timelike exactly where `Δ > 0`. Outside, a surface of constant radius is a place that lasts; between the horizons it is all
  space, and the radius is the time.
* **The collapse.** **`collapse_iff`**: it has a direction at right angles to all of it, itself included, exactly where `Δ = 0`. **`horizon_projects`**: there the metric does not see that direction: the length of a step `(dv, dθ, dφ)` is that of its shadow
  `(dθ, dφ − Ω dv)`, `Ω = a/(r² + a²)`, on a two-dimensional sky. The projection is along the light rays of the horizon. `cone_projects`: a light cone in a space with no spin does the same, and its sky grows as `r²`.
* **The lens.** `ray_null`, `opening_eq`: the outgoing light opens at the rate `r Δ/((r² + a²) Σ)`. **`one_number`**: it opens, stands still and closes exactly where the shell has a time, has lost a dimension, and is all space. So the horizon is a light cone whose sky
  no longer grows.

**Triviality check.** All of it is textbook: a horizon is a null surface with no expansion. The content is that the three words of the sentence above are one sign, on the tree's metric and in coordinates where the horizon is an ordinary place.

What is not here: a two-dimensional *spacetime*. What is left at a horizon is a sphere, two dimensions of space and no time; its area is the tree's `4π(r₊² + a²)` (`RH.GravityLaw.Horizon.area_eq_integral_kerrBL`). The metric itself does not degenerate there (`det_kerrIn_ne_zero`):
what collapses is the surface that stays at the horizon, not the space around it. The expansion used is that of the principal rays (`RH.PenroseFocusing.expansion`), `∂_r Σ/Σ`.
-/

set_option autoImplicit false

noncomputable section

namespace RH.HorizonCollapse

open Real Matrix RH.GravityLaw RH.GravityLaw.Horizon RH.KerrComplexTime

variable {M a : ℝ} {p : Coord 4}

/-! ## 1. The surfaces of constant radius -/

/-- The metric on the surface `r = const`, with the coordinates `(v, θ, φ̃)`. -/
def shell (M a : ℝ) (p : Coord 4) : Matrix (Fin 3) (Fin 3) ℝ := (kerrIn M a p).submatrix ![0, 2, 3] ![0, 2, 3]

theorem det3 (X : Matrix (Fin 3) (Fin 3) ℝ) : X.det = X 0 0 * X 1 1 * X 2 2 - X 0 0 * X 1 2 * X 2 1 - X 0 1 * X 1 0 * X 2 2 + X 0 1 * X 1 2 * X 2 0 +
    X 0 2 * X 1 0 * X 2 1 - X 0 2 * X 1 1 * X 2 0 := by convert Matrix.det_fin_three X

/-- **One determinant**: `−Δ Σ sin²θ`. -/
theorem shell_det (hS : Sig a (p 1) (p 2) ≠ 0) : (shell M a p).det = -(Del M a (p 1) * Sig a (p 1) (p 2) * sin (p 2) ^ 2) := by
  have e := Sig_eq a (p 1) (p 2)
  have h : (shell M a p).det = -(1 - 2 * M * p 1 / Sig a (p 1) (p 2)) * (Sig a (p 1) (p 2) *
      (sin (p 2) ^ 2 * (p 1 ^ 2 + a ^ 2 + 2 * M * p 1 * a ^ 2 * sin (p 2) ^ 2 / Sig a (p 1) (p 2)))) -
        (2 * M * p 1 * a * sin (p 2) ^ 2 / Sig a (p 1) (p 2)) ^ 2 * Sig a (p 1) (p 2) := by
    unfold shell
    rw [det3]
    simp [kerrIn]
    ring
  rw [h]
  field_simp
  unfold Del
  rw [e]
  ring

/-- Its quadratic form, in squares: `−(Δ/Σ)(dv − a sin²θ dφ)² + Σ dθ² + (sin²θ/Σ)((r² + a²)dφ − a dv)²`. -/
theorem shell_squares (hS : Sig a (p 1) (p 2) ≠ 0) (v t f : ℝ) : quad (kerrIn M a) p ![v, 0, t, f] =
    -(Del M a (p 1) / Sig a (p 1) (p 2)) * (v - a * sin (p 2) ^ 2 * f) ^ 2 + Sig a (p 1) (p 2) * t ^ 2 +
      sin (p 2) ^ 2 / Sig a (p 1) (p 2) * ((p 1 ^ 2 + a ^ 2) * f - a * v) ^ 2 := by
  have e := Sig_eq a (p 1) (p 2)
  simp [quad, kerrIn, dotProduct, mulVec, Fin.sum_univ_four]
  field_simp
  unfold Del
  rw [e]
  ring

/-! ## 2. The flip -/

/-- **Outside, a surface of constant radius has a time in it, and between the horizons it has none**: at a point off the ring and off the axis some direction in it is timelike exactly where `Δ > 0`. -/
theorem time_in_shell_iff (hr : p 1 ≠ 0) (hs : sin (p 2) ≠ 0) : (∃ v t f, quad (kerrIn M a) p ![v, 0, t, f] < 0) ↔ 0 < Del M a (p 1) := by
  have hS : 0 < Sig a (p 1) (p 2) := RH.PenroseFocusing.Sig_pos hr
  constructor
  · rintro ⟨v, t, f, h⟩
    rw [shell_squares hS.ne'] at h
    by_contra k
    have h1 : 0 ≤ -(Del M a (p 1) / Sig a (p 1) (p 2)) := by rw [← neg_div]; exact div_nonneg (by linarith) hS.le
    have h2 : 0 ≤ sin (p 2) ^ 2 / Sig a (p 1) (p 2) := by positivity
    have := mul_nonneg h1 (sq_nonneg (v - a * sin (p 2) ^ 2 * f))
    have := mul_nonneg h2 (sq_nonneg ((p 1 ^ 2 + a ^ 2) * f - a * v))
    have := mul_nonneg hS.le (sq_nonneg t)
    linarith
  · intro h
    refine ⟨p 1 ^ 2 + a ^ 2, 0, a, ?_⟩
    rw [shell_squares hS.ne']
    have e : p 1 ^ 2 + a ^ 2 - a * sin (p 2) ^ 2 * a = Sig a (p 1) (p 2) := by rw [Sig_eq]; ring
    rw [e]
    have : 0 < Del M a (p 1) / Sig a (p 1) (p 2) * Sig a (p 1) (p 2) ^ 2 := by positivity
    have z : (p 1 ^ 2 + a ^ 2) * a - a * (p 1 ^ 2 + a ^ 2) = 0 := by ring
    rw [z]
    nlinarith

/-! ## 3. The collapse -/

/-- **At a horizon the metric sees only the sky**: the length of a step `(dv, dθ, dφ)` is that of its shadow `(dθ, dφ − Ω dv)`, along the light rays of the horizon. -/
theorem horizon_projects (hr : p 1 ≠ 0) (hD : Del M a (p 1) = 0) (v t f : ℝ) : quad (kerrIn M a) p ![v, 0, t, f] =
    Sig a (p 1) (p 2) * t ^ 2 + sin (p 2) ^ 2 * (p 1 ^ 2 + a ^ 2) ^ 2 / Sig a (p 1) (p 2) * (f - a / (p 1 ^ 2 + a ^ 2) * v) ^ 2 := by
  have hS := (RH.PenroseFocusing.Sig_pos (a := a) (θ := p 2) hr).ne'
  have hR : p 1 ^ 2 + a ^ 2 ≠ 0 := by positivity
  rw [shell_squares hS, hD]
  field_simp
  ring

/-- **Four dimensions, then two**: in a surface of constant radius there is a step at right angles to every step of it exactly at a horizon. -/
theorem collapse_iff (hr : p 1 ≠ 0) (hs : sin (p 2) ≠ 0) : (∃ u : Fin 3 → ℝ, u ≠ 0 ∧ shell M a p *ᵥ u = 0) ↔ Del M a (p 1) = 0 := by
  have hS := (RH.PenroseFocusing.Sig_pos (a := a) (θ := p 2) hr).ne'
  have h2 : sin (p 2) ^ 2 ≠ 0 := pow_ne_zero 2 hs
  rw [Matrix.exists_mulVec_eq_zero_iff, shell_det hS, neg_eq_zero, mul_eq_zero, mul_eq_zero]
  tauto

/-- A light cone does the same: with no spin the surface `v = const` is one, and the metric on it does not see the step along the ray. -/
theorem cone_projects (s t f : ℝ) : quad (kerrIn M 0) p ![0, s, t, f] = p 1 ^ 2 * (t ^ 2 + sin (p 2) ^ 2 * f ^ 2) := by
  simp [quad, kerrIn, dotProduct, mulVec, Fin.sum_univ_four, Sig]
  ring

/-! ## 4. The lens -/

/-- The outgoing ray, with the time `v` as its length. -/
def ray (M a : ℝ) (p : Coord 4) : Coord 4 := ![1, Del M a (p 1) / (2 * (p 1 ^ 2 + a ^ 2)), 0, a / (p 1 ^ 2 + a ^ 2)]

theorem ray_null (hr : p 1 ≠ 0) : quad (kerrIn M a) p (ray M a p) = 0 := by
  have hS : Sig a (p 1) (p 2) ≠ 0 := (RH.PenroseFocusing.Sig_pos (a := a) (θ := p 2) hr).ne'
  have hR : p 1 ^ 2 + a ^ 2 ≠ 0 := by positivity
  have e := Sig_eq a (p 1) (p 2)
  simp [quad, kerrIn, ray, dotProduct, mulVec, Fin.sum_univ_four]
  field_simp
  unfold Del
  rw [e]
  ring

/-- How fast the outgoing light opens: the speed of the ray in `r`, times the expansion for each unit of `r`. -/
def opening (M a r θ : ℝ) : ℝ := Del M a r / (2 * (r ^ 2 + a ^ 2)) * RH.PenroseFocusing.expansion a r θ

theorem opening_eq (r θ : ℝ) : opening M a r θ = r * Del M a r / ((r ^ 2 + a ^ 2) * Sig a r θ) := by
  rw [opening, RH.PenroseFocusing.expansion_eq]
  change _ * (2 * r / Sig a r θ) = _
  rw [div_mul_div_comm, show 2 * (r ^ 2 + a ^ 2) * Sig a r θ = 2 * ((r ^ 2 + a ^ 2) * Sig a r θ) by ring, show Del M a r * (2 * r) = 2 * (r * Del M a r) by ring,
    mul_div_mul_left _ _ two_ne_zero]

/-- **One number does all three.** At `r > 0` off the axis: where `Δ > 0` the shell holds a time and the light opens; where `Δ = 0` the shell has lost a dimension and the light neither opens nor closes; where `Δ < 0` the shell is all space
and the light closes. -/
theorem one_number (hr : 0 < p 1) (hs : sin (p 2) ≠ 0) :
    (0 < Del M a (p 1) ↔ (shell M a p).det < 0) ∧ (0 < Del M a (p 1) ↔ 0 < opening M a (p 1) (p 2)) ∧
    (Del M a (p 1) = 0 ↔ (shell M a p).det = 0) ∧ (Del M a (p 1) = 0 ↔ opening M a (p 1) (p 2) = 0) ∧
    (Del M a (p 1) < 0 ↔ 0 < (shell M a p).det) ∧ (Del M a (p 1) < 0 ↔ opening M a (p 1) (p 2) < 0) := by
  have hS : 0 < Sig a (p 1) (p 2) := RH.PenroseFocusing.Sig_pos hr.ne'
  have hk : 0 < Sig a (p 1) (p 2) * sin (p 2) ^ 2 := by positivity
  have hq : 0 < p 1 / ((p 1 ^ 2 + a ^ 2) * Sig a (p 1) (p 2)) := by positivity
  have d : (shell M a p).det = -(Del M a (p 1) * (Sig a (p 1) (p 2) * sin (p 2) ^ 2)) := by rw [shell_det hS.ne']; ring
  have o : opening M a (p 1) (p 2) = Del M a (p 1) * (p 1 / ((p 1 ^ 2 + a ^ 2) * Sig a (p 1) (p 2))) := by rw [opening_eq]; ring
  rw [d, o]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [neg_lt_zero, mul_pos_iff_of_pos_right hk]
  · rw [mul_pos_iff_of_pos_right hq]
  · rw [neg_eq_zero, mul_eq_zero, or_iff_left hk.ne']
  · rw [mul_eq_zero, or_iff_left hq.ne']
  · rw [neg_pos]
    exact ⟨fun h => mul_neg_of_neg_of_pos h hk, fun h => by_contra fun k => not_lt.2 (mul_nonneg (not_lt.1 k) hk.le) h⟩
  · exact ⟨fun h => mul_neg_of_neg_of_pos h hq, fun h => by_contra fun k => not_lt.2 (mul_nonneg (not_lt.1 k) hq.le) h⟩

end RH.HorizonCollapse

#print axioms RH.HorizonCollapse.shell_det
#print axioms RH.HorizonCollapse.time_in_shell_iff
#print axioms RH.HorizonCollapse.horizon_projects
#print axioms RH.HorizonCollapse.collapse_iff
#print axioms RH.HorizonCollapse.cone_projects
#print axioms RH.HorizonCollapse.ray_null
#print axioms RH.HorizonCollapse.one_number
