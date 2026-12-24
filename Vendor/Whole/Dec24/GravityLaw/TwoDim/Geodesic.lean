import Vendor.Whole.Dec24.GravityLaw.TwoDim.HalfPlane

/-!
# The geodesics of the half-plane metric

`RH.GravityLaw.IsGeodesic` for `(dx² + dy²)/(κ y²)`, `κ ≠ 0`:

* `isGeodesic_vertical`, `isGeodesic_circle`: `LadderGap.verticalPoint x (at + b)` and `LadderGap.circlePoint c r (at + b)`
  satisfy the geodesic equation.
* `geodesic_classification`: a twice differentiable curve in `{y > 0}` that satisfies the geodesic equation is one of these.
* `isGeodesic_iff`: the two together.
* `geodesic_dist`: along such a curve Mathlib's hyperbolic distance is `|a| |s − t|`, and `a² = κ g(γ̇, γ̇)`.
* `isGeodesic_stepCurve`: a curve with a jump satisfies `IsGeodesic`, because Lean's `deriv` is `0` where there is no
  derivative; so the classification needs the two differentiability hypotheses.

On the proof path: the free motion between two bounces of the billiard is the geodesic equation of the metric whose wave
operator is the billiard's.
-/

set_option autoImplicit false

noncomputable section

namespace RH.GravityLaw.TwoDim

open Filter Topology LadderGap

/-- The coordinates `(x, y)` of a point of Mathlib's upper half-plane. -/
def toCoord (z : UpperHalfPlane) : Coord 2 := ![z.re, z.im]

theorem toCoord_mem (z : UpperHalfPlane) : toCoord z ∈ upperHalf := z.im_pos

/-- The geodesic equation of the half-plane metric, written out: `ẍ = 2ẋẏ/y`, `ÿ = (ẏ² − ẋ²)/y`. -/
theorem isGeodesic_halfPlane_iff {κ : ℝ} (hκ : κ ≠ 0) {γ : ℝ → Coord 2} (hU : ∀ t, γ t 1 ≠ 0) :
    IsGeodesic (halfPlane κ) γ ↔ ∀ t,
      deriv (deriv fun v => γ v 0) t = 2 * deriv (fun v => γ v 0) t * deriv (fun v => γ v 1) t / γ t 1 ∧
      deriv (deriv fun v => γ v 1) t = (deriv (fun v => γ v 1) t ^ 2 - deriv (fun v => γ v 0) t ^ 2) / γ t 1 := by
  unfold IsGeodesic
  refine forall_congr' fun t => ?_
  have h := hU t
  rw [Fin.forall_fin_two]
  simp only [Fin.sum_univ_two, christoffel_halfPlane hκ h]
  refine and_congr ?_ ?_
  · rw [← sub_eq_zero (b := 2 * _ * _ / _)]
    refine Eq.congr ?_ rfl
    simp
    field_simp
    ring
  · rw [← sub_eq_zero (b := (_ - _) / _)]
    refine Eq.congr ?_ rfl
    simp
    field_simp
    ring

/-! ## 1. The lines and the half-circles are geodesics -/

theorem hasDerivAt_affine (a b t : ℝ) : HasDerivAt (fun t : ℝ => a * t + b) a t := by
  simpa using ((hasDerivAt_id' t).const_mul a).add_const b

theorem vertical_coords (x u : ℝ) : toCoord (verticalPoint x u) = ![x, Real.exp u] := rfl

theorem circle_coords (c r : ℝ) (hr : 0 < r) (u : ℝ) :
    toCoord (circlePoint c r hr u) = ![c + r * Real.tanh u, r / Real.cosh u] := rfl

theorem vertical_deriv (a b t : ℝ) :
    HasDerivAt (fun t => Real.exp (a * t + b)) (a * Real.exp (a * t + b)) t := by
  simpa [mul_comm] using (hasDerivAt_affine a b t).exp

theorem circle_deriv_x (c r a b t : ℝ) :
    HasDerivAt (fun t => c + r * Real.tanh (a * t + b)) (r * a / Real.cosh (a * t + b) ^ 2) t := by
  have h := hasDerivAt_affine a b t
  have hc := (Real.cosh_pos (a * t + b)).ne'
  have h1 := ((h.sinh.div h.cosh hc).const_mul r).const_add c
  have e : (fun t => c + r * Real.tanh (a * t + b)) =
      fun t => c + r * (Real.sinh (a * t + b) / Real.cosh (a * t + b)) := by
    funext t; rw [Real.tanh_eq_sinh_div_cosh]
  rw [e]
  refine h1.congr_deriv ?_
  have h2 := Real.cosh_sq (a * t + b)
  field_simp
  linear_combination r * a * h2

theorem circle_deriv_y (r a b t : ℝ) :
    HasDerivAt (fun t => r / Real.cosh (a * t + b)) (-(r * a * Real.sinh (a * t + b)) / Real.cosh (a * t + b) ^ 2) t := by
  have h := hasDerivAt_affine a b t
  have hc := (Real.cosh_pos (a * t + b)).ne'
  refine ((hasDerivAt_const t r).div h.cosh hc).congr_deriv ?_
  field_simp
  ring

theorem circle_deriv_xx (r a b t : ℝ) :
    HasDerivAt (fun t => r * a / Real.cosh (a * t + b) ^ 2)
      (-(2 * r * a ^ 2 * Real.sinh (a * t + b)) / Real.cosh (a * t + b) ^ 3) t := by
  have h := hasDerivAt_affine a b t
  have hc := (Real.cosh_pos (a * t + b)).ne'
  refine ((hasDerivAt_const t (r * a)).div (h.cosh.fun_pow 2) (pow_ne_zero 2 hc)).congr_deriv ?_
  field_simp
  ring

theorem circle_deriv_yy (r a b t : ℝ) :
    HasDerivAt (fun t => -(r * a * Real.sinh (a * t + b)) / Real.cosh (a * t + b) ^ 2)
      (r * a ^ 2 * (Real.sinh (a * t + b) ^ 2 - 1) / Real.cosh (a * t + b) ^ 3) t := by
  have h := hasDerivAt_affine a b t
  have hc := (Real.cosh_pos (a * t + b)).ne'
  refine (((h.sinh.const_mul (r * a)).neg).div (h.cosh.fun_pow 2) (pow_ne_zero 2 hc)).congr_deriv ?_
  have h2 := Real.cosh_sq (a * t + b)
  simp only [Pi.neg_apply]
  field_simp
  linear_combination (-(r * a ^ 2 * Real.cosh (a * t + b))) * h2

/-- **A vertical line is a geodesic of the half-plane metric**, in the parameter of `LadderGap.vertical_isGeodesic`. -/
theorem isGeodesic_vertical {κ : ℝ} (hκ : κ ≠ 0) (x a b : ℝ) :
    IsGeodesic (halfPlane κ) fun t => toCoord (verticalPoint x (a * t + b)) := by
  refine (isGeodesic_halfPlane_iff hκ fun t => (toCoord_mem _).ne').2 fun t => ?_
  have e0 : (deriv fun v => toCoord (verticalPoint x (a * v + b)) 0) = fun _ => 0 := by
    funext s; exact (hasDerivAt_const s x).deriv
  have e1 : (deriv fun v => toCoord (verticalPoint x (a * v + b)) 1) = fun s => a * Real.exp (a * s + b) := by
    funext s; exact (vertical_deriv a b s).deriv
  have e2 : toCoord (verticalPoint x (a * t + b)) 1 = Real.exp (a * t + b) := rfl
  rw [e0, e1, e2, ((vertical_deriv a b t).const_mul a).deriv]
  have := (Real.exp_pos (a * t + b)).ne'
  constructor
  · simp
  · field_simp
    ring

/-- **A half-circle centred on the boundary is a geodesic of the half-plane metric**, in the parameter of
`LadderGap.circle_isGeodesic`. -/
theorem isGeodesic_circle {κ : ℝ} (hκ : κ ≠ 0) (c r : ℝ) (hr : 0 < r) (a b : ℝ) :
    IsGeodesic (halfPlane κ) fun t => toCoord (circlePoint c r hr (a * t + b)) := by
  refine (isGeodesic_halfPlane_iff hκ fun t => (toCoord_mem _).ne').2 fun t => ?_
  have e0 : (deriv fun v => toCoord (circlePoint c r hr (a * v + b)) 0) =
      fun s => r * a / Real.cosh (a * s + b) ^ 2 := by
    funext s; exact (circle_deriv_x c r a b s).deriv
  have e1 : (deriv fun v => toCoord (circlePoint c r hr (a * v + b)) 1) =
      fun s => -(r * a * Real.sinh (a * s + b)) / Real.cosh (a * s + b) ^ 2 := by
    funext s; exact (circle_deriv_y r a b s).deriv
  have e2 : toCoord (circlePoint c r hr (a * t + b)) 1 = r / Real.cosh (a * t + b) := rfl
  rw [e0, e1, e2, (circle_deriv_xx r a b t).deriv, (circle_deriv_yy r a b t).deriv]
  have := (Real.cosh_pos (a * t + b)).ne'
  have := hr.ne'
  constructor
  · field_simp
  · field_simp

/-! ## 2. Every geodesic is one of these -/

theorem const_of_hasDerivAt_zero {f : ℝ → ℝ} (h : ∀ t, HasDerivAt f 0 t) (t : ℝ) : f t = f 0 :=
  is_const_of_deriv_eq_zero (fun t => (h t).differentiableAt) (fun t => (h t).deriv) t 0

theorem affine_of_hasDerivAt_const {f : ℝ → ℝ} {a : ℝ} (h : ∀ t, HasDerivAt f a t) (t : ℝ) : f t = a * t + f 0 := by
  have h1 : ∀ t, HasDerivAt (fun t => f t - a * t) 0 t := fun t => by
    simpa using (h t).fun_sub ((hasDerivAt_id' t).const_mul a)
  have := const_of_hasDerivAt_zero h1 t
  simp only [mul_zero, sub_zero] at this
  linarith

/-- **Every geodesic of the half-plane metric is a vertical line or a half-circle centred on the boundary**: a twice
differentiable curve in `{y > 0}` that satisfies the geodesic equation is `LadderGap.verticalPoint x (at + b)` (constant when
`a = 0`) or `LadderGap.circlePoint c r (at + b)`. -/
theorem geodesic_classification {κ : ℝ} (hκ : κ ≠ 0) {γ : ℝ → Coord 2} (hU : ∀ t, γ t ∈ upperHalf)
    (h1 : ∀ k, Differentiable ℝ fun t => γ t k) (h2 : ∀ k, Differentiable ℝ (deriv fun t => γ t k))
    (hg : IsGeodesic (halfPlane κ) γ) :
    (∃ x a b, ∀ t, γ t = toCoord (verticalPoint x (a * t + b))) ∨
      ∃ (c r : ℝ) (hr : 0 < r) (a b : ℝ), a ≠ 0 ∧ ∀ t, γ t = toCoord (circlePoint c r hr (a * t + b)) := by
  have hy : ∀ t, 0 < γ t 1 := hU
  have hg' := (isGeodesic_halfPlane_iff hκ fun t => (hy t).ne').1 hg
  set x : ℝ → ℝ := fun t => γ t 0 with hx
  set y : ℝ → ℝ := fun t => γ t 1 with hyd
  have y0 : ∀ t, y t ≠ 0 := fun t => (hy t).ne'
  have ypos : ∀ t, 0 < y t := hy
  have dx : ∀ t, HasDerivAt x (deriv x t) t := fun t => (h1 0 t).hasDerivAt
  have dy : ∀ t, HasDerivAt y (deriv y t) t := fun t => (h1 1 t).hasDerivAt
  have dxx : ∀ t, HasDerivAt (deriv x) (2 * deriv x t * deriv y t / y t) t := fun t => by
    rw [← (hg' t).1]; exact (h2 0 t).hasDerivAt
  have dyy : ∀ t, HasDerivAt (deriv y) ((deriv y t ^ 2 - deriv x t ^ 2) / y t) t := fun t => by
    rw [← (hg' t).2]; exact (h2 1 t).hasDerivAt
  have hγ : ∀ t, γ t = ![x t, y t] := fun t => (eta2 (γ t)).symm
  -- the momentum `ẋ/y²` is conserved
  obtain ⟨p, hp⟩ : ∃ p, ∀ t, deriv x t = p * y t ^ 2 := by
    refine ⟨deriv x 0 / y 0 ^ 2, fun t => ?_⟩
    have h : ∀ t, HasDerivAt (fun t => deriv x t / y t ^ 2) 0 t := fun t => by
      refine ((dxx t).div ((dy t).fun_pow 2) (pow_ne_zero 2 (y0 t))).congr_deriv ?_
      have := y0 t
      field_simp
      ring
    rw [← const_of_hasDerivAt_zero h t, div_mul_cancel₀ _ (pow_ne_zero 2 (y0 t))]
  by_cases hp0 : p = 0
  · left
    have hx0 : ∀ t, HasDerivAt x 0 t := fun t => by
      have := dx t; rwa [hp t, hp0, zero_mul] at this
    obtain ⟨a, ha⟩ : ∃ a, ∀ t, deriv y t / y t = a := by
      refine ⟨deriv y 0 / y 0, const_of_hasDerivAt_zero fun t => ?_⟩
      refine ((dyy t).div (dy t) (y0 t)).congr_deriv ?_
      rw [hp t, hp0]
      have := y0 t
      field_simp
      ring
    have hl : ∀ t, HasDerivAt (fun t => Real.log (y t)) a t := fun t => by
      rw [← ha t]; exact (dy t).log (y0 t)
    refine ⟨x 0, a, Real.log (y 0), fun t => ?_⟩
    rw [vertical_coords, ← affine_of_hasDerivAt_const hl t, Real.exp_log (ypos t), hγ t,
      const_of_hasDerivAt_zero hx0 t]
  · right
    -- the centre
    obtain ⟨c, hc⟩ : ∃ c, ∀ t, deriv y t = -(p * y t * (x t - c)) := by
      have h : ∀ t, HasDerivAt (fun t => x t + deriv y t / (p * y t)) 0 t := fun t => by
        refine ((dx t).add ((dyy t).div ((dy t).const_mul p) (mul_ne_zero hp0 (y0 t)))).congr_deriv ?_
        rw [hp t]
        have := y0 t
        field_simp
        ring
      refine ⟨x 0 + deriv y 0 / (p * y 0), fun t => ?_⟩
      rw [← const_of_hasDerivAt_zero h t]
      have := y0 t
      field_simp
      ring
    -- the radius
    obtain ⟨r, hr, hr2⟩ : ∃ r, 0 < r ∧ ∀ t, (x t - c) ^ 2 + y t ^ 2 = r ^ 2 := by
      have h : ∀ t, HasDerivAt (fun t => (x t - c) ^ 2 + y t ^ 2) 0 t := fun t => by
        refine ((((dx t).sub_const c).fun_pow 2).add ((dy t).fun_pow 2)).congr_deriv ?_
        rw [hp t, hc t]
        push_cast
        ring
      have h0 : 0 < (x 0 - c) ^ 2 + y 0 ^ 2 := by have := ypos 0; positivity
      exact ⟨√((x 0 - c) ^ 2 + y 0 ^ 2), Real.sqrt_pos.2 h0, fun t => by
        rw [Real.sq_sqrt h0.le]; exact const_of_hasDerivAt_zero h t⟩
    have hs : ∀ t, √(1 + ((x t - c) / y t) ^ 2) = r / y t := fun t => by
      have e : 1 + ((x t - c) / y t) ^ 2 = (r / y t) ^ 2 := by
        have := y0 t
        field_simp
        linarith [hr2 t]
      rw [e, Real.sqrt_sq (div_pos hr (ypos t)).le]
    have hu : ∀ t, HasDerivAt (fun t => Real.arsinh ((x t - c) / y t)) (p * r) t := fun t => by
      have h3 := (((dx t).sub_const c).div (dy t) (y0 t)).arsinh
      refine h3.congr_deriv ?_
      simp only [Pi.div_apply]
      rw [hs t, hp t, hc t, smul_eq_mul]
      have := y0 t
      have := hr.ne'
      field_simp
      linear_combination hr2 t
    refine ⟨c, r, hr, p * r, Real.arsinh ((x 0 - c) / y 0), mul_ne_zero hp0 hr.ne', fun t => ?_⟩
    rw [circle_coords, ← affine_of_hasDerivAt_const hu t, Real.tanh_eq_sinh_div_cosh, Real.sinh_arsinh,
      Real.cosh_arsinh, hs t, hγ t]
    have := y0 t
    have := hr.ne'
    congr 1
    · field_simp
      ring
    · congr 1
      field_simp

/-- **The geodesics of the half-plane metric.** A curve is a twice differentiable solution of the geodesic equation in
`{y > 0}` exactly when it is a vertical line or a half-circle centred on the boundary, in the parameters above. -/
theorem isGeodesic_iff {κ : ℝ} (hκ : κ ≠ 0) (γ : ℝ → Coord 2) :
    ((∀ t, γ t ∈ upperHalf) ∧ (∀ k, Differentiable ℝ fun t => γ t k) ∧
        (∀ k, Differentiable ℝ (deriv fun t => γ t k)) ∧ IsGeodesic (halfPlane κ) γ) ↔
      (∃ x a b, ∀ t, γ t = toCoord (verticalPoint x (a * t + b))) ∨
        ∃ (c r : ℝ) (hr : 0 < r) (a b : ℝ), a ≠ 0 ∧ ∀ t, γ t = toCoord (circlePoint c r hr (a * t + b)) := by
  refine ⟨fun ⟨hU, h1, h2, hg⟩ => geodesic_classification hκ hU h1 h2 hg, ?_⟩
  rintro (⟨x, a, b, h⟩ | ⟨c, r, hr, a, b, -, h⟩)
  · obtain rfl : γ = fun t => toCoord (verticalPoint x (a * t + b)) := funext h
    refine ⟨fun t => toCoord_mem _, Fin.forall_fin_two.2 ⟨fun t => (hasDerivAt_const t x).differentiableAt,
      fun t => (vertical_deriv a b t).differentiableAt⟩, Fin.forall_fin_two.2 ⟨?_, ?_⟩, isGeodesic_vertical hκ x a b⟩
    · have e : (deriv fun v => toCoord (verticalPoint x (a * v + b)) 0) = fun _ => 0 := by
        funext s; exact (hasDerivAt_const s x).deriv
      rw [e]; exact differentiable_const 0
    · have e : (deriv fun v => toCoord (verticalPoint x (a * v + b)) 1) = fun s => a * Real.exp (a * s + b) := by
        funext s; exact (vertical_deriv a b s).deriv
      rw [e]; exact fun t => ((vertical_deriv a b t).const_mul a).differentiableAt
  · obtain rfl : γ = fun t => toCoord (circlePoint c r hr (a * t + b)) := funext h
    refine ⟨fun t => toCoord_mem _, Fin.forall_fin_two.2 ⟨fun t => (circle_deriv_x c r a b t).differentiableAt,
      fun t => (circle_deriv_y r a b t).differentiableAt⟩, Fin.forall_fin_two.2 ⟨?_, ?_⟩, isGeodesic_circle hκ c r hr a b⟩
    · have e : (deriv fun v => toCoord (circlePoint c r hr (a * v + b)) 0) =
          fun s => r * a / Real.cosh (a * s + b) ^ 2 := by
        funext s; exact (circle_deriv_x c r a b s).deriv
      rw [e]; exact fun t => (circle_deriv_xx r a b t).differentiableAt
    · have e : (deriv fun v => toCoord (circlePoint c r hr (a * v + b)) 1) =
          fun s => -(r * a * Real.sinh (a * s + b)) / Real.cosh (a * s + b) ^ 2 := by
        funext s; exact (circle_deriv_y r a b s).deriv
      rw [e]; exact fun t => (circle_deriv_yy r a b t).differentiableAt

/-! ## 3. The two notions of geodesic agree -/

theorem quad_halfPlane (κ : ℝ) (p v : Coord 2) :
    quad (halfPlane κ) p v = (v 0 ^ 2 + v 1 ^ 2) / (κ * p 1 ^ 2) := by
  simp only [quad, dotProduct, Matrix.mulVec, Fin.sum_univ_two, halfPlane_apply]
  simp
  ring

/-- **A solution of the geodesic equation is a geodesic of Mathlib's hyperbolic distance**: the curve is `toCoord ∘ z` with
`dist (z s) (z t) = |a| |s − t|`, and its speed in the metric is constant, `κ g(γ̇, γ̇) = a²`. This is
`LadderGap.vertical_isGeodesic` and `LadderGap.circle_isGeodesic` read on the solutions of the equation. -/
theorem geodesic_dist {κ : ℝ} (hκ : κ ≠ 0) {γ : ℝ → Coord 2} (hU : ∀ t, γ t ∈ upperHalf)
    (h1 : ∀ k, Differentiable ℝ fun t => γ t k) (h2 : ∀ k, Differentiable ℝ (deriv fun t => γ t k))
    (hg : IsGeodesic (halfPlane κ) γ) :
    ∃ (a : ℝ) (z : ℝ → UpperHalfPlane), (∀ t, γ t = toCoord (z t)) ∧ (∀ s t, dist (z s) (z t) = |a| * |s - t|) ∧
      ∀ t, κ * quad (halfPlane κ) (γ t) (fun k => deriv (fun v => γ v k) t) = a ^ 2 := by
  have ab : ∀ a b s t : ℝ, |a * s + b - (a * t + b)| = |a| * |s - t| := fun a b s t => by
    rw [← abs_mul]; congr 1; ring
  rcases geodesic_classification hκ hU h1 h2 hg with ⟨x, a, b, h⟩ | ⟨c, r, hr, a, b, -, h⟩
  · refine ⟨a, fun t => verticalPoint x (a * t + b), h, fun s t => ?_, fun t => ?_⟩
    · rw [vertical_isGeodesic, ab]
    · obtain rfl : γ = fun t => toCoord (verticalPoint x (a * t + b)) := funext h
      have e0 : deriv (fun v => toCoord (verticalPoint x (a * v + b)) 0) t = 0 := (hasDerivAt_const t x).deriv
      have e1 : deriv (fun v => toCoord (verticalPoint x (a * v + b)) 1) t = a * Real.exp (a * t + b) :=
        (vertical_deriv a b t).deriv
      have e2 : toCoord (verticalPoint x (a * t + b)) 1 = Real.exp (a * t + b) := rfl
      rw [quad_halfPlane, e0, e1]
      beta_reduce
      rw [e2]
      have := (Real.exp_pos (a * t + b)).ne'
      field_simp
      ring
  · refine ⟨a, fun t => circlePoint c r hr (a * t + b), h, fun s t => ?_, fun t => ?_⟩
    · rw [circle_isGeodesic, ab]
    · obtain rfl : γ = fun t => toCoord (circlePoint c r hr (a * t + b)) := funext h
      have e0 : deriv (fun v => toCoord (circlePoint c r hr (a * v + b)) 0) t = r * a / Real.cosh (a * t + b) ^ 2 :=
        (circle_deriv_x c r a b t).deriv
      have e1 : deriv (fun v => toCoord (circlePoint c r hr (a * v + b)) 1) t =
          -(r * a * Real.sinh (a * t + b)) / Real.cosh (a * t + b) ^ 2 := (circle_deriv_y r a b t).deriv
      have e2 : toCoord (circlePoint c r hr (a * t + b)) 1 = r / Real.cosh (a * t + b) := rfl
      rw [quad_halfPlane, e0, e1]
      beta_reduce
      rw [e2]
      have := (Real.cosh_pos (a * t + b)).ne'
      have := hr.ne'
      have h3 := Real.cosh_sq (a * t + b)
      field_simp
      linear_combination (-(a ^ 2)) * h3

/-! ## 4. Differentiability is needed -/

/-- A curve on the line `x = 0` that jumps from height `1` to height `2`. -/
def stepCurve (t : ℝ) : Coord 2 := ![0, if t < 0 then 1 else 2]

theorem deriv_step (t : ℝ) : deriv (fun t : ℝ => if t < 0 then (1 : ℝ) else 2) t = 0 := by
  rcases lt_trichotomy t 0 with h | h | h
  · have e : (fun t : ℝ => if t < 0 then (1 : ℝ) else 2) =ᶠ[𝓝 t] fun _ => 1 := by
      filter_upwards [gt_mem_nhds h] with s hs; simp [hs]
    rw [e.deriv_eq]; simp
  · subst h
    refine deriv_zero_of_not_differentiableAt fun hd => ?_
    have hc : Tendsto (fun t : ℝ => if t < 0 then (1 : ℝ) else 2) (𝓝[<] 0) (𝓝 2) := by
      simpa using hd.continuousAt.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Iio 0))
    have h1 : Tendsto (fun t : ℝ => if t < 0 then (1 : ℝ) else 2) (𝓝[<] 0) (𝓝 1) :=
      tendsto_const_nhds.congr' (by filter_upwards [self_mem_nhdsWithin] with s hs; simp [show s < 0 from hs])
    exact absurd (tendsto_nhds_unique hc h1) (by norm_num)
  · have e : (fun t : ℝ => if t < 0 then (1 : ℝ) else 2) =ᶠ[𝓝 t] fun _ => 2 := by
      filter_upwards [lt_mem_nhds h] with s hs; simp [hs.le]
    rw [e.deriv_eq]; simp

/-- The jumping curve satisfies `IsGeodesic`, so the equation alone, with Lean's `deriv`, does not make a curve a geodesic:
`geodesic_classification` needs its differentiability hypotheses. -/
theorem isGeodesic_stepCurve (κ : ℝ) :
    (∀ t, stepCurve t ∈ upperHalf) ∧ IsGeodesic (halfPlane κ) stepCurve ∧ ¬ Continuous stepCurve := by
  have e0 : ∀ t, deriv (fun v => stepCurve v 0) t = 0 := fun t => (hasDerivAt_const t (0 : ℝ)).deriv
  have e1 : ∀ t, deriv (fun v => stepCurve v 1) t = 0 := deriv_step
  have e : ∀ k t, deriv (fun v => stepCurve v k) t = 0 := Fin.forall_fin_two.2 ⟨e0, e1⟩
  refine ⟨fun t => ?_, fun t k => ?_, fun hc => ?_⟩
  · show (0 : ℝ) < if t < 0 then 1 else 2
    split_ifs <;> norm_num
  · simp [e]
  · have h : Continuous fun t : ℝ => if t < 0 then (1 : ℝ) else 2 := (continuous_apply 1).comp hc
    have h1 : Tendsto (fun t : ℝ => if t < 0 then (1 : ℝ) else 2) (𝓝[<] 0) (𝓝 1) :=
      tendsto_const_nhds.congr' (by filter_upwards [self_mem_nhdsWithin] with s hs; simp [show s < 0 from hs])
    have h2 : Tendsto (fun t : ℝ => if t < 0 then (1 : ℝ) else 2) (𝓝[<] 0) (𝓝 2) := by
      simpa using (h.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Iio 0))
    exact absurd (tendsto_nhds_unique h1 h2) (by norm_num)

end RH.GravityLaw.TwoDim
