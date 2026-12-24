import Vendor.Whole.Dec24.GravityLaw.Gowdy.WaveMap
import Vendor.Whole.Dec24.GravityLaw.TwoDim.Geodesic

/-!
# Gowdy solutions with no `θ`-dependence are geodesics of the half-plane

* `homogeneous_iff_geodesic`: `(p(τ), q(τ))` solves the field equations exactly when `τ ↦ (p, q)` is a geodesic of
  `dP² + e^(2P) dQ²`.
* `homogeneous_iff_halfPlane`: exactly when `τ ↦ (q, e^(−p))` is a geodesic of `(dx² + dy²)/y²`.
* `homogeneous_classification`: these are the vertical lines and half-circles, run at constant hyperbolic speed.
* `kasner_isVacuum`: `P = vτ`, `Q = 0`, `λ = v²τ` solves Einstein's vacuum equations everywhere.

On the proof path: one point of space alone is in free flight on the half-plane, as on the billiard table between walls.
-/

set_option autoImplicit false

noncomputable section

namespace RH.GravityLaw.Gowdy

open RH.GravityLaw RH.GravityLaw.Calculus LadderGap
open RH.GravityLaw.TwoDim (gowdyTarget gowdyMap halfPlane upperHalf toCoord)
open scoped BigOperators Topology Matrix
open Filter

variable {p q : ℝ → ℝ}

theorem coordPartial_time (f : ℝ → ℝ) (i : Fin 2) :
    coordPartial i (fun r : Coord 2 => f (r 0)) = fun r => if i = 0 then deriv f (r 0) else 0 :=
  funext fun r => coordPartial_coord_fun f i 0 r

/-- With no `θ`-dependence the field equations are `p'' = e^(2p) q'²`, `q'' = −2 p' q'`. -/
theorem homogeneous_iff_ode (p q : ℝ → ℝ) :
    FieldEquations (fun r => p (r 0)) (fun r => q (r 0)) Set.univ ↔
      ∀ t, deriv (deriv p) t = Real.exp (2 * p t) * deriv q t ^ 2 ∧ deriv (deriv q) t = -2 * (deriv p t * deriv q t) := by
  have key : ∀ r : Coord 2, (waveP (fun r => p (r 0)) (fun r => q (r 0)) r =
      deriv (deriv p) (r 0) - Real.exp (2 * p (r 0)) * deriv q (r 0) ^ 2) ∧
      (waveQ (fun r => p (r 0)) (fun r => q (r 0)) r = deriv (deriv q) (r 0) + 2 * (deriv p (r 0) * deriv q (r 0))) := by
    intro r
    have k : ∀ f : ℝ → ℝ, coordPartial 0 (fun r : Coord 2 => deriv f (r 0)) r = deriv (deriv f) (r 0) := fun f =>
      (coordPartial_coord_fun (deriv f) 0 0 r).trans (if_pos rfl)
    simp only [waveP, waveQ, coordPartial_time]
    simp [k]
  constructor
  · intro h t
    have := h ![t, 0] trivial
    rw [(key _).1, (key _).2] at this
    simp only [Matrix.cons_val_zero] at this
    exact ⟨by linarith [this.1], by linarith [this.2]⟩
  · intro h r _
    rw [(key r).1, (key r).2]
    exact ⟨by linarith [(h (r 0)).1], by linarith [(h (r 0)).2]⟩

/-- **Free flight, in the coordinates `(P, Q)`.** -/
theorem homogeneous_iff_geodesic (p q : ℝ → ℝ) :
    FieldEquations (fun r => p (r 0)) (fun r => q (r 0)) Set.univ ↔ IsGeodesic gowdyTarget fun t => ![p t, q t] := by
  rw [homogeneous_iff_ode]
  refine forall_congr' fun t => ?_
  rw [Fin.forall_fin_two]
  simp only [christoffel_gowdyTarget, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
  simp
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨by rw [h1]; ring, by rw [h2]; ring⟩
  · rintro ⟨h1, h2⟩
    exact ⟨by linear_combination h1, by linear_combination h2⟩

/-- The curve `τ ↦ (q, e^(−p))` in the half-plane. -/
def flight (p q : ℝ → ℝ) (t : ℝ) : Coord 2 := gowdyMap ![p t, q t]

theorem flight_mem (p q : ℝ → ℝ) (t : ℝ) : flight p q t ∈ upperHalf := Real.exp_pos _

/-- **Free flight in the half-plane.** For twice differentiable `p`, `q`: the field equations hold exactly when
`τ ↦ (q, e^(−p))` is a geodesic of `(dx² + dy²)/y²`. -/
theorem homogeneous_iff_halfPlane (hp : Differentiable ℝ p) (hp' : Differentiable ℝ (deriv p)) :
    FieldEquations (fun r => p (r 0)) (fun r => q (r 0)) Set.univ ↔ IsGeodesic (halfPlane 1) (flight p q) := by
  rw [homogeneous_iff_ode, TwoDim.isGeodesic_halfPlane_iff one_ne_zero fun t => (flight_mem p q t).ne']
  have e0 : (fun v => flight p q v 0) = q := rfl
  have e1 : (fun v => flight p q v 1) = fun v => Real.exp (-p v) := rfl
  have d1 : deriv (fun v => Real.exp (-p v)) = fun v => Real.exp (-p v) * -deriv p v :=
    funext fun v => (hp v).hasDerivAt.neg.exp.deriv
  have d2 : ∀ t, deriv (fun v => Real.exp (-p v) * -deriv p v) t =
      Real.exp (-p t) * (deriv p t ^ 2 - deriv (deriv p) t) := fun t => by
    have := ((hp t).hasDerivAt.fun_neg.exp).mul (hp' t).hasDerivAt.fun_neg
    exact (this.congr_deriv (by ring)).deriv
  refine forall_congr' fun t => ?_
  have hE := Real.exp_ne_zero (-p t)
  have hv : flight p q t 1 = Real.exp (-p t) := rfl
  have h2 : Real.exp (2 * p t) = (Real.exp (-p t) ^ 2)⁻¹ := by
    rw [← Real.exp_nat_mul, ← Real.exp_neg]; congr 1; push_cast; ring
  rw [e0, e1, d1, d2, hv, h2]
  beta_reduce
  generalize Real.exp (-p t) = y at hE
  constructor
  · rintro ⟨h1, h3⟩
    rw [h1, h3]
    constructor <;> field_simp
  · rintro ⟨h1, h3⟩
    constructor
    · field_simp at h3 ⊢; linear_combination -h3
    · rw [h1]; field_simp

/-- **The solutions with no `θ`-dependence.** For twice differentiable `p`, `q`: the field equations hold exactly when
`(q, e^(−p))` runs along a vertical line or a half-circle centred on the boundary, with arc length `aτ + b`. -/
theorem homogeneous_classification (hp : Differentiable ℝ p) (hp' : Differentiable ℝ (deriv p))
    (hq : Differentiable ℝ q) (hq' : Differentiable ℝ (deriv q)) :
    FieldEquations (fun r => p (r 0)) (fun r => q (r 0)) Set.univ ↔
      (∃ x a b, ∀ t, flight p q t = toCoord (verticalPoint x (a * t + b))) ∨
        ∃ (c r : ℝ) (hr : 0 < r) (a b : ℝ), a ≠ 0 ∧ ∀ t, flight p q t = toCoord (circlePoint c r hr (a * t + b)) := by
  rw [homogeneous_iff_halfPlane hp hp', ← TwoDim.isGeodesic_iff one_ne_zero]
  have d1 : (deriv fun v => flight p q v 1) = fun v => Real.exp (-p v) * -deriv p v :=
    funext fun v => (hp v).hasDerivAt.neg.exp.deriv
  refine ⟨fun h => ⟨flight_mem p q, Fin.forall_fin_two.2 ⟨hq, hp.neg.exp⟩, Fin.forall_fin_two.2 ⟨hq', ?_⟩, h⟩,
    fun h => h.2.2.2⟩
  rw [d1]
  exact hp.neg.exp.mul hp'.neg

/-- **Constant speed.** A solution with no `θ`-dependence has `p'² + e^(2p) q'²` constant, and the hyperbolic distance
between its positions at times `s`, `t` is that constant's square root times `|s − t|`. -/
theorem homogeneous_speed (hp : Differentiable ℝ p) (hp' : Differentiable ℝ (deriv p)) (hq : Differentiable ℝ q)
    (hq' : Differentiable ℝ (deriv q)) (h : FieldEquations (fun r => p (r 0)) (fun r => q (r 0)) Set.univ) :
    ∃ (a : ℝ) (z : ℝ → UpperHalfPlane), (∀ t, flight p q t = toCoord (z t)) ∧
      (∀ s t, dist (z s) (z t) = |a| * |s - t|) ∧ ∀ t, deriv p t ^ 2 + Real.exp (2 * p t) * deriv q t ^ 2 = a ^ 2 := by
  have d1 : (deriv fun v => flight p q v 1) = fun v => Real.exp (-p v) * -deriv p v :=
    funext fun v => (hp v).hasDerivAt.neg.exp.deriv
  have d0 : (deriv fun v => flight p q v 0) = deriv q := rfl
  obtain ⟨a, z, h1, h2, h3⟩ := TwoDim.geodesic_dist one_ne_zero (γ := flight p q) (flight_mem p q)
    (Fin.forall_fin_two.2 ⟨hq, hp.neg.exp⟩) (Fin.forall_fin_two.2 ⟨hq', by rw [d1]; exact hp.neg.exp.mul hp'.neg⟩)
    ((homogeneous_iff_halfPlane hp hp').1 h)
  refine ⟨a, z, h1, h2, fun t => ?_⟩
  rw [← h3 t, TwoDim.quad_halfPlane, d0, d1]
  have hv : flight p q t 1 = Real.exp (-p t) := rfl
  have hE := Real.exp_ne_zero (-p t)
  have h4 : Real.exp (2 * p t) = (Real.exp (-p t) ^ 2)⁻¹ := by
    rw [← Real.exp_nat_mul, ← Real.exp_neg]; congr 1; push_cast; ring
  rw [hv, h4]; field_simp; ring

/-- **A vacuum space-time for every velocity**: `P = vτ`, `Q = 0`, `λ = v²τ` solves Einstein's vacuum equations at every
point of `ℝ⁴`. -/
theorem kasner_isVacuum (v : ℝ) :
    IsVacuum (gowdy (fun r => v * r 0) (fun _ => 0) (fun r => v ^ 2 * r 0)) Set.univ := by
  have lin : ∀ c : ℝ, ContDiff ℝ 2 fun r : Coord 2 => c * r 0 := fun c => contDiff_const.mul (contDiff_apply ℝ ℝ 0)
  have d : ∀ (c : ℝ), deriv (fun t : ℝ => c * t) = fun _ => c := fun c => funext fun t => by
    simp
  have h := (gowdy_isVacuum_iff (P := fun r => v * r 0) (Q := fun _ => 0) (lam := fun r => v ^ 2 * r 0)
    isOpen_univ (fun r _ => (lin v).contDiffAt) (fun r _ => contDiffAt_const) (fun r _ => (lin (v ^ 2)).contDiffAt)).2 ?_
  · simpa using h
  · have e0 : ∀ c : ℝ, ∀ i, coordPartial i (fun r : Coord 2 => c * r 0) = fun _ => if i = 0 then c else 0 := fun c i => by
      rw [coordPartial_time (fun t => c * t) i, d]
    have e1 : ∀ i, coordPartial i (fun _ : Coord 2 => (0 : ℝ)) = fun _ => 0 := fun i => funext fun r => coordPartial_const _ _ _
    refine ⟨fun r _ => ?_, fun r _ => ?_⟩
    · simp only [waveP, waveQ, e0, e1, coordPartial_const]; simp
    · simp only [density, flux, e0, e1]; simp

end RH.GravityLaw.Gowdy
