import Vendor.Whole.Dec24.GravityLaw.Gowdy.Ricci
import Vendor.Whole.Dec24.GravityLaw.Covariance
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Two commuting symmetries with a general area function

The Gowdy metric of `Gowdy/Metric.lean` uses the area of the symmetry torus as its time, `R = e^(−τ)`. Here the area is any function
`R(u, θ)` of the two coordinates of the base.

* `areaMetric R P Q W`: the metric `W(−du² + dθ²) + R(e^P (dσ + Q dδ)² + e^(−P) dδ²)` on `(u, θ, σ, δ)`; `quad_areaMetric` is that
  line element.
* `AreaFieldEquations R P Q V`: `∂_u(R P_u) − ∂_θ(R P_θ) = R e^(2P)(Q_u² − Q_θ²)` and
  `∂_u(R e^(2P) Q_u) − ∂_θ(R e^(2P) Q_θ) = 0` on `V`. `AreaWave R V`: `R_uu = R_θθ`. `ConformalEquations R P Q W V`: the two
  first-order equations for `W`. `ConformalWave R P Q W V`: the second-order equation for `W`.
* **`ricci_area`**: the Ricci tensor of `areaMetric`, from the definition.
* **`area_isVacuum_iff_all`**: where `R`, `P`, `Q`, `W` are C² and `R`, `W` have no zero, the metric is vacuum exactly when all
  four of these hold. There is no condition on the gradient of `R`.
* **`conformalWave_of_gradient`**, **`area_isVacuum_iff`**: on an open set where the points with `dR ≠ 0` are dense, the second-order
  equation follows from the others, and the metric is vacuum exactly when the field equations, the wave equation of the area and
  the two first-order equations hold.
* **`first_order_not_sufficient`**: without a gradient the second-order equation is needed. For `R = 1`, `P = Q = 0`, `W = 1 + u²`
  the other equations hold and the metric is not vacuum.
* **`not_exp_iff`**: `AreaFieldEquations` for `R = e^(−u)` are not the Gowdy field equations with `u = τ`: `P = τ`, `Q = 0` solves
  the second and not the first. The time in which the Gowdy metric has the form `W(−dt² + dθ²)` is `t = e^(−τ)`, the area itself.
* **`areaField_time_iff`**: in that time, with `R = t`, `AreaFieldEquations` are the Gowdy field equations. **`lapse_exp_iff`**: in
  the time `τ` the Gowdy field equations are the equations for `R = e^(−τ)` with the lapse `N = e^(−τ)` (`LapseFieldEquations`;
  with lapse `1` they are `AreaFieldEquations`, `lapse_one_iff`).
* `conformal_time_iff`: in the time `t` the two first-order equations for `W = e^((τ−λ)/2)` are the two equations for `λ`.
* `pullback_gowdy`: the Gowdy metric in the time `t` is `areaMetric`. **`gowdy_isVacuum_iff_of_area`**: `gowdy_isVacuum_iff` of
  `Gowdy/Ricci.lean`, derived from `area_isVacuum_iff` through that change of time.

What is not here: metrics whose symmetry orbits are not orthogonal to a surface (non-zero twist), and matter.

On the proof path: with it the whole interior of the rotating hole, where the area of the torus is not everywhere a time, is a
solution of field equations in one chart (`KerrWhole.lean`).
-/

set_option autoImplicit false

noncomputable section

namespace RH.GravityLaw.GowdyArea

open RH.GravityLaw RH.GravityLaw.Calculus RH.GravityLaw.Gowdy
open scoped BigOperators Topology Matrix
open Filter

/-! ## 1. The metric and the equations -/

/-- The metric `W(−du² + dθ²) + R(e^P (dσ + Q dδ)² + e^(−P) dδ²)` on `(u, θ, σ, δ)`, with area function `R`. -/
def areaMetric (R P Q W : Coord 2 → ℝ) : MetricField 4 := fun p =>
  !![-W (base p), 0, 0, 0;
    0, W (base p), 0, 0;
    0, 0, R (base p) * Real.exp (P (base p)), R (base p) * (Real.exp (P (base p)) * Q (base p));
    0, 0, R (base p) * (Real.exp (P (base p)) * Q (base p)),
      R (base p) * (Real.exp (P (base p)) * Q (base p) ^ 2 + Real.exp (-P (base p)))]

/-- **The line element.** -/
theorem quad_areaMetric (R P Q W : Coord 2 → ℝ) (p v : Coord 4) :
    quad (areaMetric R P Q W) p v = W (base p) * (-v 0 ^ 2 + v 1 ^ 2) +
      R (base p) * (Real.exp (P (base p)) * (v 2 + Q (base p) * v 3) ^ 2 + Real.exp (-P (base p)) * v 3 ^ 2) := by
  simp [quad, areaMetric, dotProduct, Matrix.mulVec, Fin.sum_univ_four]
  ring

/-- **The two field equations for a general area function `R`**, `0` for `∂_u` and `1` for `∂_θ`:
`∂_u(R P_u) − ∂_θ(R P_θ) = R e^(2P)(Q_u² − Q_θ²)` and `∂_u(R e^(2P) Q_u) − ∂_θ(R e^(2P) Q_θ) = 0`. -/
def AreaFieldEquations (R P Q : Coord 2 → ℝ) (V : Set (Coord 2)) : Prop :=
  ∀ r ∈ V,
    coordPartial 0 (fun q => R q * coordPartial 0 P q) r - coordPartial 1 (fun q => R q * coordPartial 1 P q) r =
        R r * Real.exp (2 * P r) * (coordPartial 0 Q r ^ 2 - coordPartial 1 Q r ^ 2) ∧
      coordPartial 0 (fun q => R q * Real.exp (2 * P q) * coordPartial 0 Q q) r -
        coordPartial 1 (fun q => R q * Real.exp (2 * P q) * coordPartial 1 Q q) r = 0

/-- The wave equation of the area, `R_uu = R_θθ`. -/
def AreaWave (R : Coord 2 → ℝ) (V : Set (Coord 2)) : Prop :=
  ∀ r ∈ V, coordPartial 0 (coordPartial 0 R) r = coordPartial 1 (coordPartial 1 R) r

/-- The two first-order equations for the conformal factor `W`:
`R_u W_u + R_θ W_θ = W (R_uu + R_θθ − (R_u² + R_θ²)/(2R) + (R/2)(P_u² + P_θ² + e^(2P)(Q_u² + Q_θ²)))` and
`R_u W_θ + R_θ W_u = W (2 R_uθ − R_u R_θ/R + R(P_u P_θ + e^(2P) Q_u Q_θ))`. -/
def ConformalEquations (R P Q W : Coord 2 → ℝ) (V : Set (Coord 2)) : Prop :=
  ∀ r ∈ V,
    coordPartial 0 R r * coordPartial 0 W r + coordPartial 1 R r * coordPartial 1 W r =
        W r * (coordPartial 0 (coordPartial 0 R) r + coordPartial 1 (coordPartial 1 R) r -
          (coordPartial 0 R r ^ 2 + coordPartial 1 R r ^ 2) / (2 * R r) +
          R r / 2 * (coordPartial 0 P r ^ 2 + coordPartial 1 P r ^ 2 +
            Real.exp (2 * P r) * (coordPartial 0 Q r ^ 2 + coordPartial 1 Q r ^ 2))) ∧
      coordPartial 0 R r * coordPartial 1 W r + coordPartial 1 R r * coordPartial 0 W r =
        W r * (2 * coordPartial 0 (coordPartial 1 R) r - coordPartial 0 R r * coordPartial 1 R r / R r +
          R r * (coordPartial 0 P r * coordPartial 1 P r +
            Real.exp (2 * P r) * (coordPartial 0 Q r * coordPartial 1 Q r)))

/-- `W² ((log W)_uu − (log W)_θθ) − W² ((R_u² − R_θ²)/(2R²) − ½(P_u² − P_θ² + e^(2P)(Q_u² − Q_θ²)))`, the left side of the
second-order equation for `W`. -/
def conformalWave (R P Q W : Coord 2 → ℝ) (r : Coord 2) : ℝ :=
  W r * (coordPartial 0 (coordPartial 0 W) r - coordPartial 1 (coordPartial 1 W) r) -
      (coordPartial 0 W r ^ 2 - coordPartial 1 W r ^ 2) -
    W r ^ 2 * ((coordPartial 0 R r ^ 2 - coordPartial 1 R r ^ 2) / (2 * R r ^ 2) -
      (coordPartial 0 P r ^ 2 - coordPartial 1 P r ^ 2 +
        Real.exp (2 * P r) * (coordPartial 0 Q r ^ 2 - coordPartial 1 Q r ^ 2)) / 2)

/-- The second-order equation for `W`, `(log W)_uu − (log W)_θθ = (R_u² − R_θ²)/(2R²) − ½(P_u² − P_θ² + e^(2P)(Q_u² − Q_θ²))`. -/
def ConformalWave (R P Q W : Coord 2 → ℝ) (V : Set (Coord 2)) : Prop := ∀ r ∈ V, conformalWave R P Q W r = 0

/-! ## 2. The jet and the Christoffel symbols -/

/-- The values at a point of `P`, `Q`, `R`, `W`, their first two derivatives (`0` for `u`, `1` for `θ`), and `E = e^P`. -/
structure Jet where
  (Q R W E P0 P1 Q0 Q1 R0 R1 W0 W1 P00 P01 P11 Q00 Q01 Q11 R00 R01 R11 W00 W01 W11 : ℝ)

/-- The jet of `(R, P, Q, W)` at a point of space-time. -/
def jt (R P Q W : Coord 2 → ℝ) (p : Coord 4) : Jet where
  Q := Q (base p)
  R := R (base p)
  W := W (base p)
  E := Real.exp (P (base p))
  P0 := coordPartial 0 P (base p)
  P1 := coordPartial 1 P (base p)
  P00 := coordPartial 0 (coordPartial 0 P) (base p)
  P01 := coordPartial 0 (coordPartial 1 P) (base p)
  P11 := coordPartial 1 (coordPartial 1 P) (base p)
  Q0 := coordPartial 0 Q (base p)
  Q1 := coordPartial 1 Q (base p)
  Q00 := coordPartial 0 (coordPartial 0 Q) (base p)
  Q01 := coordPartial 0 (coordPartial 1 Q) (base p)
  Q11 := coordPartial 1 (coordPartial 1 Q) (base p)
  R0 := coordPartial 0 R (base p)
  R1 := coordPartial 1 R (base p)
  R00 := coordPartial 0 (coordPartial 0 R) (base p)
  R01 := coordPartial 0 (coordPartial 1 R) (base p)
  R11 := coordPartial 1 (coordPartial 1 R) (base p)
  W0 := coordPartial 0 W (base p)
  W1 := coordPartial 1 W (base p)
  W00 := coordPartial 0 (coordPartial 0 W) (base p)
  W01 := coordPartial 0 (coordPartial 1 W) (base p)
  W11 := coordPartial 1 (coordPartial 1 W) (base p)

/-- The metric in the jet. -/
def gm (j : Jet) : Matrix (Fin 4) (Fin 4) ℝ :=
  !![-j.W, 0, 0, 0; 0, j.W, 0, 0; 0, 0, j.R * j.E, j.R * (j.E * j.Q);
    0, 0, j.R * (j.E * j.Q), j.R * (j.E * j.Q ^ 2 + j.E⁻¹)]

/-- The inverse metric. -/
def gmInv (j : Jet) : Matrix (Fin 4) (Fin 4) ℝ :=
  !![-j.W⁻¹, 0, 0, 0; 0, j.W⁻¹, 0, 0;
    0, 0, j.R⁻¹ * (j.E * j.Q ^ 2 + j.E⁻¹), -(j.R⁻¹ * (j.E * j.Q)); 0, 0, -(j.R⁻¹ * (j.E * j.Q)), j.R⁻¹ * j.E]

theorem jt_E_ne (R P Q W : Coord 2 → ℝ) (p : Coord 4) : (jt R P Q W p).E ≠ 0 := Real.exp_ne_zero _

theorem areaMetric_eq (R P Q W : Coord 2 → ℝ) (p : Coord 4) : areaMetric R P Q W p = gm (jt R P Q W p) := by
  simp only [areaMetric, gm, jt, Real.exp_neg (P (base p))]

theorem gm_mul_inv {j : Jet} (hE : j.E ≠ 0) (hR : j.R ≠ 0) (hW : j.W ≠ 0) : gm j * gmInv j = 1 := by
  ext a b
  fin_cases a <;> fin_cases b <;> simp [gm, gmInv, Matrix.mul_apply, Fin.sum_univ_four, hW] <;> field_simp <;> ring

theorem inverseMetric_area {R P Q W : Coord 2 → ℝ} {p : Coord 4} (hR : R (base p) ≠ 0) (hW : W (base p) ≠ 0) :
    inverseMetric (areaMetric R P Q W) p = gmInv (jt R P Q W p) :=
  inverseMetric_of_mul_eq_one (by rw [areaMetric_eq]; exact gm_mul_inv (jt_E_ne _ _ _ _ _) hR hW)

/-- The derivative of an inverse. -/
theorem hasPD_inv {f : Coord 4 → ℝ} {a b : ℝ} {p : Coord 4} (hf : HasPD f a b p) (h0 : f p ≠ 0) :
    HasPD (fun q => (f q)⁻¹) (-(a * (f p)⁻¹ ^ 2)) (-(b * (f p)⁻¹ ^ 2)) p :=
  ⟨hf.diff.fun_inv h0, fun l => by
    rw [coordPartial_inv hf.diff h0, hf.part]; fin_cases l <;> simp [div_eq_mul_inv]⟩

/-- The first derivatives of the metric. -/
def gmU (j : Jet) : Matrix (Fin 4) (Fin 4) ℝ :=
  !![-j.W0, 0, 0, 0; 0, j.W0, 0, 0; 0, 0, j.E * (j.R0 + j.R * j.P0), j.E * (j.R0 * j.Q + j.R * j.P0 * j.Q + j.R * j.Q0);
    0, 0, j.E * (j.R0 * j.Q + j.R * j.P0 * j.Q + j.R * j.Q0),
      j.R0 * (j.E * j.Q ^ 2 + j.E⁻¹) + j.R * (j.E * j.P0 * j.Q ^ 2 + 2 * j.E * j.Q * j.Q0 - j.E⁻¹ * j.P0)]

@[inherit_doc gmU]
def gmX (j : Jet) : Matrix (Fin 4) (Fin 4) ℝ :=
  !![-j.W1, 0, 0, 0; 0, j.W1, 0, 0; 0, 0, j.E * (j.R1 + j.R * j.P1), j.E * (j.R1 * j.Q + j.R * j.P1 * j.Q + j.R * j.Q1);
    0, 0, j.E * (j.R1 * j.Q + j.R * j.P1 * j.Q + j.R * j.Q1),
      j.R1 * (j.E * j.Q ^ 2 + j.E⁻¹) + j.R * (j.E * j.P1 * j.Q ^ 2 + 2 * j.E * j.Q * j.Q1 - j.E⁻¹ * j.P1)]

section Atoms

variable {R P Q W : Coord 2 → ℝ} {p : Coord 4}

theorem hasPD_E (hP : DifferentiableAt ℝ P (base p)) :
    HasPD (fun q => (jt R P Q W q).E) ((jt R P Q W p).E * (jt R P Q W p).P0) ((jt R P Q W p).E * (jt R P Q W p).P1) p :=
  (hasPD_base hP).exp

theorem hasPD_Ei (hP : DifferentiableAt ℝ P (base p)) :
    HasPD (fun q => (jt R P Q W q).E⁻¹) (-((jt R P Q W p).E⁻¹ * (jt R P Q W p).P0))
      (-((jt R P Q W p).E⁻¹ * (jt R P Q W p).P1)) p := by
  have h := (hasPD_base hP).neg.exp
  simp only [Real.exp_neg] at h
  exact h.congr (by simp [jt]) (by simp [jt])

end Atoms

theorem hasPD_area {R P Q W : Coord 2 → ℝ} {p : Coord 4} (hR : DifferentiableAt ℝ R (base p))
    (hP : DifferentiableAt ℝ P (base p)) (hQ : DifferentiableAt ℝ Q (base p)) (hW : DifferentiableAt ℝ W (base p))
    (i j : Fin 4) :
    HasPD (fun q => areaMetric R P Q W q i j) (gmU (jt R P Q W p) i j) (gmX (jt R P Q W p) i j) p := by
  simp only [areaMetric_eq]
  have h1 := hasPD_E (R := R) (Q := Q) (W := W) hP
  have h2 := hasPD_Ei (R := R) (Q := Q) (W := W) hP
  have h3 : HasPD (fun q => (jt R P Q W q).R) (jt R P Q W p).R0 (jt R P Q W p).R1 p := hasPD_base hR
  have h4 : HasPD (fun q => (jt R P Q W q).W) (jt R P Q W p).W0 (jt R P Q W p).W1 p := hasPD_base hW
  have h5 : HasPD (fun q => (jt R P Q W q).Q) (jt R P Q W p).Q0 (jt R P Q W p).Q1 p := hasPD_base hQ
  fin_cases i <;> fin_cases j <;>
    simp only [gm, gmU, gmX, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;>
    first
    | exact HasPD.const 0
    | (apply HasPD.congr
       · hpd
       all_goals ring)

/-- The Christoffel symbols `gam j k i i' = Γ^k_{i i'}` in the jet. -/
def gam (j : Jet) : Fin 4 → Matrix (Fin 4) (Fin 4) ℝ
  | 0 => !![(1 / 2) * j.W0 * j.W⁻¹, (1 / 2) * j.W1 * j.W⁻¹, 0, 0; (1 / 2) * j.W1 * j.W⁻¹, (1 / 2) * j.W0 * j.W⁻¹, 0, 0; 0, 0,
      (1 / 2) * j.E * j.R0 * j.W⁻¹ + (1 / 2) * j.E * j.P0 * j.R * j.W⁻¹, (1 / 2) * j.E * j.Q * j.R0 * j.W⁻¹ + (1 / 2) * j.E *
      j.Q0 * j.R * j.W⁻¹ + (1 / 2) * j.E * j.P0 * j.Q * j.R * j.W⁻¹; 0, 0, (1 / 2) * j.E * j.Q * j.R0 * j.W⁻¹ + (1 / 2) *
      j.E * j.Q0 * j.R * j.W⁻¹ + (1 / 2) * j.E * j.P0 * j.Q * j.R * j.W⁻¹, (1 / 2) * j.R0 * j.E⁻¹ * j.W⁻¹ + (1 / 2) * j.E *
      j.R0 * j.Q ^ 2 * j.W⁻¹ - (1 / 2) * j.P0 * j.R * j.E⁻¹ * j.W⁻¹ + j.E * j.Q * j.Q0 * j.R * j.W⁻¹ + (1 / 2) * j.E *
      j.P0 * j.R * j.Q ^ 2 * j.W⁻¹]
  | 1 => !![(1 / 2) * j.W1 * j.W⁻¹, (1 / 2) * j.W0 * j.W⁻¹, 0, 0; (1 / 2) * j.W0 * j.W⁻¹, (1 / 2) * j.W1 * j.W⁻¹, 0, 0; 0, 0,
      -((1 / 2) * j.E * j.R1 * j.W⁻¹) - (1 / 2) * j.E * j.P1 * j.R * j.W⁻¹, -((1 / 2) * j.E * j.Q * j.R1 * j.W⁻¹) - (1 / 2) *
      j.E * j.Q1 * j.R * j.W⁻¹ - (1 / 2) * j.E * j.P1 * j.Q * j.R * j.W⁻¹; 0, 0, -((1 / 2) * j.E * j.Q * j.R1 * j.W⁻¹) -
      (1 / 2) * j.E * j.Q1 * j.R * j.W⁻¹ - (1 / 2) * j.E * j.P1 * j.Q * j.R * j.W⁻¹, -((1 / 2) * j.R1 * j.E⁻¹ * j.W⁻¹) +
      (1 / 2) * j.P1 * j.R * j.E⁻¹ * j.W⁻¹ - (1 / 2) * j.E * j.R1 * j.Q ^ 2 * j.W⁻¹ - j.E * j.Q * j.Q1 * j.R * j.W⁻¹ -
      (1 / 2) * j.E * j.P1 * j.R * j.Q ^ 2 * j.W⁻¹]
  | 2 => !![0, 0, (1 / 2) * j.P0 + (1 / 2) * j.R0 * j.R⁻¹ - (1 / 2) * j.Q * j.Q0 * j.E ^ 2, (1 / 2) * j.Q0 + j.P0 * j.Q -
      (1 / 2) * j.Q0 * j.E ^ 2 * j.Q ^ 2; 0, 0, (1 / 2) * j.P1 + (1 / 2) * j.R1 * j.R⁻¹ - (1 / 2) * j.Q * j.Q1 * j.E ^ 2,
      (1 / 2) * j.Q1 + j.P1 * j.Q - (1 / 2) * j.Q1 * j.E ^ 2 * j.Q ^ 2; (1 / 2) * j.P0 + (1 / 2) * j.R0 * j.R⁻¹ - (1 / 2) * j.Q
      * j.Q0 * j.E ^ 2, (1 / 2) * j.P1 + (1 / 2) * j.R1 * j.R⁻¹ - (1 / 2) * j.Q * j.Q1 * j.E ^ 2, 0, 0; (1 / 2) * j.Q0 + j.P0
      * j.Q - (1 / 2) * j.Q0 * j.E ^ 2 * j.Q ^ 2, (1 / 2) * j.Q1 + j.P1 * j.Q - (1 / 2) * j.Q1 * j.E ^ 2 * j.Q ^ 2, 0, 0]
  | 3 => !![0, 0, (1 / 2) * j.Q0 * j.E ^ 2, -((1 / 2) * j.P0) + (1 / 2) * j.R0 * j.R⁻¹ + (1 / 2) * j.Q * j.Q0 * j.E ^ 2; 0, 0,
      (1 / 2) * j.Q1 * j.E ^ 2, -((1 / 2) * j.P1) + (1 / 2) * j.R1 * j.R⁻¹ + (1 / 2) * j.Q * j.Q1 * j.E ^ 2; (1 / 2) * j.Q0 *
      j.E ^ 2, (1 / 2) * j.Q1 * j.E ^ 2, 0, 0; -((1 / 2) * j.P0) + (1 / 2) * j.R0 * j.R⁻¹ + (1 / 2) * j.Q * j.Q0 * j.E ^ 2,
      -((1 / 2) * j.P1) + (1 / 2) * j.R1 * j.R⁻¹ + (1 / 2) * j.Q * j.Q1 * j.E ^ 2, 0, 0]

/-- The `u`-derivatives of the symbols. -/
def gamU (j : Jet) : Fin 4 → Matrix (Fin 4) (Fin 4) ℝ
  | 0 => !![(1 / 2) * j.W00 * j.W⁻¹ - (1 / 2) * j.W⁻¹ ^ 2 * j.W0 ^ 2, (1 / 2) * j.W01 * j.W⁻¹ - (1 / 2) * j.W0 * j.W1 * j.W⁻¹
      ^ 2, 0, 0; (1 / 2) * j.W01 * j.W⁻¹ - (1 / 2) * j.W0 * j.W1 * j.W⁻¹ ^ 2, (1 / 2) * j.W00 * j.W⁻¹ - (1 / 2) * j.W⁻¹ ^ 2 *
      j.W0 ^ 2, 0, 0; 0, 0, (1 / 2) * j.E * j.R00 * j.W⁻¹ + j.E * j.P0 * j.R0 * j.W⁻¹ + (1 / 2) * j.E * j.P00 * j.R *
      j.W⁻¹ + (1 / 2) * j.E * j.R * j.P0 ^ 2 * j.W⁻¹ - (1 / 2) * j.E * j.R0 * j.W0 * j.W⁻¹ ^ 2 - (1 / 2) * j.E * j.P0 * j.R
      * j.W0 * j.W⁻¹ ^ 2, j.E * j.Q0 * j.R0 * j.W⁻¹ + (1 / 2) * j.E * j.Q * j.R00 * j.W⁻¹ + (1 / 2) * j.E * j.Q00 * j.R *
      j.W⁻¹ + j.E * j.P0 * j.Q * j.R0 * j.W⁻¹ + j.E * j.P0 * j.Q0 * j.R * j.W⁻¹ + (1 / 2) * j.E * j.P00 * j.Q * j.R *
      j.W⁻¹ + (1 / 2) * j.E * j.Q * j.R * j.P0 ^ 2 * j.W⁻¹ - (1 / 2) * j.E * j.Q * j.R0 * j.W0 * j.W⁻¹ ^ 2 - (1 / 2) * j.E *
      j.Q0 * j.R * j.W0 * j.W⁻¹ ^ 2 - (1 / 2) * j.E * j.P0 * j.Q * j.R * j.W0 * j.W⁻¹ ^ 2; 0, 0, j.E * j.Q0 * j.R0 *
      j.W⁻¹ + (1 / 2) * j.E * j.Q * j.R00 * j.W⁻¹ + (1 / 2) * j.E * j.Q00 * j.R * j.W⁻¹ + j.E * j.P0 * j.Q * j.R0 * j.W⁻¹
      + j.E * j.P0 * j.Q0 * j.R * j.W⁻¹ + (1 / 2) * j.E * j.P00 * j.Q * j.R * j.W⁻¹ + (1 / 2) * j.E * j.Q * j.R * j.P0 ^ 2
      * j.W⁻¹ - (1 / 2) * j.E * j.Q * j.R0 * j.W0 * j.W⁻¹ ^ 2 - (1 / 2) * j.E * j.Q0 * j.R * j.W0 * j.W⁻¹ ^ 2 - (1 / 2) *
      j.E * j.P0 * j.Q * j.R * j.W0 * j.W⁻¹ ^ 2, (1 / 2) * j.R00 * j.E⁻¹ * j.W⁻¹ + j.E * j.R * j.Q0 ^ 2 * j.W⁻¹ + (1 / 2)
      * j.E * j.R00 * j.Q ^ 2 * j.W⁻¹ + (1 / 2) * j.R * j.E⁻¹ * j.P0 ^ 2 * j.W⁻¹ - j.P0 * j.R0 * j.E⁻¹ * j.W⁻¹ - (1 / 2) *
      j.P00 * j.R * j.E⁻¹ * j.W⁻¹ - (1 / 2) * j.R0 * j.W0 * j.E⁻¹ * j.W⁻¹ ^ 2 + j.E * j.P0 * j.R0 * j.Q ^ 2 * j.W⁻¹ +
      j.E * j.Q * j.Q00 * j.R * j.W⁻¹ + (1 / 2) * j.E * j.P00 * j.R * j.Q ^ 2 * j.W⁻¹ + (1 / 2) * j.E * j.R * j.P0 ^ 2 *
      j.Q ^ 2 * j.W⁻¹ + (1 / 2) * j.P0 * j.R * j.W0 * j.E⁻¹ * j.W⁻¹ ^ 2 + 2 * j.E * j.Q * j.Q0 * j.R0 * j.W⁻¹ - (1 / 2) *
      j.E * j.R0 * j.W0 * j.Q ^ 2 * j.W⁻¹ ^ 2 - j.E * j.Q * j.Q0 * j.R * j.W0 * j.W⁻¹ ^ 2 + 2 * j.E * j.P0 * j.Q *
      j.Q0 * j.R * j.W⁻¹ - (1 / 2) * j.E * j.P0 * j.R * j.W0 * j.Q ^ 2 * j.W⁻¹ ^ 2]
  | 1 => !![(1 / 2) * j.W01 * j.W⁻¹ - (1 / 2) * j.W0 * j.W1 * j.W⁻¹ ^ 2, (1 / 2) * j.W00 * j.W⁻¹ - (1 / 2) * j.W⁻¹ ^ 2 * j.W0
      ^ 2, 0, 0; (1 / 2) * j.W00 * j.W⁻¹ - (1 / 2) * j.W⁻¹ ^ 2 * j.W0 ^ 2, (1 / 2) * j.W01 * j.W⁻¹ - (1 / 2) * j.W0 * j.W1 *
      j.W⁻¹ ^ 2, 0, 0; 0, 0, -((1 / 2) * j.E * j.R01 * j.W⁻¹) + (1 / 2) * j.E * j.R1 * j.W0 * j.W⁻¹ ^ 2 - (1 / 2) * j.E *
      j.P0 * j.R1 * j.W⁻¹ - (1 / 2) * j.E * j.P01 * j.R * j.W⁻¹ - (1 / 2) * j.E * j.P1 * j.R0 * j.W⁻¹ + (1 / 2) * j.E * j.P1
      * j.R * j.W0 * j.W⁻¹ ^ 2 - (1 / 2) * j.E * j.P0 * j.P1 * j.R * j.W⁻¹, -((1 / 2) * j.E * j.Q * j.R01 * j.W⁻¹) - (1 / 2)
      * j.E * j.Q0 * j.R1 * j.W⁻¹ - (1 / 2) * j.E * j.Q01 * j.R * j.W⁻¹ - (1 / 2) * j.E * j.Q1 * j.R0 * j.W⁻¹ + (1 / 2) *
      j.E * j.Q * j.R1 * j.W0 * j.W⁻¹ ^ 2 + (1 / 2) * j.E * j.Q1 * j.R * j.W0 * j.W⁻¹ ^ 2 - (1 / 2) * j.E * j.P0 * j.Q *
      j.R1 * j.W⁻¹ - (1 / 2) * j.E * j.P0 * j.Q1 * j.R * j.W⁻¹ - (1 / 2) * j.E * j.P01 * j.Q * j.R * j.W⁻¹ - (1 / 2) * j.E *
      j.P1 * j.Q * j.R0 * j.W⁻¹ - (1 / 2) * j.E * j.P1 * j.Q0 * j.R * j.W⁻¹ + (1 / 2) * j.E * j.P1 * j.Q * j.R * j.W0 *
      j.W⁻¹ ^ 2 - (1 / 2) * j.E * j.P0 * j.P1 * j.Q * j.R * j.W⁻¹; 0, 0, -((1 / 2) * j.E * j.Q * j.R01 * j.W⁻¹) - (1 / 2) *
      j.E * j.Q0 * j.R1 * j.W⁻¹ - (1 / 2) * j.E * j.Q01 * j.R * j.W⁻¹ - (1 / 2) * j.E * j.Q1 * j.R0 * j.W⁻¹ + (1 / 2) * j.E
      * j.Q * j.R1 * j.W0 * j.W⁻¹ ^ 2 + (1 / 2) * j.E * j.Q1 * j.R * j.W0 * j.W⁻¹ ^ 2 - (1 / 2) * j.E * j.P0 * j.Q * j.R1
      * j.W⁻¹ - (1 / 2) * j.E * j.P0 * j.Q1 * j.R * j.W⁻¹ - (1 / 2) * j.E * j.P01 * j.Q * j.R * j.W⁻¹ - (1 / 2) * j.E * j.P1
      * j.Q * j.R0 * j.W⁻¹ - (1 / 2) * j.E * j.P1 * j.Q0 * j.R * j.W⁻¹ + (1 / 2) * j.E * j.P1 * j.Q * j.R * j.W0 * j.W⁻¹ ^
      2 - (1 / 2) * j.E * j.P0 * j.P1 * j.Q * j.R * j.W⁻¹, -((1 / 2) * j.R01 * j.E⁻¹ * j.W⁻¹) + (1 / 2) * j.P0 * j.R1 *
      j.E⁻¹ * j.W⁻¹ + (1 / 2) * j.P01 * j.R * j.E⁻¹ * j.W⁻¹ + (1 / 2) * j.P1 * j.R0 * j.E⁻¹ * j.W⁻¹ + (1 / 2) * j.R1 * j.W0
      * j.E⁻¹ * j.W⁻¹ ^ 2 - (1 / 2) * j.E * j.R01 * j.Q ^ 2 * j.W⁻¹ + (1 / 2) * j.E * j.R1 * j.W0 * j.Q ^ 2 * j.W⁻¹ ^ 2 -
      j.E * j.Q * j.Q0 * j.R1 * j.W⁻¹ - j.E * j.Q * j.Q01 * j.R * j.W⁻¹ - j.E * j.Q * j.Q1 * j.R0 * j.W⁻¹ - j.E * j.Q0
      * j.Q1 * j.R * j.W⁻¹ - (1 / 2) * j.E * j.P0 * j.R1 * j.Q ^ 2 * j.W⁻¹ - (1 / 2) * j.E * j.P01 * j.R * j.Q ^ 2 * j.W⁻¹
      - (1 / 2) * j.E * j.P1 * j.R0 * j.Q ^ 2 * j.W⁻¹ - (1 / 2) * j.P0 * j.P1 * j.R * j.E⁻¹ * j.W⁻¹ - (1 / 2) * j.P1 * j.R *
      j.W0 * j.E⁻¹ * j.W⁻¹ ^ 2 + j.E * j.Q * j.Q1 * j.R * j.W0 * j.W⁻¹ ^ 2 + (1 / 2) * j.E * j.P1 * j.R * j.W0 * j.Q ^ 2
      * j.W⁻¹ ^ 2 - j.E * j.P0 * j.Q * j.Q1 * j.R * j.W⁻¹ - j.E * j.P1 * j.Q * j.Q0 * j.R * j.W⁻¹ - (1 / 2) * j.E * j.P0
      * j.P1 * j.R * j.Q ^ 2 * j.W⁻¹]
  | 2 => !![0, 0, (1 / 2) * j.P00 + (1 / 2) * j.R00 * j.R⁻¹ - (1 / 2) * j.E ^ 2 * j.Q0 ^ 2 - (1 / 2) * j.R⁻¹ ^ 2 * j.R0 ^ 2 -
      (1 / 2) * j.Q * j.Q00 * j.E ^ 2 - j.P0 * j.Q * j.Q0 * j.E ^ 2, (1 / 2) * j.Q00 + j.P0 * j.Q0 + j.P00 * j.Q - j.Q *
      j.E ^ 2 * j.Q0 ^ 2 - (1 / 2) * j.Q00 * j.E ^ 2 * j.Q ^ 2 - j.P0 * j.Q0 * j.E ^ 2 * j.Q ^ 2; 0, 0, (1 / 2) * j.P01 +
      (1 / 2) * j.R01 * j.R⁻¹ - (1 / 2) * j.Q * j.Q01 * j.E ^ 2 - (1 / 2) * j.Q0 * j.Q1 * j.E ^ 2 - (1 / 2) * j.R0 * j.R1 *
      j.R⁻¹ ^ 2 - j.P0 * j.Q * j.Q1 * j.E ^ 2, (1 / 2) * j.Q01 + j.P01 * j.Q + j.P1 * j.Q0 - (1 / 2) * j.Q01 * j.E ^ 2 *
      j.Q ^ 2 - j.P0 * j.Q1 * j.E ^ 2 * j.Q ^ 2 - j.Q * j.Q0 * j.Q1 * j.E ^ 2; (1 / 2) * j.P00 + (1 / 2) * j.R00 * j.R⁻¹ -
      (1 / 2) * j.E ^ 2 * j.Q0 ^ 2 - (1 / 2) * j.R⁻¹ ^ 2 * j.R0 ^ 2 - (1 / 2) * j.Q * j.Q00 * j.E ^ 2 - j.P0 * j.Q * j.Q0 *
      j.E ^ 2, (1 / 2) * j.P01 + (1 / 2) * j.R01 * j.R⁻¹ - (1 / 2) * j.Q * j.Q01 * j.E ^ 2 - (1 / 2) * j.Q0 * j.Q1 * j.E ^ 2 -
      (1 / 2) * j.R0 * j.R1 * j.R⁻¹ ^ 2 - j.P0 * j.Q * j.Q1 * j.E ^ 2, 0, 0; (1 / 2) * j.Q00 + j.P0 * j.Q0 + j.P00 * j.Q -
      j.Q * j.E ^ 2 * j.Q0 ^ 2 - (1 / 2) * j.Q00 * j.E ^ 2 * j.Q ^ 2 - j.P0 * j.Q0 * j.E ^ 2 * j.Q ^ 2, (1 / 2) * j.Q01 +
      j.P01 * j.Q + j.P1 * j.Q0 - (1 / 2) * j.Q01 * j.E ^ 2 * j.Q ^ 2 - j.P0 * j.Q1 * j.E ^ 2 * j.Q ^ 2 - j.Q * j.Q0 *
      j.Q1 * j.E ^ 2, 0, 0]
  | 3 => !![0, 0, (1 / 2) * j.Q00 * j.E ^ 2 + j.P0 * j.Q0 * j.E ^ 2, -((1 / 2) * j.P00) + (1 / 2) * j.R00 * j.R⁻¹ + (1 / 2) *
      j.E ^ 2 * j.Q0 ^ 2 - (1 / 2) * j.R⁻¹ ^ 2 * j.R0 ^ 2 + (1 / 2) * j.Q * j.Q00 * j.E ^ 2 + j.P0 * j.Q * j.Q0 * j.E ^ 2;
      0, 0, (1 / 2) * j.Q01 * j.E ^ 2 + j.P0 * j.Q1 * j.E ^ 2, -((1 / 2) * j.P01) + (1 / 2) * j.R01 * j.R⁻¹ + (1 / 2) * j.Q *
      j.Q01 * j.E ^ 2 + (1 / 2) * j.Q0 * j.Q1 * j.E ^ 2 - (1 / 2) * j.R0 * j.R1 * j.R⁻¹ ^ 2 + j.P0 * j.Q * j.Q1 * j.E ^ 2;
      (1 / 2) * j.Q00 * j.E ^ 2 + j.P0 * j.Q0 * j.E ^ 2, (1 / 2) * j.Q01 * j.E ^ 2 + j.P0 * j.Q1 * j.E ^ 2, 0, 0; -((1 / 2)
      * j.P00) + (1 / 2) * j.R00 * j.R⁻¹ + (1 / 2) * j.E ^ 2 * j.Q0 ^ 2 - (1 / 2) * j.R⁻¹ ^ 2 * j.R0 ^ 2 + (1 / 2) * j.Q *
      j.Q00 * j.E ^ 2 + j.P0 * j.Q * j.Q0 * j.E ^ 2, -((1 / 2) * j.P01) + (1 / 2) * j.R01 * j.R⁻¹ + (1 / 2) * j.Q * j.Q01 *
      j.E ^ 2 + (1 / 2) * j.Q0 * j.Q1 * j.E ^ 2 - (1 / 2) * j.R0 * j.R1 * j.R⁻¹ ^ 2 + j.P0 * j.Q * j.Q1 * j.E ^ 2, 0, 0]

/-- The `θ`-derivatives of the symbols. -/
def gamX (j : Jet) : Fin 4 → Matrix (Fin 4) (Fin 4) ℝ
  | 0 => !![(1 / 2) * j.W01 * j.W⁻¹ - (1 / 2) * j.W0 * j.W1 * j.W⁻¹ ^ 2, (1 / 2) * j.W11 * j.W⁻¹ - (1 / 2) * j.W⁻¹ ^ 2 * j.W1
      ^ 2, 0, 0; (1 / 2) * j.W11 * j.W⁻¹ - (1 / 2) * j.W⁻¹ ^ 2 * j.W1 ^ 2, (1 / 2) * j.W01 * j.W⁻¹ - (1 / 2) * j.W0 * j.W1 *
      j.W⁻¹ ^ 2, 0, 0; 0, 0, (1 / 2) * j.E * j.R01 * j.W⁻¹ + (1 / 2) * j.E * j.P0 * j.R1 * j.W⁻¹ + (1 / 2) * j.E * j.P01 *
      j.R * j.W⁻¹ + (1 / 2) * j.E * j.P1 * j.R0 * j.W⁻¹ - (1 / 2) * j.E * j.R0 * j.W1 * j.W⁻¹ ^ 2 + (1 / 2) * j.E * j.P0 *
      j.P1 * j.R * j.W⁻¹ - (1 / 2) * j.E * j.P0 * j.R * j.W1 * j.W⁻¹ ^ 2, (1 / 2) * j.E * j.Q * j.R01 * j.W⁻¹ + (1 / 2) *
      j.E * j.Q0 * j.R1 * j.W⁻¹ + (1 / 2) * j.E * j.Q01 * j.R * j.W⁻¹ + (1 / 2) * j.E * j.Q1 * j.R0 * j.W⁻¹ + (1 / 2) * j.E
      * j.P0 * j.Q * j.R1 * j.W⁻¹ + (1 / 2) * j.E * j.P0 * j.Q1 * j.R * j.W⁻¹ + (1 / 2) * j.E * j.P01 * j.Q * j.R * j.W⁻¹
      + (1 / 2) * j.E * j.P1 * j.Q * j.R0 * j.W⁻¹ + (1 / 2) * j.E * j.P1 * j.Q0 * j.R * j.W⁻¹ - (1 / 2) * j.E * j.Q * j.R0 *
      j.W1 * j.W⁻¹ ^ 2 - (1 / 2) * j.E * j.Q0 * j.R * j.W1 * j.W⁻¹ ^ 2 + (1 / 2) * j.E * j.P0 * j.P1 * j.Q * j.R * j.W⁻¹ -
      (1 / 2) * j.E * j.P0 * j.Q * j.R * j.W1 * j.W⁻¹ ^ 2; 0, 0, (1 / 2) * j.E * j.Q * j.R01 * j.W⁻¹ + (1 / 2) * j.E * j.Q0
      * j.R1 * j.W⁻¹ + (1 / 2) * j.E * j.Q01 * j.R * j.W⁻¹ + (1 / 2) * j.E * j.Q1 * j.R0 * j.W⁻¹ + (1 / 2) * j.E * j.P0 *
      j.Q * j.R1 * j.W⁻¹ + (1 / 2) * j.E * j.P0 * j.Q1 * j.R * j.W⁻¹ + (1 / 2) * j.E * j.P01 * j.Q * j.R * j.W⁻¹ + (1 / 2) *
      j.E * j.P1 * j.Q * j.R0 * j.W⁻¹ + (1 / 2) * j.E * j.P1 * j.Q0 * j.R * j.W⁻¹ - (1 / 2) * j.E * j.Q * j.R0 * j.W1 *
      j.W⁻¹ ^ 2 - (1 / 2) * j.E * j.Q0 * j.R * j.W1 * j.W⁻¹ ^ 2 + (1 / 2) * j.E * j.P0 * j.P1 * j.Q * j.R * j.W⁻¹ - (1 / 2)
      * j.E * j.P0 * j.Q * j.R * j.W1 * j.W⁻¹ ^ 2, (1 / 2) * j.R01 * j.E⁻¹ * j.W⁻¹ + (1 / 2) * j.E * j.R01 * j.Q ^ 2 *
      j.W⁻¹ - (1 / 2) * j.P0 * j.R1 * j.E⁻¹ * j.W⁻¹ - (1 / 2) * j.P01 * j.R * j.E⁻¹ * j.W⁻¹ - (1 / 2) * j.P1 * j.R0 * j.E⁻¹
      * j.W⁻¹ - (1 / 2) * j.R0 * j.W1 * j.E⁻¹ * j.W⁻¹ ^ 2 + j.E * j.Q * j.Q0 * j.R1 * j.W⁻¹ + j.E * j.Q * j.Q01 * j.R *
      j.W⁻¹ + j.E * j.Q * j.Q1 * j.R0 * j.W⁻¹ + j.E * j.Q0 * j.Q1 * j.R * j.W⁻¹ + (1 / 2) * j.E * j.P0 * j.R1 * j.Q ^ 2
      * j.W⁻¹ + (1 / 2) * j.E * j.P01 * j.R * j.Q ^ 2 * j.W⁻¹ + (1 / 2) * j.E * j.P1 * j.R0 * j.Q ^ 2 * j.W⁻¹ + (1 / 2) *
      j.P0 * j.P1 * j.R * j.E⁻¹ * j.W⁻¹ + (1 / 2) * j.P0 * j.R * j.W1 * j.E⁻¹ * j.W⁻¹ ^ 2 - (1 / 2) * j.E * j.R0 * j.W1 *
      j.Q ^ 2 * j.W⁻¹ ^ 2 + j.E * j.P0 * j.Q * j.Q1 * j.R * j.W⁻¹ + j.E * j.P1 * j.Q * j.Q0 * j.R * j.W⁻¹ + (1 / 2) *
      j.E * j.P0 * j.P1 * j.R * j.Q ^ 2 * j.W⁻¹ - j.E * j.Q * j.Q0 * j.R * j.W1 * j.W⁻¹ ^ 2 - (1 / 2) * j.E * j.P0 * j.R
      * j.W1 * j.Q ^ 2 * j.W⁻¹ ^ 2]
  | 1 => !![(1 / 2) * j.W11 * j.W⁻¹ - (1 / 2) * j.W⁻¹ ^ 2 * j.W1 ^ 2, (1 / 2) * j.W01 * j.W⁻¹ - (1 / 2) * j.W0 * j.W1 * j.W⁻¹
      ^ 2, 0, 0; (1 / 2) * j.W01 * j.W⁻¹ - (1 / 2) * j.W0 * j.W1 * j.W⁻¹ ^ 2, (1 / 2) * j.W11 * j.W⁻¹ - (1 / 2) * j.W⁻¹ ^ 2 *
      j.W1 ^ 2, 0, 0; 0, 0, -((1 / 2) * j.E * j.R11 * j.W⁻¹) + (1 / 2) * j.E * j.R1 * j.W1 * j.W⁻¹ ^ 2 - j.E * j.P1 * j.R1
      * j.W⁻¹ - (1 / 2) * j.E * j.P11 * j.R * j.W⁻¹ - (1 / 2) * j.E * j.R * j.P1 ^ 2 * j.W⁻¹ + (1 / 2) * j.E * j.P1 * j.R *
      j.W1 * j.W⁻¹ ^ 2, -(j.E * j.Q1 * j.R1 * j.W⁻¹) - (1 / 2) * j.E * j.Q * j.R11 * j.W⁻¹ - (1 / 2) * j.E * j.Q11 * j.R *
      j.W⁻¹ + (1 / 2) * j.E * j.Q * j.R1 * j.W1 * j.W⁻¹ ^ 2 + (1 / 2) * j.E * j.Q1 * j.R * j.W1 * j.W⁻¹ ^ 2 - j.E * j.P1 *
      j.Q * j.R1 * j.W⁻¹ - j.E * j.P1 * j.Q1 * j.R * j.W⁻¹ - (1 / 2) * j.E * j.P11 * j.Q * j.R * j.W⁻¹ - (1 / 2) * j.E *
      j.Q * j.R * j.P1 ^ 2 * j.W⁻¹ + (1 / 2) * j.E * j.P1 * j.Q * j.R * j.W1 * j.W⁻¹ ^ 2; 0, 0, -(j.E * j.Q1 * j.R1 *
      j.W⁻¹) - (1 / 2) * j.E * j.Q * j.R11 * j.W⁻¹ - (1 / 2) * j.E * j.Q11 * j.R * j.W⁻¹ + (1 / 2) * j.E * j.Q * j.R1 * j.W1
      * j.W⁻¹ ^ 2 + (1 / 2) * j.E * j.Q1 * j.R * j.W1 * j.W⁻¹ ^ 2 - j.E * j.P1 * j.Q * j.R1 * j.W⁻¹ - j.E * j.P1 * j.Q1
      * j.R * j.W⁻¹ - (1 / 2) * j.E * j.P11 * j.Q * j.R * j.W⁻¹ - (1 / 2) * j.E * j.Q * j.R * j.P1 ^ 2 * j.W⁻¹ + (1 / 2) *
      j.E * j.P1 * j.Q * j.R * j.W1 * j.W⁻¹ ^ 2, -((1 / 2) * j.R11 * j.E⁻¹ * j.W⁻¹) + j.P1 * j.R1 * j.E⁻¹ * j.W⁻¹ +
      (1 / 2) * j.P11 * j.R * j.E⁻¹ * j.W⁻¹ + (1 / 2) * j.R1 * j.W1 * j.E⁻¹ * j.W⁻¹ ^ 2 - j.E * j.R * j.Q1 ^ 2 * j.W⁻¹ -
      (1 / 2) * j.E * j.R11 * j.Q ^ 2 * j.W⁻¹ - (1 / 2) * j.R * j.E⁻¹ * j.P1 ^ 2 * j.W⁻¹ + (1 / 2) * j.E * j.R1 * j.W1 * j.Q
      ^ 2 * j.W⁻¹ ^ 2 - j.E * j.P1 * j.R1 * j.Q ^ 2 * j.W⁻¹ - j.E * j.Q * j.Q11 * j.R * j.W⁻¹ - 2 * j.E * j.Q * j.Q1 *
      j.R1 * j.W⁻¹ - (1 / 2) * j.E * j.P11 * j.R * j.Q ^ 2 * j.W⁻¹ - (1 / 2) * j.E * j.R * j.P1 ^ 2 * j.Q ^ 2 * j.W⁻¹ -
      (1 / 2) * j.P1 * j.R * j.W1 * j.E⁻¹ * j.W⁻¹ ^ 2 + j.E * j.Q * j.Q1 * j.R * j.W1 * j.W⁻¹ ^ 2 + (1 / 2) * j.E * j.P1 *
      j.R * j.W1 * j.Q ^ 2 * j.W⁻¹ ^ 2 - 2 * j.E * j.P1 * j.Q * j.Q1 * j.R * j.W⁻¹]
  | 2 => !![0, 0, (1 / 2) * j.P01 + (1 / 2) * j.R01 * j.R⁻¹ - (1 / 2) * j.Q * j.Q01 * j.E ^ 2 - (1 / 2) * j.Q0 * j.Q1 * j.E ^
      2 - (1 / 2) * j.R0 * j.R1 * j.R⁻¹ ^ 2 - j.P1 * j.Q * j.Q0 * j.E ^ 2, (1 / 2) * j.Q01 + j.P0 * j.Q1 + j.P01 * j.Q -
      (1 / 2) * j.Q01 * j.E ^ 2 * j.Q ^ 2 - j.P1 * j.Q0 * j.E ^ 2 * j.Q ^ 2 - j.Q * j.Q0 * j.Q1 * j.E ^ 2; 0, 0, (1 / 2) *
      j.P11 + (1 / 2) * j.R11 * j.R⁻¹ - (1 / 2) * j.E ^ 2 * j.Q1 ^ 2 - (1 / 2) * j.R⁻¹ ^ 2 * j.R1 ^ 2 - (1 / 2) * j.Q * j.Q11
      * j.E ^ 2 - j.P1 * j.Q * j.Q1 * j.E ^ 2, (1 / 2) * j.Q11 + j.P1 * j.Q1 + j.P11 * j.Q - j.Q * j.E ^ 2 * j.Q1 ^ 2 -
      (1 / 2) * j.Q11 * j.E ^ 2 * j.Q ^ 2 - j.P1 * j.Q1 * j.E ^ 2 * j.Q ^ 2; (1 / 2) * j.P01 + (1 / 2) * j.R01 * j.R⁻¹ -
      (1 / 2) * j.Q * j.Q01 * j.E ^ 2 - (1 / 2) * j.Q0 * j.Q1 * j.E ^ 2 - (1 / 2) * j.R0 * j.R1 * j.R⁻¹ ^ 2 - j.P1 * j.Q *
      j.Q0 * j.E ^ 2, (1 / 2) * j.P11 + (1 / 2) * j.R11 * j.R⁻¹ - (1 / 2) * j.E ^ 2 * j.Q1 ^ 2 - (1 / 2) * j.R⁻¹ ^ 2 * j.R1 ^
      2 - (1 / 2) * j.Q * j.Q11 * j.E ^ 2 - j.P1 * j.Q * j.Q1 * j.E ^ 2, 0, 0; (1 / 2) * j.Q01 + j.P0 * j.Q1 + j.P01 * j.Q
      - (1 / 2) * j.Q01 * j.E ^ 2 * j.Q ^ 2 - j.P1 * j.Q0 * j.E ^ 2 * j.Q ^ 2 - j.Q * j.Q0 * j.Q1 * j.E ^ 2, (1 / 2) *
      j.Q11 + j.P1 * j.Q1 + j.P11 * j.Q - j.Q * j.E ^ 2 * j.Q1 ^ 2 - (1 / 2) * j.Q11 * j.E ^ 2 * j.Q ^ 2 - j.P1 * j.Q1 *
      j.E ^ 2 * j.Q ^ 2, 0, 0]
  | 3 => !![0, 0, (1 / 2) * j.Q01 * j.E ^ 2 + j.P1 * j.Q0 * j.E ^ 2, -((1 / 2) * j.P01) + (1 / 2) * j.R01 * j.R⁻¹ + (1 / 2) *
      j.Q * j.Q01 * j.E ^ 2 + (1 / 2) * j.Q0 * j.Q1 * j.E ^ 2 - (1 / 2) * j.R0 * j.R1 * j.R⁻¹ ^ 2 + j.P1 * j.Q * j.Q0 *
      j.E ^ 2; 0, 0, (1 / 2) * j.Q11 * j.E ^ 2 + j.P1 * j.Q1 * j.E ^ 2, -((1 / 2) * j.P11) + (1 / 2) * j.R11 * j.R⁻¹ + (1 / 2)
      * j.E ^ 2 * j.Q1 ^ 2 - (1 / 2) * j.R⁻¹ ^ 2 * j.R1 ^ 2 + (1 / 2) * j.Q * j.Q11 * j.E ^ 2 + j.P1 * j.Q * j.Q1 * j.E ^
      2; (1 / 2) * j.Q01 * j.E ^ 2 + j.P1 * j.Q0 * j.E ^ 2, (1 / 2) * j.Q11 * j.E ^ 2 + j.P1 * j.Q1 * j.E ^ 2, 0, 0;
      -((1 / 2) * j.P01) + (1 / 2) * j.R01 * j.R⁻¹ + (1 / 2) * j.Q * j.Q01 * j.E ^ 2 + (1 / 2) * j.Q0 * j.Q1 * j.E ^ 2 - (1 / 2)
      * j.R0 * j.R1 * j.R⁻¹ ^ 2 + j.P1 * j.Q * j.Q0 * j.E ^ 2, -((1 / 2) * j.P11) + (1 / 2) * j.R11 * j.R⁻¹ + (1 / 2) * j.E
      ^ 2 * j.Q1 ^ 2 - (1 / 2) * j.R⁻¹ ^ 2 * j.R1 ^ 2 + (1 / 2) * j.Q * j.Q11 * j.E ^ 2 + j.P1 * j.Q * j.Q1 * j.E ^ 2, 0,
      0]

/-- **The Christoffel symbols of the metric with area `R`.** -/
theorem christoffel_area {R P Q W : Coord 2 → ℝ} {p : Coord 4} (hR : DifferentiableAt ℝ R (base p))
    (hP : DifferentiableAt ℝ P (base p)) (hQ : DifferentiableAt ℝ Q (base p)) (hW : DifferentiableAt ℝ W (base p))
    (hR0 : R (base p) ≠ 0) (hW0 : W (base p) ≠ 0) (k i j : Fin 4) :
    christoffel (areaMetric R P Q W) k i j p = gam (jt R P Q W p) k i j := by
  have hd : ∀ l i j, coordPartial l (fun q => areaMetric R P Q W q i j) p =
      (![gmU (jt R P Q W p) i j, gmX (jt R P Q W p) i j, 0, 0] : Fin 4 → ℝ) l :=
    fun l i j => (hasPD_area hR hP hQ hW i j).part l
  simp only [christoffel, hd, inverseMetric_area hR0 hW0]
  have hE := jt_E_ne R P Q W p
  have hR' : (jt R P Q W p).R ≠ 0 := hR0
  have hW' : (jt R P Q W p).W ≠ 0 := hW0
  generalize jt R P Q W p = t at *
  fin_cases k <;> fin_cases i <;> fin_cases j <;>
    simp [gam, gmInv, gmU, gmX, Fin.sum_univ_four] <;> field_simp <;> ring

theorem hasPD_gam {R P Q W : Coord 2 → ℝ} {p : Coord 4} (hR : ContDiffAt ℝ 2 R (base p)) (hP : ContDiffAt ℝ 2 P (base p))
    (hQ : ContDiffAt ℝ 2 Q (base p)) (hW : ContDiffAt ℝ 2 W (base p)) (hR0 : R (base p) ≠ 0) (hW0 : W (base p) ≠ 0)
    (k i j : Fin 4) :
    HasPD (fun q => gam (jt R P Q W q) k i j) (gamU (jt R P Q W p) k i j) (gamX (jt R P Q W p) k i j) p := by
  have two : (2 : WithTop ℕ∞) ≠ 0 := by norm_num
  have h1 := hasPD_E (R := R) (Q := Q) (W := W) (hP.differentiableAt two)
  have h2 := hasPD_Ei (R := R) (Q := Q) (W := W) (hP.differentiableAt two)
  have h3 : HasPD (fun q => (jt R P Q W q).R) (jt R P Q W p).R0 (jt R P Q W p).R1 p := hasPD_base (hR.differentiableAt two)
  have h4 : HasPD (fun q => (jt R P Q W q).W) (jt R P Q W p).W0 (jt R P Q W p).W1 p := hasPD_base (hW.differentiableAt two)
  have h5 : HasPD (fun q => (jt R P Q W q).Q) (jt R P Q W p).Q0 (jt R P Q W p).Q1 p := hasPD_base (hQ.differentiableAt two)
  have h6 := hasPD_inv h3 hR0
  have h7 := hasPD_inv h4 hW0
  have kP0 : HasPD (fun q => (jt R P Q W q).P0) (jt R P Q W p).P00 (jt R P Q W p).P01 p :=
    (hasPD_base (differentiableAt_coordPartial hP 0)).congr rfl (coordPartial_comm hP 1 0)
  have kP1 : HasPD (fun q => (jt R P Q W q).P1) (jt R P Q W p).P01 (jt R P Q W p).P11 p :=
    hasPD_base (differentiableAt_coordPartial hP 1)
  have kQ0 : HasPD (fun q => (jt R P Q W q).Q0) (jt R P Q W p).Q00 (jt R P Q W p).Q01 p :=
    (hasPD_base (differentiableAt_coordPartial hQ 0)).congr rfl (coordPartial_comm hQ 1 0)
  have kQ1 : HasPD (fun q => (jt R P Q W q).Q1) (jt R P Q W p).Q01 (jt R P Q W p).Q11 p :=
    hasPD_base (differentiableAt_coordPartial hQ 1)
  have kR0 : HasPD (fun q => (jt R P Q W q).R0) (jt R P Q W p).R00 (jt R P Q W p).R01 p :=
    (hasPD_base (differentiableAt_coordPartial hR 0)).congr rfl (coordPartial_comm hR 1 0)
  have kR1 : HasPD (fun q => (jt R P Q W q).R1) (jt R P Q W p).R01 (jt R P Q W p).R11 p :=
    hasPD_base (differentiableAt_coordPartial hR 1)
  have kW0 : HasPD (fun q => (jt R P Q W q).W0) (jt R P Q W p).W00 (jt R P Q W p).W01 p :=
    (hasPD_base (differentiableAt_coordPartial hW 0)).congr rfl (coordPartial_comm hW 1 0)
  have kW1 : HasPD (fun q => (jt R P Q W q).W1) (jt R P Q W p).W01 (jt R P Q W p).W11 p :=
    hasPD_base (differentiableAt_coordPartial hW 1)
  fin_cases k <;> fin_cases i <;> fin_cases j <;>
    simp only [gam, gamU, gamX, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;>
    first
    | exact HasPD.const 0
    | (apply HasPD.congr
       · hpd
       all_goals ring)

/-! ## 3. The Ricci tensor -/

/-- The left sides of the equations in the jet. -/
def wR (j : Jet) : ℝ := j.R00 - j.R11
@[inherit_doc wR]
def wP (j : Jet) : ℝ :=
  j.R0 * j.P0 + j.R * j.P00 - j.R1 * j.P1 - j.R * j.P11 - j.R * j.E ^ 2 * (j.Q0 ^ 2 - j.Q1 ^ 2)
@[inherit_doc wR]
def wQ (j : Jet) : ℝ :=
  j.R0 * j.Q0 + j.R * j.Q00 - j.R1 * j.Q1 - j.R * j.Q11 + 2 * j.R * (j.P0 * j.Q0 - j.P1 * j.Q1)
@[inherit_doc wR]
def cS (j : Jet) : ℝ :=
  j.R0 * j.W0 + j.R1 * j.W1 - j.W * (j.R00 + j.R11 - (j.R0 ^ 2 + j.R1 ^ 2) / (2 * j.R) +
    j.R / 2 * (j.P0 ^ 2 + j.P1 ^ 2 + j.E ^ 2 * (j.Q0 ^ 2 + j.Q1 ^ 2)))
@[inherit_doc wR]
def cX (j : Jet) : ℝ :=
  j.R0 * j.W1 + j.R1 * j.W0 - j.W * (2 * j.R01 - j.R0 * j.R1 / j.R + j.R * (j.P0 * j.P1 + j.E ^ 2 * (j.Q0 * j.Q1)))
@[inherit_doc wR]
def cW (j : Jet) : ℝ :=
  j.W * (j.W00 - j.W11) - (j.W0 ^ 2 - j.W1 ^ 2) - j.W ^ 2 * ((j.R0 ^ 2 - j.R1 ^ 2) / (2 * j.R ^ 2) -
    (j.P0 ^ 2 - j.P1 ^ 2 + j.E ^ 2 * (j.Q0 ^ 2 - j.Q1 ^ 2)) / 2)

/-- The Ricci tensor in the jet. -/
def ric (j : Jet) : Matrix (Fin 4) (Fin 4) ℝ :=
  !![cS j / (2 * j.R * j.W) - cW j / (2 * j.W ^ 2) - wR j / (2 * j.R), cX j / (2 * j.R * j.W), 0, 0;
    cX j / (2 * j.R * j.W), cS j / (2 * j.R * j.W) + cW j / (2 * j.W ^ 2) + wR j / (2 * j.R), 0, 0;
    0, 0, j.E * j.W⁻¹ / 2 * (wP j + wR j), j.E * j.W⁻¹ / 2 * (j.Q * (wP j + wR j) + wQ j);
    0, 0, j.E * j.W⁻¹ / 2 * (j.Q * (wP j + wR j) + wQ j),
      j.W⁻¹ / 2 * ((j.E * j.Q ^ 2 - j.E⁻¹) * wP j + (j.E * j.Q ^ 2 + j.E⁻¹) * wR j + 2 * j.E * j.Q * wQ j)]

set_option maxHeartbeats 4000000 in
/-- The polynomial identity behind `ricci_area`. -/
theorem ric_algebra {t : Jet} (hE : t.E ≠ 0) (hR : t.R ≠ 0) (hW : t.W ≠ 0) (k j : Fin 4) :
    (∑ l, ((![gamU t l j k, gamX t l j k, 0, 0] : Fin 4 → ℝ) l - (![gamU t l l k, gamX t l l k, 0, 0] : Fin 4 → ℝ) j +
      ∑ m, (gam t m j k * gam t l l m - gam t m l k * gam t l j m))) = ric t k j := by
  fin_cases k <;> fin_cases j <;>
    simp [gam, gamU, gamX, ric, wP, wQ, wR, cS, cX, cW, Fin.sum_univ_four] <;> field_simp <;> ring

/-- **The Ricci tensor of the metric with area `R`**, at a point where `R`, `P`, `Q`, `W` are C² and `R`, `W` are not `0`. -/
theorem ricci_area {R P Q W : Coord 2 → ℝ} {p : Coord 4} (hR : ContDiffAt ℝ 2 R (base p)) (hP : ContDiffAt ℝ 2 P (base p))
    (hQ : ContDiffAt ℝ 2 Q (base p)) (hW : ContDiffAt ℝ 2 W (base p)) (hR0 : R (base p) ≠ 0) (hW0 : W (base p) ≠ 0)
    (k j : Fin 4) : ricci (areaMetric R P Q W) k j p = ric (jt R P Q W p) k j := by
  have hb := continuous_base.continuousAt (x := p)
  have hG : ∀ l i j, christoffel (areaMetric R P Q W) l i j =ᶠ[𝓝 p] fun q => gam (jt R P Q W q) l i j := by
    intro l i j
    filter_upwards [hb.eventually (eventually_differentiableAt hR), hb.eventually (eventually_differentiableAt hP),
      hb.eventually (eventually_differentiableAt hQ), hb.eventually (eventually_differentiableAt hW),
      hb.eventually (hR.continuousAt.eventually_ne hR0), hb.eventually (hW.continuousAt.eventually_ne hW0)]
      with q h1 h2 h3 h4 h5 h6
    exact christoffel_area h1 h2 h3 h4 h5 h6 l i j
  rw [ricci_of_eventuallyEq (G := fun l i j q => gam (jt R P Q W q) l i j) hG]
  simp only [(hasPD_gam hR hP hQ hW hR0 hW0 _ _ _).part]
  exact ric_algebra (jt_E_ne _ _ _ _ _) hR0 hW0 k j

/-! ## 4. The vacuum equations -/

/-- The point of space-time over `r` with `σ = δ = 0`. -/
def lift (r : Coord 2) : Coord 4 := ![r 0, r 1, 0, 0]

theorem base_lift (r : Coord 2) : base (lift r) = r := by ext i; fin_cases i <;> rfl

theorem jt_lift (R P Q W : Coord 2 → ℝ) (p : Coord 4) : jt R P Q W (lift (base p)) = jt R P Q W p := by
  simp only [jt, base_lift]

section Vacuum

variable {R P Q W : Coord 2 → ℝ} {V : Set (Coord 2)}

/-- The first field equation in the jet. -/
theorem wP_jt (W : Coord 2 → ℝ) {p : Coord 4} (hR : DifferentiableAt ℝ R (base p)) (hP : ContDiffAt ℝ 2 P (base p)) :
    coordPartial 0 (fun q => R q * coordPartial 0 P q) (base p) - coordPartial 1 (fun q => R q * coordPartial 1 P q) (base p) -
      R (base p) * Real.exp (2 * P (base p)) * (coordPartial 0 Q (base p) ^ 2 - coordPartial 1 Q (base p) ^ 2) =
      wP (jt R P Q W p) := by
  rw [coordPartial_mul hR (differentiableAt_coordPartial hP 0), coordPartial_mul hR (differentiableAt_coordPartial hP 1)]
  simp only [wP, jt, exp_two]
  ring

/-- The second field equation in the jet. -/
theorem wQ_jt (W : Coord 2 → ℝ) {p : Coord 4} (hR : DifferentiableAt ℝ R (base p)) (hP : DifferentiableAt ℝ P (base p))
    (hQ : ContDiffAt ℝ 2 Q (base p)) :
    coordPartial 0 (fun q => R q * Real.exp (2 * P q) * coordPartial 0 Q q) (base p) -
      coordPartial 1 (fun q => R q * Real.exp (2 * P q) * coordPartial 1 Q q) (base p) =
      (jt R P Q W p).E ^ 2 * wQ (jt R P Q W p) := by
  have dE : DifferentiableAt ℝ (fun q => Real.exp (2 * P q)) (base p) := (hP.const_mul 2).exp
  rw [coordPartial_mul (hR.fun_mul dE) (differentiableAt_coordPartial hQ 0),
    coordPartial_mul (hR.fun_mul dE) (differentiableAt_coordPartial hQ 1), coordPartial_mul hR dE, coordPartial_mul hR dE,
    coordPartial_exp (hP.const_mul 2), coordPartial_exp (hP.const_mul 2), coordPartial_const_mul, coordPartial_const_mul]
  simp only [wQ, jt, exp_two]
  ring

/-- The two field equations at a point, in the jet. -/
theorem areaField_iff (W : Coord 2 → ℝ) (hR : ∀ r ∈ V, DifferentiableAt ℝ R r) (hP : ∀ r ∈ V, ContDiffAt ℝ 2 P r)
    (hQ : ∀ r ∈ V, ContDiffAt ℝ 2 Q r) :
    AreaFieldEquations R P Q V ↔ ∀ r ∈ V, wP (jt R P Q W (lift r)) = 0 ∧ wQ (jt R P Q W (lift r)) = 0 := by
  refine forall₂_congr fun r hr => ?_
  have e1 := wP_jt (R := R) (P := P) (Q := Q) W (p := lift r) (by rw [base_lift]; exact hR r hr)
    (by rw [base_lift]; exact hP r hr)
  have e2 := wQ_jt (R := R) (P := P) (Q := Q) W (p := lift r) (by rw [base_lift]; exact hR r hr)
    (by rw [base_lift]; exact (hP r hr).differentiableAt (by norm_num)) (by rw [base_lift]; exact hQ r hr)
  rw [base_lift] at e1 e2
  rw [← sub_eq_zero, e1, e2]
  have hE := pow_ne_zero 2 (jt_E_ne R P Q W (lift r))
  exact and_congr Iff.rfl (by rw [mul_eq_zero]; exact or_iff_right hE)

theorem areaWave_iff (P Q W : Coord 2 → ℝ) : AreaWave R V ↔ ∀ r ∈ V, wR (jt R P Q W (lift r)) = 0 := by
  refine forall₂_congr fun r _ => ?_
  simp only [wR, jt, base_lift, sub_eq_zero]

theorem conformal_iff : ConformalEquations R P Q W V ↔
    ∀ r ∈ V, cS (jt R P Q W (lift r)) = 0 ∧ cX (jt R P Q W (lift r)) = 0 := by
  refine forall₂_congr fun r _ => ?_
  simp only [cS, cX, jt, base_lift, sub_eq_zero, exp_two]

theorem conformalWave_jt (R P Q W : Coord 2 → ℝ) (r : Coord 2) :
    conformalWave R P Q W r = cW (jt R P Q W (lift r)) := by
  simp only [conformalWave, cW, jt, base_lift, exp_two]

/-- **The vacuum equations for a general area function.** On an open set `V` where `R`, `P`, `Q`, `W` are C² and `R`, `W` have
no zero, the metric `W(−du² + dθ²) + R(e^P (dσ + Q dδ)² + e^(−P) dδ²)` over `V` solves Einstein's vacuum equations exactly when
the two field equations hold, the area solves the wave equation, and `W` solves its two first-order equations and its
second-order equation. -/
theorem area_isVacuum_iff_all (hR : ∀ r ∈ V, ContDiffAt ℝ 2 R r) (hP : ∀ r ∈ V, ContDiffAt ℝ 2 P r)
    (hQ : ∀ r ∈ V, ContDiffAt ℝ 2 Q r) (hW : ∀ r ∈ V, ContDiffAt ℝ 2 W r) (hR0 : ∀ r ∈ V, R r ≠ 0) (hW0 : ∀ r ∈ V, W r ≠ 0) :
    IsVacuum (areaMetric R P Q W) (base ⁻¹' V) ↔
      AreaFieldEquations R P Q V ∧ AreaWave R V ∧ ConformalEquations R P Q W V ∧ ConformalWave R P Q W V := by
  have key : ∀ r ∈ V, ∀ p : Coord 4, base p = r → ∀ k j, ricci (areaMetric R P Q W) k j p = ric (jt R P Q W (lift r)) k j := by
    rintro r hr p rfl k j
    rw [jt_lift]
    exact ricci_area (hR _ hr) (hP _ hr) (hQ _ hr) (hW _ hr) (hR0 _ hr) (hW0 _ hr) k j
  have hvac : IsVacuum (areaMetric R P Q W) (base ⁻¹' V) ↔ ∀ r ∈ V, ∀ k j, ric (jt R P Q W (lift r)) k j = 0 := by
    constructor
    · intro h r hr k j
      rw [← key r hr (lift r) (base_lift r)]
      exact h _ (by show base (lift r) ∈ V; rw [base_lift]; exact hr) k j
    · intro h p hp k j
      rw [key (base p) hp p rfl]
      exact h _ hp k j
  rw [hvac, areaField_iff W (fun r hr => (hR r hr).differentiableAt (by norm_num)) hP hQ, areaWave_iff P Q W, conformal_iff]
  simp only [ConformalWave, conformalWave_jt]
  rw [← forall₂_and, ← forall₂_and, ← forall₂_and]
  refine forall₂_congr fun r hr => ?_
  have hE := jt_E_ne R P Q W (lift r)
  have hR' : (jt R P Q W (lift r)).R ≠ 0 := by simpa only [jt, base_lift] using hR0 r hr
  have hW' : (jt R P Q W (lift r)).W ≠ 0 := by simpa only [jt, base_lift] using hW0 r hr
  generalize jt R P Q W (lift r) = t at *
  constructor
  · intro h
    have h00 : cS t / (2 * t.R * t.W) - cW t / (2 * t.W ^ 2) - wR t / (2 * t.R) = 0 := h 0 0
    have h01 : cX t / (2 * t.R * t.W) = 0 := h 0 1
    have h11 : cS t / (2 * t.R * t.W) + cW t / (2 * t.W ^ 2) + wR t / (2 * t.R) = 0 := h 1 1
    have h22 : t.E * t.W⁻¹ / 2 * (wP t + wR t) = 0 := h 2 2
    have h23 : t.E * t.W⁻¹ / 2 * (t.Q * (wP t + wR t) + wQ t) = 0 := h 2 3
    have h33 : t.W⁻¹ / 2 * ((t.E * t.Q ^ 2 - t.E⁻¹) * wP t + (t.E * t.Q ^ 2 + t.E⁻¹) * wR t + 2 * t.E * t.Q * wQ t) = 0 :=
      h 3 3
    have c1 : t.E * t.W⁻¹ / 2 ≠ 0 := by positivity
    have c2 : t.W⁻¹ / 2 ≠ 0 := by positivity
    have a1 := (mul_eq_zero.1 h22).resolve_left c1
    have a2 := (mul_eq_zero.1 h23).resolve_left c1
    have a3 := (mul_eq_zero.1 h33).resolve_left c2
    have b2 : wQ t = 0 := by linear_combination a2 - t.Q * a1
    have b3 : t.E⁻¹ * (2 * wR t) = 0 := by linear_combination a3 - (t.E * t.Q ^ 2 - t.E⁻¹) * a1 - 2 * t.E * t.Q * b2
    have b4 : wR t = 0 := by
      have := (mul_eq_zero.1 b3).resolve_left (inv_ne_zero hE)
      linarith
    have b1 : wP t = 0 := by linear_combination a1 - b4
    have b5 : cS t = 0 := by
      have : cS t / (2 * t.R * t.W) = 0 := by linear_combination (h00 + h11) / 2
      exact (div_eq_zero_iff.1 this).resolve_right (by positivity)
    have b6 : cW t = 0 := by
      have : cW t / (2 * t.W ^ 2) = 0 := by rw [b5, b4] at h11; simpa using h11
      exact (div_eq_zero_iff.1 this).resolve_right (by positivity)
    exact ⟨⟨b1, b2⟩, b4, ⟨b5, (div_eq_zero_iff.1 h01).resolve_right (by positivity)⟩, b6⟩
  · rintro ⟨⟨b1, b2⟩, b4, ⟨b5, b7⟩, b6⟩ k j
    fin_cases k <;> fin_cases j <;> simp [ric, b1, b2, b4, b5, b6, b7]

end Vacuum

/-! ## 5. The second-order equation follows where the area has a gradient -/

/-- `R_uu + R_θθ` and `2 R_uθ` as the two first-order equations for `W` give them, and their derivatives. -/
def fs (j : Jet) : ℝ :=
  (j.R0 * j.W0 + j.R1 * j.W1) * j.W⁻¹ + (j.R0 ^ 2 + j.R1 ^ 2) * (1 / 2) * j.R⁻¹ -
    j.R * (1 / 2) * (j.P0 ^ 2 + j.P1 ^ 2 + j.E ^ 2 * (j.Q0 ^ 2 + j.Q1 ^ 2))
@[inherit_doc fs]
def fx (j : Jet) : ℝ :=
  (j.R0 * j.W1 + j.R1 * j.W0) * j.W⁻¹ + j.R0 * j.R1 * j.R⁻¹ - j.R * (j.P0 * j.P1 + j.E ^ 2 * (j.Q0 * j.Q1))
@[inherit_doc fs]
def fsU (j : Jet) : ℝ :=
  -((1 / 2) * j.R0 * j.P0 ^ 2) - (1 / 2) * j.R0 * j.P1 ^ 2 - (1 / 2) * j.R⁻¹ ^ 2 * j.R0 ^ 3 + j.R0 * j.R00 *
    j.R⁻¹ + j.R0 * j.W00 * j.W⁻¹ + j.R00 * j.W0 * j.W⁻¹ + j.R01 * j.R1 * j.R⁻¹ + j.R01 * j.W1 * j.W⁻¹ + j.R1 *
    j.W01 * j.W⁻¹ - j.P0 * j.P00 * j.R - j.P01 * j.P1 * j.R - j.R0 * j.W⁻¹ ^ 2 * j.W0 ^ 2 - (1 / 2) * j.R0 * j.E
    ^ 2 * j.Q0 ^ 2 - (1 / 2) * j.R0 * j.E ^ 2 * j.Q1 ^ 2 - (1 / 2) * j.R0 * j.R⁻¹ ^ 2 * j.R1 ^ 2 - j.P0 * j.R *
    j.E ^ 2 * j.Q0 ^ 2 - j.P0 * j.R * j.E ^ 2 * j.Q1 ^ 2 - j.Q0 * j.Q00 * j.R * j.E ^ 2 - j.Q01 * j.Q1 * j.R *
    j.E ^ 2 - j.R1 * j.W0 * j.W1 * j.W⁻¹ ^ 2
@[inherit_doc fs]
def fsX (j : Jet) : ℝ :=
  -((1 / 2) * j.R1 * j.P0 ^ 2) - (1 / 2) * j.R1 * j.P1 ^ 2 - (1 / 2) * j.R⁻¹ ^ 2 * j.R1 ^ 3 + j.R0 * j.R01 *
    j.R⁻¹ + j.R0 * j.W01 * j.W⁻¹ + j.R01 * j.W0 * j.W⁻¹ + j.R1 * j.R11 * j.R⁻¹ + j.R1 * j.W11 * j.W⁻¹ + j.R11 *
    j.W1 * j.W⁻¹ - j.P0 * j.P01 * j.R - j.P1 * j.P11 * j.R - j.R1 * j.W⁻¹ ^ 2 * j.W1 ^ 2 - (1 / 2) * j.R1 * j.E
    ^ 2 * j.Q0 ^ 2 - (1 / 2) * j.R1 * j.E ^ 2 * j.Q1 ^ 2 - (1 / 2) * j.R1 * j.R⁻¹ ^ 2 * j.R0 ^ 2 - j.P1 * j.R *
    j.E ^ 2 * j.Q0 ^ 2 - j.P1 * j.R * j.E ^ 2 * j.Q1 ^ 2 - j.Q0 * j.Q01 * j.R * j.E ^ 2 - j.Q1 * j.Q11 * j.R *
    j.E ^ 2 - j.R0 * j.W0 * j.W1 * j.W⁻¹ ^ 2
@[inherit_doc fs]
def fxU (j : Jet) : ℝ :=
  j.R0 * j.R01 * j.R⁻¹ + j.R0 * j.W01 * j.W⁻¹ + j.R00 * j.R1 * j.R⁻¹ + j.R00 * j.W1 * j.W⁻¹ + j.R01 * j.W0 *
    j.W⁻¹ + j.R1 * j.W00 * j.W⁻¹ - j.P0 * j.P01 * j.R - j.P0 * j.P1 * j.R0 - j.P00 * j.P1 * j.R - j.R1 * j.R⁻¹ ^
    2 * j.R0 ^ 2 - j.R1 * j.W⁻¹ ^ 2 * j.W0 ^ 2 - j.Q0 * j.Q01 * j.R * j.E ^ 2 - j.Q0 * j.Q1 * j.R0 * j.E ^ 2 -
    j.Q00 * j.Q1 * j.R * j.E ^ 2 - j.R0 * j.W0 * j.W1 * j.W⁻¹ ^ 2 - 2 * j.P0 * j.Q0 * j.Q1 * j.R * j.E ^ 2
@[inherit_doc fs]
def fxX (j : Jet) : ℝ :=
  j.R0 * j.R11 * j.R⁻¹ + j.R0 * j.W11 * j.W⁻¹ + j.R01 * j.R1 * j.R⁻¹ + j.R01 * j.W1 * j.W⁻¹ + j.R1 * j.W01 *
    j.W⁻¹ + j.R11 * j.W0 * j.W⁻¹ - j.P0 * j.P1 * j.R1 - j.P0 * j.P11 * j.R - j.P01 * j.P1 * j.R - j.R0 * j.R⁻¹ ^
    2 * j.R1 ^ 2 - j.R0 * j.W⁻¹ ^ 2 * j.W1 ^ 2 - j.Q0 * j.Q1 * j.R1 * j.E ^ 2 - j.Q0 * j.Q11 * j.R * j.E ^ 2 -
    j.Q01 * j.Q1 * j.R * j.E ^ 2 - j.R1 * j.W0 * j.W1 * j.W⁻¹ ^ 2 - 2 * j.P1 * j.Q0 * j.Q1 * j.R * j.E ^ 2

/-- The compatibility of the two first-order equations, first half. -/
theorem compat_zero {t : Jet} (hR : t.R ≠ 0) (hW : t.W ≠ 0) :
    fsU t - fxX t = t.R0 * (cW t / t.W ^ 2) - t.P0 * wP t - t.E ^ 2 * t.Q0 * wQ t + (t.W0 / t.W + t.R0 / t.R) * wR t := by
  simp only [fsU, fxX, cW, wP, wQ, wR]
  field_simp
  ring

/-- The compatibility of the two first-order equations, second half. -/
theorem compat_one {t : Jet} (hR : t.R ≠ 0) (hW : t.W ≠ 0) :
    fxU t - fsX t = t.R1 * (cW t / t.W ^ 2) - t.P1 * wP t - t.E ^ 2 * t.Q1 * wQ t + (t.W1 / t.W + t.R1 / t.R) * wR t := by
  simp only [fxU, fsX, cW, wP, wQ, wR]
  field_simp
  ring

/-- A function of the plane, differentiable near `r`, whose two partial derivatives are C¹ at `r`, is C² at `r`. -/
theorem contDiffAt_two_of_partials {f : Coord 2 → ℝ} {r : Coord 2} (hf : ∀ᶠ q in 𝓝 r, DifferentiableAt ℝ f q)
    (h0 : ContDiffAt ℝ 1 (coordPartial 0 f) r) (h1 : ContDiffAt ℝ 1 (coordPartial 1 f) r) : ContDiffAt ℝ 2 f r := by
  let e : Fin 2 → (Coord 2 →L[ℝ] ℝ) := fun i => ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) i
  have hd : fderiv ℝ f = fun q => coordPartial 0 f q • e 0 + coordPartial 1 f q • e 1 := by
    funext q
    ext v
    have hv : v = v 0 • (Pi.single 0 1 : Coord 2) + v 1 • (Pi.single 1 1 : Coord 2) := by
      ext i; fin_cases i <;> simp
    conv_lhs => rw [hv]
    simp [coordPartial, e, mul_comm]
  have hc : ContDiffAt ℝ 1 (fderiv ℝ f) r := by
    rw [hd]
    exact (h0.smul contDiffAt_const).add (h1.smul contDiffAt_const)
  have h2 : ContDiffAt ℝ ((1 : ℕ) + 1) f r :=
    contDiffAt_succ_iff_hasFDerivAt.2 ⟨fderiv ℝ f, ⟨_, hf, fun q hq => DifferentiableAt.hasFDerivAt hq⟩, by exact_mod_cast hc⟩
  have e2 : ((1 : ℕ) + 1 : WithTop ℕ∞) = 2 := by norm_num
  rwa [e2] at h2

section Evolution

variable {R P Q W : Coord 2 → ℝ} {V : Set (Coord 2)}

theorem hasPD_fs_fx {p : Coord 4} (hR : ContDiffAt ℝ 2 R (base p)) (hP : ContDiffAt ℝ 2 P (base p))
    (hQ : ContDiffAt ℝ 2 Q (base p)) (hW : ContDiffAt ℝ 2 W (base p)) (hR0 : R (base p) ≠ 0) (hW0 : W (base p) ≠ 0) :
    HasPD (fun q => fs (jt R P Q W q)) (fsU (jt R P Q W p)) (fsX (jt R P Q W p)) p ∧
      HasPD (fun q => fx (jt R P Q W q)) (fxU (jt R P Q W p)) (fxX (jt R P Q W p)) p := by
  have two : (2 : WithTop ℕ∞) ≠ 0 := by norm_num
  have h1 := hasPD_E (R := R) (Q := Q) (W := W) (hP.differentiableAt two)
  have h3 : HasPD (fun q => (jt R P Q W q).R) (jt R P Q W p).R0 (jt R P Q W p).R1 p := hasPD_base (hR.differentiableAt two)
  have h4 : HasPD (fun q => (jt R P Q W q).W) (jt R P Q W p).W0 (jt R P Q W p).W1 p := hasPD_base (hW.differentiableAt two)
  have h6 := hasPD_inv h3 hR0
  have h7 := hasPD_inv h4 hW0
  have kP0 : HasPD (fun q => (jt R P Q W q).P0) (jt R P Q W p).P00 (jt R P Q W p).P01 p :=
    (hasPD_base (differentiableAt_coordPartial hP 0)).congr rfl (coordPartial_comm hP 1 0)
  have kP1 : HasPD (fun q => (jt R P Q W q).P1) (jt R P Q W p).P01 (jt R P Q W p).P11 p :=
    hasPD_base (differentiableAt_coordPartial hP 1)
  have kQ0 : HasPD (fun q => (jt R P Q W q).Q0) (jt R P Q W p).Q00 (jt R P Q W p).Q01 p :=
    (hasPD_base (differentiableAt_coordPartial hQ 0)).congr rfl (coordPartial_comm hQ 1 0)
  have kQ1 : HasPD (fun q => (jt R P Q W q).Q1) (jt R P Q W p).Q01 (jt R P Q W p).Q11 p :=
    hasPD_base (differentiableAt_coordPartial hQ 1)
  have kR0 : HasPD (fun q => (jt R P Q W q).R0) (jt R P Q W p).R00 (jt R P Q W p).R01 p :=
    (hasPD_base (differentiableAt_coordPartial hR 0)).congr rfl (coordPartial_comm hR 1 0)
  have kR1 : HasPD (fun q => (jt R P Q W q).R1) (jt R P Q W p).R01 (jt R P Q W p).R11 p :=
    hasPD_base (differentiableAt_coordPartial hR 1)
  have kW0 : HasPD (fun q => (jt R P Q W q).W0) (jt R P Q W p).W00 (jt R P Q W p).W01 p :=
    (hasPD_base (differentiableAt_coordPartial hW 0)).congr rfl (coordPartial_comm hW 1 0)
  have kW1 : HasPD (fun q => (jt R P Q W q).W1) (jt R P Q W p).W01 (jt R P Q W p).W11 p :=
    hasPD_base (differentiableAt_coordPartial hW 1)
  constructor
  · unfold fs
    apply HasPD.congr
    · hpd
    all_goals (simp only [fsU, fsX]; ring)
  · unfold fx
    apply HasPD.congr
    · hpd
    all_goals (simp only [fxU, fxX]; ring)

theorem contDiffAt_fs_fx {r : Coord 2} (hR : ContDiffAt ℝ 2 R r) (hP : ContDiffAt ℝ 2 P r) (hQ : ContDiffAt ℝ 2 Q r)
    (hW : ContDiffAt ℝ 2 W r) (hR0 : R r ≠ 0) (hW0 : W r ≠ 0) :
    ContDiffAt ℝ 1 (fun x => fs (jt R P Q W (lift x))) r ∧ ContDiffAt ℝ 1 (fun x => fx (jt R P Q W (lift x))) r := by
  have h12 : (1 : WithTop ℕ∞) + 1 ≤ 2 := by norm_num
  have o12 : (1 : WithTop ℕ∞) ≤ 2 := by norm_num
  have r0 := contDiffAt_coordPartial hR h12 0
  have r1 := contDiffAt_coordPartial hR h12 1
  have p0 := contDiffAt_coordPartial hP h12 0
  have p1 := contDiffAt_coordPartial hP h12 1
  have q0 := contDiffAt_coordPartial hQ h12 0
  have q1 := contDiffAt_coordPartial hQ h12 1
  have w0 := contDiffAt_coordPartial hW h12 0
  have w1 := contDiffAt_coordPartial hW h12 1
  have ri := (hR.of_le o12).inv hR0
  have wi := (hW.of_le o12).inv hW0
  have hr := hR.of_le o12
  have e := ((hP.of_le o12).exp).pow 2
  simp only [fs, fx, jt, base_lift]
  exact ⟨((((r0.mul w0).add (r1.mul w1)).mul wi).add ((((r0.pow 2).add (r1.pow 2)).mul contDiffAt_const).mul ri)).sub
      ((hr.mul contDiffAt_const).mul (((p0.pow 2).add (p1.pow 2)).add (e.mul ((q0.pow 2).add (q1.pow 2))))),
    ((((r0.mul w1).add (r1.mul w0)).mul wi).add ((r0.mul r1).mul ri)).sub
      (hr.mul ((p0.mul p1).add (e.mul (q0.mul q1))))⟩

/-- **The second-order equation for `W` follows from the others at every point where the area has a gradient.** -/
theorem conformalWave_of_gradient (hV : IsOpen V) (hR : ∀ r ∈ V, ContDiffAt ℝ 2 R r) (hP : ∀ r ∈ V, ContDiffAt ℝ 2 P r)
    (hQ : ∀ r ∈ V, ContDiffAt ℝ 2 Q r) (hW : ∀ r ∈ V, ContDiffAt ℝ 2 W r) (hR0 : ∀ r ∈ V, R r ≠ 0) (hW0 : ∀ r ∈ V, W r ≠ 0)
    (hF : AreaFieldEquations R P Q V) (hA : AreaWave R V) (hC : ConformalEquations R P Q W V) {r : Coord 2} (hr : r ∈ V)
    (hg : coordPartial 0 R r ≠ 0 ∨ coordPartial 1 R r ≠ 0) : conformalWave R P Q W r = 0 := by
  have hF' := (areaField_iff W (fun r hr => (hR r hr).differentiableAt (by norm_num)) hP hQ).1 hF r hr
  have hA' := (areaWave_iff P Q W).1 hA r hr
  have hC' := conformal_iff.1 hC
  -- the second derivatives of `R` through the first-order equations
  have hS : ∀ q ∈ V, coordPartial 0 (coordPartial 0 R) q = (1 / 2 : ℝ) * fs (jt R P Q W (lift q)) := by
    intro q hq
    have h1 := (hC' q hq).1
    have h2 := hA q hq
    have h3 := hW0 q hq
    have h4 := hR0 q hq
    simp only [cS, fs, jt, base_lift] at h1 ⊢
    rw [← h2] at h1
    generalize coordPartial 0 (coordPartial 0 R) q = z at *
    field_simp at h1 ⊢
    linear_combination (-1 : ℝ) * h1
  have hX : ∀ q ∈ V, coordPartial 0 (coordPartial 1 R) q = (1 / 2 : ℝ) * fx (jt R P Q W (lift q)) := by
    intro q hq
    have h1 := (hC' q hq).2
    have h3 := hW0 q hq
    have h4 := hR0 q hq
    simp only [cX, fx, jt, base_lift] at h1 ⊢
    generalize coordPartial 0 (coordPartial 1 R) q = z at *
    field_simp at h1 ⊢
    linear_combination (-1 : ℝ) * h1
  have hX' : ∀ q ∈ V, coordPartial 1 (coordPartial 0 R) q = (1 / 2 : ℝ) * fx (jt R P Q W (lift q)) := fun q hq => by
    rw [coordPartial_comm (hR q hq) 1 0]; exact hX q hq
  have hS' : ∀ q ∈ V, coordPartial 1 (coordPartial 1 R) q = (1 / 2 : ℝ) * fs (jt R P Q W (lift q)) := fun q hq => by
    rw [← hA q hq]; exact hS q hq
  obtain ⟨cs, cx⟩ := contDiffAt_fs_fx (hR r hr) (hP r hr) (hQ r hr) (hW r hr) (hR0 r hr) (hW0 r hr)
  have cs' := (contDiffAt_const (c := (1 / 2 : ℝ))).mul cs
  have cx' := (contDiffAt_const (c := (1 / 2 : ℝ))).mul cx
  have nV := hV.mem_nhds hr
  have ev : ∀ {f g : Coord 2 → ℝ}, (∀ q ∈ V, f q = g q) → f =ᶠ[𝓝 r] g := fun h => eventually_of_mem nV h
  have dR : ∀ i, ∀ᶠ q in 𝓝 r, DifferentiableAt ℝ (coordPartial i R) q := fun i =>
    eventually_of_mem nV fun q hq => differentiableAt_coordPartial (hR q hq) i
  have C0 : ContDiffAt ℝ 2 (coordPartial 0 R) r := contDiffAt_two_of_partials (dR 0)
    (cs'.congr_of_eventuallyEq (ev hS)) (cx'.congr_of_eventuallyEq (ev hX'))
  have C1 : ContDiffAt ℝ 2 (coordPartial 1 R) r := contDiffAt_two_of_partials (dR 1)
    (cx'.congr_of_eventuallyEq (ev hX)) (cs'.congr_of_eventuallyEq (ev hS'))
  have m0 := coordPartial_comm C0 0 1
  have m1 := coordPartial_comm C1 0 1
  rw [coordPartial_congr (ev hX') 0, coordPartial_congr (ev hS) 1, coordPartial_const_mul, coordPartial_const_mul] at m0
  rw [coordPartial_congr (ev hS') 0, coordPartial_congr (ev hX) 1, coordPartial_const_mul, coordPartial_const_mul] at m1
  -- their values in the jet
  have bl := base_lift r
  obtain ⟨Hs, Hx⟩ := hasPD_fs_fx (R := R) (P := P) (Q := Q) (W := W) (p := lift r) (by rw [bl]; exact hR r hr)
    (by rw [bl]; exact hP r hr) (by rw [bl]; exact hQ r hr) (by rw [bl]; exact hW r hr) (by rw [bl]; exact hR0 r hr)
    (by rw [bl]; exact hW0 r hr)
  have Bs := hasPD_base (F := fun x => fs (jt R P Q W (lift x))) (p := lift r)
    (by rw [bl]; exact cs.differentiableAt (by norm_num))
  have Bx := hasPD_base (F := fun x => fx (jt R P Q W (lift x))) (p := lift r)
    (by rw [bl]; exact cx.differentiableAt (by norm_num))
  simp only [jt_lift, bl] at Bs Bx
  have s0 := (Bs.part 0).symm.trans (Hs.part 0)
  have s1 := (Bs.part 1).symm.trans (Hs.part 1)
  have x0 := (Bx.part 0).symm.trans (Hx.part 0)
  have x1 := (Bx.part 1).symm.trans (Hx.part 1)
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at s0 s1 x0 x1
  rw [x0, s1] at m0
  rw [s0, x1] at m1
  have hR' : (jt R P Q W (lift r)).R ≠ 0 := by simpa only [jt, bl] using hR0 r hr
  have hW' : (jt R P Q W (lift r)).W ≠ 0 := by simpa only [jt, bl] using hW0 r hr
  have k0 := compat_zero hR' hW'
  have k1 := compat_one hR' hW'
  rw [hF'.1, hF'.2, hA'] at k0 k1
  have g0 : (jt R P Q W (lift r)).R0 = coordPartial 0 R r := by simp only [jt, bl]
  have g1 : (jt R P Q W (lift r)).R1 = coordPartial 1 R r := by simp only [jt, bl]
  rw [g0] at k0
  rw [g1] at k1
  have z0 : coordPartial 0 R r * (cW (jt R P Q W (lift r)) / (jt R P Q W (lift r)).W ^ 2) = 0 := by
    linear_combination 2 * m1 - k0
  have z1 : coordPartial 1 R r * (cW (jt R P Q W (lift r)) / (jt R P Q W (lift r)).W ^ 2) = 0 := by
    linear_combination 2 * m0 - k1
  rw [conformalWave_jt]
  have hz : cW (jt R P Q W (lift r)) / (jt R P Q W (lift r)).W ^ 2 = 0 := by
    rcases hg with h | h
    · exact (mul_eq_zero.1 z0).resolve_left h
    · exact (mul_eq_zero.1 z1).resolve_left h
  exact (div_eq_zero_iff.1 hz).resolve_right (pow_ne_zero 2 hW')

theorem continuousAt_conformalWave {r : Coord 2} (hR : ContDiffAt ℝ 2 R r) (hP : ContDiffAt ℝ 2 P r)
    (hQ : ContDiffAt ℝ 2 Q r) (hW : ContDiffAt ℝ 2 W r) (hR0 : R r ≠ 0) : ContinuousAt (conformalWave R P Q W) r := by
  have h12 : (1 : WithTop ℕ∞) + 1 ≤ 2 := by norm_num
  have h01 : (0 : WithTop ℕ∞) + 1 ≤ 1 := by norm_num
  have d : ∀ {f : Coord 2 → ℝ}, ContDiffAt ℝ 2 f r → ∀ i, ContinuousAt (coordPartial i f) r := fun h i =>
    (contDiffAt_coordPartial h h12 i).continuousAt
  have dd : ∀ i, ContinuousAt (coordPartial i (coordPartial i W)) r := fun i =>
    (contDiffAt_coordPartial (contDiffAt_coordPartial hW h12 i) h01 i).continuousAt
  have hE : ContinuousAt (fun q => Real.exp (2 * P q)) r :=
    Real.continuous_exp.continuousAt.comp (continuousAt_const.mul hP.continuousAt)
  unfold conformalWave
  exact ((hW.continuousAt.mul ((dd 0).sub (dd 1))).sub (((d hW 0).pow 2).sub ((d hW 1).pow 2))).sub
    ((hW.continuousAt.pow 2).mul (((((d hR 0).pow 2).sub ((d hR 1).pow 2)).div (continuousAt_const.mul (hR.continuousAt.pow 2))
      (mul_ne_zero two_ne_zero (pow_ne_zero 2 hR0))).sub
      (((((d hP 0).pow 2).sub ((d hP 1).pow 2)).add (hE.mul (((d hQ 0).pow 2).sub ((d hQ 1).pow 2)))).div_const 2)))

/-- **The vacuum equations for a general area function, with the two first-order equations for `W` only.** On an open set `V`
where `R`, `P`, `Q`, `W` are C², `R`, `W` have no zero, and the points at which the area has a gradient are dense, the metric
`W(−du² + dθ²) + R(e^P (dσ + Q dδ)² + e^(−P) dδ²)` over `V` solves Einstein's vacuum equations exactly when the two field equations
hold, the area solves the wave equation, and `W` solves its two first-order equations. -/
theorem area_isVacuum_iff (hV : IsOpen V) (hR : ∀ r ∈ V, ContDiffAt ℝ 2 R r) (hP : ∀ r ∈ V, ContDiffAt ℝ 2 P r)
    (hQ : ∀ r ∈ V, ContDiffAt ℝ 2 Q r) (hW : ∀ r ∈ V, ContDiffAt ℝ 2 W r) (hR0 : ∀ r ∈ V, R r ≠ 0) (hW0 : ∀ r ∈ V, W r ≠ 0)
    (hg : V ⊆ closure {r | r ∈ V ∧ (coordPartial 0 R r ≠ 0 ∨ coordPartial 1 R r ≠ 0)}) :
    IsVacuum (areaMetric R P Q W) (base ⁻¹' V) ↔
      AreaFieldEquations R P Q V ∧ AreaWave R V ∧ ConformalEquations R P Q W V := by
  rw [area_isVacuum_iff_all hR hP hQ hW hR0 hW0]
  refine ⟨fun ⟨h1, h2, h3, _⟩ => ⟨h1, h2, h3⟩, fun ⟨h1, h2, h3⟩ => ⟨h1, h2, h3, fun r hr => ?_⟩⟩
  have hfr : ∃ᶠ q in 𝓝 r, conformalWave R P Q W q ∈ ({0} : Set ℝ) :=
    (mem_closure_iff_frequently.1 (hg hr)).mono fun q hq =>
      conformalWave_of_gradient hV hR hP hQ hW hR0 hW0 h1 h2 h3 hq.1 hq.2
  exact isClosed_singleton.mem_of_frequently_of_tendsto hfr
    (continuousAt_conformalWave (hR r hr) (hP r hr) (hQ r hr) (hW r hr) (hR0 r hr))

end Evolution

/-- **Without a gradient of the area the two first-order equations for `W` do not suffice**: for `R = 1`, `P = Q = 0`,
`W = 1 + u²` on the whole plane, the two field equations, the wave equation of the area and the two first-order equations for `W`
hold, and the metric is not vacuum. -/
theorem first_order_not_sufficient :
    AreaFieldEquations (fun _ => 1) (fun _ => 0) (fun _ => 0) Set.univ ∧ AreaWave (fun _ => 1) Set.univ ∧
      ConformalEquations (fun _ => 1) (fun _ => 0) (fun _ => 0) (fun q => 1 + q 0 ^ 2) Set.univ ∧
      ¬IsVacuum (areaMetric (fun _ => 1) (fun _ => 0) (fun _ => 0) fun q => 1 + q 0 ^ 2) (base ⁻¹' Set.univ) := by
  have z : ∀ (c : ℝ) (i : Fin 2), coordPartial i (fun _ : Coord 2 => c) = fun _ => 0 := fun c i => by
    funext q; exact coordPartial_const i c q
  have h1 : AreaFieldEquations (fun _ => 1) (fun _ => 0) (fun _ => 0) Set.univ := by
    intro r _
    simp
  have h2 : AreaWave (fun _ => 1) Set.univ := by
    intro r _
    simp [z]
  have h3 : ConformalEquations (fun _ => 1) (fun _ => 0) (fun _ => 0) (fun q => 1 + q 0 ^ 2) Set.univ := by
    intro r _
    simp [z]
  refine ⟨h1, h2, h3, fun h => ?_⟩
  have hW : ∀ r ∈ (Set.univ : Set (Coord 2)), ContDiffAt ℝ 2 (fun q : Coord 2 => 1 + q 0 ^ 2) r := fun r _ =>
    contDiffAt_const.add ((contDiffAt_apply (𝕜 := ℝ) (E := ℝ) (0 : Fin 2) r).pow 2)
  have hall := (area_isVacuum_iff_all (V := Set.univ) (fun _ _ => contDiffAt_const) (fun _ _ => contDiffAt_const)
    (fun _ _ => contDiffAt_const) hW (fun _ _ => one_ne_zero) (fun r _ => by positivity)).1 h
  have h4 := hall.2.2.2 0 (Set.mem_univ _)
  have d0 : ∀ i : Fin 2, coordPartial i (fun q : Coord 2 => 1 + q 0 ^ 2) = fun q => if i = 0 then 2 * q 0 else 0 := by
    intro i
    funext q
    rw [coordPartial_coord_fun (fun s : ℝ => 1 + s ^ 2) i 0 q]
    simp
  have d00 : coordPartial 0 (fun q : Coord 2 => 2 * q 0) 0 = 2 := by
    rw [coordPartial_const_mul, coordPartial_coord]
    simp
  simp [conformalWave, d0, d00] at h4

/-! ## 6. The area gauge: `R` as the time -/

/-- The first field equations with a lapse `N`: for the wave operator of `−N² du² + dθ²`,
`∂_u(N⁻¹ R P_u) − ∂_θ(N R P_θ) = R e^(2P)(N⁻¹ Q_u² − N Q_θ²)` and `∂_u(N⁻¹ R e^(2P) Q_u) − ∂_θ(N R e^(2P) Q_θ) = 0`. -/
def LapseFieldEquations (N R P Q : Coord 2 → ℝ) (V : Set (Coord 2)) : Prop :=
  ∀ r ∈ V,
    coordPartial 0 (fun q => (N q)⁻¹ * R q * coordPartial 0 P q) r -
          coordPartial 1 (fun q => N q * R q * coordPartial 1 P q) r =
        R r * Real.exp (2 * P r) * ((N r)⁻¹ * coordPartial 0 Q r ^ 2 - N r * coordPartial 1 Q r ^ 2) ∧
      coordPartial 0 (fun q => (N q)⁻¹ * R q * Real.exp (2 * P q) * coordPartial 0 Q q) r -
        coordPartial 1 (fun q => N q * R q * Real.exp (2 * P q) * coordPartial 1 Q q) r = 0

/-- With lapse `1` they are `AreaFieldEquations`. -/
theorem lapse_one_iff (R P Q : Coord 2 → ℝ) (V : Set (Coord 2)) :
    LapseFieldEquations (fun _ => 1) R P Q V ↔ AreaFieldEquations R P Q V := by
  simp only [LapseFieldEquations, AreaFieldEquations, inv_one, one_mul]

section Gauge

variable {P Q lam : Coord 2 → ℝ} {V : Set (Coord 2)}

/-- **For `R = e^(−τ)` and the lapse `N = e^(−τ)` of the Gowdy metric they are the Gowdy field equations.** -/
theorem lapse_exp_iff (hP : ∀ r ∈ V, ContDiffAt ℝ 2 P r) (hQ : ∀ r ∈ V, ContDiffAt ℝ 2 Q r) :
    LapseFieldEquations (fun r => Real.exp (-r 0)) (fun r => Real.exp (-r 0)) P Q V ↔ FieldEquations P Q V := by
  refine forall₂_congr fun r hr => ?_
  have hE : Real.exp (2 * P r) ≠ 0 := Real.exp_ne_zero _
  have dP := (hP r hr).differentiableAt (by norm_num : (2 : WithTop ℕ∞) ≠ 0)
  have dE : DifferentiableAt ℝ (fun q => Real.exp (2 * P q)) r := (dP.const_mul 2).exp
  have dt : DifferentiableAt ℝ (fun q : Coord 2 => Real.exp (-2 * q 0)) r := by fun_prop
  have i1 : ∀ q : Coord 2, (Real.exp (-q 0))⁻¹ * Real.exp (-q 0) = 1 := fun q => inv_mul_cancel₀ (Real.exp_ne_zero _)
  have i2 : ∀ q : Coord 2, Real.exp (-q 0) * Real.exp (-q 0) = Real.exp (-2 * q 0) := fun q => by
    rw [← Real.exp_add]; congr 1; ring
  have a1 : Real.exp (-r 0) * ((Real.exp (-r 0))⁻¹ * coordPartial 0 Q r ^ 2 - Real.exp (-r 0) * coordPartial 1 Q r ^ 2) =
      coordPartial 0 Q r ^ 2 - Real.exp (-2 * r 0) * coordPartial 1 Q r ^ 2 := by
    linear_combination coordPartial 0 Q r ^ 2 * i1 r - coordPartial 1 Q r ^ 2 * i2 r
  simp only [i1, i2, one_mul]
  rw [mul_right_comm, a1, coordPartial_mul dt (differentiableAt_coordPartial (hP r hr) 1),
    coordPartial_mul dE (differentiableAt_coordPartial (hQ r hr) 0),
    coordPartial_mul (dt.fun_mul dE) (differentiableAt_coordPartial (hQ r hr) 1), coordPartial_mul dt dE,
    coordPartial_exp (dP.const_mul 2), coordPartial_exp (dP.const_mul 2), coordPartial_const_mul, coordPartial_const_mul,
    coordPartial_exp_tau]
  simp only [if_neg (one_ne_zero : (1 : Fin 2) ≠ 0)]
  refine and_congr ?_ ?_
  · unfold waveP
    constructor <;> intro h <;> linear_combination h
  · have e : Real.exp (2 * P r) * waveQ P Q r = 0 ↔ waveQ P Q r = 0 := by rw [mul_eq_zero]; exact or_iff_right hE
    rw [← e]
    unfold waveQ
    constructor <;> intro h <;> linear_combination h

/-- **With `e^(−u)` in place of `R` and no lapse they are not the Gowdy equations**: `P = τ`, `Q = 0` solves the Gowdy field
equations on the whole plane and not `AreaFieldEquations` for `R = e^(−u)`. The area `e^(−u)` does not solve the wave equation;
the conformal time of the Gowdy metric is `e^(−τ)`, not `τ`. -/
theorem not_exp_iff :
    FieldEquations (fun r => r 0) (fun _ => 0) Set.univ ∧
      ¬AreaFieldEquations (fun r => Real.exp (-r 0)) (fun r => r 0) (fun _ => 0) Set.univ := by
  have z : ∀ (c : ℝ) (i : Fin 2), coordPartial i (fun _ : Coord 2 => c) = fun _ => 0 := fun c i => by
    funext q; exact coordPartial_const i c q
  have d : ∀ i : Fin 2, coordPartial i (fun q : Coord 2 => q 0) = fun _ => if i = 0 then 1 else 0 := fun i => by
    funext q; exact coordPartial_coord i 0 q
  constructor
  · intro r _
    simp [waveP, waveQ, z, d]
  · intro h
    have h1 := (h 0 (Set.mem_univ _)).1
    have e : coordPartial 0 (fun q : Coord 2 => Real.exp (-q 0)) 0 = -1 := by
      rw [coordPartial_exp (f := fun q : Coord 2 => -q 0) (by fun_prop), coordPartial_neg, coordPartial_coord]
      simp
    simp [e] at h1

/-- The change of time `t = e^(−τ)`: `(t, θ) ↦ (τ, θ) = (−log t, θ)`. -/
def toTau (q : Coord 2) : Coord 2 := ![-Real.log (q 0), q 1]

/-- The set `V` of the `(τ, θ)` plane in the time `t = e^(−τ)`. -/
def tauSet (V : Set (Coord 2)) : Set (Coord 2) := {q | 0 < q 0 ∧ toTau q ∈ V}

theorem toTau_exp (r : Coord 2) : toTau ![Real.exp (-r 0), r 1] = r := by
  ext i; fin_cases i <;> simp [toTau]

theorem exp_mem_tauSet {r : Coord 2} (hr : r ∈ V) : (![Real.exp (-r 0), r 1] : Coord 2) ∈ tauSet V :=
  ⟨Real.exp_pos _, by rw [toTau_exp]; exact hr⟩

theorem exp_toTau {q : Coord 2} (hq : 0 < q 0) : Real.exp (-(toTau q) 0) = q 0 := by
  show Real.exp (- -Real.log (q 0)) = q 0
  rw [neg_neg, Real.exp_log hq]

theorem contDiffAt_toTau {q : Coord 2} (hq : 0 < q 0) {m : WithTop ℕ∞} : ContDiffAt ℝ m toTau q := by
  refine contDiffAt_pi.2 fun i => ?_
  fin_cases i
  · exact ((contDiffAt_apply (𝕜 := ℝ) (E := ℝ) (0 : Fin 2) q).log hq.ne').neg
  · exact contDiffAt_apply (𝕜 := ℝ) (E := ℝ) (1 : Fin 2) q

theorem isOpen_tauSet (hV : IsOpen V) : IsOpen (tauSet V) := by
  refine isOpen_iff_mem_nhds.2 fun q hq => ?_
  have c0 : ContinuousAt (fun q : Coord 2 => q 0) q := (continuous_apply 0).continuousAt
  exact (c0.eventually (lt_mem_nhds hq.1)).and
    ((contDiffAt_toTau hq.1 (m := 0)).continuousAt.eventually (hV.mem_nhds hq.2))

/-- The chain rule for `t = e^(−τ)`: `∂_t = −t⁻¹ ∂_τ`. -/
theorem coordPartial_toTau {F : Coord 2 → ℝ} {q : Coord 2} (hq : 0 < q 0) (hF : DifferentiableAt ℝ F (toTau q)) :
    coordPartial 0 (fun x => F (toTau x)) q = -(q 0)⁻¹ * coordPartial 0 F (toTau q) ∧
      coordPartial 1 (fun x => F (toTau x)) q = coordPartial 1 F (toTau q) := by
  let L : Coord 2 →L[ℝ] Coord 2 :=
    ContinuousLinearMap.pi ![(-(q 0)⁻¹) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) 0,
      ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) 1]
  have hb : HasFDerivAt toTau L q := by
    refine hasFDerivAt_pi'.2 fun i => ?_
    have h0 : HasFDerivAt (fun x : Coord 2 => x 0) (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) 0) q :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) 0).hasFDerivAt
    fin_cases i
    · refine (h0.log hq.ne').neg.congr_fderiv ?_
      ext v; simp [L]
    · exact (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) 1).hasFDerivAt
  have h := (hF.hasFDerivAt.comp q hb).fderiv
  have e : ∀ l, coordPartial l (fun x => F (toTau x)) q = fderiv ℝ F (toTau q) (L (Pi.single l 1)) := fun l =>
    congrArg (fun M : Coord 2 →L[ℝ] ℝ => M (Pi.single l 1)) h
  have k0 : L (Pi.single 0 1) = (-(q 0)⁻¹) • (Pi.single 0 1 : Coord 2) := by ext i; fin_cases i <;> simp [L]
  have k1 : L (Pi.single 1 1) = Pi.single 1 1 := by ext i; fin_cases i <;> simp [L]
  refine ⟨?_, ?_⟩
  · rw [e, k0, map_smul]; rfl
  · rw [e, k1]; rfl

/-- The second derivatives in the time `t = e^(−τ)`. -/
theorem coordPartial_toTau_two {F : Coord 2 → ℝ} {q : Coord 2} (hq : 0 < q 0) (hF : ContDiffAt ℝ 2 F (toTau q)) :
    coordPartial 0 (coordPartial 0 fun x => F (toTau x)) q =
        (q 0)⁻¹ ^ 2 * (coordPartial 0 F (toTau q) + coordPartial 0 (coordPartial 0 F) (toTau q)) ∧
      coordPartial 1 (coordPartial 1 fun x => F (toTau x)) q = coordPartial 1 (coordPartial 1 F) (toTau q) := by
  have c0 : ContinuousAt (fun q : Coord 2 => q 0) q := (continuous_apply 0).continuousAt
  have hev : ∀ᶠ x in 𝓝 q, 0 < x 0 ∧ DifferentiableAt ℝ F (toTau x) :=
    (c0.eventually (lt_mem_nhds hq)).and
      ((contDiffAt_toTau hq (m := 0)).continuousAt.eventually (eventually_differentiableAt hF))
  have d0 := differentiableAt_coordPartial hF 0
  have d1 := differentiableAt_coordPartial hF 1
  have dT : DifferentiableAt ℝ toTau q := (contDiffAt_toTau hq (m := 1)).differentiableAt (by norm_num)
  have dx : DifferentiableAt ℝ (fun x : Coord 2 => x 0) q := differentiableAt_apply 0 q
  have di : DifferentiableAt ℝ (fun x : Coord 2 => -(x 0)⁻¹) q := (dx.fun_inv hq.ne').fun_neg
  constructor
  · rw [coordPartial_congr (hev.mono fun x hx => (coordPartial_toTau hx.1 hx.2).1) 0,
      coordPartial_mul (h := fun x => coordPartial 0 F (toTau x)) di (d0.comp q dT), (coordPartial_toTau hq d0).1, coordPartial_neg, coordPartial_inv dx hq.ne',
      coordPartial_coord]
    simp only [if_true]
    field_simp
  · rw [coordPartial_congr (hev.mono fun x hx => (coordPartial_toTau hx.1 hx.2).2) 1, (coordPartial_toTau hq d1).2]

/-- **In the time `t = e^(−τ)`, where the area `R = e^(−τ)` is the coordinate `t`, `AreaFieldEquations` are the Gowdy field
equations.** -/
theorem areaField_time_iff (hP : ∀ r ∈ V, ContDiffAt ℝ 2 P r) (hQ : ∀ r ∈ V, ContDiffAt ℝ 2 Q r) :
    AreaFieldEquations (fun q => q 0) (fun q => P (toTau q)) (fun q => Q (toTau q)) (tauSet V) ↔ FieldEquations P Q V := by
  have c : ∀ {F : Coord 2 → ℝ}, (∀ r ∈ V, ContDiffAt ℝ 2 F r) → ∀ q ∈ tauSet V, ContDiffAt ℝ 2 (fun x => F (toTau x)) q :=
    fun h q hq => (h _ hq.2).comp q (contDiffAt_toTau hq.1)
  rw [areaField_iff (fun _ => 1) (fun q _ => differentiableAt_apply 0 q) (c hP) (c hQ)]
  have key : ∀ q ∈ tauSet V, (wP (jt (fun q => q 0) (fun q => P (toTau q)) (fun q => Q (toTau q)) (fun _ => 1) (lift q)) = 0 ∧
      wQ (jt (fun q => q 0) (fun q => P (toTau q)) (fun q => Q (toTau q)) (fun _ => 1) (lift q)) = 0) ↔
      (waveP P Q (toTau q) = 0 ∧ waveQ P Q (toTau q) = 0) := by
    intro q hq
    have h0 := hq.1.ne'
    have two : (2 : WithTop ℕ∞) ≠ 0 := by norm_num
    have p1 := coordPartial_toTau hq.1 ((hP _ hq.2).differentiableAt two)
    have p2 := coordPartial_toTau_two hq.1 (hP _ hq.2)
    have q1 := coordPartial_toTau hq.1 ((hQ _ hq.2).differentiableAt two)
    have q2 := coordPartial_toTau_two hq.1 (hQ _ hq.2)
    have ht : Real.exp (-2 * (toTau q) 0) = q 0 ^ 2 := by rw [exp_neg_two, exp_toTau hq.1]
    have e1 : wP (jt (fun q => q 0) (fun q => P (toTau q)) (fun q => Q (toTau q)) (fun _ => 1) (lift q)) =
        (q 0)⁻¹ * waveP P Q (toTau q) := by
      simp only [wP, jt, base_lift, p1.1, p1.2, p2.1, p2.2, q1.1, q1.2, coordPartial_coord, waveP, ht, exp_two, if_true,
        if_neg (one_ne_zero : (1 : Fin 2) ≠ 0)]
      field_simp
      ring
    have e2 : wQ (jt (fun q => q 0) (fun q => P (toTau q)) (fun q => Q (toTau q)) (fun _ => 1) (lift q)) =
        (q 0)⁻¹ * waveQ P Q (toTau q) := by
      simp only [wQ, jt, base_lift, p1.1, p1.2, q1.1, q1.2, q2.1, q2.2, coordPartial_coord, waveQ, ht, if_true,
        if_neg (one_ne_zero : (1 : Fin 2) ≠ 0)]
      field_simp
      ring
    have hi := inv_ne_zero h0
    rw [e1, e2, mul_eq_zero, mul_eq_zero, or_iff_right hi, or_iff_right hi]
  constructor
  · intro h r hr
    have h1 := (key _ (exp_mem_tauSet hr)).1 (h _ (exp_mem_tauSet hr))
    rwa [toTau_exp] at h1
  · intro h q hq
    exact (key q hq).2 (h _ hq.2)

/-- The conformal factor `e^((τ−λ)/2)` of the Gowdy metric. -/
def gowdyW (lam : Coord 2 → ℝ) (r : Coord 2) : ℝ := Real.exp ((r 0 - lam r) / 2)

theorem contDiffAt_gowdyW {r : Coord 2} (hL : ContDiffAt ℝ 2 lam r) : ContDiffAt ℝ 2 (gowdyW lam) r :=
  (((contDiffAt_apply (𝕜 := ℝ) (E := ℝ) (0 : Fin 2) r).sub hL).div_const 2).exp

/-- **In the time `t = e^(−τ)` the two first-order equations for `W = e^((τ−λ)/2)` are the two equations for `λ`.** -/
theorem conformal_time_iff (hP : ∀ r ∈ V, DifferentiableAt ℝ P r) (hQ : ∀ r ∈ V, DifferentiableAt ℝ Q r)
    (hL : ∀ r ∈ V, DifferentiableAt ℝ lam r) :
    ConformalEquations (fun q => q 0) (fun q => P (toTau q)) (fun q => Q (toTau q)) (fun q => gowdyW lam (toTau q))
      (tauSet V) ↔ LambdaEquations P Q lam V := by
  have z : ∀ (c : ℝ) (i : Fin 2), coordPartial i (fun _ : Coord 2 => c) = fun _ => 0 := fun c i => by
    funext q; exact coordPartial_const i c q
  have d : ∀ i : Fin 2, coordPartial i (fun q : Coord 2 => q 0) = fun _ => if i = 0 then 1 else 0 := fun i => by
    funext q; exact coordPartial_coord i 0 q
  have hW : ∀ r ∈ V, DifferentiableAt ℝ (gowdyW lam) r ∧
      coordPartial 0 (gowdyW lam) r = gowdyW lam r * ((1 - coordPartial 0 lam r) / 2) ∧
      coordPartial 1 (gowdyW lam) r = -(gowdyW lam r * (coordPartial 1 lam r / 2)) := by
    intro r hr
    have dx : DifferentiableAt ℝ (fun x : Coord 2 => x 0) r := differentiableAt_apply 0 r
    have dd : DifferentiableAt ℝ (fun x : Coord 2 => x 0 - lam x) r := dx.fun_sub (hL r hr)
    have ds : DifferentiableAt ℝ (fun x : Coord 2 => (x 0 - lam x) / 2) r := by
      simpa only [div_eq_mul_inv] using dd.mul_const (2 : ℝ)⁻¹
    have e : ∀ i, coordPartial i (gowdyW lam) r =
        gowdyW lam r * (((if i = 0 then 1 else 0) - coordPartial i lam r) / 2) := fun i => by
      unfold gowdyW
      rw [coordPartial_exp ds, coordPartial_div_const, coordPartial_sub dx (hL r hr), coordPartial_coord]
    refine ⟨ds.exp, by rw [e]; simp, by rw [e]; simp; ring⟩
  have key : ∀ q ∈ tauSet V, (cS (jt (fun q => q 0) (fun q => P (toTau q)) (fun q => Q (toTau q))
        (fun q => gowdyW lam (toTau q)) (lift q)) = 0 ∧
      cX (jt (fun q => q 0) (fun q => P (toTau q)) (fun q => Q (toTau q)) (fun q => gowdyW lam (toTau q)) (lift q)) = 0) ↔
      (coordPartial 0 lam (toTau q) = density P Q (toTau q) ∧ coordPartial 1 lam (toTau q) = flux P Q (toTau q)) := by
    intro q hq
    have h0 := hq.1.ne'
    obtain ⟨w0, w1, w2⟩ := hW _ hq.2
    have p1 := coordPartial_toTau hq.1 (hP _ hq.2)
    have q1 := coordPartial_toTau hq.1 (hQ _ hq.2)
    have l1 := coordPartial_toTau hq.1 w0
    have ht : Real.exp (-2 * (toTau q) 0) = q 0 ^ 2 := by rw [exp_neg_two, exp_toTau hq.1]
    have hw : gowdyW lam (toTau q) ≠ 0 := Real.exp_ne_zero _
    have e1 : cS (jt (fun q => q 0) (fun q => P (toTau q)) (fun q => Q (toTau q)) (fun q => gowdyW lam (toTau q)) (lift q)) =
        gowdyW lam (toTau q) * (q 0)⁻¹ / 2 * (coordPartial 0 lam (toTau q) - density P Q (toTau q)) := by
      simp only [cS, jt, base_lift, p1.1, p1.2, q1.1, q1.2, l1.1, l1.2, w1, w2, d, z, density, ht, exp_two, if_true,
        if_neg (one_ne_zero : (1 : Fin 2) ≠ 0)]
      field_simp
      ring
    have e2 : cX (jt (fun q => q 0) (fun q => P (toTau q)) (fun q => Q (toTau q)) (fun q => gowdyW lam (toTau q)) (lift q)) =
        -(gowdyW lam (toTau q) / 2) * (coordPartial 1 lam (toTau q) - flux P Q (toTau q)) := by
      simp only [cX, jt, base_lift, p1.1, p1.2, q1.1, q1.2, l1.1, l1.2, w1, w2, d, z, flux, exp_two, if_true,
        if_neg (one_ne_zero : (1 : Fin 2) ≠ 0)]
      field_simp
      ring
    have c1 : gowdyW lam (toTau q) * (q 0)⁻¹ / 2 ≠ 0 := by positivity
    have c2 : -(gowdyW lam (toTau q) / 2) ≠ 0 := neg_ne_zero.2 (by positivity)
    rw [e1, e2, mul_eq_zero, mul_eq_zero, or_iff_right c1, or_iff_right c2, sub_eq_zero, sub_eq_zero]
  rw [conformal_iff]
  constructor
  · intro h r hr
    have h1 := (key _ (exp_mem_tauSet hr)).1 (h _ (exp_mem_tauSet hr))
    rwa [toTau_exp] at h1
  · intro h q hq
    exact (key q hq).2 (h _ hq.2)

/-- The change of time on space-time, `(t, θ, σ, δ) ↦ (−log t, θ, σ, δ)`. -/
def timeChart (p : Coord 4) : Coord 4 := ![-Real.log (p 0), p 1, p 2, p 3]

theorem base_timeChart (p : Coord 4) : base (timeChart p) = toTau (base p) := rfl

theorem jacobian_timeChart (p : Coord 4) :
    jacobian timeChart p = !![-(p 0)⁻¹, 0, 0, 0; 0, 1, 0, 0; 0, 0, 1, 0; 0, 0, 0, 1] := by
  have h0 : ∀ i : Fin 4, coordPartial i (fun q : Coord 4 => -Real.log (q 0)) p = if i = 0 then -(p 0)⁻¹ else 0 := fun i => by
    rw [coordPartial_coord_fun (fun s : ℝ => -Real.log s) i 0 p]
    simp
  ext b i
  fin_cases b
  · refine (h0 i).trans ?_; fin_cases i <;> simp
  · refine (coordPartial_coord i 1 p).trans ?_; fin_cases i <;> simp
  · refine (coordPartial_coord i 2 p).trans ?_; fin_cases i <;> simp
  · refine (coordPartial_coord i 3 p).trans ?_; fin_cases i <;> simp

/-- **The Gowdy metric in the time `t = e^(−τ)` is the metric with area `R = t` and `W = e^((τ−λ)/2)`.** -/
theorem pullback_gowdy (P Q lam : Coord 2 → ℝ) {p : Coord 4} (hp : 0 < p 0) :
    pullback timeChart (gowdy P Q lam) p =
      areaMetric (fun q => q 0) (fun q => P (toTau q)) (fun q => Q (toTau q)) (fun q => gowdyW lam (toTau q)) p := by
  have h0 := hp.ne'
  have e0 : timeChart p 0 = -Real.log (p 0) := rfl
  have e1 : Real.exp (- -Real.log (p 0)) = p 0 := by rw [neg_neg, Real.exp_log hp]
  have e2 : Real.exp (-2 * -Real.log (p 0)) = p 0 ^ 2 := by rw [exp_neg_two, e1]
  have e3 : gowdyW lam (toTau (base p)) = Real.exp ((-Real.log (p 0) - lam (toTau (base p))) / 2) := rfl
  have e4 : (base p) 0 = p 0 := rfl
  have hinv : (p 0)⁻¹ * (p 0) = 1 := inv_mul_cancel₀ h0
  unfold pullback
  rw [jacobian_timeChart p]
  simp only [gowdy, areaMetric, base_timeChart, e0, e1, e2, e3, e4]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_four]
  field_simp

theorem timeChart_isLocalChange (hV : IsOpen V) :
    Covariance.IsLocalChange timeChart (base ⁻¹' tauSet V) (base ⁻¹' V) where
  isOpen_source := (isOpen_tauSet hV).preimage continuous_base
  isOpen_target := hV.preimage continuous_base
  mapsTo p hp := hp.2
  smooth p hp := by
    have h0 : (p 0) ≠ 0 := ne_of_gt hp.1
    refine contDiffAt_pi.2 fun i => ?_
    fin_cases i
    · exact ((contDiffAt_apply (𝕜 := ℝ) (E := ℝ) (0 : Fin 4) p).log h0).neg
    · exact contDiffAt_apply (𝕜 := ℝ) (E := ℝ) (1 : Fin 4) p
    · exact contDiffAt_apply (𝕜 := ℝ) (E := ℝ) (2 : Fin 4) p
    · exact contDiffAt_apply (𝕜 := ℝ) (E := ℝ) (3 : Fin 4) p
  det_ne p hp := by
    have h0 : (p 0) ≠ 0 := ne_of_gt hp.1
    rw [jacobian_timeChart p, Matrix.det_succ_row_zero]
    simp [Fin.sum_univ_succ, Matrix.det_fin_three, Matrix.submatrix, Fin.succAbove, h0]

theorem gowdy_isMetricOn (hP : ∀ r ∈ V, ContDiffAt ℝ 2 P r) (hQ : ∀ r ∈ V, ContDiffAt ℝ 2 Q r)
    (hL : ∀ r ∈ V, ContDiffAt ℝ 2 lam r) : Covariance.IsMetricOn (gowdy P Q lam) (base ⁻¹' V) where
  smooth p hp i j := by
    have hb : ContDiffAt ℝ 2 base p := by
      refine contDiffAt_pi.2 fun i => ?_
      fin_cases i
      · exact contDiffAt_apply (𝕜 := ℝ) (E := ℝ) (0 : Fin 4) p
      · exact contDiffAt_apply (𝕜 := ℝ) (E := ℝ) (1 : Fin 4) p
    have t : ContDiffAt ℝ 2 (fun q : Coord 4 => q 0) p := contDiffAt_apply (𝕜 := ℝ) (E := ℝ) (0 : Fin 4) p
    have cP : ContDiffAt ℝ 2 (fun q => P (base q)) p := (hP _ hp).comp p hb
    have cQ : ContDiffAt ℝ 2 (fun q => Q (base q)) p := (hQ _ hp).comp p hb
    have cL : ContDiffAt ℝ 2 (fun q => lam (base q)) p := (hL _ hp).comp p hb
    have w := ((t.sub cL).div_const 2).exp
    have s := t.neg.exp
    have z : ContDiffAt ℝ 2 (fun _ : Coord 4 => (0 : ℝ)) p := contDiffAt_const
    fin_cases i <;> fin_cases j
    · exact (w.mul (contDiffAt_const.mul t).exp).neg
    · exact z
    · exact z
    · exact z
    · exact z
    · exact w
    · exact z
    · exact z
    · exact z
    · exact z
    · exact s.mul cP.exp
    · exact s.mul (cP.exp.mul cQ)
    · exact z
    · exact z
    · exact s.mul (cP.exp.mul cQ)
    · exact s.mul ((cP.exp.mul (cQ.pow 2)).add cP.neg.exp)
  symm p _ := (isLorentzianAt_gowdy P Q lam p).1
  nondeg p _ := by
    rw [gowdy_eq]
    exact Matrix.det_ne_zero_of_right_inverse
      (Gowdy.gm_mul_inv (Gowdy.jt_E_ne _ _ _ _) (Gowdy.jt_S_ne _ _ _ _) (Gowdy.jt_W_ne _ _ _ _))

/-- **`area_isVacuum_iff` in the area gauge is `gowdy_isVacuum_iff`**: derived here from the general theorem, by the change of
time `t = e^(−τ)`. -/
theorem gowdy_isVacuum_iff_of_area (hV : IsOpen V) (hP : ∀ r ∈ V, ContDiffAt ℝ 2 P r) (hQ : ∀ r ∈ V, ContDiffAt ℝ 2 Q r)
    (hL : ∀ r ∈ V, ContDiffAt ℝ 2 lam r) :
    IsVacuum (gowdy P Q lam) (base ⁻¹' V) ↔ FieldEquations P Q V ∧ LambdaEquations P Q lam V := by
  have two : (2 : WithTop ℕ∞) ≠ 0 := by norm_num
  have hφ := timeChart_isLocalChange hV
  have him : timeChart '' (base ⁻¹' tauSet V) = base ⁻¹' V := by
    refine Set.Subset.antisymm hφ.mapsTo.image_subset fun p hp => ?_
    refine ⟨![Real.exp (-p 0), p 1, p 2, p 3], exp_mem_tauSet (r := base p) hp, ?_⟩
    ext i; fin_cases i <;> simp [timeChart]
  have c : ∀ {F : Coord 2 → ℝ}, (∀ r ∈ V, ContDiffAt ℝ 2 F r) → ∀ q ∈ tauSet V, ContDiffAt ℝ 2 (fun x => F (toTau x)) q :=
    fun h q hq => (h _ hq.2).comp q (contDiffAt_toTau hq.1)
  have d : ∀ i : Fin 2, coordPartial i (fun q : Coord 2 => q 0) = fun _ => if i = 0 then 1 else 0 := fun i => by
    funext q; exact coordPartial_coord i 0 q
  have hwave : AreaWave (fun q => q 0) (tauSet V) := fun r _ => by simp [d]
  rw [← him, ← Covariance.isVacuum_pullback_iff hφ (gowdy_isMetricOn hP hQ hL),
    isVacuum_congr hφ.isOpen_source fun p hp => pullback_gowdy P Q lam hp.1,
    area_isVacuum_iff (isOpen_tauSet hV) (fun r _ => contDiffAt_apply (𝕜 := ℝ) (E := ℝ) (0 : Fin 2) r) (c hP) (c hQ)
      (c fun r hr => contDiffAt_gowdyW (hL r hr)) (fun r hr => ne_of_gt hr.1) (fun _ _ => Real.exp_ne_zero _)
      (fun r hr => subset_closure ⟨hr, Or.inl (by simp)⟩),
    areaField_time_iff hP hQ, conformal_time_iff (fun r hr => (hP r hr).differentiableAt two)
      (fun r hr => (hQ r hr).differentiableAt two) (fun r hr => (hL r hr).differentiableAt two)]
  exact ⟨fun h => ⟨h.1, h.2.2⟩, fun h => ⟨h.1, hwave, h.2⟩⟩

end Gauge

end RH.GravityLaw.GowdyArea
