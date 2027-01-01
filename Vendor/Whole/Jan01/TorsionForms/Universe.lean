import Vendor.Whole.Jan01.TorsionForms.Connection
import Vendor.Whole.Dec29.TorsionBounce.Metric

/-!
# A flat universe whose matter has spin

The universe is `−dt² + a² (dx² + dy² + dz²)`, `a` any positive function of the time with two derivatives. Its matter stands still and carries the spin `w = (w₁, w₂, w₃)` in the volume `1`, so `w/a³` in the volume `a³`. Cartan's second equation makes the torsion `8πG` times the spin: two directions of space close up to a step in time, `T^t_{xy} = κ w₃/a` and so on round.

* `uni a`: the metric. `spinConn3`: the connection, written out. `uni_keeps`, **`uni_tors`**: it keeps the metric and its torsion is that of the spin, so by `conn_unique` it is the connection.
* **`uni_ric`**: Ricci's tensor of the connection. It is diagonal: the terms with one power of the spin add up to the change of `w = (w/a³)·a³`, which is nothing.
* **`uni_ein`**: Einstein's tensor of the connection is that of the metric and `κ²|w|²/(4a⁶)` times `g + 2 u u`.
-/

set_option autoImplicit false

noncomputable section

namespace RH.TorsionForms

open Finset Matrix RH.GravityLaw RH.GravityLaw.Covariance RH.TorsionBounce

/-- The flat universe with the scale `a`. -/
def uni (a : ℝ → ℝ) : MetricField 4 := fun p => Matrix.diagonal ![-1, a (p 0) ^ 2, a (p 0) ^ 2, a (p 0) ^ 2]

/-- The connection: `H` the rate, `b = a²`, and `x, y, z` half the torsion read by length. -/
def mA (H b x y z : ℝ) : Fin 4 → Matrix (Fin 4) (Fin 4) ℝ :=
  ![!![0, 0, 0, 0; 0, H, -z, y; 0, z, H, -x; 0, -y, x, H],
    !![0, b * H, b * z, -(b * y); H, 0, 0, 0; z, 0, 0, 0; -y, 0, 0, 0],
    !![0, -(b * z), b * H, b * x; -z, 0, 0, 0; H, 0, 0, 0; x, 0, 0, 0],
    !![0, b * y, -(b * x), b * H; y, 0, 0, 0; -x, 0, 0, 0; H, 0, 0, 0]]

/-- Its rate of change, when `b' = 2Hb`, `H' = J` and the spin is kept, `x' = −3Hx`. -/
def mD (H J b x y z : ℝ) : Fin 4 → Matrix (Fin 4) (Fin 4) ℝ :=
  ![!![0, 0, 0, 0; 0, J, 3 * H * z, -(3 * H * y); 0, -(3 * H * z), J, 3 * H * x; 0, 3 * H * y, -(3 * H * x), J],
    !![0, b * (2 * H ^ 2 + J), -(b * H * z), b * H * y; J, 0, 0, 0; -(3 * H * z), 0, 0, 0; 3 * H * y, 0, 0, 0],
    !![0, b * H * z, b * (2 * H ^ 2 + J), -(b * H * x); 3 * H * z, 0, 0, 0; J, 0, 0, 0; -(3 * H * x), 0, 0, 0],
    !![0, -(b * H * y), b * H * x, b * (2 * H ^ 2 + J); -(3 * H * y), 0, 0, 0; 3 * H * x, 0, 0, 0; J, 0, 0, 0]]

/-- **The connection of the universe with the coupling `κ` and the spin `w`.** -/
def spinConn3 (κ : ℝ) (w : Fin 3 → ℝ) (a a' : ℝ → ℝ) : Conn 4 := fun i p =>
  mA (a' (p 0) / a (p 0)) (a (p 0) ^ 2) (κ * w 0 / (2 * a (p 0) ^ 3)) (κ * w 1 / (2 * a (p 0) ^ 3)) (κ * w 2 / (2 * a (p 0) ^ 3)) i

/-- The spin as a table in two directions of space: `w₃` in the plane of `x` and `y`, and so on round. -/
def area (w : Fin 3 → ℝ) : Matrix (Fin 4) (Fin 4) ℝ := !![0, 0, 0, 0; 0, 0, w 2, -w 1; 0, -w 2, 0, w 0; 0, w 1, -w 0, 0]

/-- **The spin density** `s^k_{ij} = s_{ij} u^k`: the spin `w` in each volume `a³`, at rest. In the directions of unit length it is `w/a³`. -/
def spinDensity (w : Fin 3 → ℝ) (a : ℝ → ℝ) (p : Coord 4) (k i j : Fin 4) : ℝ := (if k = 0 then 1 else 0) * (a (p 0) ^ 2 * area w i j / a (p 0) ^ 3)

section

variable {a a' a'' : ℝ → ℝ} (ha : ∀ t, 0 < a t) (h1 : ∀ t, HasDerivAt a (a' t) t) (h2 : ∀ t, HasDerivAt a' (a'' t) t) (κ : ℝ) (w : Fin 3 → ℝ)

theorem uni_det (ha : ∀ t, 0 < a t) (p : Coord 4) : (uni a p).det ≠ 0 := by
  have := (ha (p 0)).ne'
  rw [uni, det_diagonal, Fin.prod_univ_four]; simp [this]

theorem uni_inv (ha : ∀ t, 0 < a t) (p : Coord 4) : inverseMetric (uni a) p = Matrix.diagonal ![-1, (a (p 0) ^ 2)⁻¹, (a (p 0) ^ 2)⁻¹, (a (p 0) ^ 2)⁻¹] := by
  have := (ha (p 0)).ne'
  refine Matrix.inv_eq_right_inv ?_
  rw [uni, diagonal_mul_diagonal, ← diagonal_one]
  congr 1; funext i; fin_cases i <;> simp [this]

include ha h1

omit ha in
theorem uni_dM (i : Fin 4) (p : Coord 4) : dM i (uni a) p = if i = 0 then Matrix.diagonal ![0, 2 * a (p 0) * a' (p 0), 2 * a (p 0) * a' (p 0), 2 * a (p 0) * a' (p 0)] else 0 := by
  have d : ∀ t, HasDerivAt (fun t => a t ^ 2) (2 * a t * a' t) t := fun t => ((h1 t).pow 2).congr_deriv (by push_cast; ring)
  have e := coordPartial_time d i p
  have c : ∀ c : ℝ, coordPartial i (fun _ : Coord 4 => c) p = 0 := fun c => by simp [coordPartial]
  ext k j
  show coordPartial i (fun q => uni a q k j) p = _
  by_cases hi : i = 0
  · rw [if_pos hi] at e ⊢
    fin_cases k <;> fin_cases j <;> simp [uni, c, e]
  · rw [if_neg hi] at e ⊢
    fin_cases k <;> fin_cases j <;> simp [uni, c, e]

/-- **It keeps the metric.** -/
theorem uni_keeps (p : Coord 4) : Keeps (uni a) (spinConn3 κ w a a') p := fun i => by
  have := (ha (p 0)).ne'
  rw [uni_dM h1]
  ext k j
  fin_cases i <;> fin_cases k <;> fin_cases j <;> simp [uni, spinConn3, mA, Matrix.diagonal_mul] <;> field_simp <;> ring

omit h1 in
/-- **Its torsion is the spin**: `T = κ s`. -/
theorem uni_tors (p : Coord 4) : tors (spinConn3 κ w a a') p = κ • spinDensity w a p := by
  have := (ha (p 0)).ne'
  funext k i j
  fin_cases i <;> fin_cases k <;> fin_cases j <;> simp [tors, spinConn3, mA, spinDensity, area] <;> field_simp <;> ring

omit h1 ha in
/-- The spin has no trace, so the left side of Cartan's equation is the torsion alone. -/
theorem uni_spin_trace (p : Coord 4) : tr1 (κ • spinDensity w a p) = 0 := by
  funext j; fin_cases j <;> simp [tr1, spinDensity, area]

include h2

theorem uni_dA (i j : Fin 4) (p : Coord 4) : dM i (spinConn3 κ w a a' j) p = if i = 0 then
    mD (a' (p 0) / a (p 0)) ((a'' (p 0) * a (p 0) - a' (p 0) ^ 2) / a (p 0) ^ 2) (a (p 0) ^ 2) (κ * w 0 / (2 * a (p 0) ^ 3)) (κ * w 1 / (2 * a (p 0) ^ 3)) (κ * w 2 / (2 * a (p 0) ^ 3)) j else 0 := by
  have n := fun t => (ha t).ne'
  have dH : ∀ t, HasDerivAt (fun t => a' t / a t) ((a'' t * a t - a' t ^ 2) / a t ^ 2) t := fun t => ((h2 t).div (h1 t) (n t)).congr_deriv (by ring)
  have dx : ∀ c : ℝ, ∀ t, HasDerivAt (fun t => c / (2 * a t ^ 3)) (-(3 * (a' t / a t) * (c / (2 * a t ^ 3)))) t := fun c t =>
    ((hasDerivAt_const t c).div (((h1 t).fun_pow 3).const_mul 2) (mul_ne_zero two_ne_zero (pow_ne_zero 3 (n t)))).congr_deriv (by have := n t; field_simp; push_cast; ring)
  have db : ∀ t, HasDerivAt (fun t => a t ^ 2) (2 * a t * a' t) t := fun t => ((h1 t).pow 2).congr_deriv (by push_cast; ring)
  have dbH : ∀ t, HasDerivAt (fun t => a t ^ 2 * (a' t / a t)) (a t ^ 2 * (2 * (a' t / a t) ^ 2 + (a'' t * a t - a' t ^ 2) / a t ^ 2)) t := fun t =>
    ((db t).mul (dH t)).congr_deriv (by have := n t; field_simp; try ring)
  have dbx : ∀ c : ℝ, ∀ t, HasDerivAt (fun t => a t ^ 2 * (c / (2 * a t ^ 3))) (-(a t ^ 2 * (a' t / a t) * (c / (2 * a t ^ 3)))) t := fun c t =>
    ((db t).mul (dx c t)).congr_deriv (by have := n t; field_simp; try ring)
  have c0 : ∀ c : ℝ, coordPartial i (fun _ : Coord 4 => c) p = 0 := fun c => by simp [coordPartial]
  have neg : ∀ f : Coord 4 → ℝ, coordPartial i (fun q => -f q) p = -coordPartial i f p := fun f => by simp [coordPartial]
  have e1 := coordPartial_time dH i p
  have e2 := fun c => coordPartial_time (dx c) i p
  have e3 := coordPartial_time dbH i p
  have e4 := fun c => coordPartial_time (dbx c) i p
  ext k l
  show coordPartial i (fun q => spinConn3 κ w a a' j q k l) p = _
  by_cases hi : i = 0
  · simp only [if_pos hi] at e1 e2 e3 e4 ⊢
    fin_cases j <;> fin_cases k <;> fin_cases l <;> simp [spinConn3, mA, mD, c0, neg, e1, e2, e3, e4]
  · simp only [if_neg hi] at e1 e2 e3 e4 ⊢
    fin_cases j <;> fin_cases k <;> fin_cases l <;> simp [spinConn3, mA, c0, neg, e1, e2, e3, e4]

/-- **Ricci's tensor of the connection**, with `H = a'/a`, `J = H'` and `N = κ²|w|²/(4a⁶)`: `R_tt = −3(J + H²) + 2N`, `R_xx = a² (J + 3H²)`, and nothing off the diagonal. -/
theorem uni_ric (p : Coord 4) : ricA (spinConn3 κ w a a') p = Matrix.diagonal (
    let H := a' (p 0) / a (p 0); let J := (a'' (p 0) * a (p 0) - a' (p 0) ^ 2) / a (p 0) ^ 2; let N := κ ^ 2 * (w 0 ^ 2 + w 1 ^ 2 + w 2 ^ 2) / (4 * a (p 0) ^ 6)
    ![-3 * (J + H ^ 2) + 2 * N, a (p 0) ^ 2 * (J + 3 * H ^ 2), a (p 0) ^ 2 * (J + 3 * H ^ 2), a (p 0) ^ 2 * (J + 3 * H ^ 2)]) := by
  have hN : κ ^ 2 * (w 0 ^ 2 + w 1 ^ 2 + w 2 ^ 2) / (4 * a (p 0) ^ 6) = (κ * w 0 / (2 * a (p 0) ^ 3)) ^ 2 + (κ * w 1 / (2 * a (p 0) ^ 3)) ^ 2 + (κ * w 2 / (2 * a (p 0) ^ 3)) ^ 2 := by
    have := (ha (p 0)).ne'; field_simp; ring
  have c : ∀ k j, ricA (spinConn3 κ w a a') p k j = ∑ l, (dM l (spinConn3 κ w a a' j) p - dM j (spinConn3 κ w a a' l) p + (spinConn3 κ w a a' l p * spinConn3 κ w a a' j p - spinConn3 κ w a a' j p * spinConn3 κ w a a' l p)) l k := fun k j => rfl
  ext k j
  rw [c]
  simp only [uni_dA ha h1 h2, hN]
  simp only [spinConn3]
  generalize a' (p 0) / a (p 0) = H
  generalize (a'' (p 0) * a (p 0) - a' (p 0) ^ 2) / a (p 0) ^ 2 = J
  generalize a (p 0) ^ 2 = b
  generalize κ * w 0 / (2 * a (p 0) ^ 3) = x
  generalize κ * w 1 / (2 * a (p 0) ^ 3) = y
  generalize κ * w 2 / (2 * a (p 0) ^ 3) = z
  fin_cases k <;> fin_cases j <;> simp [Fin.sum_univ_four, mA, mD, Matrix.mul_apply] <;> ring

/-- The covector of matter at rest against itself is `1` in the place `tt`. -/
def uu : Matrix (Fin 4) (Fin 4) ℝ := Matrix.diagonal ![1, 0, 0, 0]

theorem uni_ein_entries (p : Coord 4) : einA (uni a) (spinConn3 κ w a a') p = Matrix.diagonal (
    let H := a' (p 0) / a (p 0); let J := (a'' (p 0) * a (p 0) - a' (p 0) ^ 2) / a (p 0) ^ 2; let N := κ ^ 2 * (w 0 ^ 2 + w 1 ^ 2 + w 2 ^ 2) / (4 * a (p 0) ^ 6)
    ![3 * H ^ 2 + N, a (p 0) ^ 2 * (-2 * J - 3 * H ^ 2 + N), a (p 0) ^ 2 * (-2 * J - 3 * H ^ 2 + N), a (p 0) ^ 2 * (-2 * J - 3 * H ^ 2 + N)]) := by
  have hb := (ha (p 0)).ne'
  have hb2 : a (p 0) ^ 2 ≠ 0 := pow_ne_zero 2 hb
  rw [einA, uni_ric ha h1 h2, uni_inv ha, uni]
  dsimp only
  generalize a' (p 0) / a (p 0) = H
  generalize (a'' (p 0) * a (p 0) - a' (p 0) ^ 2) / a (p 0) ^ 2 = J
  generalize κ ^ 2 * (w 0 ^ 2 + w 1 ^ 2 + w 2 ^ 2) / (4 * a (p 0) ^ 6) = N
  generalize a (p 0) ^ 2 = b at hb2
  ext k j
  fin_cases k <;> fin_cases j <;> simp [Fin.sum_univ_four] <;> field_simp <;> ring

/-- **What the torsion does to Einstein's tensor**: `G(A) = G(g) + (κ²|w|²/4a⁶)(g + 2 u u)`. -/
theorem uni_ein (p : Coord 4) : einA (uni a) (spinConn3 κ w a a') p = einA (uni a) (spinConn3 0 0 a a') p + (κ ^ 2 * (w 0 ^ 2 + w 1 ^ 2 + w 2 ^ 2) / (4 * a (p 0) ^ 6)) • (uni a p + (2 : ℝ) • uu) := by
  rw [uni_ein_entries ha h1 h2, uni_ein_entries ha h1 h2, uni, uu]
  ext k j
  fin_cases k <;> fin_cases j <;> simp <;> ring

end

end RH.TorsionForms
