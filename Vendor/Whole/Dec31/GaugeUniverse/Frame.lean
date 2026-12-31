import Vendor.Whole.Dec24.GravityLaw.Friedmann
import Vendor.Whole.Dec24.GravityLaw.BianchiNine.Metric

/-!
# The turning frame of the three-sphere, in the chart of the closed universe

`flrw a 1` is the closed universe of `Friedmann.lean`, its space the unit three-sphere in the stereographic chart, `w = 1 + (x² + y² + z²)/4`. The sphere is the group `SU(2)`, and the group carries one frame to
every point. Here is that frame, written in the chart.

* `turn i j`, `frame i j = turn i j / w²`: the three forms. `frame_orth`: at every point they are orthogonal, of length one in the metric of the sphere.
* **`frame_curl`**: `∂_j θ^i_k − ∂_k θ^i_j = −2 (θ^{i+1}_j θ^{i+2}_k − θ^{i+2}_j θ^{i+1}_k)`, the Maurer–Cartan equation. `wedge_*`: the product of two of the forms is the third, turned.
* `frame_div`: the frame has no divergence.
* **`same_group`**: with the time added and the forms doubled it has the structure constants `su2` of the tree's Bianchi IX coframe (`BianchiNine.maurerCartan`). That coframe is in Euler angles and stops at `sin θ = 0`; this one
  is good at every point of the chart, which leaves out one point of the sphere.

The order of the steps in this folder, frame, curvature, reduction, stress, coupling, pulse, is that of Emad Mostaque's `YangMills`, `StaticCylinder`, `ExpandingCylinder` and `GaugePulse`
(https://github.com/emad-ii/physics, `d4ce3d181`). The definitions and the proofs are on the tree's own metric.
-/

set_option autoImplicit false

noncomputable section

namespace RH.GaugeUniverse

open scoped BigOperators Topology
open Filter RH.GravityLaw RH.GravityLaw.Calculus RH.GravityLaw.Friedmann

/-- The numerator of the frame: `(1 − r²/4) δ_ij + x_i x_j/2 + ε_ijk x_k`, with no part along the time. -/
def turn (i : Fin 3) (j : Fin 4) (p : Coord 4) : ℝ :=
  (!![0, 1 + (p 1 * p 1 - p 2 * p 2 - p 3 * p 3) / 4, p 1 * p 2 / 2 + p 3, p 1 * p 3 / 2 - p 2;
      0, p 1 * p 2 / 2 - p 3, 1 + (p 2 * p 2 - p 1 * p 1 - p 3 * p 3) / 4, p 2 * p 3 / 2 + p 1;
      0, p 1 * p 3 / 2 + p 2, p 2 * p 3 / 2 - p 1, 1 + (p 3 * p 3 - p 1 * p 1 - p 2 * p 2) / 4] : Matrix (Fin 3) (Fin 4) ℝ) i j

/-- The partial derivatives of `turn`: `dturn l i j = ∂_l (turn i j)`. -/
def dturn (l : Fin 4) (i : Fin 3) (j : Fin 4) (p : Coord 4) : ℝ :=
  ((![0,
      !![0, p 1 / 2, p 2 / 2, p 3 / 2; 0, p 2 / 2, -(p 1 / 2), 1; 0, p 3 / 2, -1, -(p 1 / 2)],
      !![0, -(p 2 / 2), p 1 / 2, -1; 0, p 1 / 2, p 2 / 2, p 3 / 2; 0, 1, p 3 / 2, -(p 2 / 2)],
      !![0, -(p 3 / 2), 1, p 1 / 2; 0, -1, -(p 3 / 2), p 2 / 2; 0, p 1 / 2, p 2 / 2, p 3 / 2]] : Fin 4 → Matrix (Fin 3) (Fin 4) ℝ) l) i j

theorem chart_pos (p : Coord 4) : 0 < chart 1 p := by unfold chart; positivity

theorem chart_ne (p : Coord 4) : chart 1 p ≠ 0 := (chart_pos p).ne'

theorem contDiff_turn (i : Fin 3) (j : Fin 4) {m : WithTop ℕ∞} : ContDiff ℝ m (turn i j) := by
  have h : ContDiff ℝ m fun p : Coord 4 => turn i j p := by
    unfold turn
    fin_cases i <;> fin_cases j <;> simp <;> fun_prop
  exact h

theorem coordPartial_turn (l : Fin 4) (i : Fin 3) (j : Fin 4) (p : Coord 4) : coordPartial l (turn i j) p = dturn l i j p := by
  have c : ∀ k : Fin 4, DifferentiableAt ℝ (fun q : Coord 4 => q k) p := fun k => by fun_prop
  have m : ∀ a b : Fin 4, coordPartial l (fun q : Coord 4 => q a * q b) p = (if l = a then 1 else 0) * p b + p a * (if l = b then 1 else 0) := fun a b => by
    rw [coordPartial_mul (c a) (c b), coordPartial_coord, coordPartial_coord]
  have sq3 : ∀ a b d : Fin 4, coordPartial l (fun q : Coord 4 => 1 + (q a * q a - q b * q b - q d * q d) / 4) p =
      ((if l = a then 1 else 0) * p a - (if l = b then 1 else 0) * p b - (if l = d then 1 else 0) * p d) / 2 := fun a b d => by
    rw [coordPartial_add (f := fun _ => (1 : ℝ)) (by fun_prop) (by fun_prop), coordPartial_const, coordPartial_div_const,
      coordPartial_sub (f := fun q => q a * q a - q b * q b) (by fun_prop) (by fun_prop),
      coordPartial_sub (f := fun q => q a * q a) (by fun_prop) (by fun_prop), m, m, m]
    ring
  have pl : ∀ a b d : Fin 4, coordPartial l (fun q : Coord 4 => q a * q b / 2 + q d) p =
      ((if l = a then 1 else 0) * p b + p a * (if l = b then 1 else 0)) / 2 + if l = d then 1 else 0 := fun a b d => by
    rw [coordPartial_add (f := fun q => q a * q b / 2) (by fun_prop) (by fun_prop), coordPartial_div_const, m, coordPartial_coord]
  have mi : ∀ a b d : Fin 4, coordPartial l (fun q : Coord 4 => q a * q b / 2 - q d) p =
      ((if l = a then 1 else 0) * p b + p a * (if l = b then 1 else 0)) / 2 - if l = d then 1 else 0 := fun a b d => by
    rw [coordPartial_sub (f := fun q => q a * q b / 2) (by fun_prop) (by fun_prop), coordPartial_div_const, m, coordPartial_coord]
  have z : coordPartial l (fun _ : Coord 4 => (0 : ℝ)) p = 0 := coordPartial_const _ _ _
  fin_cases i <;> fin_cases j
  · exact z.trans (by fin_cases l <;> simp [dturn])
  · exact (sq3 1 2 3).trans (by fin_cases l <;> simp [dturn] <;> ring)
  · exact (pl 1 2 3).trans (by fin_cases l <;> simp [dturn])
  · exact (mi 1 3 2).trans (by fin_cases l <;> simp [dturn])
  · exact z.trans (by fin_cases l <;> simp [dturn])
  · exact (mi 1 2 3).trans (by fin_cases l <;> simp [dturn])
  · exact (sq3 2 1 3).trans (by fin_cases l <;> simp [dturn] <;> ring)
  · exact (pl 2 3 1).trans (by fin_cases l <;> simp [dturn])
  · exact z.trans (by fin_cases l <;> simp [dturn])
  · exact (pl 1 3 2).trans (by fin_cases l <;> simp [dturn])
  · exact (mi 2 3 1).trans (by fin_cases l <;> simp [dturn])
  · exact (sq3 3 1 2).trans (by fin_cases l <;> simp [dturn] <;> ring)

/-- **The turning frame of the three-sphere**: the three left-invariant forms of `SU(2)`, orthonormal on the unit sphere. -/
def frame (i : Fin 3) (j : Fin 4) (p : Coord 4) : ℝ := turn i j p / chart 1 p ^ 2

/-- The partial derivatives of the frame. -/
def dframe (l : Fin 4) (i : Fin 3) (j : Fin 4) (p : Coord 4) : ℝ :=
  dturn l i j p / chart 1 p ^ 2 - (if l = 0 then 0 else p l) * turn i j p / chart 1 p ^ 3

theorem contDiff_frame (i : Fin 3) (j : Fin 4) {m : WithTop ℕ∞} : ContDiff ℝ m (frame i j) :=
  (contDiff_turn i j).div ((contDiff_chart 1).pow 2) fun p => pow_ne_zero 2 (chart_ne p)

theorem differentiableAt_frame (i : Fin 3) (j : Fin 4) (p : Coord 4) : DifferentiableAt ℝ (frame i j) p :=
  (contDiff_frame i j (m := 1)).differentiable (by norm_num) p

theorem coordPartial_frame (l : Fin 4) (i : Fin 3) (j : Fin 4) (p : Coord 4) : coordPartial l (frame i j) p = dframe l i j p := by
  have hw : DifferentiableAt ℝ (chart 1) p := (contDiff_chart 1 (m := 1)).differentiable (by norm_num) p
  have ht : DifferentiableAt ℝ (turn i j) p := (contDiff_turn i j (m := 1)).differentiable (by norm_num) p
  have n := chart_ne p
  change coordPartial l (fun q => turn i j q / chart 1 q ^ 2) p = _
  rw [coordPartial_div ht (hw.fun_pow 2) (pow_ne_zero 2 n), coordPartial_pow hw, coordPartial_turn, coordPartial_chart, dframe]
  by_cases h : l = 0 <;> simp only [h, if_true, if_false] <;> field_simp <;> ring

theorem frame_zero (i : Fin 3) (p : Coord 4) : frame i 0 p = 0 := by
  fin_cases i <;> simp [frame, turn]

theorem dframe_time (i : Fin 3) (j : Fin 4) (p : Coord 4) : dframe 0 i j p = 0 := by simp [dframe, dturn]

theorem dframe_zero (l : Fin 4) (i : Fin 3) (p : Coord 4) : dframe l i 0 p = 0 := by
  rw [← coordPartial_frame, show frame i 0 = fun _ => (0 : ℝ) from funext (frame_zero i), coordPartial_const]

/-- The bracket of `su(2)` in components: `(u × v)_i = u_{i+1} v_{i+2} − u_{i+2} v_{i+1}`. -/
def cross (u v : Fin 3 → ℝ) (i : Fin 3) : ℝ := u (i + 1) * v (i + 2) - u (i + 2) * v (i + 1)

/-- The frame is orthogonal, and of length one in the metric of the sphere. -/
theorem frame_orth (j k : Fin 4) (hj : j ≠ 0) (hk : k ≠ 0) (p : Coord 4) :
    ∑ i, frame i j p * frame i k p = if j = k then 1 / chart 1 p ^ 2 else 0 := by
  have n := chart_ne p
  have e : ∑ i, turn i j p * turn i k p = if j = k then chart 1 p ^ 2 else 0 := by
    fin_cases j <;> fin_cases k <;> first | exact absurd rfl hj | exact absurd rfl hk | (simp [Fin.sum_univ_three, turn, chart]; ring)
  have f : ∑ i, frame i j p * frame i k p = (∑ i, turn i j p * turn i k p) / chart 1 p ^ 4 := by
    rw [Finset.sum_div]; exact Finset.sum_congr rfl fun i _ => by unfold frame; field_simp
  rw [f, e]
  split_ifs
  · field_simp
  · simp

theorem turn_wedge (i : Fin 3) (p : Coord 4) :
    cross (fun a => turn a 1 p) (fun a => turn a 2 p) i = chart 1 p * turn i 3 p ∧
      cross (fun a => turn a 2 p) (fun a => turn a 3 p) i = chart 1 p * turn i 1 p ∧
        cross (fun a => turn a 3 p) (fun a => turn a 1 p) i = chart 1 p * turn i 2 p := by
  fin_cases i <;> refine ⟨?_, ?_, ?_⟩ <;> simp [cross, turn, chart] <;> ring

/-- **The product of two of the forms is the third**, turned by the metric. -/
theorem frame_wedge (i : Fin 3) (p : Coord 4) :
    cross (fun a => frame a 1 p) (fun a => frame a 2 p) i = frame i 3 p / chart 1 p ∧
      cross (fun a => frame a 2 p) (fun a => frame a 3 p) i = frame i 1 p / chart 1 p ∧
        cross (fun a => frame a 3 p) (fun a => frame a 1 p) i = frame i 2 p / chart 1 p := by
  have n := chart_ne p
  have s : ∀ j k : Fin 4, cross (fun a => frame a j p) (fun a => frame a k p) i = cross (fun a => turn a j p) (fun a => turn a k p) i / chart 1 p ^ 4 := fun j k => by
    simp only [cross, frame]; field_simp
  obtain ⟨a, b, c⟩ := turn_wedge i p
  refine ⟨?_, ?_, ?_⟩ <;> rw [s]
  · rw [a, frame]; field_simp
  · rw [b, frame]; field_simp
  · rw [c, frame]; field_simp

theorem cross_antisymm (u v : Fin 3 → ℝ) (i : Fin 3) : cross u v i = -cross v u i := by unfold cross; ring

theorem cross_self (u : Fin 3 → ℝ) (i : Fin 3) : cross u u i = 0 := by unfold cross; ring

/-- **The Maurer–Cartan equation**, on the three planes of space. -/
theorem frame_curl (i : Fin 3) (p : Coord 4) :
    dframe 1 i 2 p - dframe 2 i 1 p = -2 * (frame i 3 p / chart 1 p) ∧ dframe 2 i 3 p - dframe 3 i 2 p = -2 * (frame i 1 p / chart 1 p) ∧
      dframe 3 i 1 p - dframe 1 i 3 p = -2 * (frame i 2 p / chart 1 p) := by
  have n := chart_ne p
  refine ⟨?_, ?_, ?_⟩ <;> simp only [dframe, frame] <;> field_simp <;> fin_cases i <;> simp [dturn, turn, chart] <;> ring

/-- The frame has no divergence. -/
theorem frame_div (i : Fin 3) (p : Coord 4) :
    (dframe 1 i 1 p + dframe 2 i 2 p + dframe 3 i 3 p) * chart 1 p = (p 1 * frame i 1 p + p 2 * frame i 2 p + p 3 * frame i 3 p) / 2 := by
  have n := chart_ne p
  simp only [dframe, frame]; field_simp; fin_cases i <;> simp [dturn, turn, chart] <;> ring

/-- The coframe `(dt, 2θ¹, 2θ², 2θ³)`. -/
def coframe (p : Coord 4) : Matrix (Fin 4) (Fin 4) ℝ := Matrix.of fun a j => Fin.cases (if j = 0 then 1 else 0) (fun i => 2 * frame i j p) a

/-- **It is the group of the tree's Bianchi IX universe**: the same structure constants `su2`. -/
theorem same_group (p : Coord 4) (a i j : Fin 4) :
    BianchiNine.mpartial i coframe p a j - BianchiNine.mpartial j coframe p a i = ∑ c, ∑ d, BianchiNine.su2 a c d * coframe p c i * coframe p d j := by
  have m : ∀ l b k, BianchiNine.mpartial l coframe p b k = Fin.cases (0 : ℝ) (fun i => 2 * dframe l i k p) b := fun l b k => by
    rw [BianchiNine.mpartial_apply]
    refine Fin.cases ?_ (fun i => ?_) b
    · simp [coframe]
    · simp only [coframe, Matrix.of_apply, Fin.cases_succ]; rw [coordPartial_const_mul, coordPartial_frame]
  have z := fun i => frame_zero i p
  have w := fun i => frame_wedge i p
  have c := fun i => frame_curl i p
  have w0 := w 0; have w1 := w 1; have w2 := w 2
  have c0 := c 0; have c1 := c 1; have c2 := c 2
  simp only [cross, Fin.isValue, show (0 : Fin 3) + 1 = 1 from rfl, show (0 : Fin 3) + 2 = 2 from rfl, show (1 : Fin 3) + 1 = 2 from rfl, show (1 : Fin 3) + 2 = 0 from rfl,
    show (2 : Fin 3) + 1 = 0 from rfl, show (2 : Fin 3) + 2 = 1 from rfl] at w0 w1 w2
  obtain ⟨a1, a2, a3⟩ := w0; obtain ⟨b1, b2, b3⟩ := w1; obtain ⟨d1, d2, d3⟩ := w2
  obtain ⟨e1, e2, e3⟩ := c0; obtain ⟨f1, f2, f3⟩ := c1; obtain ⟨g1, g2, g3⟩ := c2
  simp only [m, Fin.sum_univ_four]
  have s1 : (1 : Fin 4) = Fin.succ 0 := rfl
  have s2 : (2 : Fin 4) = Fin.succ 1 := rfl
  have s3 : (3 : Fin 4) = Fin.succ 2 := rfl
  have k0 : ∀ j, coframe p 0 j = if j = 0 then 1 else 0 := fun j => rfl
  have k1 : ∀ j, coframe p 1 j = 2 * frame 0 j p := fun j => rfl
  have k2 : ∀ j, coframe p 2 j = 2 * frame 1 j p := fun j => rfl
  have k3 : ∀ j, coframe p 3 j = 2 * frame 2 j p := fun j => rfl
  have t := fun i j => dframe_time i j p
  have u := fun l i => dframe_zero l i p
  have q0 : ∀ f : Fin 3 → ℝ, (Fin.cases (0 : ℝ) f (0 : Fin 4) : ℝ) = 0 := fun f => rfl
  have q1 : ∀ f : Fin 3 → ℝ, (Fin.cases (0 : ℝ) f (1 : Fin 4) : ℝ) = f 0 := fun f => rfl
  have q2 : ∀ f : Fin 3 → ℝ, (Fin.cases (0 : ℝ) f (2 : Fin 4) : ℝ) = f 1 := fun f => rfl
  have q3 : ∀ f : Fin 3 → ℝ, (Fin.cases (0 : ℝ) f (3 : Fin 4) : ℝ) = f 2 := fun f => rfl
  fin_cases a <;> fin_cases i <;> fin_cases j <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, k0, k1, k2, k3, q0, q1, q2, q3, z, t, u, BianchiNine.su2, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      Matrix.cons_val_fin_one] <;> norm_num <;> linarith

end RH.GaugeUniverse
