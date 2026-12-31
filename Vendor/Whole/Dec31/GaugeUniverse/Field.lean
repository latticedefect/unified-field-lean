import Vendor.Whole.Dec31.GaugeUniverse.Frame

/-!
# Yang–Mills on a curved metric, and the field that is the same at every point of the sphere

* `strength A`: the field `F^i_{μν} = ∂_μ A^i_ν − ∂_ν A^i_μ + (A_μ × A_ν)^i` of an `SU(2)` potential in its three components.
* `IsYangMillsOn g A U`: the Yang–Mills equations on the metric `g`, `∂_μ(√|g| F^{μν}) + A_μ × √|g| F^{μν} = 0`, for any metric in four dimensions.
* `breathing φ = (1 + φ(t)) θ^i`: along the turning frame, with one function of the time. **`strength_breathing`**: electric part `φ'`, magnetic part `φ² − 1`.
* **`yangMills_iff`**: on the closed universe, whatever its scale factor `a`, it solves the Yang–Mills equations exactly if `φ'' = −2 φ (φ² − 1)`: a ball in a double well. The size of the universe is not in the equation.
-/

set_option autoImplicit false

noncomputable section

namespace RH.GaugeUniverse

open scoped BigOperators Topology
open Filter Set RH.GravityLaw RH.GravityLaw.Calculus RH.GravityLaw.Friedmann

/-- An `SU(2)` potential on four-dimensional space-time, in its three components: `A i μ`. -/
abbrev Triplet := Fin 3 → Fin 4 → Coord 4 → ℝ

/-- The field strength `F^i_{μν}`. -/
def strength (A : Triplet) (i : Fin 3) (μ ν : Fin 4) (p : Coord 4) : ℝ :=
  coordPartial μ (A i ν) p - coordPartial ν (A i μ) p + cross (fun a => A a μ p) (fun a => A a ν p) i

/-- `√|det g| F^{i μν}`, the field with its indices raised by the metric, as a density. -/
def raised (g : MetricField 4) (A : Triplet) (i : Fin 3) (μ ν : Fin 4) (p : Coord 4) : ℝ :=
  √|(g p).det| * ∑ α, ∑ β, inverseMetric g p μ α * inverseMetric g p ν β * strength A i α β p

/-- **The Yang–Mills equations on the metric `g`.** -/
def IsYangMillsOn (g : MetricField 4) (A : Triplet) (U : Set (Coord 4)) : Prop :=
  ∀ p ∈ U, ∀ i ν, ∑ μ, (coordPartial μ (raised g A i μ ν) p + cross (fun a => A a μ p) (fun a => raised g A a μ ν p) i) = 0

/-- The field that is the same at every point of the sphere: `A^i = (1 + φ(t)) θ^i`. -/
def breathing (φ : ℝ → ℝ) : Triplet := fun i j p => (1 + φ (p 0)) * frame i j p

/-- Which form of the frame the field on the plane `μν` lies along. -/
def pick : Fin 4 → Fin 4 → Fin 4 := ![![1, 1, 2, 3], ![1, 1, 3, 2], ![2, 3, 1, 1], ![3, 2, 1, 1]]

theorem pick_ne : ∀ μ ν, pick μ ν ≠ 0 := by decide

/-- The size of the field on the plane `μν`: `E` between time and space, `B` within space. -/
def size (E B : ℝ) : Fin 4 → Fin 4 → ℝ := ![![0, E, E, E], ![-E, 0, B, -B], ![-E, -B, 0, B], ![-E, B, -B, 0]]

variable {φ a : ℝ → ℝ} {p : Coord 4}

theorem differentiableAt_time {f : ℝ → ℝ} (h : DifferentiableAt ℝ f (p 0)) : DifferentiableAt ℝ (fun q : Coord 4 => f (q 0)) p :=
  DifferentiableAt.comp (f := fun q : Coord 4 => q 0) (g := f) p h (differentiableAt_apply 0 p)

theorem coordPartial_time_mul {f : ℝ → ℝ} {h : Coord 4 → ℝ} (hf : DifferentiableAt ℝ f (p 0)) (hh : DifferentiableAt ℝ h p) (l : Fin 4) :
    coordPartial l (fun q => f (q 0) * h q) p = (if l = 0 then deriv f (p 0) else 0) * h p + f (p 0) * coordPartial l h p := by
  rw [coordPartial_mul (differentiableAt_time hf) hh, coordPartial_coord_fun]

theorem coordPartial_breathing (h : DifferentiableAt ℝ φ (p 0)) (l : Fin 4) (i : Fin 3) (j : Fin 4) :
    coordPartial l (breathing φ i j) p = (if l = 0 then deriv φ (p 0) else 0) * frame i j p + (1 + φ (p 0)) * dframe l i j p := by
  have e := coordPartial_time_mul (f := fun t => 1 + φ t) (h.const_add 1) (differentiableAt_frame i j p) l
  rw [coordPartial_frame, deriv_const_add] at e
  exact e

/-- **The field of `breathing φ`**: electric part `φ'`, magnetic part `φ² − 1`, each along the frame. -/
theorem strength_breathing (h : DifferentiableAt ℝ φ (p 0)) (i : Fin 3) (μ ν : Fin 4) :
    strength (breathing φ) i μ ν p = size (deriv φ (p 0)) ((φ (p 0) ^ 2 - 1) / chart 1 p) μ ν * frame i (pick μ ν) p := by
  have c : ∀ j k, cross (fun a => breathing φ a j p) (fun a => breathing φ a k p) i = (1 + φ (p 0)) ^ 2 * cross (fun a => frame a j p) (fun a => frame a k p) i := fun j k => by
    simp only [cross, breathing]; ring
  obtain ⟨w1, w2, w3⟩ := frame_wedge i p
  obtain ⟨c1, c2, c3⟩ := frame_curl i p
  have n := cross_antisymm (fun a => frame a 2 p) (fun a => frame a 1 p) i
  have n' := cross_antisymm (fun a => frame a 3 p) (fun a => frame a 2 p) i
  have n'' := cross_antisymm (fun a => frame a 1 p) (fun a => frame a 3 p) i
  have z0 : ∀ v : Fin 3 → ℝ, cross (fun a => frame a 0 p) v i = 0 := fun v => by simp [cross, frame_zero]
  have z1 : ∀ v : Fin 3 → ℝ, cross v (fun a => frame a 0 p) i = 0 := fun v => by simp [cross, frame_zero]
  rw [strength, coordPartial_breathing h, coordPartial_breathing h, c]
  have t := fun j => dframe_time i j p
  have u := fun l => dframe_zero l i p
  have f0 := frame_zero i p
  fin_cases μ <;> fin_cases ν <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, z0, z1, cross_self, t, u, f0, size, pick, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, if_true, if_false, Fin.isValue, one_ne_zero,
      Fin.reduceEq] <;> ring_nf
  · linear_combination (1 + φ (p 0)) * c1 + (1 + φ (p 0)) ^ 2 * w1
  · linear_combination -(1 + φ (p 0)) * c3 + (1 + φ (p 0)) ^ 2 * n'' - (1 + φ (p 0)) ^ 2 * w3
  · linear_combination -(1 + φ (p 0)) * c1 + (1 + φ (p 0)) ^ 2 * n - (1 + φ (p 0)) ^ 2 * w1
  · linear_combination (1 + φ (p 0)) * c2 + (1 + φ (p 0)) ^ 2 * w2
  · linear_combination (1 + φ (p 0)) * c3 + (1 + φ (p 0)) ^ 2 * w3
  · linear_combination -(1 + φ (p 0)) * c2 + (1 + φ (p 0)) ^ 2 * n' - (1 + φ (p 0)) ^ 2 * w2

/-- The volume of the closed universe. -/
theorem sqrt_det_flrw (ha : a (p 0) ≠ 0) : √|(flrw a 1 p).det| = a (p 0) ^ 4 / chart 1 p ^ 3 := by
  have n := chart_pos p
  have e : |(flrw a 1 p).det| = (a (p 0) ^ 4 / chart 1 p ^ 3) ^ 2 := by
    rw [flrw, Matrix.det_diagonal, Fin.prod_univ_four]
    simp only [if_true, one_ne_zero, if_false, Fin.reduceEq, Fin.isValue]
    rw [show -a (p 0) ^ 2 * (a (p 0) ^ 2 / chart 1 p ^ 2) * (a (p 0) ^ 2 / chart 1 p ^ 2) * (a (p 0) ^ 2 / chart 1 p ^ 2) = -(a (p 0) ^ 4 / chart 1 p ^ 3) ^ 2 by field_simp, abs_neg, abs_of_nonneg (sq_nonneg _)]
  rw [e, Real.sqrt_sq (by positivity)]

/-- **The size of the universe drops out**: the raised field does not know the scale factor. -/
theorem raised_breathing (ha : a (p 0) ≠ 0) (h : DifferentiableAt ℝ φ (p 0)) (i : Fin 3) (μ ν : Fin 4) :
    raised (flrw a 1) (breathing φ) i μ ν p = size (-(deriv φ (p 0) / chart 1 p)) (φ (p 0) ^ 2 - 1) μ ν * frame i (pick μ ν) p := by
  have n := chart_ne p
  simp only [raised, sqrt_det_flrw ha, inverseMetric_flrw ha n, strength_breathing h, Fin.sum_univ_four]
  fin_cases μ <;> fin_cases ν <;> simp [size, pick] <;> field_simp <;> ring

/-- **What is left of the Yang–Mills equations.** -/
theorem yangMills_residual {I : Set ℝ} (hI : IsOpen I) (ha : ∀ t ∈ I, a t ≠ 0) (hφ : ContDiffOn ℝ 2 φ I) (hp : p 0 ∈ I) (i : Fin 3) (ν : Fin 4) :
    ∑ μ, (coordPartial μ (raised (flrw a 1) (breathing φ) i μ ν) p + cross (fun b => breathing φ b μ p) (fun b => raised (flrw a 1) (breathing φ) b μ ν p) i) =
      -(deriv (deriv φ) (p 0) + 2 * φ (p 0) * (φ (p 0) ^ 2 - 1)) * (frame i ν p / chart 1 p) := by
  have n := chart_ne p
  have hw : DifferentiableAt ℝ (chart 1) p := (contDiff_chart 1 (m := 1)).differentiable (by norm_num) p
  have d1 : ∀ t ∈ I, DifferentiableAt ℝ φ t := fun t ht => (hφ.contDiffAt (hI.mem_nhds ht)).differentiableAt (by norm_num)
  have d2 : DifferentiableAt ℝ (deriv φ) (p 0) := (contDiffAt_deriv (hφ.contDiffAt (hI.mem_nhds hp))).differentiableAt (by norm_num)
  have near : ∀ᶠ q : Coord 4 in 𝓝 p, q 0 ∈ I := (continuous_apply (0 : Fin 4)).continuousAt.eventually (hI.mem_nhds hp)
  have cl : ∀ μ ν, raised (flrw a 1) (breathing φ) i μ ν =ᶠ[𝓝 p] fun q => size (-(deriv φ (q 0) / chart 1 q)) (φ (q 0) ^ 2 - 1) μ ν * frame i (pick μ ν) q := fun μ ν =>
    near.mono fun q hq => raised_breathing (ha _ hq) (d1 _ hq) i μ ν
  -- the two kinds of derivative
  have el : ∀ (s : ℝ) (l k : Fin 4), coordPartial l (fun q => s * (deriv φ (q 0) / chart 1 q) * frame i k q) p =
      s * ((if l = 0 then deriv (deriv φ) (p 0) else 0) * (frame i k p / chart 1 p) + deriv φ (p 0) * ((dframe l i k p * chart 1 p - frame i k p * (if l = 0 then 0 else p l / 2)) / chart 1 p ^ 2)) := fun s l k => by
    have e : (fun q => s * (deriv φ (q 0) / chart 1 q) * frame i k q) = fun q => s * (deriv φ (q 0) * (frame i k q / chart 1 q)) := by funext q; ring
    rw [e, coordPartial_const_mul, coordPartial_time_mul (h := fun q => frame i k q / chart 1 q) d2 (((contDiff_frame i k (m := 1)).div (contDiff_chart 1) chart_ne).differentiable (by norm_num) p), coordPartial_div (differentiableAt_frame i k p) hw n, coordPartial_frame, coordPartial_chart]
    congr 5; split_ifs <;> ring
  have mg : ∀ (s : ℝ) (l k : Fin 4), l ≠ 0 → coordPartial l (fun q => s * (φ (q 0) ^ 2 - 1) * frame i k q) p = s * ((φ (p 0) ^ 2 - 1) * dframe l i k p) := fun s l k hl => by
    have e : (fun q => s * (φ (q 0) ^ 2 - 1) * frame i k q) = fun q => s * ((fun t => φ t ^ 2 - 1) (q 0) * frame i k q) := by funext q; ring
    rw [e, coordPartial_const_mul, coordPartial_time_mul (((d1 _ hp).fun_pow 2).sub_const 1) (differentiableAt_frame i k p), if_neg hl, coordPartial_frame]; ring
  have cx : ∀ (s : ℝ) (j k : Fin 4), cross (fun b => breathing φ b j p) (fun b => s * frame b k p) i = (1 + φ (p 0)) * s * cross (fun b => frame b j p) (fun b => frame b k p) i := fun s j k => by
    simp only [cross, breathing]; ring
  have rb := fun b μ ν => raised_breathing (a := a) (φ := φ) (ha _ hp) (d1 _ hp) b μ ν
  simp only [rb, cx, coordPartial_congr (cl _ _), Fin.sum_univ_four]
  obtain ⟨w1, w2, w3⟩ := frame_wedge i p
  obtain ⟨c1, c2, c3⟩ := frame_curl i p
  have dv := frame_div i p
  have n1 := cross_antisymm (fun b => frame b 2 p) (fun b => frame b 1 p) i
  have n2 := cross_antisymm (fun b => frame b 3 p) (fun b => frame b 2 p) i
  have n3 := cross_antisymm (fun b => frame b 1 p) (fun b => frame b 3 p) i
  have z0 : ∀ v : Fin 3 → ℝ, cross (fun b => frame b 0 p) v i = 0 := fun v => by simp [cross, frame_zero]
  have t := fun j => dframe_time i j p
  have f0 := frame_zero i p
  have E1 : ∀ l k, coordPartial l (fun q => -(deriv φ (q 0) / chart 1 q) * frame i k q) p = _ := fun l k => by simpa only [neg_one_mul] using el (-1) l k
  have E2 : ∀ l k, coordPartial l (fun q => (deriv φ (q 0) / chart 1 q) * frame i k q) p = _ := fun l k => by simpa only [one_mul] using el 1 l k
  have M1 : ∀ l k, l ≠ 0 → coordPartial l (fun q => (φ (q 0) ^ 2 - 1) * frame i k q) p = _ := fun l k hl => by simpa only [one_mul] using mg 1 l k hl
  have M2 : ∀ l k, l ≠ 0 → coordPartial l (fun q => -(φ (q 0) ^ 2 - 1) * frame i k q) p = _ := fun l k hl => by simpa only [neg_one_mul] using mg (-1) l k hl
  have h1 : (1 : Fin 4) ≠ 0 := by decide
  have h2 : (2 : Fin 4) ≠ 0 := by decide
  have h3 : (3 : Fin 4) ≠ 0 := by decide
  fin_cases ν <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, size, pick, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, neg_neg, E1, E2, M1 _ _ h1, M1 _ _ h2, M1 _ _ h3, M2 _ _ h1, M2 _ _ h2, M2 _ _ h3,
      z0, cross_self, t, f0, ↓reduceIte, if_true, if_neg h1, if_neg h2, if_neg h3, mul_zero, zero_mul, add_zero, zero_add, zero_div, coordPartial_const, sub_zero]
  · have dv' : dframe 1 i 1 p * chart 1 p - frame i 1 p * (p 1 / 2) + (dframe 2 i 2 p * chart 1 p - frame i 2 p * (p 2 / 2)) + (dframe 3 i 3 p * chart 1 p - frame i 3 p * (p 3 / 2)) = 0 := by linear_combination dv
    linear_combination deriv φ (p 0) / chart 1 p ^ 2 * dv'
  · rw [w2, n2, w2]
    linear_combination (φ (p 0) ^ 2 - 1) * -c2
  · rw [w3, n3, w3]
    linear_combination (φ (p 0) ^ 2 - 1) * -c3
  · rw [w1, n1, w1]
    linear_combination (φ (p 0) ^ 2 - 1) * -c1

/-- **On every closed universe the field that is the same everywhere is a ball in a double well**: the Yang–Mills equations are `φ'' = −2 φ (φ² − 1)`, and the scale factor is not in them. -/
theorem yangMills_iff {I : Set ℝ} (hI : IsOpen I) (ha : ∀ t ∈ I, a t ≠ 0) (hφ : ContDiffOn ℝ 2 φ I) :
    IsYangMillsOn (flrw a 1) (breathing φ) (slab I 1) ↔ ∀ t ∈ I, deriv (deriv φ) t = -2 * φ t * (φ t ^ 2 - 1) := by
  constructor
  · intro h t ht
    have e := h _ (slab_origin ht 1) 0 1
    rw [yangMills_residual hI ha hφ (by simpa using ht)] at e
    have f : frame 0 1 ![t, 0, 0, 0] / chart 1 ![t, 0, 0, 0] = 1 := by simp [frame, turn, chart]
    rw [f] at e
    simp only [Matrix.cons_val_zero] at e
    linarith
  · intro h p hp i ν
    rw [yangMills_residual hI ha hφ hp.1, h _ hp.1]; ring

end RH.GaugeUniverse
