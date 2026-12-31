import Vendor.Whole.Dec30.ThesisDirac.WaysRicci
import Vendor.Whole.Dec24.GravityLaw.Linearised.Variation
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# The curvature of the ways is the Ricci tensor of the tree

Twenty-ninth file of the folder. `WaysRicci.lean` has the linear Ricci tensor written out by hand, as `ricTwo`. Here it is joined to the tensor the tree already has.

* **`wayCurv_is_linRicci`**: put on every way the integral of `h(w, w)` along it, `h` a quadratic field of symmetric matrices. The curvature of the way `v` from the site 0 is `Ric(v, v) − ⅓ R g(v, v)`, where `Ric` is `RH.GravityLaw.Linearised.linRicci` around the metric 1, the first derivative of the Ricci tensor of the metric `1 + ε h`.
* `road_is_integral`: `roadField` is that integral. `bent_second`, `linRicci_bent`: the second derivatives and the tensor of the field.

**What it teaches.** The number that 29 ways of the lattice give, with no derivative in it, and the tensor that differential geometry gives, are the same.

**Triviality check.** Reordering of finite sums. The content is in `wayCurv_is_ricci`; what is gained is that "Ricci" is no longer a name for a formula of this folder.
-/

set_option autoImplicit false

noncomputable section

namespace RH.ThesisDirac

attribute [-instance] Classical.decEq Classical.propDecidable

/-! ## It is the Ricci tensor of the tree -/

section Joined

open RH.GravityLaw RH.GravityLaw.Linearised

/-- The field `h_ab(y) = Σ q_abcd y_c y_d` in smooth space. -/
def bentMetric (q : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ) : MetricField 4 := fun y => Matrix.of fun a b => ∑ c, ∑ d, q a b c d * (y c * y d)

/-- `roadField` is the integral of `h(w, w)` along the way `w` from `y`. -/
theorem road_is_integral (q : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ) (y w : Fin 4 → ℤ) :
    ∫ s in (0 : ℝ)..1, ThesisDirac.quad (bentMetric q fun i => (y i : ℝ) + s * w i) w = roadField q y w := by
  have c : ∀ a b c d : Fin 4, Continuous fun s : ℝ => q a b c d * (((y c : ℝ) + s * w c) * (y d + s * w d)) * ((w a : ℝ) * w b) := fun a b c d => by fun_prop
  have poly : ∀ A B C : ℝ, ∫ s in (0 : ℝ)..1, (A + B * s + C * s ^ 2) = A + B / 2 + C / 3 := fun A B C => by
    rw [intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; fun_prop) (by apply Continuous.intervalIntegrable; fun_prop), intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; fun_prop) (by apply Continuous.intervalIntegrable; fun_prop)]
    rw [intervalIntegral.integral_const_mul B fun x : ℝ => x, intervalIntegral.integral_const_mul C fun x : ℝ => x ^ 2, integral_id, integral_pow, intervalIntegral.integral_const, smul_eq_mul]; norm_num; ring
  have one : ∀ a b c d : Fin 4, ∫ s in (0 : ℝ)..1, q a b c d * (((y c : ℝ) + s * w c) * (y d + s * w d)) * ((w a : ℝ) * w b) = q a b c d * ((w a : ℝ) * w b * (((y c : ℝ) + w c / 2) * (y d + w d / 2) + w c * w d / 12)) := fun a b c d => by
    have e : (fun s : ℝ => q a b c d * (((y c : ℝ) + s * w c) * (y d + s * w d)) * ((w a : ℝ) * w b)) = fun s : ℝ => q a b c d * ((w a : ℝ) * w b) * ((y c : ℝ) * y d) + q a b c d * ((w a : ℝ) * w b) * ((y c : ℝ) * w d + w c * y d) * s + q a b c d * ((w a : ℝ) * w b) * ((w c : ℝ) * w d) * s ^ 2 := by funext s; ring
    rw [e, poly]; ring
  simp only [ThesisDirac.quad, bentMetric, Matrix.of_apply, Finset.sum_mul, roadField]
  rw [intervalIntegral.integral_finsetSum fun a _ => (continuous_finsetSum _ fun b _ => continuous_finsetSum _ fun e _ => continuous_finsetSum _ fun d _ => c a b e d).intervalIntegrable _ _]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [intervalIntegral.integral_finsetSum fun b _ => (continuous_finsetSum _ fun e _ => continuous_finsetSum _ fun d _ => c a b e d).intervalIntegrable _ _]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [intervalIntegral.integral_finsetSum fun e _ => (continuous_finsetSum _ fun d _ => c a b e d).intervalIntegrable _ _]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [intervalIntegral.integral_finsetSum fun d _ => (c a b e d).intervalIntegrable _ _]
  exact Finset.sum_congr rfl fun d _ => one a b e d

/-- The second derivatives of the field. -/
theorem bent_second (q : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ) (a b m k : Fin 4) (p : Coord 4) : coordPartial m (coordPartial k fun y => bentMetric q y a b) p = q a b m k + q a b k m := by
  have pr : ∀ (i : Fin 4) (x : Coord 4), HasFDerivAt (fun y : Coord 4 => y i) (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) i) x := fun i x => (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) i).hasFDerivAt
  have one : (coordPartial k fun y : Coord 4 => bentMetric q y a b) = fun y => ∑ c, (q a b k c + q a b c k) * y c := by
    funext y
    have h : HasFDerivAt (fun y : Coord 4 => bentMetric q y a b) (∑ c, ∑ d, q a b c d • (y c • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) d + y d • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) c)) y := by
      simp only [bentMetric, Matrix.of_apply]
      exact HasFDerivAt.fun_sum fun c _ => HasFDerivAt.fun_sum fun d _ => ((pr c y).mul (pr d y)).const_mul _
    rw [coordPartial, h.fderiv]
    simp only [_root_.sum_apply, ContinuousLinearMap.smul_apply, ContinuousLinearMap.add_apply, ContinuousLinearMap.proj_apply, smul_eq_mul, Pi.single_apply, mul_add, mul_ite, mul_one, mul_zero, Finset.sum_add_distrib, add_mul]
    rw [add_comm]; congr 1
    · rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun d _ => by simp
    · exact Finset.sum_congr rfl fun c _ => by simp
  have h : HasFDerivAt (fun y : Coord 4 => ∑ c, (q a b k c + q a b c k) * y c) (∑ c, (q a b k c + q a b c k) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) c) p := HasFDerivAt.fun_sum fun c _ => (pr c p).const_mul _
  rw [one, coordPartial, h.fderiv]
  simp only [_root_.sum_apply, ContinuousLinearMap.smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul, Pi.single_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true]; ring

/-- The tree's linear Ricci tensor of the field, around the metric 1. -/
theorem linRicci_bent (q : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ) (k j : Fin 4) (p : Coord 4) :
    linRicci 1 (bentMetric q) k j p = 1 / 2 * ∑ a, ((q a j a k + q a j k a) + (q a k a j + q a k j a) - (q k j a a + q k j a a) - (q a a k j + q a a j k)) := by
  rw [linRicci]; congr 1; refine Finset.sum_congr rfl fun a _ => ?_
  rw [inv_one, Finset.sum_eq_single a (fun b _ h => by rw [Matrix.one_apply_ne (Ne.symm h), zero_mul]) (fun h => absurd (Finset.mem_univ a) h), Matrix.one_apply_eq, one_mul]
  simp only [bent_second]

/-- **The curvature of a way is the Ricci tensor of the tree.** Put on every way the integral of `h(w, w)` along it, for a metric `1 + h` with `h` a quadratic field, symmetric. The curvature of the way `v` is `Ric(v, v) − ⅓ R g(v, v)`, with `Ric` the first-order Ricci tensor `linRicci`, which is the derivative of the Ricci tensor of the metric (`hasDerivAt_ricci`). -/
theorem wayCurv_is_linRicci {q : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ} (hq : ∀ a b c d, q a b c d = q b a c d) {v : Fin 4 → ℤ} (hv : v ∈ ways) :
    wayCurv (fun y w => ∫ s in (0 : ℝ)..1, ThesisDirac.quad (bentMetric q fun i => (y i : ℝ) + s * w i) w) 0 v
      = ∑ k, ∑ j, (v k : ℝ) * v j * linRicci 1 (bentMetric q) k j 0 - 2 / 3 * ∑ k, linRicci 1 (bentMetric q) k k 0 := by
  have f : (fun y w => ∫ s in (0 : ℝ)..1, ThesisDirac.quad (bentMetric q fun i => (y i : ℝ) + s * w i) w) = roadField q := by funext y w; exact road_is_integral q y w
  rw [f, wayCurv_is_ricci q hv]
  let d : Fin 4 → Fin 4 → ℝ := fun i j => if i = j then 1 else 0
  let A := ∑ k, ∑ j, ∑ a, q a k a j * ((v k : ℝ) * v j)
  let B := ∑ k, ∑ j, ∑ a, q a k j a * ((v k : ℝ) * v j)
  let C := ∑ k, ∑ j, ∑ a, q k j a a * ((v k : ℝ) * v j)
  let E := ∑ k, ∑ j, ∑ a, q a a k j * ((v k : ℝ) * v j)
  have t1 : ∑ a, ∑ b, ∑ c, ∑ e, q a b c e * ((v a : ℝ) * v e * d b c) = A := by
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_congr rfl fun b _ => Finset.sum_comm, Finset.sum_comm]
    exact Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun b _ => by simp [d, hq a b]
  have t2 : ∑ a, ∑ b, ∑ c, ∑ e, q a b c e * ((v a : ℝ) * v c * d b e) = B := by
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun b _ => by simp [d, hq a b]
  have t3 : ∑ a, ∑ b, ∑ c, ∑ e, q a b c e * ((v b : ℝ) * v e * d a c) = A := by
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun b _ => ?_
    rw [Finset.sum_congr rfl fun a _ => Finset.sum_comm, Finset.sum_comm]
    exact Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun a _ => by simp [d]
  have t4 : ∑ a, ∑ b, ∑ c, ∑ e, q a b c e * ((v b : ℝ) * v c * d a e) = B := by
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun b _ => ?_
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun a _ => by simp [d]
  have t5 : ∑ a, ∑ b, ∑ c, ∑ e, q a b c e * ((v a : ℝ) * v b * d c e) = C :=
    Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun c _ => by simp [d]
  have t6 : ∑ a, ∑ b, ∑ c, ∑ e, q a b c e * ((v c : ℝ) * v e * d a b) = E := by
    have : ∀ a, ∑ b, ∑ c, ∑ e, q a b c e * ((v c : ℝ) * v e * d a b) = ∑ c, ∑ e, q a a c e * ((v c : ℝ) * v e) := fun a => by
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun c _ => ?_
      rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun e _ => by simp [d]
    rw [Finset.sum_congr rfl fun a _ => this a, Finset.sum_comm]; exact Finset.sum_congr rfl fun c _ => Finset.sum_comm
  have w1 : ∑ k, ∑ j, ∑ a, q a j a k * ((v k : ℝ) * v j) = A := by
    rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by rw [mul_comm (v _ : ℝ)]
  have w2 : ∑ k, ∑ j, ∑ a, q a j k a * ((v k : ℝ) * v j) = B := by
    rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by rw [mul_comm (v _ : ℝ)]
  have w3 : ∑ k, ∑ j, ∑ a, q a a j k * ((v k : ℝ) * v j) = E := by
    rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by rw [mul_comm (v _ : ℝ)]
  have left : ∑ a, ∑ b, ∑ c, ∑ e, q a b c e * ((ricTwo v a b c e : ℝ) / 2) = 1 / 2 * (A + B + A + B) - C - E := by
    rw [← t5, ← t6]; nth_rw 1 [← t1]; nth_rw 1 [← t2]; nth_rw 1 [← t3]; nth_rw 1 [← t4]
    simp only [← Finset.sum_add_distrib, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun e _ => ?_
    simp only [ricTwo, d]; push_cast; ring
  have right : ∑ k, ∑ j, (v k : ℝ) * v j * linRicci 1 (bentMetric q) k j 0 = 1 / 2 * (A + B + A + B) - C - E := by
    have : 1 / 2 * (A + B + A + B) - C - E = 1 / 2 * (A + B + A + B - 2 * C - E - E) := by ring
    rw [this]; nth_rw 1 [← w1]; nth_rw 1 [← w2]; nth_rw 1 [← w3]
    simp only [A, B, C, E, linRicci_bent, ← Finset.sum_add_distrib, Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun a _ => by ring
  have scal : ∑ a, ∑ b, ∑ c, ∑ e, q a b c e * (scalOne a b c e : ℝ) = ∑ k, linRicci 1 (bentMetric q) k k 0 := by
    have u1 : ∑ a, ∑ b, ∑ c, ∑ e, q a b c e * (d a c * d b e) = ∑ k, ∑ a, q a k a k := by
      rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun a _ => by simp [d]
    have u2 : ∑ a, ∑ b, ∑ c, ∑ e, q a b c e * (d a e * d b c) = ∑ k, ∑ a, q a k k a := by
      rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun a _ => by simp [d]
    have u3 : ∑ a, ∑ b, ∑ c, ∑ e, q a b c e * (d a b * d c e) = ∑ k, ∑ a, q k k a a := by
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun c _ => by simp [d]
    have u4 : ∑ k, ∑ a, q a a k k = ∑ k, ∑ a, q k k a a := Finset.sum_comm
    have l : ∑ a, ∑ b, ∑ c, ∑ e, q a b c e * (scalOne a b c e : ℝ) = ∑ k, ∑ a, q a k a k + ∑ k, ∑ a, q a k k a - 2 * ∑ k, ∑ a, q k k a a := by
      rw [← u1, ← u2, ← u3]
      simp only [← Finset.sum_add_distrib, Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun e _ => ?_
      simp only [scalOne, d]; push_cast; ring
    have r : ∑ k, linRicci 1 (bentMetric q) k k 0 = ∑ k, ∑ a, q a k a k + ∑ k, ∑ a, q a k k a - ∑ k, ∑ a, q k k a a - ∑ k, ∑ a, q a a k k := by
      simp only [linRicci_bent, ← Finset.sum_add_distrib, Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun a _ => by ring
    rw [l, r, u4]; ring
  rw [left, right, scal]

end Joined

end RH.ThesisDirac
