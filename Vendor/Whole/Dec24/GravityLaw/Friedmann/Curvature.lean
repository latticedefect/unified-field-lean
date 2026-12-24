import Vendor.Whole.Dec24.GravityLaw.Calculus
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp

/-!
# The curvature of the Friedmann–Lemaître–Robertson–Walker metric in conformal time

`flrw a K = a(η)² (−dη² + (dx² + dy² + dz²) / (1 + K (x² + y² + z²)/4)²)` on `ℝ⁴`, the slices being the space of constant
curvature `K` in its stereographic chart. The chart is the set `1 + K (x² + y² + z²)/4 ≠ 0`: all of `ℝ³` for `K ≥ 0`, and for
`K < 0` the ball and its exterior, each a copy of hyperbolic space. The metric is nondegenerate where `a ≠ 0`; the sign of `a` is free.

On the proof path: Boyle and Turok's polynomial `RH.SheetSwap.turning` is derived from the Einstein tensor computed here.
-/

set_option autoImplicit false

noncomputable section

namespace RH.GravityLaw.Friedmann

open scoped BigOperators Topology Matrix
open Filter RH.GravityLaw.Calculus

/-- The conformal factor `w = 1 + K (x² + y² + z²)/4` of the stereographic chart. -/
def chart (K : ℝ) (p : Coord 4) : ℝ := 1 + K / 4 * (p 1 ^ 2 + p 2 ^ 2 + p 3 ^ 2)

/-- The metric `a(η)² (−dη² + (dx² + dy² + dz²)/w²)`. -/
def flrw (a : ℝ → ℝ) (K : ℝ) : MetricField 4 := fun p =>
  Matrix.diagonal fun i => if i = 0 then -(a (p 0)) ^ 2 else a (p 0) ^ 2 / chart K p ^ 2

/-- The part of the chart over the conformal times in `I`. -/
def slab (I : Set ℝ) (K : ℝ) : Set (Coord 4) := {p | p 0 ∈ I ∧ chart K p ≠ 0}

theorem slab_origin {I : Set ℝ} {t : ℝ} (ht : t ∈ I) (K : ℝ) : (![t, 0, 0, 0] : Coord 4) ∈ slab I K := by
  refine ⟨by simpa using ht, by simp [chart]⟩

theorem slab_nonempty {I : Set ℝ} (hI : I.Nonempty) (K : ℝ) : (slab I K).Nonempty :=
  hI.elim fun _ ht => ⟨_, slab_origin ht K⟩

theorem contDiff_chart (K : ℝ) {m : WithTop ℕ∞} : ContDiff ℝ m (chart K) := by
  unfold chart
  fun_prop

theorem coordPartial_chart (K : ℝ) (l : Fin 4) (p : Coord 4) :
    coordPartial l (chart K) p = if l = 0 then 0 else K / 2 * p l := by
  have hd : ∀ j : Fin 4, DifferentiableAt ℝ (fun q : Coord 4 => q j) p := fun j => by fun_prop
  have h : ∀ j : Fin 4, coordPartial l (fun q : Coord 4 => q j ^ 2) p = 2 * p j * if l = j then 1 else 0 := by
    intro j
    rw [coordPartial_pow (hd j), coordPartial_coord]
    simp
  change coordPartial l (fun q => 1 + K / 4 * (q 1 ^ 2 + q 2 ^ 2 + q 3 ^ 2)) p = _
  rw [coordPartial_add (f := fun _ => (1 : ℝ)) (by fun_prop) (by fun_prop), coordPartial_const, coordPartial_const_mul,
    coordPartial_add (f := fun q => q 1 ^ 2 + q 2 ^ 2) (by fun_prop) (by fun_prop),
    coordPartial_add (f := fun q => q 1 ^ 2) (by fun_prop) (by fun_prop), h, h, h]
  fin_cases l <;> simp <;> ring

/-! ## The metric as a diagonal exponential -/

/-- The signs `(−, +, +, +)`. -/
def sgn (i : Fin 4) : ℝ := if i = 0 then -1 else 1

theorem sgn_or (i : Fin 4) : sgn i = 1 ∨ sgn i = -1 := by
  by_cases h : i = 0 <;> simp [sgn, h]

/-- The exponents `f₀ = log a`, `f_i = log a − log w`. -/
def expo (a : ℝ → ℝ) (K : ℝ) (i : Fin 4) (p : Coord 4) : ℝ :=
  Real.log (a (p 0)) - if i = 0 then 0 else Real.log (chart K p)

theorem exp_two_log {x : ℝ} (hx : x ≠ 0) : Real.exp (2 * Real.log x) = x ^ 2 := by
  rw [two_mul, Real.exp_add, Real.exp_log_eq_abs hx, ← sq, sq_abs]

theorem flrw_eq_diagExp {a : ℝ → ℝ} {K : ℝ} {p : Coord 4} (ha : a (p 0) ≠ 0) (hw : chart K p ≠ 0) :
    flrw a K p = diagExp sgn (expo a K) p := by
  unfold flrw diagExp
  congr 1
  funext i
  by_cases h : i = 0
  · simp [h, sgn, expo, exp_two_log ha]
  · simp [h, sgn, expo, mul_sub, Real.exp_sub, exp_two_log ha, exp_two_log hw]

section Local

variable {a : ℝ → ℝ} {K : ℝ} {p : Coord 4}

theorem eventually_ne (hc : ContinuousAt a (p 0)) (ha : a (p 0) ≠ 0) (hw : chart K p ≠ 0) :
    ∀ᶠ q in 𝓝 p, a (q 0) ≠ 0 ∧ chart K q ≠ 0 := by
  have h1 : ContinuousAt (fun q : Coord 4 => a (q 0)) p :=
    ContinuousAt.comp (f := fun q : Coord 4 => q 0) hc (continuous_apply 0).continuousAt
  exact (h1.eventually_ne ha).and ((contDiff_chart K (m := 0)).continuous.continuousAt.eventually_ne hw)

theorem flrw_eventuallyEq (hc : ContinuousAt a (p 0)) (ha : a (p 0) ≠ 0) (hw : chart K p ≠ 0) :
    flrw a K =ᶠ[𝓝 p] diagExp sgn (expo a K) :=
  (eventually_ne hc ha hw).mono fun _ hq => flrw_eq_diagExp hq.1 hq.2

/-- The metric has one negative and three positive directions wherever `a ≠ 0` in the chart. -/
theorem flrw_isLorentzianAt (ha : a (p 0) ≠ 0) (hw : chart K p ≠ 0) : IsLorentzianAt (flrw a K) p := by
  have h := isLorentzianAt_diagExp (e := sgn) (f := expo a K) 0 (fun i => rfl) p
  unfold IsLorentzianAt at h ⊢
  rwa [flrw_eq_diagExp ha hw]

theorem contDiffAt_expo (hd : ContDiffAt ℝ 2 a (p 0)) (ha : a (p 0) ≠ 0) (hw : chart K p ≠ 0) (i : Fin 4) :
    ContDiffAt ℝ 2 (expo a K i) p := by
  have h1 : ContDiffAt ℝ 2 (fun q : Coord 4 => Real.log (a (q 0))) p :=
    contDiffAt_time (u := fun t => Real.log (a t)) (hd.log ha)
  have h2 : ContDiffAt ℝ 2 (fun q : Coord 4 => Real.log (chart K q)) p := (contDiff_chart K).contDiffAt.log hw
  unfold expo
  by_cases h : i = 0
  · simpa [h] using h1
  · simpa [h] using h1.sub h2

theorem deriv_log_scale (hd : DifferentiableAt ℝ a (p 0)) (ha : a (p 0) ≠ 0) :
    deriv (fun t => Real.log (a t)) (p 0) = deriv a (p 0) / a (p 0) :=
  (hd.hasDerivAt.log ha).deriv

theorem coordPartial_expo (hd : DifferentiableAt ℝ a (p 0)) (ha : a (p 0) ≠ 0) (hw : chart K p ≠ 0) (l i : Fin 4) :
    coordPartial l (expo a K i) p =
      (if l = 0 then deriv a (p 0) / a (p 0) else 0) -
        if i = 0 then 0 else (if l = 0 then 0 else K / 2 * p l) / chart K p := by
  have h1 : DifferentiableAt ℝ (fun q : Coord 4 => Real.log (a (q 0))) p :=
    DifferentiableAt.comp (f := fun q : Coord 4 => q 0) (g := fun t => Real.log (a t)) p (hd.log ha)
      (differentiableAt_apply 0 p)
  have hw1 : DifferentiableAt ℝ (chart K) p := (contDiff_chart K (m := 1)).differentiable (by norm_num) p
  have h3 : coordPartial l (fun q : Coord 4 => Real.log (a (q 0))) p =
      if l = 0 then deriv a (p 0) / a (p 0) else 0 := by
    rw [coordPartial_coord_fun (fun t => Real.log (a t)) l 0 p, deriv_log_scale hd ha]
  have h4 : coordPartial l (fun q => Real.log (chart K q)) p =
      (if l = 0 then 0 else K / 2 * p l) / chart K p := by
    rw [coordPartial_real_comp (Real.differentiableAt_log hw) hw1, Real.deriv_log, coordPartial_chart]
    ring
  by_cases h : i = 0
  · simp only [h, if_true, sub_zero]
    rw [← h3]
    congr 1
    funext q
    simp [expo]
  · simp only [h, if_false]
    rw [← h3, ← h4, ← coordPartial_sub h1 (hw1.log hw)]
    congr 1
    funext q
    simp [expo, h]

theorem coordPartial_coordPartial_expo (hd : ContDiffAt ℝ 2 a (p 0)) (ha : a (p 0) ≠ 0) (hw : chart K p ≠ 0)
    (m l i : Fin 4) :
    coordPartial m (coordPartial l (expo a K i)) p =
      (if l = 0 then if m = 0 then
        (deriv (deriv a) (p 0) * a (p 0) - deriv a (p 0) ^ 2) / a (p 0) ^ 2 else 0 else 0) -
        if i = 0 then 0 else if l = 0 then 0 else
          (K / 2 * (if m = l then 1 else 0) * chart K p - K / 2 * p l * (if m = 0 then 0 else K / 2 * p m)) /
            chart K p ^ 2 := by
  have hd1 : DifferentiableAt ℝ a (p 0) := hd.differentiableAt (by norm_num)
  have hdd : DifferentiableAt ℝ (deriv a) (p 0) := by
    have h : ContDiffAt ℝ 1 (deriv a) (p 0) := by
      have h2 := hd.fderiv_right (m := 1) (by norm_num)
      exact h2.clm_apply contDiffAt_const
    exact h.differentiableAt (by norm_num)
  have hdq : ∀ᶠ q in 𝓝 p, DifferentiableAt ℝ a (q 0) := by
    have h := (hd.eventually (by simp)).mono fun t ht => ht.differentiableAt (n := 2) (by norm_num)
    exact (continuous_apply (0 : Fin 4)).continuousAt.eventually h
  have hev : coordPartial l (expo a K i) =ᶠ[𝓝 p] fun q =>
      (if l = 0 then deriv a (q 0) / a (q 0) else 0) -
        if i = 0 then 0 else (if l = 0 then 0 else K / 2 * q l) / chart K q :=
    ((eventually_ne hd1.continuousAt ha hw).and hdq).mono fun q hq => coordPartial_expo hq.2 hq.1.1 hq.1.2 l i
  have hw1 : DifferentiableAt ℝ (chart K) p := (contDiff_chart K (m := 1)).differentiable (by norm_num) p
  rw [coordPartial_congr hev]
  by_cases hl : l = 0
  · subst hl
    simp only [if_true, zero_div, ite_self, sub_zero]
    have hq : deriv (fun t => deriv a t / a t) (p 0) =
        (deriv (deriv a) (p 0) * a (p 0) - deriv a (p 0) * deriv a (p 0)) / a (p 0) ^ 2 :=
      (hdd.hasDerivAt.div hd1.hasDerivAt ha).deriv
    rw [coordPartial_coord_fun (fun t => deriv a t / a t) m 0 p, hq]
    simp only [sq]
  · simp only [hl, if_false, zero_sub]
    rw [coordPartial_neg]
    by_cases hi : i = 0
    · simp [hi]
    · simp only [hi, if_false]
      rw [coordPartial_div (f := fun q => K / 2 * q l) (by fun_prop) hw1 hw, coordPartial_const_mul,
        coordPartial_coord, coordPartial_chart]

theorem ratio_expo (hw : chart K p ≠ 0) (l j : Fin 4) :
    ratio sgn (expo a K) l j p =
      sgn l * sgn j * ((if l = 0 then 1 else chart K p ^ 2) / (if j = 0 then 1 else chart K p ^ 2)) := by
  unfold ratio expo
  congr 1
  have h1 : ∀ i : Fin 4, Real.exp (2 * if i = 0 then 0 else Real.log (chart K p)) =
      if i = 0 then 1 else chart K p ^ 2 := by
    intro i
    by_cases hi : i = 0 <;> simp [hi, exp_two_log hw]
  rw [← h1, ← h1, ← Real.exp_sub]
  congr 1
  ring

/-! ## The Ricci tensor -/

/-- The Ricci tensor of the metric: `R₀₀ = −3 (a a'' − a'²)/a²`, `R_ij = (a a'' + a'² + 2 K a²)/a² · δ_ij/w²`, and no other
component. -/
theorem ricci_flrw (hd : ContDiffAt ℝ 2 a (p 0)) (ha : a (p 0) ≠ 0) (hw : chart K p ≠ 0) (k j : Fin 4) :
    ricci (flrw a K) k j p = if k = j then
      if k = 0 then -3 * (a (p 0) * deriv (deriv a) (p 0) - deriv a (p 0) ^ 2) / a (p 0) ^ 2
      else (a (p 0) * deriv (deriv a) (p 0) + deriv a (p 0) ^ 2 + 2 * K * a (p 0) ^ 2) /
        (a (p 0) ^ 2 * chart K p ^ 2) else 0 := by
  have hd1 : DifferentiableAt ℝ a (p 0) := hd.differentiableAt (by norm_num)
  rw [ricci_congr (flrw_eventuallyEq hd1.continuousAt ha hw), ricci_diagExp sgn_or (contDiffAt_expo hd ha hw)]
  simp only [coordPartial_coordPartial_expo hd ha hw, coordPartial_expo hd1 ha hw, ratio_expo hw, Fin.sum_univ_four]
  have hW : chart K p = 1 + K / 4 * (p 1 ^ 2 + p 2 ^ 2 + p 3 ^ 2) := rfl
  generalize chart K p = w at hw hW ⊢
  generalize a (p 0) = A at ha ⊢
  generalize deriv (deriv a) (p 0) = A2
  generalize deriv a (p 0) = A1
  fin_cases k <;> fin_cases j <;> simp [sgn] <;> field_simp <;> (try rw [hW]) <;> ring

/-- The components of the inverse metric. -/
theorem inverseMetric_flrw (ha : a (p 0) ≠ 0) (hw : chart K p ≠ 0) (i j : Fin 4) :
    inverseMetric (flrw a K) p i j =
      if i = j then if i = 0 then -(1 / a (p 0) ^ 2) else chart K p ^ 2 / a (p 0) ^ 2 else 0 := by
  have h := inverseMetric_diagonal_apply (p := p)
    (d := fun (q : Coord 4) (i : Fin 4) => if i = 0 then -(a (q 0)) ^ 2 else a (q 0) ^ 2 / chart K q ^ 2)
    (fun i => by by_cases h : i = 0 <;> simp [h, ha, hw]) i j
  refine h.trans ?_
  by_cases hij : i = j
  · by_cases hi : i = 0
    · subst hij
      rw [if_pos rfl, if_pos rfl, if_pos hi, if_pos hi, inv_neg, one_div]
    · subst hij
      rw [if_pos rfl, if_pos rfl, if_neg hi, if_neg hi, inv_div]
  · simp [hij]

theorem flrw_apply (i j : Fin 4) :
    flrw a K p i j = if i = j then if i = 0 then -(a (p 0)) ^ 2 else a (p 0) ^ 2 / chart K p ^ 2 else 0 := by
  simp [flrw, Matrix.diagonal_apply]

/-- The scalar curvature `R = 6 (a'' + K a)/a³`. -/
theorem scalarCurvature_flrw (hd : ContDiffAt ℝ 2 a (p 0)) (ha : a (p 0) ≠ 0) (hw : chart K p ≠ 0) :
    scalarCurvature (flrw a K) p = 6 * (deriv (deriv a) (p 0) + K * a (p 0)) / a (p 0) ^ 3 := by
  simp only [scalarCurvature, ricci_flrw hd ha hw, inverseMetric_flrw ha hw, Fin.sum_univ_four]
  simp
  field_simp
  ring

/-- **The Einstein tensor of the metric**: `G₀₀ = 3 (a'² + K a²)/a²`,
`G_ij = −(2 a a'' − a'² + K a²)/a² · δ_ij/w²`, and no other component. -/
theorem einsteinTensor_flrw (hd : ContDiffAt ℝ 2 a (p 0)) (ha : a (p 0) ≠ 0) (hw : chart K p ≠ 0) (k j : Fin 4) :
    einsteinTensor (flrw a K) k j p = if k = j then
      if k = 0 then 3 * (deriv a (p 0) ^ 2 + K * a (p 0) ^ 2) / a (p 0) ^ 2
      else -(2 * a (p 0) * deriv (deriv a) (p 0) - deriv a (p 0) ^ 2 + K * a (p 0) ^ 2) /
        (a (p 0) ^ 2 * chart K p ^ 2) else 0 := by
  rw [einsteinTensor, ricci_flrw hd ha hw, scalarCurvature_flrw hd ha hw, flrw_apply]
  by_cases hkj : k = j
  · by_cases hk : k = 0
    · simp only [hkj, if_true, hkj ▸ hk]
      field_simp
      ring
    · have hj : ¬ j = 0 := hkj ▸ hk
      simp only [hkj, if_true, hj, if_false]
      field_simp
      ring
  · simp [hkj]

end Local

end RH.GravityLaw.Friedmann
