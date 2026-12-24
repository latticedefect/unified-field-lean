import Vendor.Whole.Dec24.GravityLaw.Gowdy.Homogeneous
import Vendor.Whole.Dec24.GravityLaw.Gowdy.Solution
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# A vacuum Gowdy space-time that depends on `θ`

* `mode τ = ∫_0^{2π} cos(e^(−τ) sin φ) dφ`, which solves `f'' = −e^(−2τ) f` (`hasDerivAt_mode`, `hasDerivAt_modeD`).
* `wavy_isVacuum`: `P = vτ + f(τ) cos θ`, `Q = 0`, `λ = v²τ + 2 v f cos θ + f f' cos² θ − ½(f'² + e^(−2τ) f²)` solves
  Einstein's vacuum equations at every point of `ℝ⁴`; `wavy_isGowdySolution` says it meets the hypotheses of the
  decoupling theorems with period `2π`; `wavy_depends` says it depends on `θ`.

On the proof path: the decoupling theorems apply to space-times in which the points of the circle differ.
-/

set_option autoImplicit false

noncomputable section

namespace RH.GravityLaw.Gowdy

open RH.GravityLaw RH.GravityLaw.Calculus
open scoped BigOperators Topology
open Filter Set MeasureTheory

/-! ## 1. The mode -/

/-- `∫_0^{2π} cos(e^(−τ) sin φ) dφ`. -/
def mode (t : ℝ) : ℝ := ∫ φ in (0 : ℝ)..(2 * Real.pi), Real.cos (Real.exp (-t) * Real.sin φ)

/-- The derivative of `mode`. -/
def modeD (t : ℝ) : ℝ :=
  ∫ φ in (0 : ℝ)..(2 * Real.pi), Real.exp (-t) * Real.sin φ * Real.sin (Real.exp (-t) * Real.sin φ)

theorem hasDerivAt_arg (φ t : ℝ) :
    HasDerivAt (fun s => Real.exp (-s) * Real.sin φ) (-(Real.exp (-t) * Real.sin φ)) t :=
  ((hasDerivAt_exp_neg t).mul_const _).congr_deriv (by ring)

theorem abs_arg_le {φ s t : ℝ} (hs : t - 1 < s) : |Real.exp (-s) * Real.sin φ| ≤ Real.exp (1 - t) := by
  rw [abs_mul, abs_of_pos (Real.exp_pos _)]
  exact (mul_le_of_le_one_right (Real.exp_pos _).le (Real.abs_sin_le_one φ)).trans (Real.exp_le_exp.2 (by linarith))

theorem hasDerivAt_mode (t : ℝ) : HasDerivAt mode (modeD t) t := by
  refine (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume)
    (F := fun s φ => Real.cos (Real.exp (-s) * Real.sin φ))
    (F' := fun s φ => Real.exp (-s) * Real.sin φ * Real.sin (Real.exp (-s) * Real.sin φ))
    (s := Ioi (t - 1)) (bound := fun _ => Real.exp (1 - t)) (Ioi_mem_nhds (by linarith)) ?_ ?_ ?_ ?_
    (continuous_const.intervalIntegrable _ _) ?_).2
  · exact Eventually.of_forall fun s => (by fun_prop : Continuous _).aestronglyMeasurable
  · exact (by fun_prop : Continuous _).intervalIntegrable _ _
  · exact (by fun_prop : Continuous _).aestronglyMeasurable
  · refine Eventually.of_forall fun φ _ s hs => ?_
    rw [Real.norm_eq_abs, abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) (Real.abs_sin_le_one _)).trans (abs_arg_le hs)
  · refine Eventually.of_forall fun φ _ s _ => ?_
    exact (hasDerivAt_arg φ s).cos.congr_deriv (by ring)

/-- **`f'' = −e^(−2τ) f`.** -/
theorem hasDerivAt_modeD (t : ℝ) : HasDerivAt modeD (-(Real.exp (-2 * t) * mode t)) t := by
  have h := (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume) (x₀ := t)
    (a := 0) (b := 2 * Real.pi)
    (F := fun s φ => Real.exp (-s) * Real.sin φ * Real.sin (Real.exp (-s) * Real.sin φ))
    (F' := fun s φ => -(Real.exp (-s) * Real.sin φ) * Real.sin (Real.exp (-s) * Real.sin φ) -
      (Real.exp (-s) * Real.sin φ) ^ 2 * Real.cos (Real.exp (-s) * Real.sin φ))
    (s := Ioi (t - 1)) (bound := fun _ => Real.exp (1 - t) + Real.exp (1 - t) ^ 2) (Ioi_mem_nhds (by linarith))
    (Eventually.of_forall fun s => (by fun_prop : Continuous _).aestronglyMeasurable)
    ((by fun_prop : Continuous _).intervalIntegrable _ _) (by fun_prop : Continuous _).aestronglyMeasurable
    (Eventually.of_forall fun φ _ s hs => by
      have h1 := abs_arg_le (φ := φ) hs
      rw [Real.norm_eq_abs]
      refine (abs_sub _ _).trans (add_le_add ?_ ?_)
      · rw [abs_mul, abs_neg]
        exact (mul_le_of_le_one_right (abs_nonneg _) (Real.abs_sin_le_one _)).trans h1
      · rw [abs_mul, abs_pow]
        exact (mul_le_of_le_one_right (by positivity) (Real.abs_cos_le_one _)).trans
          (pow_le_pow_left₀ (abs_nonneg _) h1 2))
    (continuous_const.intervalIntegrable _ _)
    (Eventually.of_forall fun φ _ s _ => by
      have k := hasDerivAt_arg φ s
      exact (k.mul k.sin).congr_deriv (by ring))).2
  refine h.congr_deriv ?_
  set S := Real.exp (-t) with hS
  have hparts : ∫ φ in (0 : ℝ)..(2 * Real.pi), (-(S * Real.sin φ) * Real.sin (S * Real.sin φ) +
      (S * Real.cos φ) ^ 2 * Real.cos (S * Real.sin φ)) = 0 := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun φ => S * Real.cos φ * Real.sin (S * Real.sin φ))
      (fun φ _ => by
        have k1 := (Real.hasDerivAt_cos φ).const_mul S
        have k2 := ((Real.hasDerivAt_sin φ).const_mul S).sin
        exact (k1.mul k2).congr_deriv (by ring))
      ((by fun_prop : Continuous _).intervalIntegrable _ _)]
    simp
  have hsplit : ∀ φ, -(S * Real.sin φ) * Real.sin (S * Real.sin φ) - (S * Real.sin φ) ^ 2 * Real.cos (S * Real.sin φ) =
      (-(S * Real.sin φ) * Real.sin (S * Real.sin φ) + (S * Real.cos φ) ^ 2 * Real.cos (S * Real.sin φ)) -
        S ^ 2 * Real.cos (S * Real.sin φ) := fun φ => by
    linear_combination (-S ^ 2 * Real.cos (S * Real.sin φ)) * Real.sin_sq_add_cos_sq φ
  simp only [hsplit]
  rw [intervalIntegral.integral_sub ((by fun_prop : Continuous _).intervalIntegrable _ _)
    ((by fun_prop : Continuous _).intervalIntegrable _ _), hparts, intervalIntegral.integral_const_mul, exp_neg_two]
  simp only [mode, hS]; ring

theorem deriv_mode : deriv mode = modeD := funext fun t => (hasDerivAt_mode t).deriv
theorem deriv_modeD : deriv modeD = fun t => -(Real.exp (-2 * t) * mode t) := funext fun t => (hasDerivAt_modeD t).deriv

theorem contDiff_mode : ContDiff ℝ 3 mode ∧ ContDiff ℝ 2 modeD := by
  have d0 : Differentiable ℝ mode := fun t => (hasDerivAt_mode t).differentiableAt
  have d1 : Differentiable ℝ modeD := fun t => (hasDerivAt_modeD t).differentiableAt
  have e : ∀ {m : WithTop ℕ∞}, ContDiff ℝ m fun t : ℝ => Real.exp (-2 * t) := (contDiff_const.mul contDiff_id).exp
  have m1 : ContDiff ℝ 1 mode := contDiff_one_iff_deriv.2 ⟨d0, by rw [deriv_mode]; exact d1.continuous⟩
  have k2 : ContDiff ℝ 2 modeD := by
    rw [show (2 : WithTop ℕ∞) = 1 + 1 by norm_num, contDiff_succ_iff_deriv]
    refine ⟨d1, by simp, ?_⟩
    rw [deriv_modeD]; exact (e.mul m1).neg
  refine ⟨?_, k2⟩
  rw [show (3 : WithTop ℕ∞) = 2 + 1 by norm_num, contDiff_succ_iff_deriv]
  exact ⟨d0, by simp, by rw [deriv_mode]; exact k2⟩

theorem mode_zero_pos : 0 < mode 0 := by
  refine intervalIntegral.intervalIntegral_pos_of_pos ((by fun_prop : Continuous _).intervalIntegrable _ _) (fun φ => ?_)
    Real.two_pi_pos
  have h1 := Real.neg_one_le_sin φ
  have h2 := Real.sin_le_one φ
  have h3 := Real.pi_gt_three
  refine Real.cos_pos_of_mem_Ioo ⟨?_, ?_⟩ <;> simp <;> linarith

/-! ## 2. The space-time -/

/-- `P = vτ + f(τ) cos θ`. -/
def wavyP (v : ℝ) (r : Coord 2) : ℝ := v * r 0 + mode (r 0) * Real.cos (r 1)

/-- `λ = v²τ + 2 v f cos θ + f f' cos² θ − ½(f'² + e^(−2τ) f²)`. -/
def wavyL (v : ℝ) (r : Coord 2) : ℝ :=
  v ^ 2 * r 0 + 2 * v * (mode (r 0) * Real.cos (r 1)) + mode (r 0) * modeD (r 0) * Real.cos (r 1) ^ 2 -
    1 / 2 * (modeD (r 0) ^ 2 + Real.exp (-2 * r 0) * mode (r 0) ^ 2)

theorem coordPartial_of_lines {F : Coord 2 → ℝ} {r : Coord 2} {a b : ℝ} (hF : DifferentiableAt ℝ F r)
    (h0 : HasDerivAt (fun s => F (pt s (r 1))) a (r 0)) (h1 : HasDerivAt (fun y => F (pt (r 0) y)) b (r 1)) :
    coordPartial 0 F r = a ∧ coordPartial 1 F r = b := by
  have hF' : DifferentiableAt ℝ F (pt (r 0) (r 1)) := by rw [pt_eta]; exact hF
  have k0 := (hasDerivAt_tau hF').unique h0
  have k1 := (hasDerivAt_theta hF').unique h1
  rw [pt_eta] at k0 k1
  exact ⟨k0, k1⟩

theorem contDiff_time {m : WithTop ℕ∞} {f : ℝ → ℝ} (hf : ContDiff ℝ m f) : ContDiff ℝ m fun r : Coord 2 => f (r 0) :=
  hf.comp (contDiff_apply ℝ ℝ 0)

theorem contDiff_cos_theta {m : WithTop ℕ∞} : ContDiff ℝ m fun r : Coord 2 => Real.cos (r 1) :=
  Real.contDiff_cos.comp (contDiff_apply ℝ ℝ (1 : Fin 2))

theorem contDiff_sin_theta {m : WithTop ℕ∞} : ContDiff ℝ m fun r : Coord 2 => Real.sin (r 1) :=
  Real.contDiff_sin.comp (contDiff_apply ℝ ℝ (1 : Fin 2))

theorem contDiff_wavyP (v : ℝ) : ContDiff ℝ 3 (wavyP v) :=
  (contDiff_const.mul (contDiff_apply ℝ ℝ 0)).add ((contDiff_time contDiff_mode.1).mul contDiff_cos_theta)

theorem contDiff_wavyL (v : ℝ) : ContDiff ℝ 2 (wavyL v) := by
  have h0 : ContDiff ℝ 2 fun r : Coord 2 => mode (r 0) := contDiff_time (contDiff_mode.1.of_le (by norm_num))
  have h1 : ContDiff ℝ 2 fun r : Coord 2 => modeD (r 0) := contDiff_time contDiff_mode.2
  have h2 : ContDiff ℝ 2 fun r : Coord 2 => Real.exp (-2 * r 0) := (contDiff_const.mul (contDiff_apply ℝ ℝ 0)).exp
  have h3 : ContDiff ℝ 2 fun r : Coord 2 => r 0 := contDiff_apply ℝ ℝ 0
  exact (((contDiff_const.mul h3).add (contDiff_const.mul (h0.mul contDiff_cos_theta))).add
    ((h0.mul h1).mul (contDiff_cos_theta.pow 2))).sub (contDiff_const.mul ((h1.pow 2).add (h2.mul (h0.pow 2))))

theorem partial_wavyP (v : ℝ) (r : Coord 2) : coordPartial 0 (wavyP v) r = v + modeD (r 0) * Real.cos (r 1) ∧
    coordPartial 1 (wavyP v) r = -(mode (r 0) * Real.sin (r 1)) := by
  refine coordPartial_of_lines ((contDiff_wavyP v).differentiable (by norm_num) r) ?_ ?_
  · exact (((hasDerivAt_id' (r 0)).const_mul v).add ((hasDerivAt_mode (r 0)).mul_const (Real.cos (r 1)))).congr_deriv
      (by ring)
  · exact (((Real.hasDerivAt_cos (r 1)).const_mul (mode (r 0))).const_add (v * r 0)).congr_deriv (by ring)

theorem partial_wavyL (v : ℝ) (r : Coord 2) :
    coordPartial 0 (wavyL v) r = v ^ 2 + 2 * v * (modeD (r 0) * Real.cos (r 1)) + modeD (r 0) ^ 2 * Real.cos (r 1) ^ 2 +
        Real.exp (-2 * r 0) * mode (r 0) ^ 2 * (1 - Real.cos (r 1) ^ 2) ∧
      coordPartial 1 (wavyL v) r = -(2 * v * (mode (r 0) * Real.sin (r 1))) -
        2 * (mode (r 0) * modeD (r 0)) * (Real.cos (r 1) * Real.sin (r 1)) := by
  refine coordPartial_of_lines ((contDiff_wavyL v).differentiable (by norm_num) r) ?_ ?_
  · have f := hasDerivAt_mode (r 0)
    have g := hasDerivAt_modeD (r 0)
    have e : HasDerivAt (fun t : ℝ => Real.exp (-2 * t)) (-2 * Real.exp (-2 * r 0)) (r 0) := by
      simpa [mul_comm] using ((hasDerivAt_id' (r 0)).const_mul (-2)).exp
    exact ((((((hasDerivAt_id' (r 0)).const_mul (v ^ 2)).fun_add
      ((f.mul_const (Real.cos (r 1))).const_mul (2 * v))).fun_add ((f.fun_mul g).mul_const (Real.cos (r 1) ^ 2)))).fun_sub
      (((g.fun_pow 2).fun_add (e.fun_mul (f.fun_pow 2))).const_mul (1 / 2))).congr_deriv (by push_cast; ring)
  · have c := Real.hasDerivAt_cos (r 1)
    exact ((((c.const_mul (mode (r 0))).const_mul (2 * v)).const_add (v ^ 2 * r 0)).fun_add
      ((c.fun_pow 2).const_mul (mode (r 0) * modeD (r 0)))).sub_const
      (1 / 2 * (modeD (r 0) ^ 2 + Real.exp (-2 * r 0) * mode (r 0) ^ 2)) |>.congr_deriv (by push_cast; ring)

theorem partial_wavyP_two (v : ℝ) (r : Coord 2) :
    coordPartial 0 (coordPartial 0 (wavyP v)) r = -(Real.exp (-2 * r 0) * mode (r 0)) * Real.cos (r 1) ∧
      coordPartial 1 (coordPartial 1 (wavyP v)) r = -(mode (r 0) * Real.cos (r 1)) := by
  have e0 : coordPartial 0 (wavyP v) = fun r => v + modeD (r 0) * Real.cos (r 1) := funext fun r => (partial_wavyP v r).1
  have e1 : coordPartial 1 (wavyP v) = fun r => -(mode (r 0) * Real.sin (r 1)) := funext fun r => (partial_wavyP v r).2
  rw [e0, e1]
  have s0 : ContDiff ℝ 2 fun r : Coord 2 => v + modeD (r 0) * Real.cos (r 1) :=
    contDiff_const.add ((contDiff_time contDiff_mode.2).mul contDiff_cos_theta)
  have s1 : ContDiff ℝ 3 fun r : Coord 2 => -(mode (r 0) * Real.sin (r 1)) :=
    ((contDiff_time contDiff_mode.1).mul contDiff_sin_theta).neg
  constructor
  · exact (coordPartial_of_lines (s0.differentiable (by norm_num) r)
      (((hasDerivAt_modeD (r 0)).mul_const (Real.cos (r 1))).const_add v)
      (((Real.hasDerivAt_cos (r 1)).const_mul (modeD (r 0))).const_add v)).1
  · exact (coordPartial_of_lines (s1.differentiable (by norm_num) r)
      ((hasDerivAt_mode (r 0)).mul_const (Real.sin (r 1))).fun_neg
      ((Real.hasDerivAt_sin (r 1)).const_mul (mode (r 0))).fun_neg).2

theorem wavy_fieldEquations (v : ℝ) (V : Set (Coord 2)) : FieldEquations (wavyP v) (fun _ => 0) V := by
  intro r _
  have e1 : ∀ i, coordPartial i (fun _ : Coord 2 => (0 : ℝ)) = fun _ => 0 := fun i => funext fun r => coordPartial_const _ _ _
  constructor
  · simp only [waveP, e1, (partial_wavyP_two v r).1, (partial_wavyP_two v r).2]; ring
  · simp only [waveQ, e1]; ring

/-- **A vacuum space-time that depends on `θ`**, for every `v`, on all of `ℝ⁴`. -/
theorem wavy_isVacuum (v : ℝ) : IsVacuum (gowdy (wavyP v) (fun _ => 0) (wavyL v)) Set.univ := by
  have h := (gowdy_isVacuum_iff (P := wavyP v) (Q := fun _ => 0) (lam := wavyL v) isOpen_univ
    (fun r _ => (contDiff_wavyP v).contDiffAt.of_le (by norm_num)) (fun r _ => contDiffAt_const)
    (fun r _ => (contDiff_wavyL v).contDiffAt)).2 ⟨wavy_fieldEquations v _, fun r _ => ?_⟩
  · simpa using h
  · have e1 : ∀ i, coordPartial i (fun _ : Coord 2 => (0 : ℝ)) = fun _ => 0 := fun i => funext fun r => coordPartial_const _ _ _
    have hs := Real.sin_sq_add_cos_sq (r 1)
    constructor
    · simp only [density, e1, (partial_wavyL v r).1, (partial_wavyP v r).1, (partial_wavyP v r).2]
      linear_combination (-Real.exp (-2 * r 0) * mode (r 0) ^ 2) * hs
    · simp only [flux, e1, (partial_wavyL v r).2, (partial_wavyP v r).1, (partial_wavyP v r).2]; ring

/-- It satisfies the hypotheses of `asymptotic_velocity` with period `2π`, from any starting time. -/
theorem wavy_isGowdySolution (v T0 : ℝ) : IsGowdySolution (wavyP v) (fun _ => 0) T0 (2 * Real.pi) where
  pos := Real.two_pi_pos
  smP := fun _ _ => (contDiff_wavyP v).contDiffAt
  smQ := fun _ _ => contDiffAt_const
  perP := fun t x _ => by simp [wavyP]
  perQ := fun _ _ _ => rfl
  eqs := wavy_fieldEquations v _

/-- It depends on `θ`. -/
theorem wavy_depends (v : ℝ) : wavyP v (pt 0 0) ≠ wavyP v (pt 0 Real.pi) := by
  have := mode_zero_pos
  simp only [wavyP, pt_zero, pt_one, Real.cos_zero, Real.cos_pi]
  intro h; linarith

end RH.GravityLaw.Gowdy
