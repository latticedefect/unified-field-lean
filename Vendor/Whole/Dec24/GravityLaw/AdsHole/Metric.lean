import Vendor.Whole.Dec24.GravityLaw.Calculus
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Algebra.BigOperators.Field

/-!
# The static metric with a horizon of constant curvature, in every dimension, and its Ricci tensor

On `ℝ^{n+3}` with coordinates `(t, r, x₁, …, x_{n+1})` the metric `ε F(r) dt² + dr²/F(r) + r² |dx|²/(1 + k|x|²/4)²`
(`stat ε k F`). The last block is `r²` times the metric of constant curvature `k` on an `(n + 1)`-dimensional space in
its conformally flat chart: the round unit sphere in stereographic coordinates at `k = 1` (`horizon_chart`), the plane at
`k = 0`, hyperbolic space in the ball chart at `k = −1`. At `ε = −1` the metric is the static Lorentzian one, at `ε = 1`
its Euclidean section.

`ricci_stat` computes every component of the Ricci tensor from the definitions, for every function `F` that is `C²` and
nonzero at `r ≠ 0`: `R_{ab} = c_a g_{ab}` with `c_t = c_r = −(F''/2 + (n + 1)F'/(2r))` and
`c_x = (n(k − F) − rF')/r²`.

On the proof path: the anti-de Sitter holes in every dimension, and the Euclidean sections whose action is the free energy,
are read off this one computation.
-/

set_option autoImplicit false
set_option linter.unusedSimpArgs false

noncomputable section

namespace RH.GravityLaw.AdsHole

open scoped BigOperators Topology Matrix
open Filter Matrix
open RH.GravityLaw.Calculus

variable {n : ℕ}

/-! ## The metric -/

/-- The conformal factor `1 + k|x|²/4` of the constant-curvature chart, `x` the last `n + 1` coordinates. -/
def conf (k : ℝ) (q : Coord (n + 3)) : ℝ := 1 + k / 4 * ∑ i : Fin (n + 1), q i.succ.succ ^ 2

/-- The diagonal entries `(ε F(r), 1/F(r), (r/(1 + k|x|²/4))², …)`. -/
def statDiag (ε k : ℝ) (F : ℝ → ℝ) (q : Coord (n + 3)) : Fin (n + 3) → ℝ :=
  vecCons (ε * F (q 1)) (vecCons (F (q 1))⁻¹ fun _ => (q 1 / conf k q) ^ 2)

/-- The metric `ε F(r) dt² + dr²/F(r) + r² |dx|²/(1 + k|x|²/4)²` on `ℝ^{n+3}`. -/
def stat (ε k : ℝ) (F : ℝ → ℝ) : MetricField (n + 3) := fun q => Matrix.diagonal (statDiag ε k F q)

@[simp] theorem ss_ne_zero (i : Fin (n + 1)) : (i.succ.succ : Fin (n + 3)) ≠ 0 := Fin.succ_ne_zero _

@[simp] theorem ss_ne_one (i : Fin (n + 1)) : (i.succ.succ : Fin (n + 3)) ≠ 1 := by
  intro h
  have := congrArg Fin.val h
  simp at this

@[simp] theorem zero_ne_ss (i : Fin (n + 1)) : (0 : Fin (n + 3)) ≠ i.succ.succ := (ss_ne_zero i).symm

@[simp] theorem one_ne_ss (i : Fin (n + 1)) : (1 : Fin (n + 3)) ≠ i.succ.succ := (ss_ne_one i).symm

theorem zero_ne_one' : (0 : Fin (n + 3)) ≠ 1 := by
  intro h
  have := congrArg Fin.val h
  simp at this

theorem ss_inj {i j : Fin (n + 1)} : (i.succ.succ : Fin (n + 3)) = j.succ.succ ↔ i = j := by simp

section Entries

variable (ε k : ℝ) (F : ℝ → ℝ) (q : Coord (n + 3))

@[simp] theorem statDiag_zero : statDiag ε k F q 0 = ε * F (q 1) := rfl
@[simp] theorem statDiag_one : statDiag ε k F q 1 = (F (q 1))⁻¹ := rfl
@[simp] theorem statDiag_ss (i : Fin (n + 1)) : statDiag ε k F q i.succ.succ = (q 1 / conf k q) ^ 2 := rfl

theorem stat_apply (a b : Fin (n + 3)) : stat ε k F q a b = if a = b then statDiag ε k F q a else 0 := by
  simp [stat, Matrix.diagonal_apply]

end Entries

/-- Three cases for an index of `ℝ^{n+3}`: `t`, `r`, or one of the horizon's coordinates. -/
theorem forall_index {P : Fin (n + 3) → Prop} (h0 : P 0) (h1 : P 1) (h2 : ∀ i : Fin (n + 1), P i.succ.succ) :
    ∀ a, P a := by
  intro a
  refine Fin.cases h0 (fun b => ?_) a
  exact Fin.cases h1 h2 b

theorem sum_index {M : Type*} [AddCommMonoid M] (f : Fin (n + 3) → M) :
    ∑ a, f a = f 0 + (f 1 + ∑ i : Fin (n + 1), f i.succ.succ) := by
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
  rfl

/-! ## The metric in exponential form -/

/-- The logarithms of the entries of the metric, halved. -/
def expo (k : ℝ) (F : ℝ → ℝ) : Fin (n + 3) → Coord (n + 3) → ℝ :=
  vecCons (fun q => Real.log (F (q 1)) / 2)
    (vecCons (fun q => -(Real.log (F (q 1)) / 2)) fun _ q => Real.log (q 1) - Real.log (conf k q))

/-- The signs of the entries. -/
def sgn (ε s : ℝ) : Fin (n + 3) → ℝ := vecCons (ε * s) (vecCons s fun _ => 1)

theorem expo_zero (k : ℝ) (F : ℝ → ℝ) :
    expo (n := n) k F 0 = fun q => Real.log (F (q 1)) / 2 := rfl
theorem expo_one (k : ℝ) (F : ℝ → ℝ) :
    expo (n := n) k F 1 = fun q => -(Real.log (F (q 1)) / 2) := rfl
theorem expo_ss (k : ℝ) (F : ℝ → ℝ) (i : Fin (n + 1)) :
    expo k F i.succ.succ = fun q => Real.log (q 1) - Real.log (conf k q) := rfl
@[simp] theorem sgn_zero (ε s : ℝ) : sgn (n := n) ε s 0 = ε * s := rfl
@[simp] theorem sgn_one (ε s : ℝ) : sgn (n := n) ε s 1 = s := rfl
@[simp] theorem sgn_ss (ε s : ℝ) (i : Fin (n + 1)) : sgn ε s i.succ.succ = 1 := rfl

theorem sgn_cases {ε s : ℝ} (hε : ε = 1 ∨ ε = -1) (hs : s = 1 ∨ s = -1) (i : Fin (n + 3)) :
    sgn ε s i = 1 ∨ sgn ε s i = -1 := by
  revert i
  refine forall_index ?_ hs fun i => Or.inl rfl
  rcases hε with rfl | rfl <;> rcases hs with rfl | rfl <;> simp

theorem stat_eq_diagExp {ε k s : ℝ} {F : ℝ → ℝ} (hs : s = 1 ∨ s = -1) {q : Coord (n + 3)} (hF : 0 < s * F (q 1))
    (hr : q 1 ≠ 0) (hc : conf k q ≠ 0) : stat ε k F q = diagExp (sgn ε s) (expo k F) q := by
  have hss : s * s = 1 := by rcases hs with rfl | rfl <;> norm_num
  have habs : |F (q 1)| = s * F (q 1) := by
    rcases hs with rfl | rfl
    · rw [one_mul] at hF ⊢; exact abs_of_pos hF
    · rw [neg_one_mul] at hF ⊢; exact abs_of_neg (by linarith)
  have hF0 : F (q 1) ≠ 0 := by rintro h; simp [h] at hF
  unfold stat diagExp
  congr 1
  funext a
  revert a
  refine forall_index ?_ ?_ fun i => ?_
  · simp only [statDiag_zero, sgn_zero, expo_zero]
    rw [show 2 * (Real.log (F (q 1)) / 2) = Real.log (F (q 1)) by ring, Real.exp_log_eq_abs hF0, habs]
    linear_combination (-ε * F (q 1)) * hss
  · simp only [statDiag_one, sgn_one, expo_one]
    rw [show 2 * -(Real.log (F (q 1)) / 2) = -Real.log (F (q 1)) by ring, Real.exp_neg, Real.exp_log_eq_abs hF0, habs,
      mul_inv]
    have : s ≠ 0 := by rintro rfl; simp at hss
    field_simp
  · simp only [statDiag_ss, sgn_ss, expo_ss]
    rw [two_mul, Real.exp_add, Real.exp_sub, Real.exp_log_eq_abs hr, Real.exp_log_eq_abs hc, ← abs_div,
      abs_mul_abs_self]
    ring

/-! ## The derivatives of the exponents -/

theorem contDiff_conf (k : ℝ) {m : WithTop ℕ∞} : ContDiff ℝ m (conf (n := n) k) := by
  unfold conf
  fun_prop

theorem isOpen_conf (k : ℝ) : IsOpen {q : Coord (n + 3) | conf k q ≠ 0} :=
  isOpen_ne_fun (contDiff_conf (m := 0) k).continuous continuous_const

theorem coordPartial_conf (k : ℝ) (a : Fin (n + 3)) (q : Coord (n + 3)) :
    coordPartial a (conf k) q = k / 4 * ∑ i : Fin (n + 1), if a = i.succ.succ then 2 * q i.succ.succ else 0 := by
  have h : ∀ i ∈ (Finset.univ : Finset (Fin (n + 1))),
      DifferentiableAt ℝ (fun q : Coord (n + 3) => q i.succ.succ ^ 2) q := fun i _ => by fun_prop
  have e : conf (n := n) k = fun q => 1 + k / 4 * ∑ i : Fin (n + 1), q i.succ.succ ^ 2 := rfl
  rw [e, coordPartial_add (differentiableAt_const _) ((DifferentiableAt.fun_sum h).const_mul _), coordPartial_const,
    coordPartial_const_mul, coordPartial_sum _ h, zero_add]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [coordPartial_coord_fun (fun x : ℝ => x ^ 2) a i.succ.succ q]
  simp

@[simp] theorem coordPartial_conf_zero (k : ℝ) (q : Coord (n + 3)) : coordPartial 0 (conf k) q = 0 := by
  rw [coordPartial_conf]; simp

@[simp] theorem coordPartial_conf_one (k : ℝ) (q : Coord (n + 3)) : coordPartial 1 (conf k) q = 0 := by
  rw [coordPartial_conf]; simp

@[simp] theorem coordPartial_conf_ss (k : ℝ) (i : Fin (n + 1)) (q : Coord (n + 3)) :
    coordPartial i.succ.succ (conf k) q = k / 2 * q i.succ.succ := by
  rw [coordPartial_conf]
  simp only [Fin.succ_inj, Finset.sum_ite_eq, Finset.mem_univ, if_true]
  ring

/-- The gradient of `log(1 + k|x|²/4)`. -/
def gradLog (k : ℝ) (a : Fin (n + 3)) (q : Coord (n + 3)) : ℝ := coordPartial a (conf k) q / conf k q

theorem coordPartial_log_conf {k : ℝ} {q : Coord (n + 3)} (hc : conf k q ≠ 0) (a : Fin (n + 3)) :
    coordPartial a (fun q => Real.log (conf k q)) q = gradLog k a q := by
  rw [coordPartial_real_comp (φ := Real.log) (Real.differentiableAt_log hc)
    ((contDiff_conf k (m := 1)).differentiable (by norm_num) q), Real.deriv_log, gradLog]
  ring

section Derivs

variable {k : ℝ} {F : ℝ → ℝ} {p : Coord (n + 3)}

theorem coordPartial_r_fun (u : ℝ → ℝ) (a : Fin (n + 3)) :
    coordPartial a (fun q : Coord (n + 3) => u (q 1)) = fun q => if a = 1 then deriv u (q 1) else 0 :=
  funext fun q => coordPartial_coord_fun u a 1 q

theorem coordPartial2_r_fun (u : ℝ → ℝ) (a b : Fin (n + 3)) (p : Coord (n + 3)) :
    coordPartial a (coordPartial b fun q : Coord (n + 3) => u (q 1)) p =
      if b = 1 then if a = 1 then deriv (deriv u) (p 1) else 0 else 0 := by
  rw [coordPartial_r_fun]
  by_cases hb : b = 1
  · simp only [hb, if_true]
    exact coordPartial_coord_fun (deriv u) a 1 p
  · simp [hb]

theorem contDiffAt_expo (hF : ContDiffAt ℝ 2 F (p 1)) (hF0 : F (p 1) ≠ 0) (hr : p 1 ≠ 0) (hc : conf k p ≠ 0) :
    ∀ a, ContDiffAt ℝ 2 (expo k F a) p := by
  have h1 : ContDiffAt ℝ 2 (fun q : Coord (n + 3) => q 1) p := contDiffAt_apply (𝕜 := ℝ) (E := ℝ) 1 p
  have h2 : ContDiffAt ℝ 2 (fun q : Coord (n + 3) => Real.log (F (q 1))) p :=
    (ContDiffAt.comp (f := fun q : Coord (n + 3) => q 1) p hF h1).log hF0
  refine forall_index ?_ ?_ fun i => ?_
  · exact h2.div_const 2
  · exact (h2.div_const 2).neg
  · exact (h1.log hr).sub ((contDiff_conf k).contDiffAt.log hc)

/-- The first partials of `log r − log(1 + k|x|²/4)`. -/
theorem coordPartial_expo_ss (hr : p 1 ≠ 0) (hc : conf k p ≠ 0) (a : Fin (n + 3)) :
    coordPartial a (fun q : Coord (n + 3) => Real.log (q 1) - Real.log (conf k q)) p =
      (if a = 1 then (p 1)⁻¹ else 0) - gradLog k a p := by
  have h1 : DifferentiableAt ℝ (fun q : Coord (n + 3) => Real.log (q 1)) p :=
    (differentiableAt_apply 1 p).log hr
  have h2 : DifferentiableAt ℝ (fun q : Coord (n + 3) => Real.log (conf k q)) p :=
    ((contDiff_conf k (m := 1)).differentiable (by norm_num) p).log hc
  rw [coordPartial_sub h1 h2, coordPartial_log_conf hc, coordPartial_r_fun]
  simp only [Real.deriv_log]

theorem coordPartial_gradLog (hc : conf k p ≠ 0) (a b : Fin (n + 3)) :
    coordPartial a (gradLog k b) p = coordPartial a (coordPartial b (conf k)) p / conf k p -
      gradLog k a p * gradLog k b p := by
  have h1 : DifferentiableAt ℝ (coordPartial b (conf (n := n) k)) p :=
    differentiableAt_coordPartial (contDiff_conf k).contDiffAt b
  have h2 : DifferentiableAt ℝ (conf (n := n) k) p := (contDiff_conf k (m := 1)).differentiable (by norm_num) p
  change coordPartial a (fun q => coordPartial b (conf k) q / conf k q) p = _
  rw [coordPartial_div h1 h2 hc, gradLog, gradLog]
  field_simp

/-- The second partials of `log r − log(1 + k|x|²/4)`. -/
theorem coordPartial2_expo_ss (hr : p 1 ≠ 0) (hc : conf k p ≠ 0) (a b : Fin (n + 3)) :
    coordPartial a (coordPartial b fun q : Coord (n + 3) => Real.log (q 1) - Real.log (conf k q)) p =
      (if b = 1 then if a = 1 then -((p 1) ^ 2)⁻¹ else 0 else 0) -
        (coordPartial a (coordPartial b (conf k)) p / conf k p - gradLog k a p * gradLog k b p) := by
  have hU : ∀ᶠ q in 𝓝 p, q 1 ≠ 0 ∧ conf k q ≠ 0 :=
    ((continuous_apply 1).continuousAt.eventually_ne hr).and
      ((contDiff_conf (m := 0) k).continuous.continuousAt.eventually_ne hc)
  rw [coordPartial_congr (hU.mono fun q hq => coordPartial_expo_ss hq.1 hq.2 b) a]
  have h1 : DifferentiableAt ℝ (fun q : Coord (n + 3) => if b = 1 then (q 1)⁻¹ else 0) p := by
    by_cases hb : b = 1
    · simp only [hb, if_true]; exact (differentiableAt_apply 1 p).fun_inv hr
    · simp [hb]
  have h2 : DifferentiableAt ℝ (gradLog (n := n) k b) p := by
    have h3 : DifferentiableAt ℝ (coordPartial b (conf (n := n) k)) p :=
      differentiableAt_coordPartial (contDiff_conf k).contDiffAt b
    have h4 : DifferentiableAt ℝ (conf (n := n) k) p := (contDiff_conf k (m := 1)).differentiable (by norm_num) p
    have h5 := h3.fun_mul (h4.fun_inv hc)
    have e : gradLog (n := n) k b = fun q => coordPartial b (conf k) q * (conf k q)⁻¹ := funext fun q => div_eq_mul_inv _ _
    rw [e]
    exact h5
  rw [coordPartial_sub h1 h2, coordPartial_gradLog hc]
  congr 1
  by_cases hb : b = 1
  · simp only [hb, if_true]
    rw [coordPartial_r_fun (fun x => x⁻¹)]
    simp
  · simp [hb]

@[simp] theorem gradLog_zero : gradLog k 0 p = 0 := by simp [gradLog]
@[simp] theorem gradLog_one : gradLog k 1 p = 0 := by simp [gradLog]
theorem gradLog_ss (i : Fin (n + 1)) : gradLog k i.succ.succ p = k / 2 * p i.succ.succ / conf k p := by simp [gradLog]

theorem hess_conf (a b : Fin (n + 3)) : coordPartial a (coordPartial b (conf k)) p =
    if a = b ∧ a ≠ 0 ∧ a ≠ 1 then k / 2 else 0 := by
  revert b
  refine forall_index ?_ ?_ fun j => ?_
  · rw [show coordPartial 0 (conf (n := n) k) = fun _ => 0 from funext fun q => coordPartial_conf_zero k q]
    simp only [coordPartial_const]
    by_cases h : a = 0 <;> simp [h]
  · rw [show coordPartial 1 (conf (n := n) k) = fun _ => 0 from funext fun q => coordPartial_conf_one k q]
    simp only [coordPartial_const]
    by_cases h : a = 1 <;> simp [h]
  · rw [show coordPartial j.succ.succ (conf (n := n) k) = fun q => k / 2 * q j.succ.succ from
      funext fun q => coordPartial_conf_ss k j q, coordPartial_const_mul, coordPartial_coord]
    by_cases h : a = j.succ.succ
    · subst h; simp
    · simp [h]

theorem differentiableAt_deriv {F : ℝ → ℝ} {r : ℝ} (hF : ContDiffAt ℝ 2 F r) : DifferentiableAt ℝ (deriv F) r := by
  have h : ContDiffAt ℝ 1 (fderiv ℝ F) r := hF.fderiv_right (by norm_num)
  exact (h.differentiableAt (by norm_num)).clm_apply (differentiableAt_const (1 : ℝ))

/-- The derivative of `½ log F`. -/
theorem deriv_half_log (hF : ContDiffAt ℝ 2 F (p 1)) (hF0 : F (p 1) ≠ 0) :
    deriv (fun r => Real.log (F r) / 2) (p 1) = deriv F (p 1) / (2 * F (p 1)) := by
  rw [deriv_div_const, deriv.log (hF.differentiableAt (by norm_num)) hF0]
  field_simp

theorem deriv2_half_log (hF : ContDiffAt ℝ 2 F (p 1)) (hF0 : F (p 1) ≠ 0) :
    deriv (deriv fun r => Real.log (F r) / 2) (p 1) =
      deriv (deriv F) (p 1) / (2 * F (p 1)) - deriv F (p 1) ^ 2 / (2 * F (p 1) ^ 2) := by
  have h1 : ∀ᶠ r in 𝓝 (p 1), ContDiffAt ℝ 2 F r := hF.eventually (by simp)
  have h2 : ∀ᶠ r in 𝓝 (p 1), F r ≠ 0 := hF.continuousAt.eventually_ne hF0
  have e : deriv (fun r => Real.log (F r) / 2) =ᶠ[𝓝 (p 1)] fun r => deriv F r / F r / 2 := by
    filter_upwards [h1, h2] with r h3 h4
    rw [deriv_div_const, deriv.log (h3.differentiableAt (by norm_num)) h4]
  have h5 : DifferentiableAt ℝ (deriv F) (p 1) := differentiableAt_deriv hF
  rw [e.deriv_eq, deriv_div_const, deriv_fun_div h5 (hF.differentiableAt (by norm_num)) hF0]
  field_simp

end Derivs

/-! ## The chart of the horizon -/

/-- **The horizon's chart is the round sphere, the plane or hyperbolic space**: with `X_i = x_i/(1 + k|x|²/4)` and
`Z = 2/(1 + k|x|²/4) − 1`, the points `(X, Z)` lie on the quadric `k|X|² + Z² = 1`. At `k = 1` it is the unit sphere and
`(X, Z)` is the inverse of stereographic projection. -/
theorem horizon_quadric {k : ℝ} {p : Coord (n + 3)} (hc : conf k p ≠ 0) :
    k * ∑ i : Fin (n + 1), (p i.succ.succ / conf k p) ^ 2 + (2 / conf k p - 1) ^ 2 = 1 := by
  have h2 : k * ∑ i : Fin (n + 1), p i.succ.succ ^ 2 = 4 * (conf k p - 1) := by unfold conf; ring
  simp only [div_pow, ← Finset.sum_div]
  field_simp
  linear_combination h2

/-- **The metric the quadric induces on the chart is the last block of `stat`**: for `k = 1, 0, −1`,
`∑_i ∂_a X_i ∂_b X_i + k ∂_a Z ∂_b Z = δ_{ab}/(1 + k|x|²/4)²`. -/
theorem horizon_chart {k : ℝ} (hk : k = 1 ∨ k = 0 ∨ k = -1) {p : Coord (n + 3)} (hc : conf k p ≠ 0)
    (a b : Fin (n + 1)) :
    ∑ i : Fin (n + 1), coordPartial a.succ.succ (fun q => q i.succ.succ / conf k q) p *
        coordPartial b.succ.succ (fun q => q i.succ.succ / conf k q) p +
      k * (coordPartial a.succ.succ (fun q => 2 / conf k q - 1) p *
        coordPartial b.succ.succ (fun q => 2 / conf k q - 1) p) = if a = b then (1 / conf k p) ^ 2 else 0 := by
  have hd : DifferentiableAt ℝ (conf (n := n) k) p := (contDiff_conf k (m := 1)).differentiable (by norm_num) p
  have h1 : ∀ a i : Fin (n + 1), coordPartial a.succ.succ (fun q => q i.succ.succ / conf k q) p =
      (if a = i then 1 / conf k p else 0) - k / 2 * p a.succ.succ / conf k p ^ 2 * p i.succ.succ := by
    intro a i
    rw [coordPartial_div (differentiableAt_apply _ p) hd hc, coordPartial_coord, coordPartial_conf_ss]
    simp only [ss_inj]
    by_cases h : a = i
    · simp only [h, if_true]; field_simp
    · simp only [h, if_false]; field_simp; ring
  have h2 : ∀ a : Fin (n + 1), coordPartial a.succ.succ (fun q => 2 / conf k q - 1) p =
      -(k * p a.succ.succ / conf k p ^ 2) := by
    intro a
    have h3 : DifferentiableAt ℝ (fun q : Coord (n + 3) => 2 / conf k q) p := by
      simp only [div_eq_mul_inv]; exact (hd.fun_inv hc).const_mul 2
    rw [coordPartial_sub h3 (differentiableAt_const _), coordPartial_div (differentiableAt_const _) hd hc,
      coordPartial_const, coordPartial_conf_ss, coordPartial_const]
    field_simp
    ring
  have hS : k * ∑ i : Fin (n + 1), p i.succ.succ ^ 2 = 4 * (conf k p - 1) := by unfold conf; ring
  have hk3 : k * k * k = k := by rcases hk with rfl | rfl | rfl <;> norm_num
  simp only [h1, h2]
  set u := k / 2 * p a.succ.succ / conf k p ^ 2 with hu
  set v := k / 2 * p b.succ.succ / conf k p ^ 2 with hv
  have h4 : ∑ i : Fin (n + 1), ((if a = i then 1 / conf k p else 0) - u * p i.succ.succ) *
      ((if b = i then 1 / conf k p else 0) - v * p i.succ.succ) =
      (if a = b then (1 / conf k p) ^ 2 else 0) - v * p a.succ.succ / conf k p - u * p b.succ.succ / conf k p +
        u * v * ∑ i : Fin (n + 1), p i.succ.succ ^ 2 := by
    simp only [sub_mul, mul_sub, ite_mul, mul_ite, mul_zero, zero_mul, Finset.sum_sub_distrib, Finset.sum_ite_eq,
      Finset.mem_univ, if_true]
    have h5 : ∑ i : Fin (n + 1), u * p i.succ.succ * (v * p i.succ.succ) =
        u * v * ∑ i : Fin (n + 1), p i.succ.succ ^ 2 := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
    rw [h5]
    by_cases h : a = b
    · subst h; simp; ring
    · have h' : b ≠ a := fun e => h e.symm
      simp [h, h']; ring
  rw [h4]
  have h6 : u * v * ∑ i : Fin (n + 1), p i.succ.succ ^ 2 =
      k * p a.succ.succ * p b.succ.succ * (conf k p - 1) / conf k p ^ 4 := by
    have : u * v * ∑ i : Fin (n + 1), p i.succ.succ ^ 2 =
        k * p a.succ.succ * p b.succ.succ / (4 * conf k p ^ 4) * (k * ∑ i : Fin (n + 1), p i.succ.succ ^ 2) := by
      rw [hu, hv]; field_simp; ring
    rw [this, hS]; field_simp
  rw [h6, hu, hv]
  field_simp
  linear_combination (2 * p a.succ.succ * p b.succ.succ) * hk3

/-! ## The Ricci tensor -/

/-- The three factors of the Ricci tensor: `−(F''/2 + (n + 1)F'/(2r))` on `t` and `r`, `(n(k − F) − rF')/r²` on the horizon. -/
def coef (n : ℕ) (k : ℝ) (F : ℝ → ℝ) (r : ℝ) : Fin (n + 3) → ℝ :=
  vecCons (-(deriv (deriv F) r / 2 + (n + 1) * deriv F r / (2 * r)))
    (vecCons (-(deriv (deriv F) r / 2 + (n + 1) * deriv F r / (2 * r))) fun _ => (n * (k - F r) - r * deriv F r) / r ^ 2)

@[simp] theorem coef_zero (k : ℝ) (F : ℝ → ℝ) (r : ℝ) :
    coef n k F r 0 = -(deriv (deriv F) r / 2 + (n + 1) * deriv F r / (2 * r)) := rfl
@[simp] theorem coef_one (k : ℝ) (F : ℝ → ℝ) (r : ℝ) :
    coef n k F r 1 = -(deriv (deriv F) r / 2 + (n + 1) * deriv F r / (2 * r)) := rfl
@[simp] theorem coef_ss (k : ℝ) (F : ℝ → ℝ) (r : ℝ) (i : Fin (n + 1)) :
    coef n k F r i.succ.succ = (n * (k - F r) - r * deriv F r) / r ^ 2 := rfl

theorem sum_gradLog_sq {k : ℝ} {p : Coord (n + 3)} (hc : conf k p ≠ 0) :
    ∑ i : Fin (n + 1), gradLog k i.succ.succ p * gradLog k i.succ.succ p = k * (conf k p - 1) / conf k p ^ 2 := by
  have h : ∀ i : Fin (n + 1), gradLog k i.succ.succ p * gradLog k i.succ.succ p =
      (k / 2 / conf k p) ^ 2 * p i.succ.succ ^ 2 := fun i => by rw [gradLog_ss]; ring
  have h2 : conf k p - 1 = k / 4 * ∑ i : Fin (n + 1), p i.succ.succ ^ 2 := by unfold conf; ring
  rw [Finset.sum_congr rfl fun i _ => h i, ← Finset.mul_sum, h2]
  field_simp
  ring

/-- **The Ricci tensor of the static metric with a constant-curvature horizon, every component, every dimension**:
`R_{ab} = c_a g_{ab}`, `c_t = c_r = −(F''/2 + (n + 1)F'/(2r))`, `c_x = (n(k − F) − rF')/r²`. -/
theorem ricci_stat {ε k : ℝ} {F : ℝ → ℝ} {p : Coord (n + 3)} (hε : ε = 1 ∨ ε = -1) (hF : ContDiffAt ℝ 2 F (p 1))
    (hF0 : F (p 1) ≠ 0) (hr : p 1 ≠ 0) (hc : conf k p ≠ 0) (a b : Fin (n + 3)) :
    ricci (stat ε k F) a b p = coef n k F (p 1) a * stat ε k F p a b := by
  obtain ⟨s, hs, hsF⟩ : ∃ s : ℝ, (s = 1 ∨ s = -1) ∧ 0 < s * F (p 1) := by
    rcases lt_or_gt_of_ne hF0 with h | h
    · exact ⟨-1, Or.inr rfl, by linarith⟩
    · exact ⟨1, Or.inl rfl, by linarith⟩
  have he : ∀ i, sgn (n := n) ε s i = 1 ∨ sgn ε s i = -1 := sgn_cases hε hs
  have hε0 : ε ≠ 0 := by rcases hε with rfl | rfl <;> norm_num
  have hcomp : ContinuousAt (fun q : Coord (n + 3) => F (q 1)) p :=
    ContinuousAt.comp (f := fun q : Coord (n + 3) => q 1) hF.continuousAt (continuous_apply 1).continuousAt
  have hev : stat ε k F =ᶠ[𝓝 p] diagExp (sgn ε s) (expo k F) := by
    have h1 : ∀ᶠ q : Coord (n + 3) in 𝓝 p, 0 < s * F (q 1) :=
      (hcomp.const_mul s).eventually (lt_mem_nhds hsF)
    filter_upwards [h1, (continuous_apply 1).continuousAt.eventually_ne hr,
      (contDiff_conf (m := 0) k).continuous.continuousAt.eventually_ne hc] with q h2 h3 h4
    exact stat_eq_diagExp hs h2 h3 h4
  have hdiag : ∀ i, sgn ε s i * Real.exp (2 * expo k F i p) = statDiag ε k F p i := by
    intro i
    have h := congrFun (congrFun hev.eq_of_nhds i) i
    rw [stat_apply, diagExp_apply] at h
    simpa using h.symm
  have hne : ∀ i, statDiag ε k F p i ≠ 0 := by
    refine forall_index ?_ ?_ fun i => ?_
    · exact mul_ne_zero hε0 hF0
    · exact inv_ne_zero hF0
    · exact pow_ne_zero 2 (div_ne_zero hr hc)
  have hratio : ∀ l j, ratio (sgn ε s) (expo k F) l j p = statDiag ε k F p j / statDiag ε k F p l := by
    intro l j
    rw [eq_div_iff (hne l), ← hdiag l, ← hdiag j, ratio, Real.exp_sub]
    have h1 := sign_mul_self he l
    field_simp
    linear_combination sgn ε s j * h1
  set A : ℝ → ℝ := fun r => Real.log (F r) / 2 with hA
  have a1 : deriv A (p 1) = deriv F (p 1) / (2 * F (p 1)) := deriv_half_log hF hF0
  have a2 : deriv (deriv A) (p 1) = deriv (deriv F) (p 1) / (2 * F (p 1)) - deriv F (p 1) ^ 2 / (2 * F (p 1) ^ 2) :=
    deriv2_half_log hF hF0
  have D0 : ∀ a, coordPartial a (expo (n := n) k F 0) p = if a = 1 then deriv A (p 1) else 0 := fun a =>
    coordPartial_coord_fun A a 1 p
  have hneg : deriv (fun r => -A r) = fun r => -deriv A r := funext fun r => deriv.fun_neg
  have D1 : ∀ a, coordPartial a (expo (n := n) k F 1) p = if a = 1 then -deriv A (p 1) else 0 := fun a => by
    have := coordPartial_coord_fun (fun r => -A r) a 1 p
    rwa [hneg] at this
  have Ds : ∀ a (i : Fin (n + 1)), coordPartial a (expo k F i.succ.succ) p =
      (if a = 1 then (p 1)⁻¹ else 0) - gradLog k a p := fun a i => coordPartial_expo_ss hr hc a
  have H0 : ∀ a b, coordPartial a (coordPartial b (expo (n := n) k F 0)) p =
      if b = 1 then if a = 1 then deriv (deriv A) (p 1) else 0 else 0 := fun a b => coordPartial2_r_fun A a b p
  have H1 : ∀ a b, coordPartial a (coordPartial b (expo (n := n) k F 1)) p =
      if b = 1 then if a = 1 then -deriv (deriv A) (p 1) else 0 else 0 := fun a b => by
    have := coordPartial2_r_fun (fun r => -A r) a b p
    rw [hneg] at this
    rwa [show deriv (fun r => -deriv A r) (p 1) = -deriv (deriv A) (p 1) from deriv.fun_neg] at this
  have Hs : ∀ a b (i : Fin (n + 1)), coordPartial a (coordPartial b (expo k F i.succ.succ)) p =
      (if b = 1 then if a = 1 then -((p 1) ^ 2)⁻¹ else 0 else 0) -
        ((if a = b ∧ a ≠ 0 ∧ a ≠ 1 then k / 2 else 0) / conf k p - gradLog k a p * gradLog k b p) := fun a b i => by
    rw [← hess_conf]
    exact coordPartial2_expo_ss hr hc a b
  have hG := sum_gradLog_sq hc
  rw [ricci_congr hev, ricci_diagExp he (contDiffAt_expo hF hF0 hr hc), stat_apply]
  simp only [sum_index, D0, D1, Ds, H0, H1, Hs, hratio]
  have n01 : (0 : Fin (n + 3)) ≠ 1 := zero_ne_one'
  have n10 : (1 : Fin (n + 3)) ≠ 0 := zero_ne_one'.symm
  revert a b
  refine forall_index (forall_index ?_ ?_ fun j => ?_) (forall_index ?_ ?_ fun j => ?_) fun i =>
    forall_index ?_ ?_ fun j => ?_
  · simp [D0, D1, Ds, H0, H1, Hs, hratio, n01, n10, a1, a2]
    field_simp
    ring
  · simp [D0, D1, Ds, H0, H1, Hs, hratio, n01, n10]
  · simp [D0, D1, Ds, H0, H1, Hs, hratio, n01, n10]
  · simp [D0, D1, Ds, H0, H1, Hs, hratio, n01, n10]
  · simp [D0, D1, Ds, H0, H1, Hs, hratio, n01, n10, a1, a2]
    field_simp
    ring
  · simp [D0, D1, Ds, H0, H1, Hs, hratio, n01, n10]
    try ring
  · simp [D0, D1, Ds, H0, H1, Hs, hratio, n01, n10]
  · simp [D0, D1, Ds, H0, H1, Hs, hratio, n01, n10]
    try ring
  · by_cases hij : i = j
    · subst hij
      have hq : ((p 1 / conf k p) ^ 2) ≠ 0 := hne i.succ.succ
      simp [D0, D1, Ds, H0, H1, Hs, hratio, n01, n10, a1, hq]
      have e : ∑ x : Fin (n + 1), (gradLog k x.succ.succ p * gradLog k x.succ.succ p - k / 2 / conf k p +
          -(gradLog k x.succ.succ p * (-((n + 1) * gradLog k x.succ.succ p) + 2 * gradLog k x.succ.succ p))) =
          n * (k * (conf k p - 1) / conf k p ^ 2) - (n + 1) * (k / 2 / conf k p) := by
        rw [← hG, Finset.mul_sum]
        have : ((n : ℝ) + 1) * (k / 2 / conf k p) = ∑ _x : Fin (n + 1), k / 2 / conf k p := by simp
        rw [this, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun x _ => by ring
      rw [e]
      field_simp
      ring
    · have hij' : j ≠ i := fun h => hij h.symm
      simp [D0, D1, Ds, H0, H1, Hs, hratio, n01, n10, hij, hij']
      try ring

end RH.GravityLaw.AdsHole
