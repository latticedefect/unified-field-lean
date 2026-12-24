import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# One exponential wall and its solutions

`WallSystem b I`: on the times in `I`, `b₀'' = −½ e^(4 b₀)`, `b₁'' = b₂'' = ½ e^(4 b₀)` and
`b₀'b₁' + b₁'b₂' + b₂'b₀' = ¼ e^(4 b₀)`.

* `taub k s c v`: `b₀ = ½ log (2k / cosh(2k(t − s)))`, `b₁ = c₀ + t v₀ − b₀`, `b₂ = c₁ + t v₁ − b₀`.
* `taub_wallSystem`: for `k > 0`, `v₀ v₁ = k²` it solves the system at all times.
* `wallSystem_iff_taub`: on an interval of times these are all the solutions of class `C²`.
* `tendsto_deriv_taub_atBot`, `tendsto_deriv_taub_atTop`: the velocities tend to `(k, v₀ − k, v₁ − k)` as `t → −∞` and to
  `(−k, v₀ + k, v₁ + k)` as `t → +∞`.
* `tendsto_taub_sub_atBot`, `tendsto_taub_sub_atTop`: the solution itself approaches a straight line at both ends.

On the proof path: this system is Einstein's vacuum equations of the Bianchi II metric in the gauge `N = e^(∑ b)`; its
solutions carry one Kasner epoch into another.
-/

set_option autoImplicit false

noncomputable section

namespace RH.GravityLaw.BianchiTwo

open scoped Topology
open Filter Real

/-- The motion in one exponential wall, with its constraint. -/
def WallSystem (b : Fin 3 → ℝ → ℝ) (I : Set ℝ) : Prop :=
  ∀ t ∈ I, deriv (deriv (b 0)) t = -(1 / 2) * exp (4 * b 0 t) ∧
    deriv (deriv (b 1)) t = 1 / 2 * exp (4 * b 0 t) ∧
    deriv (deriv (b 2)) t = 1 / 2 * exp (4 * b 0 t) ∧
    deriv (b 0) t * deriv (b 1) t + deriv (b 1) t * deriv (b 2) t + deriv (b 2) t * deriv (b 0) t =
      1 / 4 * exp (4 * b 0 t)

/-! ## 1. The function `½ log (2k sech(2k(t − s)))` -/

/-- The scale factor that hits the wall: `½ log (2k / cosh(2k(t − s)))`. -/
def hit (k s t : ℝ) : ℝ := 1 / 2 * log (2 * k / cosh (2 * k * (t - s)))

theorem exp_four_hit {k : ℝ} (hk : 0 < k) (s t : ℝ) : exp (4 * hit k s t) = (2 * k / cosh (2 * k * (t - s))) ^ 2 := by
  have h : 0 < 2 * k / cosh (2 * k * (t - s)) := by positivity
  rw [hit, show 4 * (1 / 2 * log (2 * k / cosh (2 * k * (t - s)))) =
    log (2 * k / cosh (2 * k * (t - s))) + log (2 * k / cosh (2 * k * (t - s))) by ring, exp_add, exp_log h, sq]

theorem hasDerivAt_arg (k s t : ℝ) : HasDerivAt (fun t => 2 * k * (t - s)) (2 * k) t := by
  simpa using ((hasDerivAt_id t).sub_const s).const_mul (2 * k)

theorem hasDerivAt_hit {k : ℝ} (hk : 0 < k) (s t : ℝ) :
    HasDerivAt (hit k s) (-k * tanh (2 * k * (t - s))) t := by
  have e : hit k s = fun t => 1 / 2 * (log (2 * k) - log (cosh (2 * k * (t - s)))) := by
    funext t
    rw [hit, log_div (by positivity) (cosh_pos _).ne']
  rw [e]
  have h := ((hasDerivAt_arg k s t).cosh.log (cosh_pos _).ne').const_sub (log (2 * k)) |>.const_mul (1 / 2)
  refine h.congr_deriv ?_
  rw [tanh_eq_sinh_div_cosh]
  ring

theorem deriv_hit {k : ℝ} (hk : 0 < k) (s : ℝ) : deriv (hit k s) = fun t => -k * tanh (2 * k * (t - s)) :=
  funext fun t => (hasDerivAt_hit hk s t).deriv

theorem hasDerivAt_deriv_hit {k : ℝ} (hk : 0 < k) (s t : ℝ) :
    HasDerivAt (deriv (hit k s)) (-(1 / 2) * exp (4 * hit k s t)) t := by
  have e : deriv (hit k s) = fun t => -k * (sinh (2 * k * (t - s)) / cosh (2 * k * (t - s))) := by
    rw [deriv_hit hk]; funext t; rw [tanh_eq_sinh_div_cosh]
  rw [e, exp_four_hit hk]
  have hc := (cosh_pos (2 * k * (t - s))).ne'
  have h := ((hasDerivAt_arg k s t).sinh.fun_div (hasDerivAt_arg k s t).cosh hc).const_mul (-k)
  refine h.congr_deriv ?_
  have := cosh_sq (2 * k * (t - s))
  generalize 2 * k * (t - s) = x at hc this ⊢
  field_simp
  linear_combination (-1 : ℝ) * this

/-- The energy of the motion in the wall is `k²`. -/
theorem hit_energy {k : ℝ} (hk : 0 < k) (s t : ℝ) :
    deriv (hit k s) t ^ 2 + 1 / 4 * exp (4 * hit k s t) = k ^ 2 := by
  rw [deriv_hit hk, exp_four_hit hk]
  beta_reduce
  rw [tanh_eq_sinh_div_cosh]
  have hc := (cosh_pos (2 * k * (t - s))).ne'
  have := cosh_sq (2 * k * (t - s))
  generalize 2 * k * (t - s) = x at hc this ⊢
  field_simp
  linear_combination (-4 : ℝ) * this

theorem tendsto_tanh_atTop' : Tendsto tanh atTop (𝓝 1) := by
  have e : tanh = fun x => (1 - exp (-(2 * x))) / (1 + exp (-(2 * x))) := by
    funext x
    have h : exp (-(2 * x)) = exp (-x) * exp (-x) := by rw [← exp_add]; ring_nf
    have h1 : exp x * exp (-x) = 1 := by rw [← exp_add]; simp
    have h2 := exp_pos x
    have h3 := exp_pos (-x)
    rw [tanh_eq_sinh_div_cosh, sinh_eq, cosh_eq, h, div_eq_div_iff (by positivity) (by positivity)]
    linear_combination exp (-x) * h1
  have h0 : Tendsto (fun x : ℝ => exp (-(2 * x))) atTop (𝓝 0) :=
    tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.const_mul_atTop two_pos)
  rw [e]
  have h := (h0.const_sub 1).div (h0.const_add 1) (by norm_num)
  rw [sub_zero, add_zero, div_one] at h
  exact h

theorem tendsto_tanh_atBot' : Tendsto tanh atBot (𝓝 (-1)) := by
  have h := (tendsto_tanh_atTop'.comp tendsto_neg_atBot_atTop).neg
  refine h.congr fun x => ?_
  simp [tanh_neg]

theorem tendsto_arg_atTop {k : ℝ} (hk : 0 < k) (s : ℝ) : Tendsto (fun t => 2 * k * (t - s)) atTop atTop :=
  (tendsto_atTop_add_const_right _ (-s) tendsto_id).const_mul_atTop (by positivity)

theorem tendsto_arg_atBot {k : ℝ} (hk : 0 < k) (s : ℝ) : Tendsto (fun t => 2 * k * (t - s)) atBot atBot :=
  (tendsto_atBot_add_const_right _ (-s) tendsto_id).const_mul_atBot (by positivity)

theorem tendsto_deriv_hit_atTop {k : ℝ} (hk : 0 < k) (s : ℝ) : Tendsto (deriv (hit k s)) atTop (𝓝 (-k)) := by
  rw [deriv_hit hk]
  simpa using (tendsto_tanh_atTop'.comp (tendsto_arg_atTop hk s)).const_mul (-k)

theorem tendsto_deriv_hit_atBot {k : ℝ} (hk : 0 < k) (s : ℝ) : Tendsto (deriv (hit k s)) atBot (𝓝 k) := by
  rw [deriv_hit hk]
  simpa using (tendsto_tanh_atBot'.comp (tendsto_arg_atBot hk s)).const_mul (-k)

/-- `hit` approaches the line `½ log (4k) − k(t − s)` as `t → +∞`. -/
theorem tendsto_hit_sub_atTop {k : ℝ} (hk : 0 < k) (s : ℝ) :
    Tendsto (fun t => hit k s t - (1 / 2 * log (4 * k) - k * (t - s))) atTop (𝓝 0) := by
  have e : (fun t => hit k s t - (1 / 2 * log (4 * k) - k * (t - s))) =
      fun t => -(1 / 2) * log (1 + exp (-(2 * (2 * k * (t - s))))) := by
    funext t
    set x := 2 * k * (t - s) with hx
    have h1 : cosh x = exp x * (1 + exp (-(2 * x))) / 2 := by
      rw [cosh_eq, mul_add, ← exp_add]; ring_nf
    have hp : 0 < 1 + exp (-(2 * x)) := by positivity
    rw [hit, ← hx, h1, log_div (by positivity) (by positivity), log_div (by positivity) two_ne_zero,
      log_mul (exp_pos _).ne' hp.ne', log_exp, show 4 * k = 2 * k * 2 by ring, log_mul (by positivity) two_ne_zero]
    rw [show k * (t - s) = x / 2 by rw [hx]; ring]
    ring
  rw [e]
  have h0 : Tendsto (fun t => 1 + exp (-(2 * (2 * k * (t - s))))) atTop (𝓝 (1 + 0)) :=
    (tendsto_exp_neg_atTop_nhds_zero.comp ((tendsto_arg_atTop hk s).const_mul_atTop two_pos)).const_add 1
  have h1 := (h0.log (by norm_num)).const_mul (-(1 / 2))
  simpa using h1

theorem hit_symm (k s t : ℝ) : hit k (-s) (-t) = hit k s t := by
  rw [hit, hit, show 2 * k * (-t - -s) = -(2 * k * (t - s)) by ring, cosh_neg]

/-- `hit` approaches the line `½ log (4k) + k(t − s)` as `t → −∞`. -/
theorem tendsto_hit_sub_atBot {k : ℝ} (hk : 0 < k) (s : ℝ) :
    Tendsto (fun t => hit k s t - (1 / 2 * log (4 * k) + k * (t - s))) atBot (𝓝 0) := by
  refine ((tendsto_hit_sub_atTop hk (-s)).comp tendsto_neg_atBot_atTop).congr fun t => ?_
  simp only [Function.comp_apply, hit_symm]
  ring

/-! ## 2. The solutions -/

/-- **The Taub solution**: `b₀ = hit k s`, `b₁ = c₀ + t v₀ − b₀`, `b₂ = c₁ + t v₁ − b₀`. -/
def taub (k s : ℝ) (c v : Fin 2 → ℝ) : Fin 3 → ℝ → ℝ :=
  ![hit k s, fun t => c 0 + t * v 0 - hit k s t, fun t => c 1 + t * v 1 - hit k s t]

section

variable {k : ℝ} (hk : 0 < k) (s : ℝ) (c v : Fin 2 → ℝ)
include hk

theorem hasDerivAt_line_sub_hit (a w t : ℝ) :
    HasDerivAt (fun t => a + t * w - hit k s t) (w - deriv (hit k s) t) t := by
  have h := (((hasDerivAt_id' t).mul_const w).const_add a).fun_sub (hasDerivAt_hit hk s t).differentiableAt.hasDerivAt
  simpa using h

/-- The velocities of the Taub solution. -/
theorem deriv_taub (i : Fin 3) : deriv (taub k s c v i) =
    fun t => (![deriv (hit k s) t, v 0 - deriv (hit k s) t, v 1 - deriv (hit k s) t] : Fin 3 → ℝ) i := by
  funext t
  fin_cases i
  · rfl
  · exact (hasDerivAt_line_sub_hit hk s (c 0) (v 0) t).deriv
  · exact (hasDerivAt_line_sub_hit hk s (c 1) (v 1) t).deriv

theorem contDiff_hit {m : WithTop ℕ∞} : ContDiff ℝ m (hit k s) := by
  have h : ContDiff ℝ m fun t : ℝ => 2 * k / cosh (2 * k * (t - s)) :=
    contDiff_const.div (contDiff_cosh.comp (contDiff_const.mul (contDiff_id.sub contDiff_const)))
      fun t => (cosh_pos _).ne'
  exact contDiff_const.mul (h.log fun t => by positivity)

theorem contDiff_taub {m : WithTop ℕ∞} (i : Fin 3) : ContDiff ℝ m (taub k s c v i) := by
  fin_cases i
  · exact contDiff_hit hk s
  · exact (contDiff_const.add (contDiff_id.mul contDiff_const)).sub (contDiff_hit hk s)
  · exact (contDiff_const.add (contDiff_id.mul contDiff_const)).sub (contDiff_hit hk s)

/-- **The Taub solution solves the wall system at all times.** -/
theorem taub_wallSystem (hv : v 0 * v 1 = k ^ 2) : WallSystem (taub k s c v) Set.univ := by
  intro t _
  have h := hasDerivAt_deriv_hit hk s t
  have e0 : taub k s c v 0 = hit k s := rfl
  simp only [deriv_taub hk, e0]
  refine ⟨h.deriv, ?_, ?_, ?_⟩
  · have := (h.const_sub (v 0)).deriv
    simp only [Matrix.cons_val_one, Matrix.cons_val_zero]
    rw [this]; ring
  · have := (h.const_sub (v 1)).deriv
    simp only [Matrix.cons_val]
    rw [this]; ring
  · simp only [Matrix.cons_val_one, Matrix.cons_val_zero, Matrix.cons_val]
    rw [deriv_hit hk, exp_four_hit hk]
    beta_reduce
    rw [tanh_eq_sinh_div_cosh]
    have hc := (cosh_pos (2 * k * (t - s))).ne'
    have := cosh_sq (2 * k * (t - s))
    generalize 2 * k * (t - s) = x at hc this ⊢
    field_simp
    linear_combination (4 * cosh x ^ 2) * hv + 4 * k ^ 2 * this

/-- The velocities as `t → −∞`: `(k, v₀ − k, v₁ − k)`. -/
theorem tendsto_deriv_taub_atBot :
    Tendsto (fun t i => deriv (taub k s c v i) t) atBot (𝓝 ![k, v 0 - k, v 1 - k]) := by
  have h := tendsto_deriv_hit_atBot hk s
  simp only [deriv_taub hk]
  rw [tendsto_pi_nhds]
  intro i
  fin_cases i
  · exact h
  · exact h.const_sub (v 0)
  · exact h.const_sub (v 1)

/-- The velocities as `t → +∞`: `(−k, v₀ + k, v₁ + k)`. -/
theorem tendsto_deriv_taub_atTop :
    Tendsto (fun t i => deriv (taub k s c v i) t) atTop (𝓝 ![-k, v 0 + k, v 1 + k]) := by
  have h := tendsto_deriv_hit_atTop hk s
  simp only [deriv_taub hk]
  rw [tendsto_pi_nhds]
  intro i
  fin_cases i
  · exact h
  · simpa using h.const_sub (v 0)
  · simpa using h.const_sub (v 1)

/-- As `t → −∞` the solution approaches a straight line with the velocity `(k, v₀ − k, v₁ − k)`. -/
theorem tendsto_taub_sub_atBot : ∃ a : Fin 3 → ℝ,
    Tendsto (fun t i => taub k s c v i t - (a i + t * ![k, v 0 - k, v 1 - k] i)) atBot (𝓝 0) := by
  have h := tendsto_hit_sub_atBot hk s
  refine ⟨![1 / 2 * log (4 * k) - k * s, c 0 - (1 / 2 * log (4 * k) - k * s),
    c 1 - (1 / 2 * log (4 * k) - k * s)], ?_⟩
  rw [tendsto_pi_nhds]
  intro i
  fin_cases i
  · refine h.congr fun t => ?_
    simp [taub]; ring
  · have h' := h.neg
    rw [neg_zero] at h'
    refine h'.congr fun t => ?_
    simp [taub]; ring
  · have h' := h.neg
    rw [neg_zero] at h'
    refine h'.congr fun t => ?_
    simp [taub]; ring

/-- As `t → +∞` the solution approaches a straight line with the velocity `(−k, v₀ + k, v₁ + k)`. -/
theorem tendsto_taub_sub_atTop : ∃ a : Fin 3 → ℝ,
    Tendsto (fun t i => taub k s c v i t - (a i + t * ![-k, v 0 + k, v 1 + k] i)) atTop (𝓝 0) := by
  have h := tendsto_hit_sub_atTop hk s
  refine ⟨![1 / 2 * log (4 * k) + k * s, c 0 - (1 / 2 * log (4 * k) + k * s),
    c 1 - (1 / 2 * log (4 * k) + k * s)], ?_⟩
  rw [tendsto_pi_nhds]
  intro i
  fin_cases i
  · refine h.congr fun t => ?_
    simp [taub]; ring
  · have h' := h.neg
    rw [neg_zero] at h'
    refine h'.congr fun t => ?_
    simp [taub]; ring
  · have h' := h.neg
    rw [neg_zero] at h'
    refine h'.congr fun t => ?_
    simp [taub]; ring

end

/-! ## 3. Every solution -/

/-- **One exponential wall, solved**: on an interval, every `C²` solution of `f'' = −½ e^(4 f)` is `½ log (2k sech(2k(t − s)))`
for some `k > 0` and `s`. -/
theorem eq_hit {f : ℝ → ℝ} {I : Set ℝ} (hI : IsOpen I) (hI' : IsPreconnected I) (hne : I.Nonempty)
    (hf : ContDiffOn ℝ 2 f I) (h : ∀ t ∈ I, deriv (deriv f) t = -(1 / 2) * exp (4 * f t)) :
    ∃ k s, 0 < k ∧ ∀ t ∈ I, f t = hit k s t := by
  have hd : ∀ t ∈ I, HasDerivAt f (deriv f t) t := fun t ht =>
    ((hf.differentiableOn (by norm_num)).differentiableAt (hI.mem_nhds ht)).hasDerivAt
  have hdd : ∀ t ∈ I, HasDerivAt (deriv f) (-(1 / 2) * exp (4 * f t)) t := fun t ht => by
    rw [← h t ht]
    exact (((hf.deriv_of_isOpen (m := 1) hI (by norm_num)).differentiableOn (by norm_num)).differentiableAt
      (hI.mem_nhds ht)).hasDerivAt
  -- the energy
  have hE : ∀ t ∈ I, HasDerivAt (fun t => deriv f t ^ 2 + 1 / 4 * exp (4 * f t)) 0 t := fun t ht => by
    have := ((hdd t ht).fun_pow 2).fun_add ((((hd t ht).const_mul 4).exp).const_mul (1 / 4))
    refine this.congr_deriv ?_
    push_cast
    ring
  obtain ⟨E, hEc⟩ := hI.exists_is_const_of_deriv_eq_zero hI'
    (fun t ht => (hE t ht).differentiableAt.differentiableWithinAt) fun t ht => (hE t ht).deriv
  obtain ⟨t₀, ht₀⟩ := hne
  have hEpos : 0 < E := by rw [← hEc t₀ ht₀]; positivity
  obtain ⟨k, hk, hkE⟩ : ∃ k, 0 < k ∧ k ^ 2 = E := ⟨√E, sqrt_pos.2 hEpos, sq_sqrt hEpos.le⟩
  -- the linear equation for `e^(-2f)`
  have hy : ∀ t ∈ I, HasDerivAt (fun t => exp (-(2 * f t))) (-2 * deriv f t * exp (-(2 * f t))) t := fun t ht => by
    have := ((hd t ht).const_mul 2).fun_neg.exp
    refine this.congr_deriv ?_
    ring
  have hl : ∀ a t : ℝ, HasDerivAt (fun t => exp (a * t)) (a * exp (a * t)) t := fun a t => by
    have := ((hasDerivAt_id t).const_mul a).exp
    simpa [mul_comm] using this
  have hexp : ∀ t, exp (4 * f t) * exp (-(2 * f t)) ^ 2 = 1 := fun t => by
    rw [← exp_nat_mul, ← exp_add, show 4 * f t + ((2 : ℕ) : ℝ) * -(2 * f t) = 0 by push_cast; ring, exp_zero]
  have hF : ∀ a : ℝ, a ^ 2 = k ^ 2 → ∀ t ∈ I,
      HasDerivAt (fun t => 2 * exp (-(2 * f t)) * (a - deriv f t) * exp (-(2 * a) * t)) 0 t := fun a ha t ht => by
    have := (((hy t ht).const_mul 2).fun_mul ((hdd t ht).const_sub a)).fun_mul (hl (-(2 * a)) t)
    refine this.congr_deriv ?_
    have hh := hEc t ht
    rw [← hkE, ← ha] at hh
    linear_combination (4 * exp (-(2 * f t)) * exp (-(2 * a) * t)) * hh
  have hconst : ∀ a : ℝ, a ^ 2 = k ^ 2 → ∃ F, ∀ t ∈ I,
      2 * exp (-(2 * f t)) * (a - deriv f t) * exp (-(2 * a) * t) = F := fun a ha =>
    hI.exists_is_const_of_deriv_eq_zero hI' (fun t ht => (hF a ha t ht).differentiableAt.differentiableWithinAt)
      fun t ht => (hF a ha t ht).deriv
  obtain ⟨P, hP⟩ := hconst k rfl
  obtain ⟨Q, hQ⟩ := hconst (-k) (by ring)
  -- `P > 0`, `P · (-Q) = 1`
  have hlt : deriv f t₀ ^ 2 < k ^ 2 := by
    rw [hkE, ← hEc t₀ ht₀]
    have := exp_pos (4 * f t₀)
    linarith
  have hlt' : deriv f t₀ < k := lt_of_pow_lt_pow_left₀ 2 hk.le hlt
  have hPpos : 0 < P := by
    rw [← hP t₀ ht₀]
    have : 0 < k - deriv f t₀ := by linarith
    positivity
  have hPQ : P * -Q = 1 := by
    rw [← hP t₀ ht₀, ← hQ t₀ ht₀]
    have h1 := hEc t₀ ht₀
    rw [← hkE] at h1
    have h2 := hexp t₀
    have h3 : exp (-(2 * k) * t₀) * exp (-(2 * -k) * t₀) = 1 := by rw [← exp_add]; simp
    linear_combination (4 * exp (-(2 * f t₀)) ^ 2 * (k ^ 2 - deriv f t₀ ^ 2)) * h3 +
      (-4 * exp (-(2 * f t₀)) ^ 2) * h1 + h2
  refine ⟨k, -(log P) / (2 * k), hk, fun t ht => ?_⟩
  have hPe : exp (2 * k * (t - -(log P) / (2 * k))) = P * exp (2 * k * t) := by
    rw [show 2 * k * (t - -(log P) / (2 * k)) = log P + 2 * k * t by field_simp; ring, exp_add, exp_log hPpos]
  have hPe' : exp (-(2 * k * (t - -(log P) / (2 * k)))) = -Q * exp (-(2 * k * t)) := by
    rw [exp_neg, hPe, mul_inv, ← exp_neg]
    congr 1
    exact inv_eq_of_mul_eq_one_right hPQ
  have hy1 : exp (-(2 * f t)) = cosh (2 * k * (t - -(log P) / (2 * k))) / (2 * k) := by
    have h3 : exp (-(2 * k) * t) * exp (2 * k * t) = 1 := by
      rw [← exp_add, show -(2 * k) * t + 2 * k * t = 0 by ring, exp_zero]
    have h4 : exp (-(2 * -k) * t) * exp (-(2 * k * t)) = 1 := by
      rw [← exp_add, show -(2 * -k) * t + -(2 * k * t) = 0 by ring, exp_zero]
    have h5 : P * exp (2 * k * t) + -Q * exp (-(2 * k * t)) = 4 * k * exp (-(2 * f t)) := by
      rw [← hP t ht, ← hQ t ht]
      linear_combination (2 * (k - deriv f t) * exp (-(2 * f t))) * h3 +
        (2 * (k + deriv f t) * exp (-(2 * f t))) * h4
    rw [cosh_eq, hPe, hPe', h5]
    field_simp
    ring
  rw [hit, ← inv_div (cosh _) (2 * k), log_inv, ← hy1, log_exp]
  ring

/-- **Every solution of the wall system on an interval of times is a Taub solution**, and every Taub solution with
`k > 0`, `v₀ v₁ = k²` is one. -/
theorem wallSystem_iff_taub {b : Fin 3 → ℝ → ℝ} {I : Set ℝ} (hI : IsOpen I) (hI' : IsPreconnected I)
    (hne : I.Nonempty) (hb : ∀ i, ContDiffOn ℝ 2 (b i) I) :
    WallSystem b I ↔ ∃ (k s : ℝ) (c v : Fin 2 → ℝ), 0 < k ∧ v 0 * v 1 = k ^ 2 ∧
      ∀ i, ∀ t ∈ I, b i t = taub k s c v i t := by
  constructor
  · intro h
    obtain ⟨k, s, hk, h0⟩ := eq_hit hI hI' hne (hb 0) fun t ht => (h t ht).1
    have hd : ∀ i, ∀ t ∈ I, HasDerivAt (b i) (deriv (b i) t) t := fun i t ht =>
      (((hb i).differentiableOn (by norm_num)).differentiableAt (hI.mem_nhds ht)).hasDerivAt
    have hdd : ∀ i, ∀ t ∈ I, HasDerivAt (deriv (b i)) (deriv (deriv (b i)) t) t := fun i t ht =>
      ((((hb i).deriv_of_isOpen (m := 1) hI (by norm_num)).differentiableOn (by norm_num)).differentiableAt
        (hI.mem_nhds ht)).hasDerivAt
    have line : ∀ i, (∀ t ∈ I, deriv (deriv (b i)) t = 1 / 2 * exp (4 * b 0 t)) →
        ∃ c v, (∀ t ∈ I, deriv (b i) t + deriv (b 0) t = v) ∧ ∀ t ∈ I, b i t = c + t * v - b 0 t := by
      intro i hi
      have h1 : ∀ t ∈ I, HasDerivAt (fun t => deriv (b i) t + deriv (b 0) t) 0 t := fun t ht => by
        have := (hdd i t ht).fun_add (hdd 0 t ht)
        rw [hi t ht, (h t ht).1] at this
        exact this.congr_deriv (by ring)
      obtain ⟨v, hv⟩ := hI.exists_is_const_of_deriv_eq_zero hI'
        (fun t ht => (h1 t ht).differentiableAt.differentiableWithinAt) fun t ht => (h1 t ht).deriv
      have h2 : ∀ t ∈ I, HasDerivAt (fun t => b i t + b 0 t - t * v) 0 t := fun t ht => by
        have := ((hd i t ht).fun_add (hd 0 t ht)).fun_sub ((hasDerivAt_id' t).mul_const v)
        exact this.congr_deriv (by linear_combination hv t ht)
      obtain ⟨c, hc⟩ := hI.exists_is_const_of_deriv_eq_zero hI'
        (fun t ht => (h2 t ht).differentiableAt.differentiableWithinAt) fun t ht => (h2 t ht).deriv
      exact ⟨c, v, hv, fun t ht => by linear_combination hc t ht⟩
    obtain ⟨c1, v1, hv1, h1⟩ := line 1 fun t ht => (h t ht).2.1
    obtain ⟨c2, v2, hv2, h2⟩ := line 2 fun t ht => (h t ht).2.2.1
    refine ⟨k, s, ![c1, c2], ![v1, v2], hk, ?_, ?_⟩
    · obtain ⟨t, ht⟩ := hne
      have hc := (h t ht).2.2.2
      have e0 : b 0 =ᶠ[𝓝 t] hit k s := eventually_of_mem (hI.mem_nhds ht) h0
      have hen := hit_energy hk s t
      rw [← e0.deriv_eq, ← h0 t ht] at hen
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
      rw [← hv1 t ht, ← hv2 t ht]
      linear_combination hc + hen
    · intro i t ht
      fin_cases i
      · exact h0 t ht
      · change b 1 t = c1 + t * v1 - hit k s t
        rw [h1 t ht, h0 t ht]
      · change b 2 t = c2 + t * v2 - hit k s t
        rw [h2 t ht, h0 t ht]
  · rintro ⟨k, s, c, v, hk, hv, h⟩ t ht
    have e : ∀ i, b i =ᶠ[𝓝 t] taub k s c v i := fun i => eventually_of_mem (hI.mem_nhds ht) (h i)
    have hs := taub_wallSystem hk s c v hv t (Set.mem_univ t)
    rw [(e 0).deriv.deriv_eq, (e 1).deriv.deriv_eq, (e 2).deriv.deriv_eq, (e 0).deriv_eq, (e 1).deriv_eq,
      (e 2).deriv_eq, h 0 t ht]
    exact hs

end RH.GravityLaw.BianchiTwo
