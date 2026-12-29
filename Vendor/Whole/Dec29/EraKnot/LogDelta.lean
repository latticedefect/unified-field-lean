import Mathlib.NumberTheory.ModularForms.Discriminant
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# The logarithm of Δ, and what the two shears do to it

Tom, 2026-12-29: "the whole point is the physics=number theory".

* `logD τ = 2πiτ + 24 Σ log (1 − qⁿ)`: a continuous logarithm of the discriminant on the upper half plane (`exp_logD`, `logD_cont`); it is `24 log η`.
* `logD_T`: a shear `τ ↦ τ + 1` adds one full turn, `2πi`. `logD_S`: `logD (−1/τ) = logD τ + 12 log τ − 6πi`, the constant read off at `τ = i`.
* **`logD_R`**: the other shear, `τ ↦ τ/(τ + 1)`, takes one full turn away.

This is Dedekind's transformation of `log η` for the two generators; the general one has his sums in it.
-/

set_option autoImplicit false

noncomputable section

namespace RH.EraKnot

open Complex ModularForm Filter Topology Set
open UpperHalfPlane hiding I continuous_im I_im I_re
open scoped MatrixGroups

/-- The open upper half plane. -/
abbrev Hp : Set ℂ := {z | 0 < z.im}

/-- The logarithm of the discriminant. -/
def logD (τ : ℂ) : ℂ := 2 * Real.pi * I * τ + 24 * ∑' n : ℕ, log (1 - eta_q n τ)

theorem eta_q_norm (n : ℕ) (z : ℂ) : ‖eta_q n z‖ = Real.exp (-(2 * Real.pi * z.im)) ^ (n + 1) := by
  rw [eta_q_eq_pow, norm_pow, Complex.norm_exp]
  congr 2
  simp [mul_re, mul_im]

theorem eta_q_lt {c : ℝ} {z : ℂ} (hz : c ≤ z.im) (n : ℕ) : ‖eta_q n z‖ ≤ Real.exp (-(2 * Real.pi * c)) ^ (n + 1) := by
  rw [eta_q_norm]
  have := Real.pi_pos
  gcongr

theorem r_lt {c : ℝ} (hc : 0 < c) : Real.exp (-(2 * Real.pi * c)) < 1 := by
  have := Real.pi_pos
  rw [Real.exp_lt_one_iff]; nlinarith

theorem log_le {c : ℝ} (hc : 0 < c) {z : ℂ} (hz : c ≤ z.im) (n : ℕ) :
    ‖log (1 - eta_q n z)‖ ≤ ((1 - Real.exp (-(2 * Real.pi * c)))⁻¹ / 2 + 1) * Real.exp (-(2 * Real.pi * c)) ^ (n + 1) := by
  set r := Real.exp (-(2 * Real.pi * c)) with hr
  have r0 : 0 < r := Real.exp_pos _
  have r1 : r < 1 := r_lt hc
  have h := eta_q_lt hz n
  have hp : r ^ (n + 1) ≤ r := by rw [pow_succ]; exact mul_le_of_le_one_left r0.le (pow_le_one₀ r0.le r1.le)
  have h1 : ‖eta_q n z‖ ≤ r := h.trans hp
  have k := Complex.norm_log_one_add_le (z := -eta_q n z) (by rw [norm_neg]; linarith)
  rw [norm_neg, ← sub_eq_add_neg] at k
  have p1 : 0 < 1 - r := by linarith
  have i1 : (1 - ‖eta_q n z‖)⁻¹ ≤ (1 - r)⁻¹ := by gcongr
  have p2 : 0 ≤ (1 - ‖eta_q n z‖)⁻¹ := inv_nonneg.2 (by linarith)
  refine k.trans ?_
  calc ‖eta_q n z‖ ^ 2 * (1 - ‖eta_q n z‖)⁻¹ / 2 + ‖eta_q n z‖ ≤ ‖eta_q n z‖ * 1 * (1 - r)⁻¹ / 2 + ‖eta_q n z‖ := by
        rw [sq]; gcongr; linarith
    _ = ((1 - r)⁻¹ / 2 + 1) * ‖eta_q n z‖ := by ring
    _ ≤ _ := by gcongr

theorem geo {c : ℝ} (hc : 0 < c) (C : ℝ) : Summable fun n : ℕ => C * Real.exp (-(2 * Real.pi * c)) ^ (n + 1) :=
  ((summable_nat_add_iff 1).2 (summable_geometric_of_lt_one (Real.exp_pos _).le (r_lt hc))).mul_left C

theorem log_summable {z : ℂ} (hz : 0 < z.im) : Summable fun n : ℕ => log (1 - eta_q n z) := (Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (log_le hz le_rfl) (geo hz _)).of_norm

/-- **It is a logarithm of `Δ`.** -/
theorem exp_logD (τ : ℍ) : cexp (logD τ) = discriminant τ := by
  rw [discriminant_eq_q_prod, logD, Complex.exp_add, show (24 : ℂ) = ((24 : ℕ) : ℂ) by norm_num, Complex.exp_nat_mul, cexp_tsum_eq_tprod (fun n => one_sub_eta_q_ne_zero n τ.2) (log_summable τ.2), Multipliable.tprod_pow]
  · congr 1
    rw [Function.Periodic.qParam]; congr 1; simp
  · have := multipliable_one_sub_pow (q := Function.Periodic.qParam 1 (τ : ℂ)) (by
      have := eta_q_norm 0 (τ : ℂ)
      rw [eta_q, zero_add, pow_one, pow_one] at this
      rw [this]; exact r_lt τ.2)
    exact this

theorem logD_cont : ContinuousOn logD Hp := by
  have key : ContinuousOn (fun z => ∑' n : ℕ, log (1 - eta_q n z)) Hp := by
    intro z₀ hz₀
    have h0 : 0 < z₀.im := hz₀
    have c0 : 0 < z₀.im / 2 := by positivity
    have hU : {z : ℂ | z₀.im / 2 < z.im} ∈ 𝓝 z₀ := (isOpen_lt continuous_const continuous_im).mem_nhds (by simp only [mem_ofPred_eq]; linarith)
    refine (ContinuousOn.continuousAt ?_ hU).continuousWithinAt
    refine continuousOn_tsum (fun n => ?_) (geo c0 _) fun n z hz => log_le c0 (le_of_lt hz) n
    intro z hz
    have hz' : 0 < z.im := c0.trans hz
    have sl : 1 - eta_q n z ∈ slitPlane := by
      rw [sub_eq_add_neg]
      refine mem_slitPlane_of_norm_lt_one ?_
      rw [norm_neg, eta_q_norm]
      exact pow_lt_one₀ (Real.exp_pos _).le (r_lt hz') (Nat.succ_ne_zero n)
    have ce : Continuous fun z => 1 - eta_q n z := by simp only [eta_q_eq_pow]; fun_prop
    exact (ContinuousAt.clog ce.continuousAt sl).continuousWithinAt
  exact (Continuous.continuousOn (by fun_prop)).add (continuousOn_const.mul key)

/-! ## The shear `T` -/

theorem logD_T (τ : ℂ) : logD (τ + 1) = logD τ + 2 * Real.pi * I := by
  have e : ∀ n : ℕ, eta_q n (τ + 1) = eta_q n τ := fun n => by
    rw [eta_q_eq_pow, eta_q_eq_pow]; congr 1
    rw [mul_add, mul_one, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
  simp only [logD, e]; ring

theorem logD_T_nat (τ : ℂ) (a : ℕ) : logD (τ + a) = logD τ + 2 * Real.pi * I * a := by
  induction a with
  | zero => simp
  | succ a ih => rw [Nat.cast_succ, ← add_assoc, logD_T, ih]; ring

/-! ## A continuous function whose exponential is one is constant -/

theorem const_of_exp {X : Type*} [TopologicalSpace X] {s : Set X} (hs : IsPreconnected s) {f : X → ℂ} (hf : ContinuousOn f s) (h : ∀ z ∈ s, cexp (f z) = 1) {z w : X} (hz : z ∈ s) (hw : w ∈ s) : f z = f w := by
  refine hs.induction₂ (fun x y => f x = f y) (fun x hx => ?_) (fun _ _ _ _ _ _ a b => a.trans b) (fun _ _ _ _ a => a.symm) hz hw
  have n := (hf x hx).eventually (Metric.ball_mem_nhds (f x) one_pos)
  filter_upwards [n, self_mem_nhdsWithin] with y hy hys
  obtain ⟨m, hm⟩ := Complex.exp_eq_one_iff.1 (h x hx)
  obtain ⟨k, hk⟩ := Complex.exp_eq_one_iff.1 (h y hys)
  rw [dist_eq_norm, hm, hk, ← sub_mul, norm_mul, ← Int.cast_sub, Complex.norm_intCast] at hy
  have t : ‖(2 : ℂ) * Real.pi * I‖ = 2 * Real.pi := by simp [abs_of_pos Real.pi_pos]
  rw [t] at hy
  have b : |((k - m : ℤ) : ℝ)| < 1 := by nlinarith [abs_nonneg ((k - m : ℤ) : ℝ), Real.pi_gt_three]
  have : k - m = 0 := Int.abs_lt_one_iff.1 (by exact_mod_cast b)
  rw [hm, hk, sub_eq_zero.1 this]

theorem Hp_pre : IsPreconnected Hp := (convex_halfSpace_im_gt 0).isPreconnected

/-! ## The crossover `S` -/

theorem neg_inv_im {τ : ℂ} (h : 0 < τ.im) : 0 < (-τ⁻¹).im := by
  rw [neg_im, inv_im, neg_div, neg_neg]
  exact div_pos h (normSq_pos.2 fun e => by rw [e] at h; simp at h)

theorem ne_zero_of_im {τ : ℂ} (h : 0 < τ.im) : τ ≠ 0 := fun e => by rw [e] at h; simp at h

theorem slit_of_im {τ : ℂ} (h : 0 < τ.im) : τ ∈ slitPlane := mem_slitPlane_iff.2 (Or.inr h.ne')

theorem delta_S (τ : ℍ) : discriminant (UpperHalfPlane.mk (-(τ : ℂ)⁻¹) (neg_inv_im τ.2)) = (τ : ℂ) ^ 12 * discriminant τ := by
  have he : ModularForm.eta (-(τ : ℂ)⁻¹) = (Complex.sqrt I)⁻¹ * (Complex.sqrt τ * ModularForm.eta τ) := by simpa [neg_div] using eta_comp_eq_csqrt_I_inv τ.2
  change ModularForm.eta (-(τ : ℂ)⁻¹) ^ 24 = (τ : ℂ) ^ 12 * ModularForm.eta τ ^ 24
  have sq24 : ∀ {z : ℂ}, z ≠ 0 → Complex.sqrt z ^ 24 = z ^ 12 := fun {z} hz => by
    rw [show 24 = 2 * 12 by norm_num, pow_mul]; congr 1
    rw [Complex.sqrt, sq, ← Complex.cpow_add _ _ hz]; norm_num
  rw [he, mul_pow, mul_pow, inv_pow, sq24 I_ne_zero, sq24 (ne_zero_of_im τ.2), show (I : ℂ) ^ 12 = 1 by rw [show 12 = 4 * 3 by norm_num, pow_mul, I_pow_four, one_pow], inv_one, one_mul]

/-- **The crossover.** -/
theorem logD_S {τ : ℂ} (h : 0 < τ.im) : logD (-τ⁻¹) = logD τ + 12 * log τ - 6 * Real.pi * I := by
  let f : ℂ → ℂ := fun τ => logD (-τ⁻¹) - logD τ - 12 * log τ
  have c1 : ContinuousOn (fun τ : ℂ => -τ⁻¹) Hp := (continuousOn_inv₀.mono fun z hz => ne_zero_of_im hz).neg
  have fc : ContinuousOn f Hp := ((logD_cont.comp c1 fun z hz => neg_inv_im hz).sub logD_cont).sub (continuousOn_const.mul (continuousOn_id.clog fun z hz => slit_of_im hz))
  have fe : ∀ z ∈ Hp, cexp (f z) = 1 := fun z hz => by
    have a := exp_logD (UpperHalfPlane.mk (-z⁻¹) (neg_inv_im hz))
    have b := exp_logD (UpperHalfPlane.mk z hz)
    have d := delta_S (UpperHalfPlane.mk z hz)
    have n := discriminant_ne_zero (UpperHalfPlane.mk z hz)
    simp only at a b d
    have z0 := ne_zero_of_im hz
    simp only [f]
    rw [Complex.exp_sub, Complex.exp_sub, a, b, d, show (12 : ℂ) = ((12 : ℕ) : ℂ) by norm_num, Complex.exp_nat_mul, Complex.exp_log z0]
    field_simp
  have k := const_of_exp Hp_pre fc fe (show τ ∈ Hp from h) (show I ∈ Hp by simp)
  have v : f I = -(6 * Real.pi * I) := by
    simp only [f]
    rw [show -I⁻¹ = I by rw [inv_I, neg_neg], log_I]; ring
  rw [v] at k
  simp only [f] at k
  linear_combination k

/-! ## The other shear -/

theorem arg_up {τ : ℂ} (h : 0 < τ.im) : 0 < arg τ ∧ arg τ < Real.pi := by
  refine ⟨lt_of_le_of_ne (arg_nonneg_iff.2 h.le) fun e => ?_, lt_of_le_of_ne (arg_le_pi τ) fun e => ?_⟩
  · have := (arg_eq_zero_iff.1 e.symm).2; linarith
  · have := (arg_eq_pi_iff.1 e).2; linarith

theorem log_im' (z : ℂ) : (log z).im = arg z := log_im z

/-- Two logarithms of the same number whose angles differ by less than a turn agree. -/
theorem eq_of_exp {a b : ℂ} (h : cexp a = cexp b) (h1 : |a.im - b.im| < 2 * Real.pi) : a = b := by
  obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 h
  have e : a.im - b.im = n * (2 * Real.pi) := by rw [hn]; simp
  rw [e, abs_mul, abs_of_pos Real.two_pi_pos] at h1
  have : |(n : ℝ)| < 1 := by nlinarith [Real.pi_pos, abs_nonneg (n : ℝ)]
  have : n = 0 := Int.abs_lt_one_iff.1 (by exact_mod_cast this)
  rw [hn, this]; simp

/-- **The other shear takes one turn away.** -/
theorem logD_R {τ : ℂ} (h : 0 < τ.im) : logD (τ / (τ + 1)) = logD τ + 12 * log (τ + 1) - 2 * Real.pi * I := by
  have t0 := ne_zero_of_im h
  have h1 : 0 < (τ + 1).im := by simpa using h
  have t1 := ne_zero_of_im h1
  have hw : 0 < (-τ⁻¹ - 1).im := by simpa using neg_inv_im h
  have w0 := ne_zero_of_im hw
  have a := logD_S hw
  have b := logD_S h
  have c := logD_T (-τ⁻¹ - 1)
  rw [sub_add_cancel] at c
  have e : -(-τ⁻¹ - 1)⁻¹ = τ / (τ + 1) := by
    have : -τ⁻¹ - 1 = -((τ + 1) / τ) := by field_simp; ring
    rw [this, inv_neg, neg_neg, inv_div]
  rw [e] at a
  have l : log τ + log (-τ⁻¹ - 1) = log (τ + 1) + Real.pi * I := by
    refine eq_of_exp ?_ ?_
    · rw [Complex.exp_add, Complex.exp_add, exp_log t0, exp_log w0, exp_log t1, Complex.exp_pi_mul_I]; field_simp; ring
    · have p := arg_up h
      have q := arg_up hw
      have r := arg_up h1
      simp only [add_im, log_im, mul_im, ofReal_re, I_im, mul_one, ofReal_im, I_re, mul_zero, add_zero]
      rw [abs_lt]; constructor <;> linarith [Real.pi_pos]
  linear_combination a + b - c + 12 * l

end RH.EraKnot
