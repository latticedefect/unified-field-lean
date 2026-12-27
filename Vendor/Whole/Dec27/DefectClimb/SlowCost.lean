import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# The arithmetic of the slow flip

The estimates on real numbers that `TypicalFlux.lean` uses, apart from the lattice. `n` is the volume of the slice, `ℓ = 1 + log β`, `w = β^{1/4}`, `m` the number of steps, `w ≤ m ≤ 2w`.

* `step_cost`: one step of the flip costs at most `32168 n⁴ ℓ w²`; `flip_exponent`: the `m` steps with the ends cost at most `65000 n⁴ ℓ w³`.
* `rate_exponent`: a rate `ρ/2` every `m + 1` steps, over `t` steps, against the price `c^{−2}` of the start.
* `share_of_rest`: from `F ≤ q (F + P)` to `F ≤ e^{−2} P`. `log_small`: `(1 + log β) β^{3/4}` is below every multiple of `β`.
-/

set_option autoImplicit false

noncomputable section

namespace RH.DefectClimb

open Filter Real

/-! ### 1. One step -/

/-- The root of a typical action, in the unit `1/w²`. -/
theorem cost_root {n w ℓ s : ℝ} (hn : 1 ≤ n) (hw : 1 ≤ w) (hℓ : 1 ≤ ℓ) (hs : s = 308 * (n * ℓ) / w ^ 4) :
    (w ^ 2 * √(2 * s)) ^ 2 = 616 * (n * ℓ) ∧ w ^ 2 * √(2 * s) ≤ 25 * (n * ℓ) := by
  have hw0 : 0 < w := by linarith
  have hnl : 1 ≤ n * ℓ := one_le_mul_of_one_le_of_one_le hn hℓ
  have hs0 : 0 ≤ s := by rw [hs]; positivity
  have e1 : w ^ 4 * s = 308 * (n * ℓ) := by rw [hs]; field_simp
  have e2 : (w ^ 2 * √(2 * s)) ^ 2 = 616 * (n * ℓ) := by
    rw [mul_pow, Real.sq_sqrt (by positivity)]; linear_combination 2 * e1
  refine ⟨e2, ?_⟩
  generalize n * ℓ = X at *
  have h : X ≤ X ^ 2 := by nlinarith
  exact (pow_le_pow_iff_left₀ (by positivity) (by positivity) two_ne_zero).1 (by rw [e2, mul_pow]; linarith)

/-- The misfit of the axes. -/
theorem cost_misfit {n B w ℓ s : ℝ} (hn : 1 ≤ n) (hB0 : 0 ≤ B) (hB : B ≤ n) (hw : 1 ≤ w) (hℓ : 1 ≤ ℓ) (hs : s = 308 * (n * ℓ) / w ^ 4) :
    w ^ 4 * (2 * √(B * √(2 * s)) + 2 * (B * √(2 * s))) ^ 2 ≤ 200 * (n ^ 2 * (ℓ * w ^ 2)) + 4928 * (n ^ 3 * ℓ) := by
  obtain ⟨e2, e3⟩ := cost_root hn hw hℓ hs
  have hw0 : 0 < w := by linarith
  have hn0 : 0 < n := by linarith
  have hℓ0 : 0 < ℓ := by linarith
  have hη0 : 0 ≤ √(2 * s) := Real.sqrt_nonneg _
  generalize √(2 * s) = η at *
  have hQ0 : 0 ≤ B * η := by positivity
  have hQη : B * η ≤ n * η := mul_le_mul_of_nonneg_right hB hη0
  generalize B * η = Q at *
  have e4 : (2 * √Q + 2 * Q) ^ 2 ≤ 8 * Q + 8 * Q ^ 2 := by
    have h1 : √Q ^ 2 = Q := Real.sq_sqrt hQ0
    linarith [sq_nonneg (√Q - Q), show (2 * √Q + 2 * Q) ^ 2 = 8 * √Q ^ 2 + 8 * Q ^ 2 - 4 * (√Q - Q) ^ 2 by ring]
  have h1 : w ^ 4 * Q ≤ 25 * (n ^ 2 * (ℓ * w ^ 2)) := by
    calc w ^ 4 * Q ≤ w ^ 4 * (n * η) := mul_le_mul_of_nonneg_left hQη (by positivity)
      _ = w ^ 2 * n * (w ^ 2 * η) := by ring
      _ ≤ w ^ 2 * n * (25 * (n * ℓ)) := mul_le_mul_of_nonneg_left e3 (by positivity)
      _ = _ := by ring
  have h2 : w ^ 4 * Q ^ 2 ≤ 616 * (n ^ 3 * ℓ) := by
    calc w ^ 4 * Q ^ 2 ≤ w ^ 4 * (n * η) ^ 2 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hQ0 hQη 2) (by positivity)
      _ = n ^ 2 * (w ^ 2 * η) ^ 2 := by ring
      _ = _ := by rw [e2]; ring
  calc _ ≤ w ^ 4 * (8 * Q + 8 * Q ^ 2) := mul_le_mul_of_nonneg_left e4 (by positivity)
    _ = 8 * (w ^ 4 * Q) + 8 * (w ^ 4 * Q ^ 2) := by ring
    _ ≤ _ := by linarith

/-- The turn of a step. -/
theorem cost_turn {w m : ℝ} (hw : 1 ≤ w) (hm : w ≤ m) : w ^ 4 * (π / m) ^ 2 ≤ 10 * w ^ 2 := by
  have hw0 : 0 < w := by linarith
  have hm0 : 0 < m := by linarith
  have hp : π ^ 2 ≤ 10 := by have := pi_lt_d2; have := pi_pos; nlinarith
  rw [div_pow, mul_div_assoc', div_le_iff₀ (by positivity)]
  calc w ^ 4 * π ^ 2 ≤ w ^ 4 * 10 := mul_le_mul_of_nonneg_left hp (by positivity)
    _ = 10 * w ^ 2 * w ^ 2 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hw0.le hm 2) (by positivity)

/-- **The cost of one step**: with the action of a typical slice, `308 n ℓ / β`, and `w ≤ m`, at most `32168 n⁴ ℓ w²`. -/
theorem step_cost {n B w ℓ m s : ℝ} (hn : 1 ≤ n) (hB0 : 0 ≤ B) (hB : B ≤ n) (hw : 1 ≤ w) (hℓ : 1 ≤ ℓ) (hm : w ≤ m) (hs : s = 308 * (n * ℓ) / w ^ 4) :
    w ^ 4 * (2 * (2 * s + 3 * n * (2 * √(B * √(2 * s)) + 2 * (B * √(2 * s))) ^ 2) + 3 * n * (π / m) ^ 2 + 96 * n * (1 / w ^ 2) ^ 2) ≤ 32168 * (n ^ 4 * (ℓ * w ^ 2)) := by
  have hw0 : 0 < w := by linarith
  have hn0 : 0 < n := by linarith
  have hℓ0 : 0 < ℓ := by linarith
  have e1 : w ^ 4 * s = 308 * (n * ℓ) := by rw [hs]; field_simp
  have e7 : w ^ 4 * (1 / w ^ 2) ^ 2 = 1 := by field_simp
  have h2 := mul_le_mul_of_nonneg_left (cost_misfit hn hB0 hB hw hℓ hs) (by positivity : 0 ≤ 6 * n)
  have h3 := mul_le_mul_of_nonneg_left (cost_turn hw hm) (by positivity : 0 ≤ 3 * n)
  generalize (2 * √(B * √(2 * s)) + 2 * (B * √(2 * s))) ^ 2 = M at *
  generalize (π / m) ^ 2 = P at *
  generalize (1 / w ^ 2) ^ 2 = R at *
  have h4 : w ^ 4 * (2 * (2 * s + 3 * n * M) + 3 * n * P + 96 * n * R) = 4 * (w ^ 4 * s) + 6 * n * (w ^ 4 * M) + 3 * n * (w ^ 4 * P) + 96 * n * (w ^ 4 * R) := by ring
  rw [h4, e1, e7]
  have hw2 : 1 ≤ w ^ 2 := one_le_pow₀ hw
  have n2 : n ≤ n ^ 4 := le_self_pow₀ hn (by norm_num)
  have n3 : n ^ 3 ≤ n ^ 4 := pow_le_pow_right₀ hn (by norm_num)
  have l1 : ℓ ≤ ℓ * w ^ 2 := le_mul_of_one_le_right hℓ0.le hw2
  have l2 : w ^ 2 ≤ ℓ * w ^ 2 := le_mul_of_one_le_left (by positivity) hℓ
  have t1 : n * ℓ ≤ n ^ 4 * (ℓ * w ^ 2) := mul_le_mul n2 l1 hℓ0.le (by positivity)
  have t2 : n ^ 3 * (ℓ * w ^ 2) ≤ n ^ 4 * (ℓ * w ^ 2) := mul_le_mul_of_nonneg_right n3 (by positivity)
  have t3 : n ^ 4 * ℓ ≤ n ^ 4 * (ℓ * w ^ 2) := mul_le_mul_of_nonneg_left l1 (by positivity)
  have t4 : n * w ^ 2 ≤ n ^ 4 * (ℓ * w ^ 2) := mul_le_mul n2 l2 (by positivity) (by positivity)
  have t5 : n * 1 ≤ n ^ 4 * (ℓ * w ^ 2) := mul_le_mul n2 (hw2.trans l2) zero_le_one (by positivity)
  have r1 : 6 * n * (200 * (n ^ 2 * (ℓ * w ^ 2)) + 4928 * (n ^ 3 * ℓ)) = 1200 * (n ^ 3 * (ℓ * w ^ 2)) + 29568 * (n ^ 4 * ℓ) := by ring
  have r2 : 3 * n * (10 * w ^ 2) = 30 * (n * w ^ 2) := by ring
  rw [r1] at h2; rw [r2] at h3
  have hp : 0 ≤ n ^ 4 * (ℓ * w ^ 2) := by positivity
  linarith

/-! ### 2. The whole flip -/

/-- **The `m` steps with their ends** cost at most `65000 n⁴ ℓ w³`: `v` is the volume of a ball at each link, `X` the cost of a step, `k` the kernel between the two slices. -/
theorem flip_exponent {N m : ℕ} (hN : 1 ≤ N) {w ℓ v X k : ℝ} (hw : 1 ≤ w) (hℓ : 1 ≤ ℓ) (hm : (m : ℝ) ≤ 2 * w) (hv : exp (-(8 * ℓ)) ≤ v)
    (hX : X ≤ 32168 * ((N : ℝ) ^ 4 * (ℓ * w ^ 2))) (hk : exp (-(154 * (N * ℓ))) ≤ k) :
    exp (-(65000 * ((N : ℝ) ^ 4 * (ℓ * w ^ 3)))) ≤ (v ^ N * exp (-X) * v ^ (3 * N)) ^ m * (exp (-(27 * (N : ℝ))) * k ^ 2) := by
  have hn : (1 : ℝ) ≤ N := by exact_mod_cast hN
  generalize hnn : (N : ℝ) = n at *
  have hw0 : 0 < w := by linarith
  have hn0 : 0 < n := by linarith
  have hℓ0 : 0 < ℓ := by linarith
  have hv0 : 0 < v := (exp_pos _).trans_le hv
  have hw2 : 1 ≤ w ^ 2 := one_le_pow₀ hw
  have hw3 : 1 ≤ w ^ 3 := one_le_pow₀ hw
  have n2 : n ≤ n ^ 4 := le_self_pow₀ hn (by norm_num)
  have h1 : exp (-(32200 * (n ^ 4 * (ℓ * w ^ 2)))) ≤ v ^ N * exp (-X) * v ^ (3 * N) := by
    have a1 : v ^ N * exp (-X) * v ^ (3 * N) = v ^ (4 * N) * exp (-X) := by ring
    have a2 : exp (-(8 * ℓ)) ^ (4 * N) ≤ v ^ (4 * N) := pow_le_pow_left₀ (exp_pos _).le hv _
    have a3 : n * ℓ ≤ n ^ 4 * (ℓ * w ^ 2) := mul_le_mul n2 (le_mul_of_one_le_right hℓ0.le hw2) hℓ0.le (by positivity)
    rw [a1]
    refine le_trans ?_ (mul_le_mul_of_nonneg_right a2 (exp_pos _).le)
    rw [← exp_nat_mul, ← exp_add, exp_le_exp]
    push_cast; rw [hnn]
    linarith [show 4 * n * -(8 * ℓ) = -(32 * (n * ℓ)) by ring]
  have h2 : exp (-(64400 * (n ^ 4 * (ℓ * w ^ 3)))) ≤ (v ^ N * exp (-X) * v ^ (3 * N)) ^ m := by
    refine le_trans ?_ (pow_le_pow_left₀ (exp_pos _).le h1 m)
    rw [← exp_nat_mul, exp_le_exp]
    have a1 := mul_le_mul_of_nonneg_right hm (by positivity : 0 ≤ 32200 * (n ^ 4 * (ℓ * w ^ 2)))
    linarith [show 2 * w * (32200 * (n ^ 4 * (ℓ * w ^ 2))) = 64400 * (n ^ 4 * (ℓ * w ^ 3)) by ring]
  have h3 : exp (-(335 * (n * ℓ))) ≤ exp (-(27 * n)) * k ^ 2 := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (exp_pos _).le hk 2) (exp_pos _).le)
    rw [← exp_nat_mul, ← exp_add, exp_le_exp]
    push_cast
    have : n ≤ n * ℓ := le_mul_of_one_le_right hn0.le hℓ
    linarith
  have a3 : n * ℓ ≤ n ^ 4 * (ℓ * w ^ 3) := mul_le_mul n2 (le_mul_of_one_le_right hℓ0.le hw3) hℓ0.le (by positivity)
  have a4 : 0 ≤ n ^ 4 * (ℓ * w ^ 3) := by positivity
  calc _ ≤ exp (-(64400 * (n ^ 4 * (ℓ * w ^ 3)))) * exp (-(335 * (n * ℓ))) := by rw [← exp_add, exp_le_exp]; linarith
    _ ≤ _ := mul_le_mul h2 h3 (exp_pos _).le (by positivity)

/-! ### 3. Many flips -/

/-- **The rate over `t` steps**: `(1 − ρ/2)^j c^{−2}` with `j = ⌊(t − 2)/(m + 1)⌋`, `ρ = e^{−A}`, `c = e^{−B}`, is at most `exp (2A − t e^{−2A})`. -/
theorem rate_exponent {m t : ℕ} (ht : 2 ≤ t) {w A B : ℝ} (hw : 1 ≤ w) (hm : (m : ℝ) ≤ 2 * w) (hA : 12 * w ≤ A) (hB : 2 * B + 1 ≤ 2 * A) :
    (1 - exp (-A) / 2) ^ ((t - 2) / (m + 1)) / exp (-B) ^ 2 ≤ exp (2 * A - t * exp (-(2 * A))) := by
  set j := (t - 2) / (m + 1) with hj
  set ρ := exp (-A) with hρ
  have hρ0 : 0 < ρ := exp_pos _
  have hρ1 : ρ ≤ 1 := exp_le_one_iff.2 (by linarith)
  have hw0 : 0 < w := by linarith
  have h1 : t - 1 ≤ (m + 1) * (j + 1) := by
    have := Nat.lt_mul_div_succ (t - 2) (Nat.succ_pos m)
    rw [← hj] at this
    have h : m.succ * (j + 1) = (m + 1) * (j + 1) := rfl
    omega
  have h2 : (t : ℝ) - 1 ≤ (m + 1) * (j + 1) := by
    have h := (Nat.cast_le (α := ℝ)).2 h1
    rw [Nat.cast_sub (by omega)] at h
    push_cast at h; linarith
  have ht2 : (2 : ℝ) ≤ t := by exact_mod_cast ht
  have h3 : (t : ℝ) ≤ 6 * w * (j + 1) := by
    have hj0 : (0 : ℝ) ≤ j + 1 := by positivity
    have := mul_le_mul_of_nonneg_right (by linarith : (m : ℝ) + 1 ≤ 3 * w) hj0
    linarith
  -- the rate against `e^{−2A}`
  have h4 : 12 * w * exp (-(2 * A)) ≤ ρ := by
    have e : exp (-(2 * A)) = ρ * ρ := by rw [hρ, ← exp_add]; congr 1; ring
    have h5 : A * ρ ≤ 1 := by
      have h6 : A * ρ ≤ exp A * ρ := mul_le_mul_of_nonneg_right (by linarith [add_one_le_exp A]) hρ0.le
      rwa [hρ, ← exp_add, add_neg_cancel, exp_zero] at h6
    have h7 := mul_le_mul_of_nonneg_right hA hρ0.le
    rw [e]
    calc 12 * w * (ρ * ρ) = (12 * w * ρ) * ρ := by ring
      _ ≤ 1 * ρ := mul_le_mul_of_nonneg_right (h7.trans h5) hρ0.le
      _ = ρ := one_mul ρ
  have h8 : t * exp (-(2 * A)) ≤ j * (ρ / 2) + 1 / 2 := by
    calc t * exp (-(2 * A)) ≤ 6 * w * (j + 1) * exp (-(2 * A)) := mul_le_mul_of_nonneg_right h3 (exp_pos _).le
      _ = (j + 1) / 2 * (12 * w * exp (-(2 * A))) := by ring
      _ ≤ (j + 1) / 2 * ρ := mul_le_mul_of_nonneg_left h4 (by positivity)
      _ ≤ _ := by linarith
  have h9 : (1 - ρ / 2) ^ j ≤ exp (-(j * (ρ / 2))) := by
    calc _ ≤ exp (-(ρ / 2)) ^ j := pow_le_pow_left₀ (by linarith) (by linarith [add_one_le_exp (-(ρ / 2))]) j
      _ = _ := by rw [← exp_nat_mul]; congr 1; ring
  rw [div_le_iff₀ (by positivity)]
  refine h9.trans ?_
  rw [← exp_nat_mul, ← exp_add, exp_le_exp]
  push_cast; linarith

/-- From a share of the whole to a share of the rest. -/
theorem share_of_rest {F P q : ℝ} (hP : 0 ≤ P) (hF : F ≤ q * (F + P)) (hF0 : 0 ≤ F) (hq : q ≤ exp (-4)) : F ≤ exp (-2) * P := by
  have e1 : exp (-4) = exp (-2) * exp (-2) := by rw [← exp_add]; norm_num
  have e2 : exp (-2) ≤ 1 / 2 := by
    have h := add_one_le_exp (2 : ℝ)
    rw [exp_neg, ← one_div]; exact one_div_le_one_div_of_le (by norm_num) (by linarith)
  have h0 := exp_pos (-2)
  have h1 : F ≤ exp (-4) * (F + P) := hF.trans (mul_le_mul_of_nonneg_right hq (by linarith))
  have h2 : exp (-4) ≤ 1 / 4 := by rw [e1]; nlinarith
  have h3 : exp (-4) ≤ exp (-2) / 2 := by rw [e1]; nlinarith
  have h4 := mul_le_mul_of_nonneg_right h2 hF0
  have h5 := mul_le_mul_of_nonneg_right h3 hP
  have h6 : 0 ≤ exp (-2) * P := by positivity
  linarith

/-- **`(1 + log β) β^{3/4}` is below every multiple of `β`.** -/
theorem log_small {η : ℝ} (hη : 0 < η) : ∀ᶠ β : ℝ in atTop, (1 + Real.log β) * (√√β) ^ 3 ≤ η * β := by
  have hq : Tendsto (fun β : ℝ => √√β) atTop atTop := tendsto_sqrt_atTop.comp tendsto_sqrt_atTop
  have h1 := (Real.isLittleO_log_id_atTop.bound (by positivity : 0 < η / 8))
  have h2 : ∀ᶠ w : ℝ in atTop, 1 + 4 * Real.log w ≤ η * w := by
    filter_upwards [h1, eventually_ge_atTop (1 : ℝ), eventually_ge_atTop (2 / η)] with w a b c
    rw [Real.norm_of_nonneg (Real.log_nonneg b), id, Real.norm_of_nonneg (by linarith)] at a
    rw [div_le_iff₀ hη] at c
    linarith
  filter_upwards [hq.eventually h2, eventually_ge_atTop (1 : ℝ)] with β a b
  have h0 : 0 ≤ β := by linarith
  have h4 : (√√β) ^ 4 = β := by rw [show (√√β) ^ 4 = ((√√β) ^ 2) ^ 2 by ring, Real.sq_sqrt (Real.sqrt_nonneg _), Real.sq_sqrt h0]
  have h5 : Real.log β = 4 * Real.log (√√β) := by
    conv_lhs => rw [← h4]
    rw [Real.log_pow]; norm_num
  rw [h5]
  calc _ ≤ η * √√β * (√√β) ^ 3 := mul_le_mul_of_nonneg_right a (by positivity)
    _ = η * (√√β) ^ 4 := by ring
    _ = _ := by rw [h4]

end RH.DefectClimb

end
