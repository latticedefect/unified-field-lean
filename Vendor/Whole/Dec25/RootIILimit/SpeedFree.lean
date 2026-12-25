import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.NumberTheory.Harmonic.Bounds

/-!
# The free analogue: the energy above the lowest one is at most of the size `log n`

The analogue with real-valued fields in place of points of the table, `H = ρ ∑ (p_i² + e^{−2τ}(φ_i − φ_{i+1})²)`, is a set of independent oscillators whose frequencies `ω_k(τ) = ω_k e^{−τ}`
fall with the time. The lowest state of the time `0` evolves by a complex solution `u = a + ib` of `u'' = −ω(τ)² u` with `|u|² = 1/2ω`, `u' = −iωu` at the time `0`. **These are statements
about ordinary differential equations: the passage from the quantised field to them is the usual one and is not formalised here, and nothing here is about the table.**

* `Mode`: the four real components of `(u, u')`, with the equation, and the values at `0`. `en`: the mean energy of the mode; `ω(τ)/2` is the lowest one.
* **`mode_above`**: for `τ ≥ 0` and `ω(τ) ≥ 1` the energy above the lowest one is between `0` and `1/(3ω(τ))`. The proof is one identity, `(e − D/2)' = −e` with `D = Re(ū u')`, and the
  conservation of `Im(ū u')`. The identity needs the fields to be scaled: the vector field `φ ∂_φ` multiplies `(φ_i − φ_{i+1})²` by a constant. The hyperbolic plane has no such vector
  field, which is why this proof does not pass to the table.
* **`sum_above_log`**: for `m` modes with `ω_k(0) ≥ c k` the sum is at most `e^τ (1 + log m)/(3c)`. For the lattice `ω_k(0) = 2n sin(πk/n) ≥ 4k`. This is the upper half of the growth `log n` that
  `TimesEnergy.lean` reports from a computation; that it does grow is computed and not proved.
* `mode_velocity`: the mean square of the velocity of each mode is at most twice its value at `0` (the statement gives `p² + q² ≤ ω`, the value at the start is `ω/2`; the sharp bound, the value at `0` itself, is true and was proved by an independent check, not in this file), so that of a smeared linear field has a bound with no number of points in it.

New: all of it. Used: Mathlib only.
-/

set_option autoImplicit false

noncomputable section

namespace RH.GravityLaw.RootIILimit.Free

open Set

/-- The frequency at the time `τ`. -/
def freq (ω τ : ℝ) : ℝ := ω * Real.exp (-τ)

/-- **A mode of the free field that starts in its lowest state at the time `0`**: `u = a + ib`, `u' = p + iq`. -/
structure Mode (ω : ℝ) (a b p q : ℝ → ℝ) : Prop where
  da : ∀ t, HasDerivAt a (p t) t
  db : ∀ t, HasDerivAt b (q t) t
  dp : ∀ t, HasDerivAt p (-(freq ω t) ^ 2 * a t) t
  dq : ∀ t, HasDerivAt q (-(freq ω t) ^ 2 * b t) t
  a0 : a 0 = 1 / √(2 * ω)
  b0 : b 0 = 0
  p0 : p 0 = 0
  q0 : q 0 = -ω * a 0

/-- The mean energy of the mode. -/
def en (ω : ℝ) (a b p q : ℝ → ℝ) (t : ℝ) : ℝ := (p t ^ 2 + q t ^ 2 + freq ω t ^ 2 * (a t ^ 2 + b t ^ 2)) / 2

theorem hasDerivAt_freq (ω t : ℝ) : HasDerivAt (freq ω) (-freq ω t) t :=
  (((hasDerivAt_id t).neg.exp).const_mul ω).congr_deriv (by simp [freq])

variable {ω : ℝ} (hω : 0 < ω) {a b p q : ℝ → ℝ} (H : Mode ω a b p q)
include hω H

theorem en_zero : en ω a b p q 0 = ω / 2 := by
  have h : a 0 ^ 2 = 1 / (2 * ω) := by rw [H.a0, div_pow, Real.sq_sqrt (by positivity), one_pow]
  rw [en, H.p0, H.q0, H.b0, mul_pow, h, freq]
  simp only [neg_zero, Real.exp_zero, mul_one]
  field_simp
  ring

/-- `Im(ū u')` does not change. -/
theorem wronskian (t : ℝ) : a t * q t - b t * p t = -1 / 2 := by
  have h1 : ∀ s, HasDerivAt (fun s => a s * q s - b s * p s) 0 s := fun s =>
    (((H.da s).mul (H.dq s)).sub ((H.db s).mul (H.dp s))).congr_deriv (by ring)
  have h2 := is_const_of_deriv_eq_zero (fun s => (h1 s).differentiableAt) (fun s => (h1 s).deriv) t 0
  beta_reduce at h2
  have h : a 0 ^ 2 = 1 / (2 * ω) := by rw [H.a0, div_pow, Real.sq_sqrt (by positivity), one_pow]
  rw [h2, H.q0, H.b0, H.p0, show a 0 * (-ω * a 0) - 0 * 0 = -ω * a 0 ^ 2 by ring, h]
  field_simp

theorem hasDerivAt_en (t : ℝ) : HasDerivAt (en ω a b p q) (-freq ω t ^ 2 * (a t ^ 2 + b t ^ 2)) t := by
  have h := ((((H.dp t).pow 2).add ((H.dq t).pow 2)).add (((hasDerivAt_freq ω t).pow 2).mul (((H.da t).pow 2).add ((H.db t).pow 2)))).div_const 2
  refine h.congr_deriv ?_
  simp only [Pi.add_apply, Pi.pow_apply]
  push_cast
  ring

/-- **The velocity of a mode is bounded by its value at the time `0`.** -/
theorem mode_velocity {t : ℝ} (ht : 0 ≤ t) : p t ^ 2 + q t ^ 2 ≤ ω := by
  have h1 : Antitone (en ω a b p q) := antitone_of_hasDerivAt_nonpos (fun s => hasDerivAt_en hω H s) fun s => by
    have : 0 ≤ freq ω s ^ 2 * (a s ^ 2 + b s ^ 2) := by positivity
    simp only [Pi.zero_apply]
    linarith
  have h2 := h1 ht
  rw [en_zero hω H, en] at h2
  have h3 : 0 ≤ freq ω t ^ 2 * (a t ^ 2 + b t ^ 2) := by positivity
  linarith

/-- **The energy of a mode above the lowest one is at most `1/(3ω(τ))`**, for `τ ≥ 0`, as long as `ω(τ) ≥ 1`. -/
theorem mode_above {t : ℝ} (ht : 0 ≤ t) (h1 : 1 ≤ freq ω t) : 0 ≤ en ω a b p q t - freq ω t / 2 ∧ en ω a b p q t - freq ω t / 2 ≤ 1 / (3 * freq ω t) := by
  have hf : ∀ s, 0 < freq ω s := fun s => mul_pos hω (Real.exp_pos _)
  -- `E² ≥ ω² (D² + ¼)`
  have h2 : ∀ s, freq ω s ^ 2 * ((a s * p s + b s * q s) ^ 2 + 1 / 4) ≤ en ω a b p q s ^ 2 := fun s => by
    have w := wronskian hω H s
    have e : (a s * p s + b s * q s) ^ 2 + 1 / 4 = (a s ^ 2 + b s ^ 2) * (p s ^ 2 + q s ^ 2) := by
      have : (1 : ℝ) / 4 = (a s * q s - b s * p s) ^ 2 := by rw [w]; norm_num
      rw [this]; ring
    rw [e, en]
    nlinarith [sq_nonneg (p s ^ 2 + q s ^ 2 - freq ω s ^ 2 * (a s ^ 2 + b s ^ 2))]
  have hE0 : ∀ s, 0 ≤ en ω a b p q s := fun s => by unfold en; positivity
  have h3 : ∀ s, 0 ≤ en ω a b p q s - freq ω s / 2 := fun s => by
    have k1 : (freq ω s / 2) ^ 2 ≤ en ω a b p q s ^ 2 := by
      refine le_trans ?_ (h2 s)
      nlinarith [mul_nonneg (sq_nonneg (freq ω s)) (sq_nonneg (a s * p s + b s * q s))]
    have := abs_le_of_sq_le_sq k1 (hE0 s)
    linarith [le_abs_self (freq ω s / 2)]
  -- `(e − D/2)' = −e`
  have h4 : ∀ s, HasDerivAt (fun s => en ω a b p q s - freq ω s / 2 - (a s * p s + b s * q s) / 2) (-(en ω a b p q s - freq ω s / 2)) s := fun s => by
    have k := ((hasDerivAt_en hω H s).sub ((hasDerivAt_freq ω s).div_const 2)).sub
      ((((H.da s).mul (H.dp s)).add ((H.db s).mul (H.dq s))).div_const 2)
    refine k.congr_deriv ?_
    rw [en]; ring
  have h5 : Antitone fun s => en ω a b p q s - freq ω s / 2 - (a s * p s + b s * q s) / 2 :=
    antitone_of_hasDerivAt_nonpos h4 fun s => by simpa using h3 s
  have h6 := h5 ht
  beta_reduce at h6
  rw [en_zero hω H, H.p0, H.b0, show freq ω 0 = ω by simp [freq]] at h6
  refine ⟨h3 t, ?_⟩
  set e := en ω a b p q t - freq ω t / 2 with he
  set D := a t * p t + b t * q t with hD
  set W := freq ω t with hW
  have e0 := h3 t
  have h7 : 2 * e ≤ D := by linarith
  have h8 : W ^ 2 * (D ^ 2 + 1 / 4) ≤ (e + W / 2) ^ 2 := by have := h2 t; rwa [show e + W / 2 = en ω a b p q t by rw [he]; ring]
  have h9 : 4 * e ^ 2 ≤ D ^ 2 := by nlinarith
  have hW0 := hf t
  -- `4 W² e² ≤ e² + e W`
  have h10 : 4 * W ^ 2 * e ^ 2 ≤ e ^ 2 + e * W := by nlinarith [mul_le_mul_of_nonneg_left h9 (sq_nonneg W)]
  have hW2 : 1 ≤ W ^ 2 := one_le_pow₀ h1
  have h11 : 3 * W ^ 2 * e ^ 2 ≤ e * W := by nlinarith [sq_nonneg e]
  rw [le_div_iff₀ (by positivity)]
  rcases e0.eq_or_lt with h | h
  · have h' : e = 0 := h.symm
    rw [h']; norm_num
  · have h12 : e * W * (3 * W * e) ≤ e * W * 1 := by nlinarith
    have := le_of_mul_le_mul_left h12 (by positivity)
    linarith

omit hω H in
/-- **The energy of `m` modes above the lowest one is at most a multiple of `1 + log m`.** -/
theorem sum_above_log {m : ℕ} {ω : ℕ → ℝ} {a b p q : ℕ → ℝ → ℝ} {c t : ℝ} (ht : 0 ≤ t) (hc : 1 ≤ c * Real.exp (-t)) (hω : ∀ k ∈ Finset.Icc 1 m, c * k ≤ ω k)
    (H : ∀ k ∈ Finset.Icc 1 m, Mode (ω k) (a k) (b k) (p k) (q k)) :
    ∑ k ∈ Finset.Icc 1 m, (en (ω k) (a k) (b k) (p k) (q k) t - freq (ω k) t / 2) ≤ Real.exp t / (3 * c) * (1 + Real.log m) := by
  have hc0 : 0 < c := by
    by_contra h
    push Not at h
    have := mul_nonpos_of_nonpos_of_nonneg h (Real.exp_pos (-t)).le
    linarith
  have h1 : ∀ k ∈ Finset.Icc 1 m, en (ω k) (a k) (b k) (p k) (q k) t - freq (ω k) t / 2 ≤ Real.exp t / (3 * c) * (k : ℝ)⁻¹ := fun k hk => by
    have k1 : (1 : ℝ) ≤ k := by exact_mod_cast (Finset.mem_Icc.1 hk).1
    have k2 := hω k hk
    have k3 : 0 < ω k := lt_of_lt_of_le (by positivity) k2
    have k4 : c * Real.exp (-t) * k ≤ freq (ω k) t := by
      rw [freq, mul_right_comm]
      exact mul_le_mul_of_nonneg_right k2 (Real.exp_pos _).le
    have k5 : 1 ≤ freq (ω k) t := le_trans (by nlinarith) k4
    refine (mode_above k3 (H k hk) ht k5).2.trans ?_
    have k6 : Real.exp t / (3 * c) * (k : ℝ)⁻¹ = 1 / (3 * (c * Real.exp (-t) * k)) := by rw [Real.exp_neg]; field_simp
    rw [k6]
    gcongr
  refine (Finset.sum_le_sum h1).trans ?_
  rw [← Finset.mul_sum]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have h2 := harmonic_le_one_add_log m
  rw [harmonic_eq_sum_Icc] at h2
  push_cast at h2
  exact h2

end RH.GravityLaw.RootIILimit.Free

#print axioms RH.GravityLaw.RootIILimit.Free.mode_velocity
#print axioms RH.GravityLaw.RootIILimit.Free.mode_above
#print axioms RH.GravityLaw.RootIILimit.Free.sum_above_log
