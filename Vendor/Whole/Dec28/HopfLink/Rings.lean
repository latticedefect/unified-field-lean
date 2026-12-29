import Vendor.Whole.Dec28.HopfLink.Crossing
import Vendor.Whole.Dec28.HopfLink.Stereo

/-!
# Two rings

Tom, 2026-12-28: "Prove the total jumps by one when they cross".

A test of `Crossing.jump` on the simplest link. `ring₁` is the unit circle in the plane; `ring₂ s` is a unit circle standing upright on it, with its centre at the distance `2 − s`. Far apart their linking number is zero
(`rings_apart`): it is whole, and less than one. At `s = 0` they touch in one point, cleanly (`rings_cross`). So once the second ring has gone through the first, **`rings_linked`**, the number is `−1`.
-/

set_option autoImplicit false

noncomputable section

namespace RH.HopfLink

open Set MeasureTheory Filter Topology Matrix

/-- The flat ring. -/
def ring₁ (_ : ℝ) (t : ℝ) : V3 := ![Real.cos t, Real.sin t, 0]
/-- The upright ring, with its centre at `2 − s`. -/
def ring₂ (s u : ℝ) : V3 := ![2 - s + Real.cos u, 0, Real.sin u]

theorem ring₁_deriv (s t : ℝ) : HasDerivAt (ring₁ s) ![-Real.sin t, Real.cos t, 0] t := hasDerivAt_pi.2 fun i => by
  fin_cases i
  · exact Real.hasDerivAt_cos t
  · exact Real.hasDerivAt_sin t
  · exact hasDerivAt_const t 0

theorem ring₂_deriv (s u : ℝ) : HasDerivAt (ring₂ s) ![-Real.sin u, 0, Real.cos u] u := hasDerivAt_pi.2 fun i => by
  fin_cases i
  · exact (Real.hasDerivAt_cos u).const_add (2 - s)
  · exact hasDerivAt_const u 0
  · exact Real.hasDerivAt_sin u

theorem rings_family : Family ring₁ ring₂ where
  smooth₁ := contDiff_pi.2 fun i => by
    fin_cases i
    · exact Real.contDiff_cos.comp contDiff_snd
    · exact Real.contDiff_sin.comp contDiff_snd
    · exact contDiff_const
  smooth₂ := contDiff_pi.2 fun i => by
    fin_cases i
    · exact (contDiff_const.sub contDiff_fst).add (Real.contDiff_cos.comp contDiff_snd)
    · exact contDiff_const
    · exact Real.contDiff_sin.comp contDiff_snd
  closed₁ s t := by simp only [ring₁, Real.cos_add_two_pi, Real.sin_add_two_pi]
  closed₂ s t := by simp only [ring₂, Real.cos_add_two_pi, Real.sin_add_two_pi]

/-- Where they touch: in the plane, on the axis. -/
theorem touch {s t u : ℝ} (h : ring₁ s t = ring₂ s u) : Real.cos t = 2 - s + Real.cos u ∧ Real.sin t = 0 ∧ Real.sin u = 0 := by
  have h0 := congrFun h 0
  have h1 := congrFun h 1
  have h2 := congrFun h 2
  simp [ring₁, ring₂] at h0 h1 h2
  exact ⟨h0, h1, h2.symm⟩

theorem unit_of_sin {t : ℝ} (h : Real.sin t = 0) : Real.cos t = 1 ∨ Real.cos t = -1 := by
  have := Real.sin_sq_add_cos_sq t
  have e : (Real.cos t - 1) * (Real.cos t + 1) = 0 := by rw [h] at this; linear_combination this
  rcases mul_eq_zero.1 e with e | e
  · exact Or.inl (by linarith)
  · exact Or.inr (by linarith)

theorem rings_miss {s : ℝ} (h1 : s < 2) (h0 : s ≠ 0) (t u : ℝ) : ring₁ s t ≠ ring₂ s u := fun h => by
  obtain ⟨a, b, c⟩ := touch h
  rcases unit_of_sin b with e | e <;> rcases unit_of_sin c with f | f <;> rw [e, f] at a
  · linarith
  · exact h0 (by linarith)
  · linarith
  · linarith

/-- **They cross at `s = 0`**, in the point `(1, 0, 0)`. -/
theorem rings_cross : Crossing ring₁ ring₂ 1 0 Real.pi where
  toFamily := rings_family
  pos := one_pos
  apart s h1 h0 := rings_miss (by linarith [(abs_le.1 h1).2]) h0
  meet := by funext i; fin_cases i <;> simp [ring₁, ring₂]; norm_num
  once x y hx hy h := by
    obtain ⟨a, b, c⟩ := touch h
    have hx' := abs_le.1 hx
    have hy' := abs_le.1 hy
    have cx := Real.cos_le_one (0 + x)
    have f : Real.cos (Real.pi + y) = -1 := by
      rcases unit_of_sin c with f | f
      · rw [f] at a; linarith
      · exact f
    have e : Real.cos (0 + x) = 1 := by rw [f] at a; linarith
    rw [zero_add] at e
    rw [add_comm, Real.cos_add_pi] at f
    have g : ∀ {z : ℝ}, -Real.pi ≤ z → z ≤ Real.pi → Real.cos z = 1 → z = 0 := fun h1 h2 h3 =>
      (Real.cos_eq_one_iff_of_lt_of_lt (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])).1 h3
    exact ⟨g hx'.1 hx'.2 e, g hy'.1 hy'.2 (by linarith)⟩

theorem rings_speed : speed ring₁ ring₂ 0 Real.pi = -1 := by
  have c : deriv (fun s => ring₁ s 0 - ring₂ s Real.pi) 0 = ![1, 0, 0] := by
    refine HasDerivAt.deriv (hasDerivAt_pi.2 fun i => ?_)
    fin_cases i
    · have := ((((hasDerivAt_id (0 : ℝ)).const_sub 2).add_const (Real.cos Real.pi)).const_sub (Real.cos 0))
      simpa [ring₁, ring₂] using this
    · simpa [ring₁, ring₂] using hasDerivAt_const (0 : ℝ) (0 : ℝ)
    · simpa [ring₁, ring₂] using hasDerivAt_const (0 : ℝ) (0 : ℝ)
  rw [speed, c, (ring₁_deriv 0 0).deriv, (ring₂_deriv 0 Real.pi).deriv]
  simp [det3]

/-- **Before the crossing the number is zero.** -/
theorem rings_apart {s : ℝ} (hs : s < 0) : gaussLink (ring₁ s) (ring₂ s) = 0 := by
  -- far apart it is smaller than one
  have far : gaussLink (ring₁ (-3)) (ring₂ (-3)) = 0 := by
    obtain ⟨k, hk⟩ := gauss_whole (rings_family.pair (rings_miss (s := -3) (by norm_num) (by norm_num)))
    have hπ := Real.pi_pos
    have b : ∀ t u, |W (ring₁ (-3) t - ring₂ (-3) u) (deriv (ring₁ (-3)) t) (deriv (ring₂ (-3)) u)| ≤ 1 / 9 := fun t u => by
      rw [(ring₁_deriv _ t).deriv, (ring₂_deriv _ u).deriv]
      have n1 : nsq ![-Real.sin t, Real.cos t, 0] = 1 := by simp [nsq]
      have n2 : nsq ![-Real.sin u, 0, Real.cos u] = 1 := by simp [nsq]
      set r := ring₁ (-3) t - ring₂ (-3) u with hr
      have n3 : 9 ≤ nsq r := by
        have e0 : r 0 = Real.cos t - (5 + Real.cos u) := by simp only [hr, ring₁, ring₂, Pi.sub_apply, cons_val_zero]; norm_num
        have : r 0 ≤ -3 := by rw [e0]; linarith [Real.cos_le_one t, Real.neg_one_le_cos u]
        unfold nsq; nlinarith [sq_nonneg (r 1), sq_nonneg (r 2)]
      have d := det3_sq_le r ![-Real.sin t, Real.cos t, 0] ![-Real.sin u, 0, Real.cos u]
      rw [n1, n2, mul_one, mul_one] at d
      have hs3 : 3 ≤ len r := Real.le_sqrt_of_sq_le (by linarith)
      have hs2 := len_sq r
      have hd : |det3 r ![-Real.sin t, Real.cos t, 0] ![-Real.sin u, 0, Real.cos u]| ≤ len r := Real.abs_le_sqrt d
      rw [W, abs_div, abs_of_pos (by positivity : (0 : ℝ) < √(nsq r) ^ 3)]
      change _ / len r ^ 3 ≤ _
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      nlinarith [mul_le_mul hs3 hs3 (by norm_num) (by positivity : (0 : ℝ) ≤ len r), pow_pos (show 0 < len r by linarith) 3]
    have i1 : ∀ t, |∫ u in (0 : ℝ)..2 * Real.pi, W (ring₁ (-3) t - ring₂ (-3) u) (deriv (ring₁ (-3)) t) (deriv (ring₂ (-3)) u)| ≤ 1 / 9 * (2 * Real.pi) := fun t => by
      have := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := 2 * Real.pi) (C := 1 / 9) (f := fun u => W (ring₁ (-3) t - ring₂ (-3) u) (deriv (ring₁ (-3)) t) (deriv (ring₂ (-3)) u)) fun u _ => b t u
      rwa [Real.norm_eq_abs, sub_zero, abs_of_pos (by positivity : 0 < 2 * Real.pi)] at this
    have i2 : |gaussLink (ring₁ (-3)) (ring₂ (-3))| ≤ (4 * Real.pi)⁻¹ * (1 / 9 * (2 * Real.pi) * (2 * Real.pi)) := by
      rw [gaussLink, abs_mul, abs_of_pos (by positivity : 0 < (4 * Real.pi)⁻¹)]
      gcongr
      have := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := 2 * Real.pi) (C := 1 / 9 * (2 * Real.pi))
        (f := fun t => ∫ u in (0 : ℝ)..2 * Real.pi, W (ring₁ (-3) t - ring₂ (-3) u) (deriv (ring₁ (-3)) t) (deriv (ring₂ (-3)) u)) fun t _ => i1 t
      rwa [Real.norm_eq_abs, sub_zero, abs_of_pos (by positivity : 0 < 2 * Real.pi)] at this
    have i3 : (4 * Real.pi)⁻¹ * (1 / 9 * (2 * Real.pi) * (2 * Real.pi)) < 1 := by
      rw [show (4 * Real.pi)⁻¹ * (1 / 9 * (2 * Real.pi) * (2 * Real.pi)) = Real.pi / 9 by field_simp; ring]
      linarith [Real.pi_le_four]
    have k0 : |k| < 1 := by
      have : |(k : ℝ)| < 1 := by rw [← hk]; exact i2.trans_lt i3
      exact_mod_cast this
    rw [hk, Int.abs_lt_one_iff.1 k0, Int.cast_zero]
  rcases le_total s (-3) with h | h
  · rw [← link_const rings_family h fun x hx => rings_miss (by linarith [hx.2]) (by linarith [hx.2])]; exact far
  · rw [link_const rings_family h fun x hx => rings_miss (by linarith [hx.2]) (by linarith [hx.2])]; exact far

/-- **Two linked rings have the linking number `−1`**: once the second has gone through the first. -/
theorem rings_linked {s : ℝ} (h0 : 0 < s) (h1 : s ≤ 1) : gaussLink (ring₁ s) (ring₂ s) = -1 := by
  have j := rings_cross.jump (by rw [rings_speed]; norm_num) h0 h1 (s' := -1) (by norm_num) (by norm_num)
  rw [rings_apart (s := -1) (by norm_num), sub_zero, rings_speed, sgn, if_neg (by norm_num)] at j
  exact j

end RH.HopfLink
