import Vendor.Whole.Jan01.Lerch.AtOne

/-!
# Lerch's formula, reflected: `∂ζ(0, a) + ∂ζ(0, 1 − a) = log Γ(a) + log Γ(1 − a) − log 2π`

Tom, 2027-01-01, asked after OpenAI's release of 31 December 2026 (paper XV, leading terms as determinants; XV.A, signed
values at `s = 0`).

**Proved here, no hypothesis:**
* `hasDerivAt_hurwitzZetaEven_zero`: for `0 < a < 1`, the even Hurwitz zeta function has derivative `−½ log(2 sin πa)` at
  `s = 0`. Proof: the functional equation `hurwitzZetaEven a (1 − s) = 2(2π)^(−s) Γ(s) cos(πs/2) cosZeta a s` (Mathlib,
  `hurwitzZetaEven_one_sub`) near `s = 1`, where `cos(π/2) = 0` leaves only `−(π/2)·(1/π)·cosZeta a 1`, and
  `cosZeta a 1 = −log(2 sin πa)` (`cosZeta_one`, `AtOne.lean`).
* `lerch_reflected`: **Lerch's formula added to its reflection**,
  `∂_s ζ(0, a) + ∂_s ζ(0, 1 − a) = log Γ(a) + log Γ(1 − a) − log 2π`, by `Γ(a)Γ(1 − a) = π/sin πa`.
* `lerch_half`, `lerch_one`: **Lerch's formula itself at `a = ½` and `a = 1`**: `∂ζ(0, ½) = log Γ(½) − ½ log 2π = −½ log 2`
  (the odd part vanishes at `½`) and `ζ′(0) = −½ log 2π` (Mathlib's `deriv_riemannZeta_zero`).

**Not proved:** Lerch's formula `∂_s ζ(0, a) = log Γ(a) − ½ log 2π` for a general `a`. What is missing is exactly its odd half,
`∂_s ζ_odd(0, a) = ½ log(Γ(a)/Γ(1 − a))` (`OddLerch`), which by the odd functional equation is a statement about
`∂_s sinZeta a` at `s = 1`, the series `∑ (log n) sin(2πan)/n` (Kummer's Fourier series of `log Γ`); Mathlib has no route to
it. `lerch_of_odd` shows that it is the only missing piece: with it, Lerch's formula follows.
-/

set_option autoImplicit false

noncomputable section

open Complex Filter Topology HurwitzZeta
open scoped Real

namespace RH.Lerch

theorem one_sub_ne_neg_nat {u : ℂ} (hu : ‖u‖ < 1) (n : ℕ) : 1 - u ≠ -(n : ℂ) := by
  intro h
  have h' := congrArg Complex.re h
  simp only [sub_re, one_re, neg_re, natCast_re] at h'
  have := (abs_re_le_norm u).trans_lt hu
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  rw [abs_lt] at this
  linarith

/-- **The derivative of the even Hurwitz zeta function at `0`**: `−½ log(2 sin πa)`, for `0 < a < 1`. -/
theorem hasDerivAt_hurwitzZetaEven_zero {a : ℝ} (ha : a ∈ Set.Ioo (0 : ℝ) 1) :
    HasDerivAt (hurwitzZetaEven a) (-(Real.log (2 * Real.sin (π * a)) : ℂ) / 2) 0 := by
  have hne := coe_ne_zero ha
  set P : ℂ → ℂ := fun s ↦ 2 * (2 * (π : ℂ)) ^ (-s) * Complex.Gamma s with hP_def
  have h2π : (2 * (π : ℂ)) ≠ 0 := mul_ne_zero two_ne_zero (ofReal_ne_zero.mpr Real.pi_ne_zero)
  have hPd : DifferentiableAt ℂ P 1 := by
    refine (DifferentiableAt.const_mul ?_ 2).mul ?_
    · exact (differentiableAt_id.neg).const_cpow (Or.inl h2π)
    · exact Complex.differentiableAt_Gamma_one
  have h1 : HasDerivAt (fun s : ℂ ↦ (π : ℂ) * s / 2) ((π : ℂ) / 2) 1 := by
    have := ((hasDerivAt_id (1 : ℂ)).const_mul (π : ℂ)).div_const 2
    simpa using this
  have hC : HasDerivAt (fun s : ℂ ↦ Complex.cos ((π : ℂ) * s / 2)) (-Complex.sin ((π : ℂ) * 1 / 2) * ((π : ℂ) / 2)) 1 :=
    (Complex.hasDerivAt_cos _).comp 1 h1
  have hZ : HasDerivAt (cosZeta a) (deriv (cosZeta a) 1) 1 :=
    (differentiableAt_cosZeta a (Or.inr hne)).hasDerivAt
  have hH := (hPd.hasDerivAt.mul hC).mul hZ
  rw [show (1 : ℂ) = 1 - 0 by ring] at hH
  have hcomp := HasDerivAt.comp_const_sub (1 : ℂ) 0 hH
  have heq : (hurwitzZetaEven a) =ᶠ[𝓝 0]
      fun u ↦ P (1 - u) * Complex.cos ((π : ℂ) * (1 - u) / 2) * cosZeta a (1 - u) := by
    filter_upwards [Metric.ball_mem_nhds (0 : ℂ) one_pos] with u hu
    have hu' : ‖u‖ < 1 := by simpa using hu
    have := hurwitzZetaEven_one_sub (a : UnitAddCircle) (one_sub_ne_neg_nat hu') (Or.inl hne)
    rw [sub_sub_cancel] at this
    rw [this]
  refine (hcomp.congr_of_eventuallyEq heq).congr_deriv ?_
  have hcos0 : Complex.cos ((π : ℂ) * 1 / 2) = 0 := by rw [mul_one]; exact Complex.cos_pi_div_two
  have hsin1 : Complex.sin ((π : ℂ) * 1 / 2) = 1 := by rw [mul_one]; exact Complex.sin_pi_div_two
  have hP1 : P 1 = (π : ℂ)⁻¹ := by
    simp only [hP_def, cpow_neg_one, Complex.Gamma_one, mul_one]
    field_simp
  have hpi : (π : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
  simp only [sub_zero, Pi.mul_apply]
  rw [hcos0, hsin1, hP1, cosZeta_one ha]
  field_simp
  ring

/-- **Lerch's formula added to its reflection**: for `0 < a < 1`,
`∂_s ζ(0, a) + ∂_s ζ(0, 1 − a) = log Γ(a) + log Γ(1 − a) − log 2π`. -/
theorem lerch_reflected {a : ℝ} (ha : a ∈ Set.Ioo (0 : ℝ) 1) :
    deriv (hurwitzZeta a) 0 + deriv (hurwitzZeta ((1 - a : ℝ) : UnitAddCircle)) 0 =
      ((Real.log (Real.Gamma a) + Real.log (Real.Gamma (1 - a)) - Real.log (2 * π) : ℝ) : ℂ) := by
  have h1 : DifferentiableAt ℂ (hurwitzZeta a) 0 := differentiableAt_hurwitzZeta _ zero_ne_one
  have h2 : DifferentiableAt ℂ (hurwitzZeta ((1 - a : ℝ) : UnitAddCircle)) 0 :=
    differentiableAt_hurwitzZeta _ zero_ne_one
  have heven : hurwitzZetaEven a =
      fun s ↦ (hurwitzZeta a s + hurwitzZeta ((1 - a : ℝ) : UnitAddCircle) s) / 2 := by
    funext s; rw [hurwitzZetaEven_eq, neg_coe]
  have hd := hasDerivAt_hurwitzZetaEven_zero ha
  rw [heven] at hd
  have hd2 := (h1.hasDerivAt.add h2.hasDerivAt).div_const 2
  have huniq := hd.unique hd2
  have hsum : deriv (hurwitzZeta a) 0 + deriv (hurwitzZeta ((1 - a : ℝ) : UnitAddCircle)) 0 =
      -(Real.log (2 * Real.sin (π * a)) : ℂ) := by
    linear_combination (-2 : ℂ) * huniq
  rw [hsum]
  have hs := sin_pos_of_mem ha
  have hg1 := Real.Gamma_pos_of_pos ha.1
  have hg2 := Real.Gamma_pos_of_pos (one_sub_mem ha).1
  have hreal : Real.log (Real.Gamma a) + Real.log (Real.Gamma (1 - a)) - Real.log (2 * π) =
      -Real.log (2 * Real.sin (π * a)) := by
    rw [← Real.log_mul hg1.ne' hg2.ne', Real.Gamma_mul_Gamma_one_sub,
      ← Real.log_div (by positivity) (by positivity), ← Real.log_inv]
    congr 1
    field_simp
  rw [hreal]
  push_cast
  ring

/-- **Lerch's formula at `a = 1`**: `ζ′(0) = log Γ(1) − ½ log 2π`. -/
theorem lerch_one :
    deriv (hurwitzZeta ((1 : ℝ) : UnitAddCircle)) 0 =
      ((Real.log (Real.Gamma 1) - Real.log (2 * π) / 2 : ℝ) : ℂ) := by
  rw [show ((1 : ℝ) : UnitAddCircle) = 0 from AddCircle.coe_period (1 : ℝ), HurwitzZeta.hurwitzZeta_zero,
    deriv_riemannZeta_zero, Real.Gamma_one, Real.log_one,
    show (2 * (π : ℂ)) = ((2 * π : ℝ) : ℂ) by push_cast; ring, ← Complex.ofReal_log (by positivity)]
  push_cast
  ring

/-- **Lerch's formula at `a = ½`**: `∂_s ζ(0, ½) = log Γ(½) − ½ log 2π`. The odd part vanishes at `½`, since `−½ = ½` on the circle. -/
theorem lerch_half :
    deriv (hurwitzZeta ((1 / 2 : ℝ) : UnitAddCircle)) 0 =
      ((Real.log (Real.Gamma (1 / 2)) - Real.log (2 * π) / 2 : ℝ) : ℂ) := by
  have h := lerch_reflected (a := 1 / 2) ⟨by norm_num, by norm_num⟩
  rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num] at h
  have h2 : (2 : ℂ) * deriv (hurwitzZeta ((1 / 2 : ℝ) : UnitAddCircle)) 0 =
      2 * ((Real.log (Real.Gamma (1 / 2)) - Real.log (2 * π) / 2 : ℝ) : ℂ) := by
    rw [two_mul, h]; push_cast; ring
  exact mul_left_cancel₀ two_ne_zero h2

/-- **The odd half of Lerch's formula**, the statement not proved here. -/
def OddLerch (a : ℝ) : Prop :=
  deriv (hurwitzZetaOdd a) 0 = ((Real.log (Real.Gamma a) - Real.log (Real.Gamma (1 - a))) / 2 : ℝ)

/-- **The odd half is all that is missing**: with it, Lerch's formula `∂_s ζ(0, a) = log Γ(a) − ½ log 2π`. -/
theorem lerch_of_odd {a : ℝ} (ha : a ∈ Set.Ioo (0 : ℝ) 1) (hodd : OddLerch a) :
    deriv (hurwitzZeta a) 0 = ((Real.log (Real.Gamma a) - Real.log (2 * π) / 2 : ℝ) : ℂ) := by
  have he := (hasDerivAt_hurwitzZetaEven_zero ha).deriv
  have hsplit : deriv (hurwitzZeta a) 0 = deriv (hurwitzZetaEven a) 0 + deriv (hurwitzZetaOdd a) 0 := by
    have : hurwitzZeta a = fun s ↦ hurwitzZetaEven a s + hurwitzZetaOdd a s := rfl
    rw [this]
    exact deriv_add (differentiableAt_hurwitzZetaEven _ zero_ne_one) (differentiable_hurwitzZetaOdd _ 0)
  rw [hsplit, he, hodd]
  have hs := sin_pos_of_mem ha
  have hg1 := Real.Gamma_pos_of_pos ha.1
  have hg2 := Real.Gamma_pos_of_pos (one_sub_mem ha).1
  have hreal : -Real.log (2 * Real.sin (π * a)) = Real.log (Real.Gamma a) + Real.log (Real.Gamma (1 - a)) -
      Real.log (2 * π) := by
    rw [← Real.log_mul hg1.ne' hg2.ne', Real.Gamma_mul_Gamma_one_sub,
      ← Real.log_div (by positivity) (by positivity), ← Real.log_inv]
    congr 1
    field_simp
  have hc : (-(Real.log (2 * Real.sin (π * a)) : ℂ)) =
      ((Real.log (Real.Gamma a) + Real.log (Real.Gamma (1 - a)) - Real.log (2 * π) : ℝ) : ℂ) := by
    rw [← hreal]; push_cast; ring
  rw [hc]
  push_cast
  ring

end RH.Lerch

end

#print axioms RH.Lerch.hasDerivAt_hurwitzZetaEven_zero
#print axioms RH.Lerch.lerch_reflected
#print axioms RH.Lerch.lerch_one
#print axioms RH.Lerch.lerch_half
#print axioms RH.Lerch.lerch_of_odd
