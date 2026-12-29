import Vendor.Whole.Dec28.TwistedTime.TwistedTime

/-!
# Along ordinary time the complex scale factor is Einstein's universe, on both sides of the bang

`TwistedTime.lean` is about a meromorphic function `a` of complex time. Here: for real times near the bang its values are real, and
`t ↦ a(t)` is a solution of Einstein's equations with cosmological constant `Λ`, curvature `K` and radiation `ρ₀` before the bang and after it
(**`IsComplexUniverse.isUniverse_near_bang`**), as `RH.GravityLaw.Friedmann.IsUniverse` states them. So the torus of `TwistedTime.lean` is the torus of
Boyle and Turok's two-sheeted universe.
-/

set_option autoImplicit false

noncomputable section

namespace RH.TwistedTime

open Complex Filter Topology Set RH.SheetSwap
open RH.GravityLaw.Friedmann (IsUniverse radConst isUniverse_iff)
open scoped ComplexConjugate

namespace IsComplexUniverse

variable {lam κ r : ℝ} {a : ℂ → ℂ}

/-- At a real time where `a` is analytic, its value and its speed are real. -/
theorem real_values (hl : 0 < lam) (hr : 0 < r) (ha : IsComplexUniverse lam κ r a) {t : ℝ} (ht : AnalyticAt ℂ a t) :
    conj (a t) = a t ∧ conj (deriv a t) = deriv a t := by
  have hA : (unitA lam r : ℂ) ≠ 0 := ofReal_ne_zero.2 (unitA_pos hl hr).ne'
  have hT : (unitT lam r : ℂ) ≠ 0 := ofReal_ne_zero.2 (unitT_pos hl hr).ne'
  have hb := ha.isAeon hl hr
  have hc := tendsto_punctured (φ := fun z : ℂ => (unitT lam r : ℂ)⁻¹ * z) (continuous_const.mul continuous_id)
    (mul_right_injective₀ (inv_ne_zero hT)) ((unitT lam r * t : ℝ) : ℂ)
  have e : (unitT lam r : ℂ)⁻¹ * ((unitT lam r * t : ℝ) : ℂ) = t := by push_cast; rw [inv_mul_cancel_left₀ hT]
  rw [e] at hc
  have h1 := hb.real_of_real (x := unitT lam r * t)
    (((ht.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).comp hc).const_mul (unitA lam r : ℂ)⁻¹)
  have hd : (deriv fun z => (unitA lam r : ℂ)⁻¹ * a ((unitT lam r : ℂ)⁻¹ * z)) =
      fun z => (unitA lam r : ℂ)⁻¹ * ((unitT lam r : ℂ)⁻¹ * deriv a ((unitT lam r : ℂ)⁻¹ * z)) := by
    funext z; rw [deriv_const_mul_field, deriv_comp_mul_left, smul_eq_mul]
  have h2 := hb.real_deriv_of_real (x := unitT lam r * t) (by
    rw [hd]
    exact (((ht.deriv.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).comp hc).const_mul (unitT lam r : ℂ)⁻¹).const_mul
      (unitA lam r : ℂ)⁻¹)
  rw [map_mul, map_inv₀, conj_ofReal] at h1
  rw [map_mul, map_mul, map_inv₀, map_inv₀, conj_ofReal, conj_ofReal] at h2
  exact ⟨mul_left_cancel₀ (inv_ne_zero hA) h1, mul_left_cancel₀ (inv_ne_zero hT) (mul_left_cancel₀ (inv_ne_zero hA) h2)⟩

/-- Near the bang, off the bang: `a` is analytic and not zero, and Friedmann's two equations hold. -/
theorem near_bang (hr : 0 < r) (ha : IsComplexUniverse lam κ r a) :
    ∃ ε > 0, ∀ z : ℂ, ‖z‖ < ε → z ≠ 0 → AnalyticAt ℂ a z ∧ a z ≠ 0 ∧ deriv a z ^ 2 = turning (lam : ℂ) κ r (a z ^ 2) / 3 ∧
      deriv (deriv a) z = (2 * lam * a z ^ 3 - 3 * κ * a z) / 3 := by
  have hv : deriv a 0 ≠ 0 := by
    rw [ha.rate]; exact ofReal_ne_zero.2 (Real.sqrt_pos.2 (by positivity)).ne'
  have h1 : ∀ᶠ z in 𝓝[≠] (0 : ℂ), a z ≠ 0 := by
    refine ha.analytic.eventually_eq_zero_or_eventually_ne_zero.resolve_left fun h => hv ?_
    rw [EventuallyEq.deriv_eq (f := fun _ => (0 : ℂ)) h, deriv_const]
  have h2 : ∀ᶠ z in 𝓝[≠] (0 : ℂ), deriv a z ≠ 0 :=
    (ha.analytic.deriv.continuousAt.eventually_ne hv).filter_mono nhdsWithin_le_nhds
  have h3 : ∀ᶠ z in 𝓝[≠] (0 : ℂ), AnalyticAt ℂ a z := ha.analytic.eventually_analyticAt.filter_mono nhdsWithin_le_nhds
  have h4 : ∀ᶠ z in 𝓝[≠] (0 : ℂ), ∀ᶠ w in 𝓝 z, deriv a w ^ 2 = turning (lam : ℂ) κ r (a w ^ 2) / 3 := by
    have h5 := eventually_eventually_nhdsWithin.2 (ha.friedmann 0)
    filter_upwards [h5, eventually_mem_nhdsWithin] with z hz hz0
    exact (IsOpen.nhdsWithin_eq isOpen_compl_singleton hz0) ▸ hz
  obtain ⟨ε, hε, H⟩ := Metric.eventually_nhds_iff.1 (eventually_nhdsWithin_iff.1 (h1.and (h2.and (h3.and h4))))
  refine ⟨ε, hε, fun z hz hz0 => ?_⟩
  obtain ⟨k1, k2, k3, k4⟩ := H (by simpa using hz) hz0
  refine ⟨k3, k1, k4.self_of_nhds, mul_left_cancel₀ (mul_ne_zero two_ne_zero k2) ?_⟩
  have hA := k3.differentiableAt.hasDerivAt
  have hR : HasDerivAt (fun w => turning (lam : ℂ) κ r (a w ^ 2) / 3) _ z :=
    ((((hA.fun_pow 2).fun_pow 2).const_mul (lam : ℂ)).sub ((hA.fun_pow 2).const_mul (3 * (κ : ℂ)))).add_const (r : ℂ) |>.div_const 3
  have h6 := (k3.deriv.differentiableAt.hasDerivAt.fun_pow 2).unique (hR.congr_of_eventuallyEq k4)
  simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one] at h6
  rw [h6]
  ring

/-- **Along ordinary time the complex scale factor is Einstein's universe on each side of the bang**: `t ↦ a(t)` is real near `0` and solves Einstein's
equations with cosmological constant `Λ`, curvature `K` and radiation `ρ₀` for `−ε < t < 0` and for `0 < t < ε`. -/
theorem isUniverse_near_bang {Λ K G ρ₀ : ℝ} (hL : 0 < Λ) (hr : 0 < radConst G ρ₀) (ha : IsComplexUniverse Λ K (radConst G ρ₀) a) :
    ∃ ε > 0, (∀ t : ℝ, |t| < ε → ((a t).re : ℂ) = a t) ∧ IsUniverse Λ K G ρ₀ (fun t => (a t).re) (Ioo 0 ε) ∧
      IsUniverse Λ K G ρ₀ (fun t => (a t).re) (Ioo (-ε) 0) := by
  obtain ⟨ε, hε, H⟩ := ha.near_bang hr
  have hn : ∀ {t : ℝ}, |t| < ε → t ≠ 0 → ‖(t : ℂ)‖ < ε ∧ (t : ℂ) ≠ 0 := fun h h0 =>
    ⟨by rwa [norm_real, Real.norm_eq_abs], ofReal_ne_zero.2 h0⟩
  have hreal : ∀ {t : ℝ}, |t| < ε → t ≠ 0 → ((a t).re : ℂ) = a t ∧ ((deriv a t).re : ℂ) = deriv a t := fun h h0 => by
    obtain ⟨h1, h2⟩ := ha.real_values hL hr (H _ (hn h h0).1 (hn h h0).2).1
    exact ⟨conj_eq_iff_re.1 h1, conj_eq_iff_re.1 h2⟩
  have key : ∀ J : Set ℝ, IsOpen J → (∀ t ∈ J, |t| < ε ∧ t ≠ 0) → IsUniverse Λ K G ρ₀ (fun t => (a t).re) J := by
    intro J hJ hJε
    have hd : ∀ t ∈ J, deriv (fun t : ℝ => (a t).re) t = (deriv a t).re := fun t ht =>
      ((H _ (hn (hJε t ht).1 (hJε t ht).2).1 (hn (hJε t ht).1 (hJε t ht).2).2).1.differentiableAt.hasDerivAt.real_of_complex).deriv
    refine isUniverse_iff.2 ⟨⟨hJ, fun t ht => ?_, fun t ht => ?_⟩, fun t ht => ⟨?_, ?_⟩⟩
    · exact (ContDiffAt.real_of_complex (H _ (hn (hJε t ht).1 (hJε t ht).2).1 (hn (hJε t ht).1 (hJε t ht).2).2).1.contDiffAt).contDiffWithinAt
    · intro h
      have h1 := (hreal (hJε t ht).1 (hJε t ht).2).1
      rw [h, ofReal_zero] at h1
      exact (H _ (hn (hJε t ht).1 (hJε t ht).2).1 (hn (hJε t ht).1 (hJε t ht).2).2).2.1 h1.symm
    · obtain ⟨-, -, h1, -⟩ := H _ (hn (hJε t ht).1 (hJε t ht).2).1 (hn (hJε t ht).1 (hJε t ht).2).2
      obtain ⟨e1, e2⟩ := hreal (hJε t ht).1 (hJε t ht).2
      rw [← e1, ← e2] at h1
      show deriv (fun t : ℝ => (a t).re) t ^ 2 = _
      rw [hd t ht]
      unfold turning radConst at h1
      have h2 : (((deriv a t).re ^ 2 : ℝ) : ℂ) = (((Λ * (a t).re ^ 4 - 3 * K * (a t).re ^ 2 + 8 * Real.pi * G * ρ₀) / 3 : ℝ) : ℂ) := by
        push_cast at h1 ⊢
        rw [h1]; ring
      exact_mod_cast h2
    · obtain ⟨h0, -, -, h1⟩ := H _ (hn (hJε t ht).1 (hJε t ht).2).1 (hn (hJε t ht).1 (hJε t ht).2).2
      obtain ⟨e1, -⟩ := hreal (hJε t ht).1 (hJε t ht).2
      show deriv (deriv fun t : ℝ => (a t).re) t = _
      have h3 : (deriv fun t : ℝ => (a t).re) =ᶠ[𝓝 t] fun t => (deriv a t).re := by
        filter_upwards [hJ.mem_nhds ht] with s hs using hd s hs
      rw [h3.deriv_eq, (h0.deriv.differentiableAt.hasDerivAt.real_of_complex).deriv, h1, ← e1]
      rw [show ((2 * (Λ : ℂ) * ((a t).re : ℂ) ^ 3 - 3 * (K : ℂ) * ((a t).re : ℂ)) / 3) =
        (((2 * Λ * (a t).re ^ 3 - 3 * K * (a t).re) / 3 : ℝ) : ℂ) by push_cast; ring, ofReal_re]
  refine ⟨ε, hε, fun t ht => ?_, key _ isOpen_Ioo fun t ht => ?_, key _ isOpen_Ioo fun t ht => ?_⟩
  · by_cases h : t = 0
    · subst h; simp [ha.bang]
    · exact (hreal ht h).1
  · exact ⟨by rw [abs_of_pos ht.1]; exact ht.2, ht.1.ne'⟩
  · exact ⟨by rw [abs_of_neg ht.2]; linarith [ht.1], ht.2.ne⟩

end IsComplexUniverse

end RH.TwistedTime
