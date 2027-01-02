import Vendor.Whole.Jan01.LerchPort.Port
import Vendor.Whole.Jan01.Lerch.OddPart
import Vendor.Whole.Jan01.Lerch.Stark

/-!
# Lerch's formula, whole: the odd half closed

Tom, 2027-01-01: "port Lerch and Cheeger, then join them".

`RH.Lerch.EvenPart` proved the even half of Lerch's formula and reduced the rest to `OddLerch a`, which stood open. Here it is a
theorem, from OpenAI's `lerch` (`Port.lean`).

* `zeta_eq_hurwitz`: their continuation of `∑ (a + n)^(−s)` is Mathlib's `hurwitzZeta a`, for `0 < a < 1`, at every `s ≠ 1`.
* `deriv_hurwitz_real`: `∂_s ζ(0, a)` is real. Their determinant is an exponential, so it fixes the derivative up to `2πi`; this
  removes the multiple.
* **`lerch_formula`**: `∂_s ζ(0, a) = log Γ(a) − ½ log 2π`.
* **`oddLerch`**, **`kummerOdd`**: the two open statements of `RH.Lerch`, for every `0 < a < 1`.
* **`hasDerivAt_LFunction_zero`**: `L′(Φ, 0) = −L(Φ, 0) log N + ∑_j Φ(j) (log Γ(j/N) − ½ log 2π)` for every periodic `Φ` with
  `Φ(0) = 0`, odd ones included.
-/

set_option autoImplicit false

noncomputable section

open Complex Filter Topology HurwitzZeta
open scoped Real ComplexConjugate

namespace RH.Lerch

open RH.LerchPort.EulerData

theorem preconnected_ne_one : IsPreconnected ({1}ᶜ : Set ℂ) :=
  (isConnected_compl_singleton_of_one_lt_rank (by simp) (1 : ℂ)).isPreconnected

theorem analytic_hurwitz (a : UnitAddCircle) : AnalyticOnNhd ℂ (hurwitzZeta a) ({1}ᶜ : Set ℂ) :=
  DifferentiableOn.analyticOnNhd
    (fun _ hs ↦ (differentiableAt_hurwitzZeta a hs).differentiableWithinAt) isOpen_compl_singleton

theorem right_mem_nhds : {u : ℂ | 1 < u.re} ∈ 𝓝 (2 : ℂ) :=
  (isOpen_lt continuous_const continuous_re).mem_nhds (by norm_num)

/-- **The two continuations are one**: a regularisation of `a, a + 1, a + 2, …` is Mathlib's Hurwitz zeta function. -/
theorem zeta_eq_hurwitz {a : ℝ} (ha : a ∈ Set.Ioo (0 : ℝ) 1) {g : ℂ → ℂ}
    (hg : ZetaReg.HasZeta (fun _ : ℕ ↦ 1) (fun n : ℕ ↦ (a : ℂ) + n) g) :
    Set.EqOn (ZetaReg.zeta g) (hurwitzZeta a) ({1}ᶜ : Set ℂ) := by
  have h1 : AnalyticOnNhd ℂ (ZetaReg.zeta g) ({1}ᶜ : Set ℂ) := fun u hu ↦
    (hg.diff.analyticAt u).div (analyticAt_id.sub analyticAt_const) (sub_ne_zero.2 hu)
  refine h1.eqOn_of_preconnected_of_eventuallyEq (analytic_hurwitz a) preconnected_ne_one
    (z₀ := 2) (by simp) ?_
  filter_upwards [right_mem_nhds] with u hu
  refine (hg.hasSum u hu).unique
    ((hasSum_hurwitzZeta_of_one_lt_re ⟨ha.1.le, ha.2.le⟩ hu).congr_fun fun n ↦ ?_)
  rw [Nat.cast_one, one_mul, cpow_neg, one_div, add_comm]

/-- The Hurwitz zeta function commutes with conjugation. -/
theorem hurwitz_conj {a : ℝ} (ha : a ∈ Set.Ioo (0 : ℝ) 1) :
    Set.EqOn (conj ∘ hurwitzZeta a ∘ conj) (hurwitzZeta a) ({1}ᶜ : Set ℂ) := by
  have hne : ∀ {u : ℂ}, u ≠ 1 → conj u ≠ 1 := fun {u} hu h ↦ hu (by simpa using congrArg conj h)
  have h1 : AnalyticOnNhd ℂ (conj ∘ hurwitzZeta a ∘ conj) ({1}ᶜ : Set ℂ) := by
    refine DifferentiableOn.analyticOnNhd (fun u hu ↦ ?_) isOpen_compl_singleton
    have h := (differentiableAt_hurwitzZeta (a : UnitAddCircle) (hne hu)).conj_conj
    rw [Complex.conj_conj] at h
    exact h.differentiableWithinAt
  refine h1.eqOn_of_preconnected_of_eventuallyEq (analytic_hurwitz a) preconnected_ne_one
    (z₀ := 2) (by simp) ?_
  filter_upwards [right_mem_nhds] with u hu
  have hu' : 1 < (conj u).re := by simpa using hu
  have hs := Complex.hasSum_conj'.2 (hasSum_hurwitzZeta_of_one_lt_re ⟨ha.1.le, ha.2.le⟩ hu')
  refine hs.unique ((hasSum_hurwitzZeta_of_one_lt_re ⟨ha.1.le, ha.2.le⟩ hu).congr_fun fun n ↦ ?_)
  have hp : (0 : ℝ) < n + a := by have := ha.1; positivity
  have he : ((n : ℂ) + a) = ((n + a : ℝ) : ℂ) := by push_cast; ring
  rw [he, map_div₀, map_one, cpow_conj _ _ (by rw [arg_ofReal_of_nonneg hp.le]; exact Real.pi_pos.ne),
    Complex.conj_conj, Complex.conj_ofReal]

/-- **The derivative at `0` is real.** -/
theorem deriv_hurwitz_real {a : ℝ} (ha : a ∈ Set.Ioo (0 : ℝ) 1) :
    conj (deriv (hurwitzZeta a) 0) = deriv (hurwitzZeta a) 0 := by
  have h0 : HasDerivAt (hurwitzZeta a) (deriv (hurwitzZeta a) 0) 0 :=
    (differentiableAt_hurwitzZeta (a : UnitAddCircle) zero_ne_one).hasDerivAt
  have h1 := h0.conj_conj
  rw [map_zero] at h1
  have h2 : (conj ∘ hurwitzZeta a ∘ conj) =ᶠ[𝓝 0] hurwitzZeta a := by
    filter_upwards [isOpen_compl_singleton.mem_nhds (show (0 : ℂ) ∈ ({1}ᶜ : Set ℂ) by simp)] with u hu
    exact hurwitz_conj ha hu
  exact (h1.congr_of_eventuallyEq h2.symm).unique h0

/-- **Lerch's formula**: `∂_s ζ(0, a) = log Γ(a) − ½ log 2π`, for `0 < a < 1`. -/
theorem lerch_formula {a : ℝ} (ha : a ∈ Set.Ioo (0 : ℝ) 1) :
    deriv (hurwitzZeta a) 0 = ((Real.log (Real.Gamma a) - Real.log (2 * π) / 2 : ℝ) : ℂ) := by
  obtain ⟨g, hg, -, -, hd⟩ := RH.LerchPort.EulerData.ZetaReg.lerch (a : ℂ) (by simpa using ha.1)
  have he : ZetaReg.zeta g =ᶠ[𝓝 0] hurwitzZeta a := by
    filter_upwards [isOpen_compl_singleton.mem_nhds (show (0 : ℂ) ∈ ({1}ᶜ : Set ℂ) by simp)] with u hu
    exact zeta_eq_hurwitz ha hg hu
  rw [ZetaReg.det, he.deriv_eq] at hd
  obtain ⟨d, hdr⟩ := Complex.conj_eq_iff_real.1 (deriv_hurwitz_real ha)
  have hG := Real.Gamma_pos_of_pos ha.1
  rw [hdr] at hd ⊢
  have hd' : Real.exp (-d) = Real.exp (Real.log (2 * π) / 2) / Real.Gamma a := by
    have h2 : Complex.log (2 * π) = ((Real.log (2 * π) : ℝ) : ℂ) := by
      rw [Complex.ofReal_log (by positivity)]; push_cast; rfl
    rw [h2, Complex.Gamma_ofReal] at hd
    exact_mod_cast hd
  have h3 := congrArg Real.log hd'
  rw [Real.log_exp, Real.log_div (Real.exp_pos _).ne' hG.ne', Real.log_exp] at h3
  congr 1
  linarith

/-- **The odd half of Lerch's formula**: the statement `EvenPart.lean` left open. -/
theorem oddLerch {a : ℝ} (ha : a ∈ Set.Ioo (0 : ℝ) 1) : OddLerch a := by
  have he := (hasDerivAt_hurwitzZetaEven_zero ha).deriv
  have hsplit : deriv (hurwitzZeta a) 0 = deriv (hurwitzZetaEven a) 0 + deriv (hurwitzZetaOdd a) 0 := by
    have : hurwitzZeta a = fun s ↦ hurwitzZetaEven a s + hurwitzZetaOdd a s := rfl
    rw [this]
    exact deriv_add (differentiableAt_hurwitzZetaEven _ zero_ne_one) (differentiable_hurwitzZetaOdd _ 0)
  have hs := sin_pos_of_mem ha
  have hg1 := Real.Gamma_pos_of_pos ha.1
  have hg2 := Real.Gamma_pos_of_pos (one_sub_mem ha).1
  have hreal : -Real.log (2 * Real.sin (π * a)) = Real.log (Real.Gamma a) + Real.log (Real.Gamma (1 - a)) -
      Real.log (2 * π) := by
    rw [← Real.log_mul hg1.ne' hg2.ne', Real.Gamma_mul_Gamma_one_sub,
      ← Real.log_div (by positivity) (by positivity), ← Real.log_inv]
    congr 1
    field_simp
  unfold OddLerch
  rw [lerch_formula ha, he] at hsplit
  have h4 : deriv (hurwitzZetaOdd a) 0 = ((Real.log (Real.Gamma a) - Real.log (2 * π) / 2 -
      -Real.log (2 * Real.sin (π * a)) / 2 : ℝ) : ℂ) := by
    push_cast at hsplit ⊢
    linear_combination -hsplit
  rw [h4, hreal]
  congr 1
  ring

/-- **The odd half of Kummer's series**, at every `0 < a < 1`. -/
theorem kummerOdd {a : ℝ} (ha : a ∈ Set.Ioo (0 : ℝ) 1) : KummerOdd a :=
  (oddLerch_iff_kummerOdd ha).1 (oddLerch ha)

/-- **The derivative at `0` of the L-function of a periodic function**, even or odd: `L′(Φ, 0) = −L(Φ, 0) log N +
∑_j Φ(j) (log Γ(j/N) − ½ log 2π)`, for `Φ(0) = 0`. -/
theorem hasDerivAt_LFunction_zero {N : ℕ} [NeZero N] (Φ : ZMod N → ℂ) (h0 : Φ 0 = 0) :
    HasDerivAt (ZMod.LFunction Φ)
      (-(ZMod.LFunction Φ 0) * Complex.log N + ∑ j : ZMod N, Φ j *
        ((Real.log (Real.Gamma ((j.val : ℝ) / N)) - Real.log (2 * π) / 2 : ℝ) : ℂ)) 0 := by
  have hN : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  have hA : HasDerivAt (fun s : ℂ ↦ (N : ℂ) ^ (-s)) ((N : ℂ) ^ (-(0 : ℂ)) * Complex.log N * (-1)) 0 :=
    (hasDerivAt_neg (0 : ℂ)).const_cpow (Or.inl hN)
  have hT : HasDerivAt (fun s ↦ ∑ j : ZMod N, Φ j * hurwitzZeta (ZMod.toAddCircle j) s)
      (∑ j : ZMod N, Φ j * deriv (hurwitzZeta (ZMod.toAddCircle j)) 0) 0 :=
    HasDerivAt.fun_sum fun j _ ↦
      ((differentiableAt_hurwitzZeta _ zero_ne_one).hasDerivAt).const_mul (Φ j)
  have hfun : ZMod.LFunction Φ =
      fun s ↦ (N : ℂ) ^ (-s) * ∑ j : ZMod N, Φ j * hurwitzZeta (ZMod.toAddCircle j) s := rfl
  have hL0 : ZMod.LFunction Φ 0 = ∑ j : ZMod N, Φ j * hurwitzZeta (ZMod.toAddCircle j) 0 := by
    rw [hfun]; simp
  rw [hL0, hfun]
  refine (hA.mul hT).congr_deriv ?_
  rw [neg_zero, cpow_zero, one_mul, one_mul]
  congr 1
  · ring
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rcases eq_or_ne j 0 with rfl | hj
  · rw [h0, zero_mul, zero_mul]
  · have hpos : 0 < j.val := ZMod.val_pos.mpr hj
    have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (NeZero.pos N)
    have hmem : (j.val : ℝ) / N ∈ Set.Ioo (0 : ℝ) 1 :=
      ⟨div_pos (Nat.cast_pos.mpr hpos) hNpos,
        (div_lt_one hNpos).mpr (Nat.cast_lt.mpr (ZMod.val_lt j))⟩
    rw [ZMod.toAddCircle_apply, lerch_formula hmem]

end RH.Lerch
