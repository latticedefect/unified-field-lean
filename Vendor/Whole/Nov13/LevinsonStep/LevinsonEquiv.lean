-- rh-lean's own. RH gives stationary positivity at every length, so the Levinson door's hypotheses are RH and no more.
-- The odd sector comes from the explicit formula on windows as `RH.EFBridge` states it in the tree: under RH the Weil
-- form of a window is `(1/π) ∫ ĝ² dμ₀` for the boundary measure `μ₀` of the zeros (`weilForm_eq_onLine_add_offLine`,
-- `offLine_zero_of_rh`, `integral_boundaryMeasure`), applied to three even windows.
import Vendor.Whole.Nov05.EFBridge
import Definitions.Def_U63_LevinsonStep
import Definitions.Def_U63_OddPrimeTwo
import Theorems.Thm_RH_LevinsonStep_IsBump_add
import Theorems.Thm_RH_LevinsonStep_cosTransform_of_odd
import Theorems.Thm_RH_LevinsonStep_cross_of_statPos
import Theorems.Thm_RH_LevinsonStep_poleMoment_deriv2_window
import Theorems.Thm_RH_LevinsonStep_poleMoment_deriv_window
import Theorems.Thm_RH_LevinsonStep_poleP_deriv_window
import Theorems.Thm_RH_LevinsonStep_poleP_of_even
import Theorems.Thm_RH_LevinsonStep_riemannHypothesis_of_cross
import Theorems.Thm_RH_LevinsonStep_stability_of_statPos
import Theorems.Thm_RH_LevinsonStep_statPos_of_sectors
import Theorems.Thm_RH_OddPrimeTwo_autocorr_deriv_far
import Theorems.Thm_RH_OddPrimeTwo_autocorr_polar
import Theorems.Thm_RH_OddPrimeTwo_deriv_anti
import Theorems.Thm_RH_OddPrimeTwo_isWindow_anti
import Theorems.Thm_RH_OddPrimeTwo_isWindow_deriv2
import Theorems.Thm_RH_OddPrimeTwo_sinTransform_deriv
import Theorems.Thm_RH_OddPrimeTwo_tau_sq_mul_sq
import Vendor.Nov12.OddPrimeTwo
import Theorems.Thm_RH_Thesis_TheSwing_stability_iff_rh
import Theorems.Thm_RH_Window_leaf_of_thesisRH
import Theorems.Thm_RH_riemann_hypothesis_of_zeta_ne_zero
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.Algebra.QuadraticDiscriminant
import Theorems.Thm_RH_Thesis_LevyEnergy_autocorr_eq_spectral_real
import Theorems.Thm_RH_Thesis_CC_cosTransform_Q
import Theorems.Thm_RH_Bet_integrableOn_sq_arch
import Theorems.Thm_RH_Thesis_CC_integrable_cosTransform_sq
import Theorems.Thm_RH_Hammer_WeilCohnElkies_autocorr_eq_zero_of_far
import Theorems.Thm_RH_Thesis_Base_window_hasCompactSupport
import Theorems.Thm_RH_Thesis_TheSwing_stability_of_rh
import Theorems.Thm_RH_Hub_mathlibRH_imp_thesisRH

set_option autoImplicit false
noncomputable section

namespace RH.LevinsonEquiv

open MeasureTheory RH.Thesis RH.OddPrimeTwo RH.LevinsonStep
open scoped ArithmeticFunction

variable {x : ℝ} {g : ℝ → ℝ}

/-! ### The stationary form of an odd window from three even windows, at every level -/

lemma combS_of_oddWindow (hx : 0 < x) (hg : IsOddWindow x g) : combS g = primeComb x g := by
  have hh := isWindow_anti hg
  have hdg := deriv_anti hg
  unfold combS primeComb
  apply tsum_eq_sum
  intro n hn
  simp only [Finset.mem_Icc, not_and_or, not_le] at hn
  rcases hn with hn | hn
  · have : n = 0 := by omega
    subst this; simp
  · have hxn : x < (n : ℝ) := Nat.lt_of_floor_lt hn
    have hz := autocorr_deriv_far hh (Real.log_lt_log hx hxn)
    rw [hdg] at hz
    rw [hz, mul_zero]

/-- **The stationary form of an odd window from three even windows.** For an odd window `g` of level `x`, with
`h = anti x g` its even antiderivative, `weilS g = (W_x(h) + W_x(h″) − W_x(h + h″)) / 2`. -/
theorem weilS_odd_eq (hx : 1 < x) (hg : IsOddWindow x g) :
    weilS g = (weilForm x (anti x g) + weilForm x (deriv (deriv (anti x g)))
      - weilForm x (fun w => anti x g w + deriv (deriv (anti x g)) w)) / 2 := by
  have hh : IsWindow x (anti x g) := isWindow_anti hg
  have hdg : deriv (anti x g) = g := deriv_anti hg
  have h2 := isWindow_deriv2 hh
  have hs := isWindow_add hh h2
  -- the archimedean term
  have j1 := RH.Bet.integrableOn_sq_arch hh
  have j2 := RH.Bet.integrableOn_sq_arch h2
  have j3 := RH.Bet.integrableOn_sq_arch hs
  have e : (fun τ => (cosTransform g τ ^ 2 + sinTransform g τ ^ 2) * archKernel τ)
      = fun τ => (1 / 2) * ((cosTransform (anti x g) τ ^ 2 * archKernel τ
          + cosTransform (deriv (deriv (anti x g))) τ ^ 2 * archKernel τ)
        - cosTransform (fun w => anti x g w + deriv (deriv (anti x g)) w) τ ^ 2 * archKernel τ) := by
    funext τ
    have hS : sinTransform g τ = -τ * cosTransform (anti x g) τ := by
      have := sinTransform_deriv hh τ
      rwa [hdg] at this
    rw [cosTransform_of_odd hg.odd, hS]
    have ht := tau_sq_mul_sq hh τ
    linear_combination (archKernel τ) * ht
  have j12 : IntegrableOn (fun τ => cosTransform (anti x g) τ ^ 2 * archKernel τ
      + cosTransform (deriv (deriv (anti x g))) τ ^ 2 * archKernel τ) (Set.Ioi 0) := j1.add j2
  have hA : (∫ τ in Set.Ioi (0 : ℝ), (cosTransform g τ ^ 2 + sinTransform g τ ^ 2) * archKernel τ)
      = (1 / 2) * ((∫ τ in Set.Ioi (0 : ℝ), cosTransform (anti x g) τ ^ 2 * archKernel τ)
          + (∫ τ in Set.Ioi (0 : ℝ), cosTransform (deriv (deriv (anti x g))) τ ^ 2 * archKernel τ)
        - ∫ τ in Set.Ioi (0 : ℝ),
            cosTransform (fun w => anti x g w + deriv (deriv (anti x g)) w) τ ^ 2 * archKernel τ) := by
    rw [e, integral_const_mul, integral_sub j12 j3, integral_add j1 j2]
  -- the pole term
  have m2 := poleMoment_deriv2_window hh
  have m3 : poleMoment (fun w => anti x g w + deriv (deriv (anti x g)) w)
      = poleMoment (anti x g) + poleMoment (deriv (deriv (anti x g))) := by
    unfold poleMoment
    rw [← integral_add (window_integrable_mul hh (by fun_prop)) (window_integrable_mul h2 (by fun_prop))]
    congr 1; funext w; ring
  have q1 : poleP g = -(1 / 2) * poleMoment (anti x g) := by
    have := poleP_deriv_window hh
    rw [hdg] at this
    rw [this, poleP_of_even hh.even]
  have q2 : poleMoment g = (1 / 2) * poleMoment (anti x g) := by
    have := poleMoment_deriv_window hh
    rw [hdg] at this
    exact this
  -- the comb
  have hC : combS g = (primeComb x (anti x g) + primeComb x (deriv (deriv (anti x g)))
      - primeComb x (fun w => anti x g w + deriv (deriv (anti x g)) w)) / 2 := by
    rw [combS_of_oddWindow (by linarith) hg]
    unfold primeComb
    rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib, Finset.sum_div]
    refine Finset.sum_congr rfl fun n _ => ?_
    have p := autocorr_polar hh (Real.log (n : ℝ))
    rw [show autocorr (deriv (anti x g)) (Real.log (n : ℝ)) = autocorr g (Real.log (n : ℝ)) by rw [hdg]] at p
    linear_combination (-(1 / 2) * (Λ n / Real.sqrt (n : ℝ))) * p
  unfold weilS weilForm
  rw [hA, hC, q1, q2, m3, m2]
  ring

/-! ### RH gives the odd sector -/

/-- Under RH the Weil form of a window of level `x > 1` is `(1/π) ∫ ĝ² dμ₀`, `μ₀` the boundary measure of the zeros. -/
lemma weilForm_eq_boundary_of_rh (hRH : _root_.RiemannHypothesis) (hx : 1 < x) {f : ℝ → ℝ} (hf : IsWindow x f) :
    weilForm x f = (1 / Real.pi) * ∫ τ, cosTransform f τ ^ 2 ∂(RH.EFBridge.boundaryMeasure) := by
  rw [RH.EFBridge.integral_boundaryMeasure hf, RH.EFBridge.weilForm_eq_onLine_add_offLine hx hf,
    RH.EFBridge.offLine_zero_of_rh hRH, add_zero, ← tsum_mul_left]
  refine tsum_congr fun u => ?_
  unfold RH.EFBridge.wt; split_ifs
  · field_simp
  · simp

/-- **RH gives the odd sector at every level.** Proof path: the Levinson door's hypotheses are RH and no more. -/
theorem oddPos_of_rh (hRH : _root_.RiemannHypothesis) (hx : 1 < x) : OddPos x := by
  intro g hg
  have hh : IsWindow x (anti x g) := isWindow_anti hg
  have h2 := isWindow_deriv2 hh
  have hs := isWindow_add hh h2
  have i1 := RH.EFBridge.integrable_boundaryMeasure hh
  have i2 := RH.EFBridge.integrable_boundaryMeasure h2
  have i3 := RH.EFBridge.integrable_boundaryMeasure hs
  have i12 : Integrable (fun τ => cosTransform (anti x g) τ ^ 2 + cosTransform (deriv (deriv (anti x g))) τ ^ 2)
      RH.EFBridge.boundaryMeasure := i1.add i2
  rw [weilS_odd_eq hx hg, weilForm_eq_boundary_of_rh hRH hx hh, weilForm_eq_boundary_of_rh hRH hx h2,
    weilForm_eq_boundary_of_rh hRH hx hs, ← mul_add, ← mul_sub, ← integral_add i1 i2, ← integral_sub i12 i3]
  refine div_nonneg (mul_nonneg (by positivity) (integral_nonneg fun τ => ?_)) (by norm_num)
  show (0 : ℝ) ≤ _
  have ht := tau_sq_mul_sq hh τ
  nlinarith [sq_nonneg (τ * cosTransform (anti x g) τ)]

/-! ### The door is an equivalence -/

/-- **RH gives stationary positivity at every length.** -/
theorem statPos_of_rh (hRH : _root_.RiemannHypothesis) {L : ℝ} (hL : 0 < L) : StatPos L := by
  have hx : 1 < Real.exp L := Real.one_lt_exp_iff.mpr hL
  have h := statPos_of_sectors hx
    (fun g hg => RH.Thesis.TheSwing.stability_of_rh (RH.Hub.mathlibRH_imp_thesisRH hRH) _ hx g hg)
    (oddPos_of_rh hRH hx)
  rwa [Real.log_exp] at h

/-- **RH ⇔ stationary positivity at every length**: the Weil form is nonnegative on every smooth function of compact
support, even or not. -/
theorem rh_iff_statPos : _root_.RiemannHypothesis ↔ ∀ L : ℝ, 0 < L → StatPos L :=
  ⟨fun h _ hL => statPos_of_rh h hL, fun h =>
    RH.riemann_hypothesis_of_zeta_ne_zero
      (RH.Window.leaf_of_thesisRH (TheSwing.stability_iff_rh.mp (stability_of_statPos h)))⟩

/-- RH gives every cross inequality of the Levinson door. -/
theorem cross_of_rh (hRH : _root_.RiemannHypothesis) (n : ℕ) (hn : 2 ≤ n) :
    Cross (Real.log (n : ℝ)) (Real.log ((n : ℝ) + 1)) := by
  have hn' : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  exact cross_of_statPos (Real.log_le_log (by linarith) (by linarith))
    (statPos_of_rh hRH (Real.log_pos (by linarith)))

/-- **The Levinson door is an equivalence**: RH holds iff stationary positivity holds at length `log 2` and the cross
inequality holds for every `n ≥ 2`. (`RH.OddSectorTwo.statPos_log_two` proves the first conjunct.) -/
theorem rh_iff_base_and_cross : _root_.RiemannHypothesis ↔
    StatPos (Real.log 2) ∧ ∀ n : ℕ, 2 ≤ n → Cross (Real.log (n : ℝ)) (Real.log ((n : ℝ) + 1)) :=
  ⟨fun h => ⟨statPos_of_rh h (Real.log_pos one_lt_two), cross_of_rh h⟩,
    fun h => riemannHypothesis_of_cross (m := 2) le_rfl (by simpa using h.1) h.2⟩

end RH.LevinsonEquiv

#print axioms RH.LevinsonEquiv.weilS_odd_eq
#print axioms RH.LevinsonEquiv.oddPos_of_rh
#print axioms RH.LevinsonEquiv.rh_iff_statPos
#print axioms RH.LevinsonEquiv.cross_of_rh
#print axioms RH.LevinsonEquiv.rh_iff_base_and_cross
