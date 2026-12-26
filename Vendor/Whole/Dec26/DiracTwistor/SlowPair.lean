import Mathlib

/-!
# A wave that starts in one of two directions stays slow

The equation is `R' = iλ q (2Π − 1) R + ℬ R`: at each point the space splits into two parts, `Π` and `1 − Π`, that turn at the opposite rates `±λq`; `Π`, `ℬ` and `q ≠ 0` depend smoothly on the point, `λ` is large.

* **`slow_one_side`**: if `R` starts in the first part, then on a whole interval `R` stays bounded and so does `R' − iλq R`, by one number for all `λ ≥ 1`. So `R = e^{iλθ} a`, `θ' = q`, with an amplitude `a` whose derivative does not
  grow with `λ`.

The second part would spoil it, being multiplied by `2λq`. It is driven by the first at the rate `2λq`, faster than it can answer, and stays of the size `1/λ`: the combination `λ(1 − Π)a + (i/2)N a`, `N = (−Π' + (1 − Π)ℬ)/q`,
has a derivative without `λ`. Nothing here is about the hole.
-/

set_option autoImplicit false

noncomputable section

namespace RH.DiracTwistor

open Set Filter Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

theorem gronwall_const {f f' : ℝ → E} {c δ K e d : ℝ} (hK : 0 < K) (he : 0 ≤ e) (hd : 0 ≤ d) (hf : ∀ r ∈ Icc c (c + δ), HasDerivAt f (f' r) r) (h0 : ‖f c‖ ≤ d)
    (hb : ∀ r ∈ Icc c (c + δ), ‖f' r‖ ≤ K * ‖f r‖ + e) : ∀ r ∈ Icc c (c + δ), ‖f r‖ ≤ (d + e / K) * Real.exp (K * δ) := fun r hr => by
  have h := norm_le_gronwallBound_of_norm_deriv_right_le (f := f) (f' := f') (δ := d) (K := K) (ε := e) (a := c) (b := c + δ) (fun x hx => (hf x hx).continuousAt.continuousWithinAt)
    (fun x hx => (hf x (Ico_subset_Icc_self hx)).hasDerivWithinAt) h0 (fun x hx => hb x (Ico_subset_Icc_self hx)) r hr
  refine h.trans ?_
  rw [gronwallBound_of_K_ne_0 hK.ne']
  have h1 : Real.exp (K * (r - c)) ≤ Real.exp (K * δ) := Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left (by linarith [hr.2]) hK.le)
  have h2 : 0 ≤ e / K := by positivity
  have h3 := mul_le_mul_of_nonneg_left h1 hd
  have h4 := mul_le_mul_of_nonneg_left h1 h2
  linarith

set_option maxHeartbeats 1600000 in
/-- **The amplitude stays slow**, on one side of the start. -/
theorem slow_one_side {U : Set ℝ} (hU : IsOpen U) {c δ : ℝ} (hδ : 0 < δ) (hI : Icc c (c + δ) ⊆ U) {P B : ℝ → E →L[ℝ] E} {q : ℝ → ℝ} (hP : ContDiffOn ℝ 2 P U) (hB : ContDiffOn ℝ 1 B U)
    (hq : ContDiffOn ℝ 1 q U) (hq0 : ∀ r ∈ U, q r ≠ 0) (hPP : ∀ r ∈ U, ∀ v, P r (P r v) = P r v) (hPc : ∀ r (z : ℂ) v, P r (z • v) = z • P r v) (hBc : ∀ r (z : ℂ) v, B r (z • v) = z • B r v)
    {x : E} (hx : P c x = x) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ lam : ℝ, 1 ≤ lam → ∀ (θ : ℝ → ℝ) (R R' : ℝ → E), θ c = 0 → R c = x → (∀ r ∈ Icc c (c + δ), HasDerivAt θ (q r) r) → (∀ r ∈ Icc c (c + δ), HasDerivAt R (R' r) r) →
      (∀ r ∈ Icc c (c + δ), R' r = (Complex.I * lam * q r) • ((2 : ℂ) • P r (R r) - R r) + B r (R r)) → ∀ r ∈ Icc c (c + δ), ‖R r‖ ≤ C ∧ ‖R' r - (Complex.I * lam * q r) • R r‖ ≤ C := by
  have hP' : ContDiffOn ℝ 1 (deriv P) U := hP.deriv_of_isOpen hU (by norm_num)
  let N : ℝ → E →L[ℝ] E := fun r => (q r)⁻¹ • (-deriv P r + (ContinuousLinearMap.id ℝ E - P r).comp (B r))
  have hN : ContDiffOn ℝ 1 N U := (hq.inv hq0).smul (hP'.neg.add (((contDiffOn_const).sub (hP.of_le (by norm_num))).clm_comp hB))
  have hN' : ContinuousOn (deriv N) U := hN.continuousOn_deriv_of_isOpen hU le_rfl
  have dP : ∀ r ∈ U, HasDerivAt P (deriv P r) r := fun r hr => ((hP.differentiableOn (by norm_num)).differentiableAt (hU.mem_nhds hr)).hasDerivAt
  have dN : ∀ r ∈ U, HasDerivAt N (deriv N r) r := fun r hr => ((hN.differentiableOn (by norm_num)).differentiableAt (hU.mem_nhds hr)).hasDerivAt
  -- one bound for everything
  obtain ⟨K₁, h₁⟩ := isCompact_Icc.exists_bound_of_continuousOn (hP.continuousOn.mono hI)
  obtain ⟨K₂, h₂⟩ := isCompact_Icc.exists_bound_of_continuousOn (hP'.continuousOn.mono hI)
  obtain ⟨K₃, h₃⟩ := isCompact_Icc.exists_bound_of_continuousOn (hB.continuousOn.mono hI)
  obtain ⟨K₄, h₄⟩ := isCompact_Icc.exists_bound_of_continuousOn (hN.continuousOn.mono hI)
  obtain ⟨K₅, h₅⟩ := isCompact_Icc.exists_bound_of_continuousOn (hN'.mono hI)
  obtain ⟨K₆, h₆⟩ := isCompact_Icc.exists_bound_of_continuousOn (hq.continuousOn.mono hI)
  obtain ⟨K, hK⟩ : ∃ K, K = 1 + |K₁| + |K₂| + |K₃| + |K₄| + |K₅| + |K₆| := ⟨_, rfl⟩
  have hK1 : 1 ≤ K := by rw [hK]; linarith [abs_nonneg K₁, abs_nonneg K₂, abs_nonneg K₃, abs_nonneg K₄, abs_nonneg K₅, abs_nonneg K₆]
  have hK0 : 0 < K := by linarith
  have a₁ := abs_nonneg K₁; have a₂ := abs_nonneg K₂; have a₃ := abs_nonneg K₃; have a₄ := abs_nonneg K₄; have a₅ := abs_nonneg K₅; have a₆ := abs_nonneg K₆
  have k₁ : ∀ r ∈ Icc c (c + δ), ∀ v, ‖P r v‖ ≤ K * ‖v‖ := fun r hr v => (P r).le_of_opNorm_le ((h₁ r hr).trans (by linarith [le_abs_self K₁])) v
  have k₂ : ∀ r ∈ Icc c (c + δ), ∀ v, ‖deriv P r v‖ ≤ K * ‖v‖ := fun r hr v => (deriv P r).le_of_opNorm_le ((h₂ r hr).trans (by linarith [le_abs_self K₂])) v
  have k₃ : ∀ r ∈ Icc c (c + δ), ∀ v, ‖B r v‖ ≤ K * ‖v‖ := fun r hr v => (B r).le_of_opNorm_le ((h₃ r hr).trans (by linarith [le_abs_self K₃])) v
  have k₄ : ∀ r ∈ Icc c (c + δ), ∀ v, ‖N r v‖ ≤ K * ‖v‖ := fun r hr v => (N r).le_of_opNorm_le ((h₄ r hr).trans (by linarith [le_abs_self K₄])) v
  have k₅ : ∀ r ∈ Icc c (c + δ), ∀ v, ‖deriv N r v‖ ≤ K * ‖v‖ := fun r hr v => (deriv N r).le_of_opNorm_le ((h₅ r hr).trans (by linarith [le_abs_self K₅])) v
  have k₆ : ∀ r ∈ Icc c (c + δ), |q r| ≤ K := fun r hr => by have := h₆ r hr; rw [Real.norm_eq_abs] at this; linarith [le_abs_self K₆]
  -- the constants
  obtain ⟨A, hA⟩ : ∃ A, A = 2 * ((‖x‖ + 0 / (2 * (K + K * K + K * K))) * Real.exp (2 * (K + K * K + K * K) * δ)) := ⟨_, rfl⟩
  have hA0 : 0 ≤ A := by rw [hA]; positivity
  obtain ⟨G, hG⟩ : ∃ G, G = (K * ‖x‖ + (K * A + K * K * K * A + K * K * A) / (K * K)) * Real.exp (K * K * δ) := ⟨_, rfl⟩
  have hG0 : 0 ≤ G := by rw [hG]; positivity
  refine ⟨A + (2 * K * (G + K * A) + K * A), by positivity, ?_⟩
  intro lam hlam θ R R' hθ0 hR0 hθ hR hRe
  -- the amplitude
  let ph : ℝ → ℂ := fun r => Complex.exp (-(Complex.I * lam * θ r))
  let ph2 : ℝ → ℂ := fun r => Complex.exp (2 * (Complex.I * lam * θ r))
  have nph : ∀ r, ‖ph r‖ = 1 := fun r => by
    show ‖Complex.exp _‖ = 1
    rw [show -(Complex.I * lam * θ r) = ((-(lam * θ r) : ℝ) : ℂ) * Complex.I by push_cast; ring, Complex.norm_exp_ofReal_mul_I]
  have nph2 : ∀ r, ‖ph2 r‖ = 1 := fun r => by
    show ‖Complex.exp _‖ = 1
    rw [show 2 * (Complex.I * lam * θ r) = ((2 * (lam * θ r) : ℝ) : ℂ) * Complex.I by push_cast; ring, Complex.norm_exp_ofReal_mul_I]
  let a : ℝ → E := fun r => ph r • R r
  have na : ∀ r, ‖a r‖ = ‖R r‖ := fun r => by show ‖ph r • R r‖ = _; rw [norm_smul, nph, one_mul]
  let a' : ℝ → E := fun r => (-(2 * (Complex.I * lam * q r))) • (a r - P r (a r)) + B r (a r)
  have ha : ∀ r ∈ Icc c (c + δ), HasDerivAt a (a' r) r := fun r hr => by
    have h1 : HasDerivAt ph (ph r * -(Complex.I * lam * q r)) r := ((hθ r hr).ofReal_comp.const_mul (Complex.I * lam)).fun_neg.cexp
    refine (h1.fun_smul (hR r hr)).congr_deriv ?_
    show ph r • R' r + (ph r * -(Complex.I * lam * q r)) • R r = (-(2 * (Complex.I * lam * q r))) • (ph r • R r - P r (ph r • R r)) + B r (ph r • R r)
    rw [hPc, hBc, hRe r hr]
    module
  have na' : ∀ r ∈ Icc c (c + δ), ‖R' r - (Complex.I * lam * q r) • R r‖ = ‖a' r‖ := fun r hr => by
    have h : a' r = ph r • (R' r - (Complex.I * lam * q r) • R r) := by
      show (-(2 * (Complex.I * lam * q r))) • (ph r • R r - P r (ph r • R r)) + B r (ph r • R r) = _
      rw [hPc, hBc, hRe r hr]
      module
    rw [h, norm_smul, nph, one_mul]
  have dph2 : ∀ r ∈ Icc c (c + δ), HasDerivAt ph2 (ph2 r * (2 * (Complex.I * lam * q r))) r := fun r hr => (((hθ r hr).ofReal_comp.const_mul (Complex.I * lam)).const_mul 2).cexp
  have sPa : ∀ r ∈ Icc c (c + δ), HasDerivAt (fun r => P r (a r)) (deriv P r (a r) + P r (B r (a r))) r := fun r hr => by
    refine ((dP r (hI hr)).clm_apply (ha r hr)).congr_deriv ?_
    show deriv P r (a r) + P r ((-(2 * (Complex.I * lam * q r))) • (a r - P r (a r)) + B r (a r)) = _
    rw [map_add, hPc, map_sub, hPP r (hI hr), sub_self, smul_zero, zero_add]
  -- first bound: the two parts together
  have bA : ∀ r ∈ Icc c (c + δ), ‖a r‖ ≤ A := by
    let X : ℝ → E × E := fun r => (P r (a r), ph2 r • (a r - P r (a r)))
    let X' : ℝ → E × E := fun r => (deriv P r (a r) + P r (B r (a r)), ph2 r • (B r (a r) - (deriv P r (a r) + P r (B r (a r)))))
    have hX : ∀ r ∈ Icc c (c + δ), HasDerivAt X (X' r) r := fun r hr => by
      refine (sPa r hr).prodMk (((dph2 r hr).fun_smul ((ha r hr).fun_sub (sPa r hr))).congr_deriv ?_)
      show ph2 r • ((-(2 * (Complex.I * lam * q r))) • (a r - P r (a r)) + B r (a r) - (deriv P r (a r) + P r (B r (a r)))) + (ph2 r * (2 * (Complex.I * lam * q r))) • (a r - P r (a r)) = _
      module
    have aX : ∀ r, ‖a r‖ ≤ 2 * ‖X r‖ := fun r => by
      have h1 : ‖P r (a r)‖ ≤ ‖X r‖ := norm_fst_le (X r)
      have h2 : ‖a r - P r (a r)‖ ≤ ‖X r‖ := by
        have := norm_snd_le (X r)
        rwa [show (X r).2 = ph2 r • (a r - P r (a r)) from rfl, norm_smul, nph2, one_mul] at this
      calc ‖a r‖ = ‖P r (a r) + (a r - P r (a r))‖ := by rw [add_sub_cancel]
        _ ≤ _ := (norm_add_le _ _).trans (by linarith)
    have hg := gronwall_const (E := E × E) (f := X) (f' := X') (K := 2 * (K + K * K + K * K)) (e := 0) (d := ‖x‖) (by positivity) le_rfl (norm_nonneg _) hX ?_ fun r hr => ?_
    · intro r hr
      refine (aX r).trans ?_
      rw [hA]
      exact mul_le_mul_of_nonneg_left (hg r hr) (by norm_num)
    · have e1 : a c = x := by show ph c • R c = x; simp [ph, hθ0, hR0]
      show ‖(P c (a c), ph2 c • (a c - P c (a c)))‖ ≤ _
      rw [e1, hx, sub_self, smul_zero, Prod.norm_mk, norm_zero]
      exact max_le le_rfl (norm_nonneg _)
    · have b1 : ‖deriv P r (a r) + P r (B r (a r))‖ ≤ (K + K * K) * ‖a r‖ := by
        refine (norm_add_le _ _).trans ?_
        have h1 := k₂ r hr (a r)
        have h2 := (k₁ r hr (B r (a r))).trans (mul_le_mul_of_nonneg_left (k₃ r hr (a r)) hK0.le)
        linarith
      have b2 : ‖ph2 r • (B r (a r) - (deriv P r (a r) + P r (B r (a r))))‖ ≤ (K + K * K + K * K) * ‖a r‖ := by
        rw [norm_smul, nph2, one_mul]
        refine (norm_sub_le _ _).trans ?_
        have h1 := k₃ r hr (a r)
        have h2 : K * ‖a r‖ ≤ K * K * ‖a r‖ := mul_le_mul_of_nonneg_right (by nlinarith) (norm_nonneg _)
        linarith
      show ‖(deriv P r (a r) + P r (B r (a r)), ph2 r • (B r (a r) - (deriv P r (a r) + P r (B r (a r)))))‖ ≤ _
      rw [Prod.norm_mk, add_zero]
      have h3 : (K + K * K + K * K) * ‖a r‖ ≤ (K + K * K + K * K) * (2 * ‖X r‖) := mul_le_mul_of_nonneg_left (aX r) (by positivity)
      have h4 : (K + K * K) * ‖a r‖ ≤ (K + K * K + K * K) * ‖a r‖ := mul_le_mul_of_nonneg_right (by nlinarith) (norm_nonneg _)
      refine max_le ?_ ?_ <;> linarith
  -- second bound: the fast part, times `λ`
  have hcN : ∀ r ∈ Icc c (c + δ), ∀ v : E, ((q r : ℝ) : ℂ) • N r v = B r v - (deriv P r v + P r (B r v)) := fun r hr v => by
    have h0 := hq0 r (hI hr)
    show ((q r : ℝ) : ℂ) • ((q r)⁻¹ • (-deriv P r + (ContinuousLinearMap.id ℝ E - P r).comp (B r))) v = _
    rw [ContinuousLinearMap.smul_apply, ← Complex.coe_smul (q r)⁻¹, smul_smul, ← Complex.ofReal_mul, mul_inv_cancel₀ h0, Complex.ofReal_one, one_smul]
    simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.neg_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.sub_apply, ContinuousLinearMap.id_apply]
    abel
  let V : ℝ → E := fun r => ph2 r • ((lam : ℂ) • (a r - P r (a r)) + (Complex.I / 2) • N r (a r))
  have lamQ : ∀ r ∈ Icc c (c + δ), lam * ‖a r - P r (a r)‖ ≤ ‖V r‖ + K * A := fun r hr => by
    have e1 : ‖V r‖ = ‖(lam : ℂ) • (a r - P r (a r)) + (Complex.I / 2) • N r (a r)‖ := by show ‖ph2 r • _‖ = _; rw [norm_smul, nph2, one_mul]
    have e2 : ‖(Complex.I / 2) • N r (a r)‖ ≤ K * A := by
      rw [norm_smul, norm_div, Complex.norm_I, Complex.norm_ofNat]
      have := (k₄ r hr (a r)).trans (mul_le_mul_of_nonneg_left (bA r hr) hK0.le)
      nlinarith [norm_nonneg (N r (a r))]
    have e3 : ‖(lam : ℂ) • (a r - P r (a r))‖ = lam * ‖a r - P r (a r)‖ := by rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by linarith)]
    rw [← e3, e1]
    calc _ = ‖((lam : ℂ) • (a r - P r (a r)) + (Complex.I / 2) • N r (a r)) - (Complex.I / 2) • N r (a r)‖ := by rw [add_sub_cancel_right]
      _ ≤ _ := (norm_sub_le _ _).trans (by linarith)
  have ba' : ∀ r ∈ Icc c (c + δ), ‖a' r‖ ≤ 2 * K * (‖V r‖ + K * A) + K * A := fun r hr => by
    refine (norm_add_le _ _).trans (add_le_add ?_ ((k₃ r hr (a r)).trans (mul_le_mul_of_nonneg_left (bA r hr) hK0.le)))
    rw [norm_smul, norm_neg, norm_mul, norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (show (0 : ℝ) ≤ lam by linarith), Complex.norm_ofNat]
    have h1 := lamQ r hr
    have h2 := k₆ r hr
    calc 2 * (lam * |q r|) * ‖a r - P r (a r)‖ = 2 * |q r| * (lam * ‖a r - P r (a r)‖) := by ring
      _ ≤ 2 * K * (‖V r‖ + K * A) := by
        refine mul_le_mul (by linarith) h1 (mul_nonneg (by linarith) (norm_nonneg _)) (by positivity)
  have bV : ∀ r ∈ Icc c (c + δ), ‖V r‖ ≤ G := by
    let V' : ℝ → E := fun r => ph2 r • ((Complex.I / 2) • (deriv N r (a r) + N r (a' r)))
    have hV : ∀ r ∈ Icc c (c + δ), HasDerivAt V (V' r) r := fun r hr => by
      have h1 := ((ha r hr).fun_sub (sPa r hr)).const_smul (lam : ℂ)
      have h2 := ((dN r (hI hr)).clm_apply (ha r hr)).const_smul (Complex.I / 2)
      refine ((dph2 r hr).fun_smul (h1.fun_add h2)).congr_deriv ?_
      have hc := hcN r hr (a r)
      show ph2 r • ((lam : ℂ) • ((-(2 * (Complex.I * lam * q r))) • (a r - P r (a r)) + B r (a r) - (deriv P r (a r) + P r (B r (a r)))) + (Complex.I / 2) • (deriv N r (a r) + N r (a' r))) +
        (ph2 r * (2 * (Complex.I * lam * q r))) • ((lam : ℂ) • (a r - P r (a r)) + (Complex.I / 2) • N r (a r)) = ph2 r • ((Complex.I / 2) • (deriv N r (a r) + N r (a' r)))
      have hc2 : (Complex.I * lam * q r * Complex.I) • N r (a r) = -((lam : ℂ) • (B r (a r) - (deriv P r (a r) + P r (B r (a r))))) := by
        rw [← hc, smul_smul, ← neg_smul]
        congr 1
        linear_combination ((lam : ℂ) * q r) * Complex.I_mul_I
      have hc3 : (2 * (Complex.I * lam * q r)) • ((Complex.I / 2) • N r (a r)) = -((lam : ℂ) • (B r (a r) - (deriv P r (a r) + P r (B r (a r))))) := by
        rw [← hc2, smul_smul]; congr 1; ring
      rw [mul_smul, smul_add (2 * (Complex.I * lam * q r)), hc3]
      module
    rw [hG]
    refine fun r hr => gronwall_const (f := V) (f' := V') (K := K * K) (e := K * A + K * K * K * A + K * K * A) (d := K * ‖x‖) (by positivity) (by positivity) (by positivity) hV ?_ (fun r hr => ?_) r hr
    · have e1 : a c = x := by show ph c • R c = x; simp [ph, hθ0, hR0]
      show ‖ph2 c • ((lam : ℂ) • (a c - P c (a c)) + (Complex.I / 2) • N c (a c))‖ ≤ _
      rw [norm_smul, nph2, one_mul, e1, hx, sub_self, smul_zero, zero_add, norm_smul, norm_div, Complex.norm_I, Complex.norm_ofNat]
      have := k₄ c ⟨le_rfl, by linarith⟩ x
      nlinarith [norm_nonneg (N c x)]
    · show ‖ph2 r • ((Complex.I / 2) • (deriv N r (a r) + N r (a' r)))‖ ≤ _
      rw [norm_smul, nph2, one_mul, norm_smul, norm_div, Complex.norm_I, Complex.norm_ofNat]
      have h1 := (k₅ r hr (a r)).trans (mul_le_mul_of_nonneg_left (bA r hr) hK0.le)
      have h2 := (k₄ r hr (a' r)).trans (mul_le_mul_of_nonneg_left (ba' r hr) hK0.le)
      have h3 := (norm_add_le (deriv N r (a r)) (N r (a' r))).trans (add_le_add h1 h2)
      have h4 : K * (2 * K * (‖V r‖ + K * A) + K * A) = 2 * (K * K * ‖V r‖) + 2 * (K * K * K * A) + K * K * A := by ring
      rw [h4] at h3
      have h5 : 0 ≤ K * A := by positivity
      have h6 : 0 ≤ K * K * A := by positivity
      linarith
  intro r hr
  have h1 := bA r hr
  have h2 := ba' r hr
  have h3 := bV r hr
  rw [← na r, na' r hr]
  have h4 : 2 * K * (‖V r‖ + K * A) ≤ 2 * K * (G + K * A) := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have h5 : 0 ≤ 2 * K * (G + K * A) + K * A := by positivity
  exact ⟨by linarith, by linarith⟩

end RH.DiracTwistor
