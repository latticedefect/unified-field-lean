import Vendor.Whole.Dec25.ZetaDirac.ScalarSpectrum
import Vendor.Nov05.Hardy

/-!
# The Krein norm of Laugesen's Dirac eigenfunction is `-Ξ′(λ)` (2026-12-25)

Tom: "very cool commit and push and chase".

Laugesen's Dirac operator (arXiv:2612.37040, his (3)) is `D = -i σ₃ d/dx - i q + [[0,0],[1,0]]` with `q = -F'/(2F)`,
`F(x) = 4 Φ(2x)`. It satisfies `D* = J D J` for `J Y(x) = (v(-x), u(-x))` (swap the components, reflect `x`), so it is
self-adjoint for the indefinite form `[Y, Z]_J = ⟪J Y, Z⟫`. At a zero `λ` of `Ξ` its eigenfunction is his (6):
`u = h_λ = √F e^{iλx}`, `v = (i/u) ∫_{-∞}^x u²`.

* `krein_integrand`: for real `λ`, `F` even makes `conj u(x) = u(-x)`, and `v u = i W` with `W = ∫_{-∞}^x u²`, so the
  integrand of `[Y, Y]_J` is `i W(-x) + conj (i W(x))`;
* `integral_WD`: `∫ W = -∫ x u(x)² dx` (integration by parts on the line; `W` and `x W` decay because `Φ(t) ≤ C e^{-|t|}`,
  from the tree's `Phi_bound`), and `∫ x u² = -(i/2) Ξ′(λ)` is the tree's `ell_chain` in Laugesen's variable;
* **`krein_eq`**: `[Y_λ, Y_λ]_J = -Ξ′(λ)` at every real zero `λ`.

**What it teaches.** The indefinite norm of the eigenfunction is the derivative of `Ξ` at the eigenvalue. It vanishes
exactly at a multiple zero, so the eigenfunction is neutral exactly where `T` has a Jordan block (`exists_chain_iff`),
and `HilbertPolya.lean`'s `real_and_simple` needs no neutral eigenfunction: Laugesen's own form is a form of that kind
exactly when the zeros are simple. With `deriv_xiLine_zOf` (`SimpleZeros.lean`), `-Ξ′(λ) = -ρ(ρ - 1)/2 · Γℝ(ρ) · ζ′(ρ) · i`:
the archimedean factor times `ζ′(ρ)` (`OnRH.lean`, `krein_at_zero`). Not here: that `v ∈ L²(ℝ)` and the rest of
Laugesen's operator theory (his §2–3); the form is computed on his explicit eigenfunction.
-/

namespace RH.ZetaDirac

open Complex MeasureTheory Filter Topology Set
open RH.Thesis.Polya

noncomputable section

/-! ### The kernel in Laugesen's variable -/

/-- Laugesen's kernel `F(x) = 4 Φ(2x)` (his (2); it is `4 · DeBruijnNewman.Phi x`). -/
def kernelF (x : ℝ) : ℝ := 4 * Phi (2 * x)

theorem kernelF_pos (x : ℝ) : 0 < kernelF x := by
  have := RH.Hammer.JensenClosed.RH.Jensen.Phi_pos (2 * x); unfold kernelF; linarith

theorem kernelF_neg (x : ℝ) : kernelF (-x) = kernelF x := by
  unfold kernelF; rw [show 2 * -x = -(2 * x) by ring, HZero.polya_even_vendored]

theorem continuous_Phi_complex : Continuous fun u : ℝ => (Phi u : ℂ) := by
  have h := RH.Hardy.continuous_PhiC_line_vendored (y := 0) (by rw [abs_zero]; positivity)
  convert h using 1
  funext u
  simp [RH.Hardy.PhiC_eq_Phi_vendored]

/-- `Φ(t) ≤ C e^{-|t|}`, from the tree's `Phi_bound` and the evenness of `Φ`. -/
theorem Phi_le_exp : ∃ C : ℝ, 0 ≤ C ∧ ∀ u : ℝ, |Phi u| ≤ C * Real.exp (-|u|) := by
  obtain ⟨C, hC0, hC⟩ := Phi_bound
  refine ⟨C, hC0, fun u => ?_⟩
  have key : ∀ v : ℝ, 0 ≤ v → |Phi v| ≤ C * Real.exp (-v) := by
    intro v hv
    refine (hC v hv).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hC0)
    have h1 : 1 + 2 * v ≤ Real.exp (2 * v) := by linarith [Real.add_one_le_exp (2 * v)]
    have hpi : 3 < Real.pi := Real.pi_gt_three
    nlinarith [mul_le_mul_of_nonneg_left h1 Real.pi_pos.le, mul_le_mul_of_nonneg_right hpi.le hv]
  rcases le_total 0 u with hu | hu
  · rw [abs_of_nonneg hu]; exact key u hu
  · rw [abs_of_nonpos hu]
    have := key (-u) (by linarith)
    rwa [HZero.polya_even_vendored] at this

/-! ### Laugesen's Dirac eigenfunction -/

/-- The first component, `u = h_λ = √F e^{iλx}`. -/
def hD (l x : ℝ) : ℂ := (Real.sqrt (kernelF x) : ℂ) * cexp (l * I * x)

/-- `w = u² = F e^{2iλx}`, the integrand of Riemann's formula in Laugesen's variable. -/
def wD (l x : ℝ) : ℂ := 4 * eig l (2 * x)

/-- Its primitive from `-∞`, `W(x) = ∫_{-∞}^x u²`. -/
def WD (l x : ℝ) : ℂ := ∫ s in Iic x, wD l s

/-- The second component, Laugesen's (6): `v = (i/u) ∫_{-∞}^x u²`. -/
def vD (l x : ℝ) : ℂ := I * WD l x / hD l x

/-- The indefinite norm `[Y, Y]_J = ⟪J Y, Y⟫` of `Y = (u, v)`, with `J Y(x) = (v(-x), u(-x))`. -/
def krein (l : ℝ) : ℂ := ∫ x, (vD l (-x) * (starRingEnd ℂ) (hD l x) + hD l (-x) * (starRingEnd ℂ) (vD l x))

theorem hD_ne_zero (l x : ℝ) : hD l x ≠ 0 :=
  mul_ne_zero (ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (kernelF_pos x)).ne') (Complex.exp_ne_zero _)

theorem hD_mul_self (l x : ℝ) : hD l x * hD l x = wD l x := by
  have hs : (Real.sqrt (kernelF x) : ℂ) * (Real.sqrt (kernelF x) : ℂ) = 4 * (Phi (2 * x) : ℂ) := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (kernelF_pos x).le, kernelF]; push_cast; ring
  have he : cexp (l * I * x) * cexp (l * I * x) = cexp (l * I * ((2 * x : ℝ) : ℂ)) := by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  unfold hD wD eig
  calc _ = ((Real.sqrt (kernelF x) : ℂ) * (Real.sqrt (kernelF x) : ℂ)) * (cexp (l * I * x) * cexp (l * I * x)) := by
          ring
    _ = _ := by rw [hs, he]; ring

theorem conj_hD (l x : ℝ) : (starRingEnd ℂ) (hD l x) = hD l (-x) := by
  unfold hD
  rw [map_mul, Complex.conj_ofReal, ← Complex.exp_conj, kernelF_neg]
  congr 2
  simp [map_mul, Complex.conj_ofReal, Complex.conj_I]

theorem vD_mul_hD (l x : ℝ) : vD l x * hD l x = I * WD l x := by
  unfold vD; exact div_mul_cancel₀ _ (hD_ne_zero l x)

/-- **The integrand of the Krein norm** is `i W(-x) + conj (i W(x))`. -/
theorem krein_integrand (l x : ℝ) :
    vD l (-x) * (starRingEnd ℂ) (hD l x) + hD l (-x) * (starRingEnd ℂ) (vD l x) =
      I * WD l (-x) + (starRingEnd ℂ) (I * WD l x) := by
  rw [conj_hD, vD_mul_hD, ← conj_hD, ← map_mul, mul_comm (hD l x), vD_mul_hD]

/-! ### `w`, `W` and their decay -/

theorem integrable_wD (l : ℝ) : Integrable (wD l) :=
  ((integrable_eig l).comp_mul_left' two_ne_zero).const_mul 4

theorem continuous_wD (l : ℝ) : Continuous (wD l) := by
  have h1 : Continuous fun x : ℝ => (Phi (2 * x) : ℂ) :=
    continuous_Phi_complex.comp (continuous_const.mul continuous_id)
  have h2 : Continuous fun x : ℝ => cexp ((l : ℂ) * I * ((2 * x : ℝ) : ℂ)) := by fun_prop
  unfold wD eig
  exact continuous_const.mul (h1.mul h2)

/-- `∫ u² = Ξ(λ)`: Riemann's formula (1) in Laugesen's variable. -/
theorem integral_wD (l : ℝ) : ∫ x, wD l x = xiLine l := by
  unfold wD
  rw [integral_const_mul, Measure.integral_comp_mul_left (fun t => eig (l : ℂ) t) 2]
  have h := ell_eig (l : ℂ)
  unfold ell at h
  rw [h]
  norm_num
  ring

theorem norm_wD_le {C : ℝ} (hC0 : 0 ≤ C) (hC : ∀ u : ℝ, |Phi u| ≤ C * Real.exp (-|u|)) (l x : ℝ) :
    ‖wD l x‖ ≤ 4 * C * Real.exp (-|x|) := by
  have h1 : ‖wD l x‖ = 4 * |Phi (2 * x)| := by
    unfold wD eig
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_exp]
    simp
  rw [h1]
  have h2 := hC (2 * x)
  have h3 : Real.exp (-|2 * x|) ≤ Real.exp (-|x|) := by
    apply Real.exp_le_exp.mpr
    rw [abs_mul, abs_two]; linarith [abs_nonneg x]
  nlinarith [mul_le_mul_of_nonneg_left h3 hC0]

theorem hasDerivAt_WD (l x : ℝ) : HasDerivAt (WD l) (wD l x) x := by
  have hint := integrable_wD l
  have e : WD l = fun y => (∫ s in Iic 0, wD l s) + ∫ s in (0 : ℝ)..y, wD l s := by
    funext y
    unfold WD
    rw [← intervalIntegral.integral_Iic_sub_Iic hint.integrableOn hint.integrableOn]
    ring
  rw [e]
  exact ((continuous_wD l).integral_hasStrictDerivAt 0 x).hasDerivAt.const_add _

theorem continuous_WD (l : ℝ) : Continuous (WD l) :=
  continuous_iff_continuousAt.mpr fun x => (hasDerivAt_WD l x).continuousAt

/-- At a zero, `W(x) = -∫_x^∞ u²`. -/
theorem WD_eq_neg_Ioi {l : ℝ} (hl : xiLine l = 0) (x : ℝ) : WD l x = -∫ s in Ioi x, wD l s := by
  have hint := integrable_wD l
  have h := intervalIntegral.integral_Iic_add_Ioi (b := x) hint.integrableOn hint.integrableOn
  rw [integral_wD, hl] at h
  unfold WD
  linear_combination h

theorem norm_WD_le {l : ℝ} (hl : xiLine l = 0) {C : ℝ} (hC0 : 0 ≤ C)
    (hC : ∀ u : ℝ, |Phi u| ≤ C * Real.exp (-|u|)) (x : ℝ) : ‖WD l x‖ ≤ 4 * C * Real.exp (-|x|) := by
  rcases le_total x 0 with hx | hx
  · unfold WD
    have hg : IntegrableOn (fun s => 4 * C * Real.exp s) (Iic x) := (integrableOn_exp_Iic x).const_mul _
    calc ‖∫ s in Iic x, wD l s‖ ≤ ∫ s in Iic x, 4 * C * Real.exp s := by
          refine norm_integral_le_of_norm_le hg ?_
          rw [ae_restrict_iff' measurableSet_Iic]
          refine Eventually.of_forall fun s hs => ?_
          have hs0 : s ≤ 0 := le_trans hs hx
          have := norm_wD_le hC0 hC l s
          rwa [abs_of_nonpos hs0, neg_neg] at this
      _ = 4 * C * Real.exp (-|x|) := by
          rw [integral_const_mul, integral_exp_Iic, abs_of_nonpos hx, neg_neg]
  · rw [WD_eq_neg_Ioi hl, norm_neg]
    have hg : IntegrableOn (fun s => 4 * C * Real.exp (-s)) (Ioi x) :=
      IntegrableOn.congr_fun ((exp_neg_integrableOn_Ioi x one_pos).const_mul (4 * C)) (fun s _ => by simp)
        measurableSet_Ioi
    calc ‖∫ s in Ioi x, wD l s‖ ≤ ∫ s in Ioi x, 4 * C * Real.exp (-s) := by
          refine norm_integral_le_of_norm_le hg ?_
          rw [ae_restrict_iff' measurableSet_Ioi]
          refine Eventually.of_forall fun s hs => ?_
          have hs0 : 0 ≤ s := le_trans hx (le_of_lt hs)
          have := norm_wD_le hC0 hC l s
          rwa [abs_of_nonneg hs0] at this
      _ = 4 * C * Real.exp (-|x|) := by
          rw [integral_const_mul, integral_exp_neg_Ioi, abs_of_nonneg hx]

theorem exp_neg_abs_le (x : ℝ) : Real.exp (-|x|) ≤ 2 * (1 + x ^ 2)⁻¹ := by
  have h1 : 1 + |x| + |x| ^ 2 / 2 ≤ Real.exp |x| := Real.quadratic_le_exp_of_nonneg (abs_nonneg x)
  have hsq : |x| ^ 2 = x ^ 2 := sq_abs x
  have hpos : 0 < 1 + x ^ 2 := by positivity
  rw [Real.exp_neg, ← div_eq_mul_inv, inv_eq_one_div, div_le_div_iff₀ (Real.exp_pos _) hpos]
  nlinarith [abs_nonneg x]

theorem integrable_WD {l : ℝ} (hl : xiLine l = 0) : Integrable (WD l) := by
  obtain ⟨C, hC0, hC⟩ := Phi_le_exp
  refine Integrable.mono' (integrable_inv_one_add_sq.const_mul (8 * C)) (continuous_WD l).aestronglyMeasurable
    (Eventually.of_forall fun x => ?_)
  calc ‖WD l x‖ ≤ 4 * C * Real.exp (-|x|) := norm_WD_le hl hC0 hC x
    _ ≤ 4 * C * (2 * (1 + x ^ 2)⁻¹) := mul_le_mul_of_nonneg_left (exp_neg_abs_le x) (by positivity)
    _ = 8 * C * (1 + x ^ 2)⁻¹ := by ring

theorem tendsto_abs_mul_exp_neg_abs_atTop : Tendsto (fun x : ℝ => |x| * Real.exp (-|x|)) atTop (𝓝 0) := by
  have h := Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1
  refine h.congr' ?_
  filter_upwards [eventually_ge_atTop 0] with x hx
  rw [pow_one, abs_of_nonneg hx]

theorem tendsto_abs_mul_exp_neg_abs_atBot : Tendsto (fun x : ℝ => |x| * Real.exp (-|x|)) atBot (𝓝 0) := by
  have h := tendsto_abs_mul_exp_neg_abs_atTop.comp tendsto_neg_atBot_atTop
  refine h.congr' (Eventually.of_forall fun x => ?_)
  simp [Function.comp, abs_neg]

theorem tendsto_WD_mul {l : ℝ} (hl : xiLine l = 0) {f : Filter ℝ}
    (hf : Tendsto (fun x : ℝ => |x| * Real.exp (-|x|)) f (𝓝 0)) :
    Tendsto (fun x => WD l x * (x : ℂ)) f (𝓝 0) := by
  obtain ⟨C, hC0, hC⟩ := Phi_le_exp
  have hb : Tendsto (fun x : ℝ => 4 * C * (|x| * Real.exp (-|x|))) f (𝓝 0) := by
    simpa using hf.const_mul (4 * C)
  refine squeeze_zero_norm (fun x => ?_) hb
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
  have := norm_WD_le hl hC0 hC x
  nlinarith [abs_nonneg x]

/-- `x u(x)²` is `-2i` times the scalar chain function at `2x`. -/
theorem wD_mul_eq (l x : ℝ) : wD l x * (x : ℂ) = (-2 * I) * chain l (2 * x) := by
  unfold wD chain
  push_cast
  linear_combination (4 * (x : ℂ) * eig l (2 * x)) * I_mul_I

theorem integrable_wD_mul (l : ℝ) : Integrable (fun x : ℝ => wD l x * (x : ℂ)) := by
  have h := (((chain_facts (l : ℂ)).1).comp_mul_left' two_ne_zero).const_mul (-2 * I)
  refine h.congr (Eventually.of_forall fun x => ?_)
  exact (wD_mul_eq l x).symm

/-- `∫ x u(x)² dx = -(i/2) Ξ′(λ)`: the tree's `ell_chain` in Laugesen's variable. -/
theorem integral_wD_mul (l : ℝ) : ∫ x, wD l x * (x : ℂ) = -(I / 2) * deriv xiLine l := by
  simp_rw [wD_mul_eq]
  rw [integral_const_mul, Measure.integral_comp_mul_left (fun t => chain (l : ℂ) t) 2]
  have h := ell_chain (l : ℂ)
  unfold ell at h
  rw [h]
  norm_num
  ring

/-- **Integration by parts:** `∫ W = -∫ x u(x)² dx = (i/2) Ξ′(λ)` at a zero. -/
theorem integral_WD {l : ℝ} (hl : xiLine l = 0) : ∫ x, WD l x = I / 2 * deriv xiLine l := by
  have hv : ∀ x : ℝ, HasDerivAt (fun x : ℝ => (x : ℂ)) 1 x := fun x => by
    simpa using (hasDerivAt_id x).ofReal_comp
  have h := integral_mul_deriv_eq_deriv_mul (u := WD l) (v := fun x : ℝ => (x : ℂ)) (u' := wD l)
    (v' := fun _ => (1 : ℂ)) (a' := 0) (b' := 0)
    (fun x _ => hasDerivAt_WD l x) (fun x _ => hv x)
    ((integrable_WD hl).mul_const 1) (integrable_wD_mul l)
    (tendsto_WD_mul hl tendsto_abs_mul_exp_neg_abs_atBot) (tendsto_WD_mul hl tendsto_abs_mul_exp_neg_abs_atTop)
  simp only [mul_one, sub_zero, zero_sub] at h
  rw [h, integral_wD_mul]
  ring

/-! ### The Krein norm -/

/-- `Ξ′` is real at real points. -/
theorem conj_deriv_xiLine (l : ℝ) : (starRingEnd ℂ) (deriv xiLine l) = deriv xiLine l := by
  have h := ell_chain (l : ℂ)
  have hc : ∀ t : ℝ, (starRingEnd ℂ) (chain l t) = chain l (-t) := by
    intro t
    unfold chain eig
    rw [HZero.polya_even_vendored]
    simp only [map_mul, Complex.conj_ofReal, Complex.conj_I, ← Complex.exp_conj, Complex.ofReal_neg]
    ring_nf
  have hconj : (starRingEnd ℂ) (ell (chain l)) = ell (chain l) := by
    unfold ell
    rw [← integral_conj]
    simp_rw [hc]
    exact integral_neg_eq_self (fun t => chain (l : ℂ) t) volume
  rw [h] at hconj
  have : deriv xiLine l = 2 * (deriv xiLine l / 2) := by ring
  rw [this, map_mul, hconj, map_ofNat]

/-- **`[Y_λ, Y_λ]_J = -Ξ′(λ)`** at every real zero `λ` of `Ξ`. -/
theorem krein_eq {l : ℝ} (hl : xiLine l = 0) : krein l = -deriv xiLine l := by
  have hW := integrable_WD hl
  have hg := hW.const_mul I
  have hconj : Integrable (fun x => (starRingEnd ℂ) (I * WD l x)) :=
    Integrable.mono' hg.norm (Complex.continuous_conj.comp_aestronglyMeasurable hg.aestronglyMeasurable)
      (Eventually.of_forall fun x => by simp)
  unfold krein
  simp_rw [krein_integrand]
  rw [integral_add ((hW.comp_neg).const_mul I) hconj, integral_const_mul,
    integral_neg_eq_self (fun x => WD l x) volume, integral_conj, integral_const_mul, integral_WD hl, map_mul,
    map_mul, conj_I, map_div₀, conj_deriv_xiLine]
  simp only [map_ofNat, Complex.conj_I]
  linear_combination (deriv xiLine l) * I_mul_I

end

end RH.ZetaDirac
