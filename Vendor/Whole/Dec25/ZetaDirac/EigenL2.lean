import Vendor.Whole.Dec25.ZetaDirac.DiracEigen
import Theorems.Thm_RH_Hammer_JensenClosed_RH_Jensen_phi_logConcave
import Theorems.Thm_RH_Hammer_JensenClosed_RH_Jensen_deriv_Phi_neg

/-!
# Laugesen's eigenfunction is square-integrable exactly at the zeros (2026-12-26)

Tom: "Prove v ∈ L²", "Sharpen W's bound to F-size decay and prove the eigenfunction is square-integrable".

The second component `v = i W / u` has `|v|² = |W|²/F`, and `F = 4Φ(2x)` decays super-exponentially, so `v ∈ L²` needs
`W` to decay like `F` itself, not like `e^{-|x|}` (`DiracKrein.norm_WD_le`). The tree has what it takes:

* `neg_Phi'_ge`: from the tree's log-concavity of Pólya's kernel (`phi_logConcave`: `-Φ'(t)/(tΦ(t))` increases on
  `(0, ∞)`) and `deriv_Phi_neg`, `-Φ'(t) ≥ κ Φ(t)` for `t ≥ 1`, with `κ = -Φ'(1)/Φ(1) > 0`;
* `kernelF_decay`: `F(s) ≤ F(y) e^{-2κ(s - y)}` for `½ ≤ y ≤ s`, so `tailF_le`: `∫_y^∞ F ≤ F(y)/(2κ)`;
* `norm_WD_le_tail`: at a zero, `‖W(x)‖ ≤ ∫_{|x|}^∞ F` (from `-∞` on the left, from `+∞` on the right, `F` even);
* **`memLp_vD`**: `v ∈ L²(ℝ)` at every real zero, so **`eigenfunction_memL2`**: `Y = (u, v) ∈ L²(ℝ; ℂ²)`;
* **`memLp_vD_iff`**: for real `λ`, `v_λ ∈ L²` iff `Ξ(λ) = 0`: off a zero `W(x) → Ξ(λ) ≠ 0` while `u → 0`, so `|v| → ∞`.

**What it teaches.** Laugesen's "selection of eigenvalues by square integrability" (his Table 1) is a theorem here: his
equation has the solution `Y_λ` at every real `λ` (`dirac_first`, `dirac_second`), and it lies in `L²` exactly when `λ`
is a zero of `Ξ`. The decay that does it is the log-concavity of Pólya's kernel, the same property that the tree's Jensen
route to the Riemann hypothesis rests on: one fact about `Φ` makes the Jensen polynomials hyperbolic and makes the zeros
the `L²` eigenvalues.
-/

namespace RH.ZetaDirac

open Complex MeasureTheory Filter Topology Set
open RH.Thesis.Polya

noncomputable section

/-! ### The rate from log-concavity -/

theorem deriv_Phi_eq_Phi' (u : ℝ) : deriv Phi u = Phi' u := (hasDerivAt_Phi' u).deriv

theorem Phi'_neg {u : ℝ} (hu : 0 < u) : Phi' u < 0 := by
  rw [← deriv_Phi_eq_Phi']; exact RH.Hammer.JensenClosed.RH.Jensen.deriv_Phi_neg hu

/-- The rate `κ = -Φ'(1)/Φ(1)`. -/
def kappa : ℝ := -Phi' 1 / Phi 1

theorem kappa_pos : 0 < kappa :=
  div_pos (neg_pos.mpr (Phi'_neg one_pos)) (RH.Hammer.JensenClosed.RH.Jensen.Phi_pos 1)

/-- **`-Φ'(t) ≥ κ Φ(t)` for `t ≥ 1`**, from the log-concavity of Pólya's kernel. -/
theorem neg_Phi'_ge {t : ℝ} (ht : 1 ≤ t) : kappa * Phi t ≤ -Phi' t := by
  have hmono := RH.Hammer.JensenClosed.RH.Jensen.phi_logConcave
  have h := hmono (mem_Ioi.mpr one_pos) (mem_Ioi.mpr (lt_of_lt_of_le one_pos ht)) ht
  simp only [deriv_Phi_eq_Phi', one_mul] at h
  have hΦ := RH.Hammer.JensenClosed.RH.Jensen.Phi_pos t
  have htΦ : 0 < t * Phi t := mul_pos (by linarith) hΦ
  rw [le_div_iff₀ htΦ] at h
  have hk := kappa_pos
  unfold kappa at hk ⊢
  nlinarith [mul_le_mul_of_nonneg_left ht (le_of_lt (mul_pos hk hΦ))]

/-- `F' + 2κ F ≤ 0` for `x ≥ ½`. -/
theorem kernelF'_le {x : ℝ} (hx : 1 / 2 ≤ x) : kernelF' x + 2 * kappa * kernelF x ≤ 0 := by
  have h := neg_Phi'_ge (t := 2 * x) (by linarith)
  unfold kernelF' kernelF
  nlinarith

theorem continuous_kernelF : Continuous kernelF :=
  continuous_iff_continuousAt.mpr fun x => (hasDerivAt_kernelF x).continuousAt

/-- **`F(s) ≤ F(y) e^{-2κ(s - y)}`** for `½ ≤ y ≤ s`. -/
theorem kernelF_decay {y s : ℝ} (hy : 1 / 2 ≤ y) (hys : y ≤ s) :
    kernelF s ≤ kernelF y * Real.exp (-(2 * kappa) * (s - y)) := by
  set c := 2 * kappa with hc
  have hd : ∀ x, HasDerivAt (fun x => kernelF x * Real.exp (c * x))
      (kernelF' x * Real.exp (c * x) + kernelF x * (Real.exp (c * x) * (c * 1))) x :=
    fun x => (hasDerivAt_kernelF x).mul ((hasDerivAt_id' x).const_mul c).exp
  have hG : AntitoneOn (fun x => kernelF x * Real.exp (c * x)) (Ici (1 / 2)) := by
    apply antitoneOn_of_deriv_nonpos (convex_Ici _)
    · exact (continuous_kernelF.mul (by fun_prop)).continuousOn
    · intro x _; exact (hd x).differentiableAt.differentiableWithinAt
    · intro x hx
      rw [interior_Ici] at hx
      rw [(hd x).deriv]
      have h1 := kernelF'_le (le_of_lt hx)
      have he := Real.exp_pos (c * x)
      calc kernelF' x * Real.exp (c * x) + kernelF x * (Real.exp (c * x) * (c * 1))
          = Real.exp (c * x) * (kernelF' x + c * kernelF x) := by ring
        _ ≤ 0 := mul_nonpos_of_nonneg_of_nonpos he.le (by rw [hc]; linarith)
  have h := hG (mem_Ici.mpr hy) (mem_Ici.mpr (le_trans hy hys)) hys
  simp only at h
  have h1 : kernelF s = kernelF s * Real.exp (c * s) * Real.exp (-(c * s)) := by
    rw [mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
  have h2 : kernelF y * Real.exp (-c * (s - y)) = kernelF y * Real.exp (c * y) * Real.exp (-(c * s)) := by
    rw [mul_assoc, ← Real.exp_add]; congr 2; ring
  rw [h1, h2]
  exact mul_le_mul_of_nonneg_right h (Real.exp_pos _).le

/-! ### The tail -/

theorem norm_wD (l x : ℝ) : ‖wD l x‖ = kernelF x := by
  have h : ‖wD l x‖ = 4 * |Phi (2 * x)| := by
    unfold wD eig
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_exp]
    simp
  rw [h, abs_of_pos (RH.Hammer.JensenClosed.RH.Jensen.Phi_pos _)]
  rfl

theorem integrable_kernelF : Integrable kernelF :=
  (integrable_wD 0).norm.congr (Eventually.of_forall fun x => norm_wD 0 x)

theorem kernelF_abs (x : ℝ) : kernelF |x| = kernelF x := by
  rcases abs_cases x with ⟨h, _⟩ | ⟨h, _⟩
  · rw [h]
  · rw [h, kernelF_neg]

/-- `∫_y^∞ F`. -/
def tailF (y : ℝ) : ℝ := ∫ s in Ioi y, kernelF s

/-- **`∫_y^∞ F ≤ F(y)/(2κ)`** for `y ≥ ½`. -/
theorem tailF_le {y : ℝ} (hy : 1 / 2 ≤ y) : tailF y ≤ kernelF y / (2 * kappa) := by
  have hc : 0 < 2 * kappa := by linarith [kappa_pos]
  have hint : IntegrableOn (fun s => kernelF y * Real.exp (2 * kappa * y) * Real.exp (-(2 * kappa) * s)) (Ioi y) :=
    (exp_neg_integrableOn_Ioi y hc).const_mul _
  have he : Real.exp (2 * kappa * y) * Real.exp (-(2 * kappa) * y) = 1 := by
    rw [← Real.exp_add, show 2 * kappa * y + -(2 * kappa) * y = 0 by ring, Real.exp_zero]
  unfold tailF
  calc ∫ s in Ioi y, kernelF s
      ≤ ∫ s in Ioi y, kernelF y * Real.exp (2 * kappa * y) * Real.exp (-(2 * kappa) * s) := by
        refine setIntegral_mono_on integrable_kernelF.integrableOn hint measurableSet_Ioi fun s hs => ?_
        calc kernelF s ≤ kernelF y * Real.exp (-(2 * kappa) * (s - y)) := kernelF_decay hy (le_of_lt hs)
          _ = _ := by rw [mul_assoc, ← Real.exp_add]; congr 2; ring
    _ = kernelF y * (Real.exp (2 * kappa * y) * Real.exp (-(2 * kappa) * y)) / (2 * kappa) := by
        rw [integral_const_mul, integral_exp_mul_Ioi (by linarith) y]
        field_simp
    _ = kernelF y / (2 * kappa) := by rw [he, mul_one]

theorem tailF_le_total (y : ℝ) : tailF y ≤ ∫ s, kernelF s :=
  setIntegral_le_integral integrable_kernelF (Eventually.of_forall fun s => (kernelF_pos s).le)

theorem tailF_nonneg (y : ℝ) : 0 ≤ tailF y :=
  setIntegral_nonneg measurableSet_Ioi fun s _ => (kernelF_pos s).le

/-- **At a zero, `‖W(x)‖ ≤ ∫_{|x|}^∞ F`.** -/
theorem norm_WD_le_tail {l : ℝ} (hl : xiLine l = 0) (x : ℝ) : ‖WD l x‖ ≤ tailF |x| := by
  rcases le_total x 0 with hx | hx
  · unfold WD
    calc ‖∫ s in Iic x, wD l s‖ ≤ ∫ s in Iic x, ‖wD l s‖ := norm_integral_le_integral_norm _
      _ = ∫ s in Iic x, kernelF (-s) := by
          refine setIntegral_congr_fun measurableSet_Iic fun s _ => ?_
          rw [norm_wD, kernelF_neg]
      _ = tailF |x| := by rw [integral_comp_neg_Iic, abs_of_nonpos hx]; rfl
  · rw [WD_eq_neg_Ioi hl, norm_neg, abs_of_nonneg hx]
    calc ‖∫ s in Ioi x, wD l s‖ ≤ ∫ s in Ioi x, ‖wD l s‖ := norm_integral_le_integral_norm _
      _ = tailF x := by
          unfold tailF
          exact setIntegral_congr_fun measurableSet_Ioi fun s _ => norm_wD l s

/-! ### `v ∈ L²` -/

theorem kernelF_antitone : AntitoneOn kernelF (Ici 0) := by
  apply antitoneOn_of_deriv_nonpos (convex_Ici _) continuous_kernelF.continuousOn
  · intro x _; exact (hasDerivAt_kernelF x).differentiableAt.differentiableWithinAt
  · intro x hx
    rw [interior_Ici] at hx
    rw [(hasDerivAt_kernelF x).deriv]
    unfold kernelF'
    have := Phi'_neg (u := 2 * x) (by have : (0 : ℝ) < x := hx; linarith)
    linarith

theorem kernelF_ge {x : ℝ} (hx : |x| ≤ 1 / 2) : kernelF (1 / 2) ≤ kernelF x := by
  rw [← kernelF_abs x]
  exact kernelF_antitone (mem_Ici.mpr (abs_nonneg x)) (mem_Ici.mpr (by norm_num)) hx

theorem norm_hD_sq (l x : ℝ) : ‖hD l x‖ ^ 2 = kernelF x := by
  unfold hD
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.sqrt_pos.mpr (kernelF_pos x)),
    norm_cexp_real, mul_one, Real.sq_sqrt (kernelF_pos x).le]

theorem norm_vD_sq (l x : ℝ) : ‖vD l x‖ ^ 2 = ‖WD l x‖ ^ 2 / kernelF x := by
  unfold vD
  rw [norm_div, norm_mul, Complex.norm_I, one_mul, div_pow, norm_hD_sq]

/-- **`|v|²` is integrable at every real zero.** -/
theorem integrable_norm_vD_sq {l : ℝ} (hl : xiLine l = 0) : Integrable (fun x => ‖vD l x‖ ^ 2) := by
  set c := 2 * kappa with hc
  have hc0 : 0 < c := by rw [hc]; linarith [kappa_pos]
  set A := ∫ s, kernelF s with hA
  have hF2 := kernelF_pos (1 / 2)
  set M := A ^ 2 / kernelF (1 / 2) with hM
  have hb : Integrable (fun x => (Icc (-(1 / 2 : ℝ)) (1 / 2)).indicator (fun _ => M) x + kernelF x / c ^ 2) :=
    ((continuous_const.integrableOn_Icc).integrable_indicator measurableSet_Icc).add (integrable_kernelF.div_const _)
  have hmeas : AEStronglyMeasurable (fun x => ‖vD l x‖ ^ 2) volume :=
    ((differentiable_vD l).continuous.norm.pow 2).aestronglyMeasurable
  refine Integrable.mono' hb hmeas (Eventually.of_forall fun x => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), norm_vD_sq]
  have hFx := kernelF_pos x
  have hW0 := norm_nonneg (WD l x)
  have hfrac : 0 ≤ kernelF x / c ^ 2 := by positivity
  by_cases hx : |x| ≤ 1 / 2
  · have hmem : x ∈ Icc (-(1 / 2 : ℝ)) (1 / 2) := abs_le.mp hx
    rw [indicator_of_mem hmem]
    have hWA : ‖WD l x‖ ≤ A := (norm_WD_le_tail hl x).trans (tailF_le_total _)
    have hA0 : 0 ≤ A := le_trans hW0 hWA
    calc ‖WD l x‖ ^ 2 / kernelF x ≤ A ^ 2 / kernelF x :=
          div_le_div_of_nonneg_right (pow_le_pow_left₀ hW0 hWA 2) hFx.le
      _ ≤ A ^ 2 / kernelF (1 / 2) := div_le_div_of_nonneg_left (sq_nonneg A) hF2 (kernelF_ge hx)
      _ ≤ M + kernelF x / c ^ 2 := by rw [hM]; linarith
  · have hmem : x ∉ Icc (-(1 / 2 : ℝ)) (1 / 2) := fun h => hx (abs_le.mpr h)
    rw [indicator_of_notMem hmem, zero_add]
    have hx' : 1 / 2 ≤ |x| := le_of_lt (not_le.mp hx)
    have hWF : ‖WD l x‖ ≤ kernelF x / c := by
      have := (norm_WD_le_tail hl x).trans (tailF_le hx')
      rwa [kernelF_abs] at this
    calc ‖WD l x‖ ^ 2 / kernelF x ≤ (kernelF x / c) ^ 2 / kernelF x :=
          div_le_div_of_nonneg_right (pow_le_pow_left₀ hW0 hWF 2) hFx.le
      _ = kernelF x / c ^ 2 := by field_simp

/-- **`v ∈ L²(ℝ)` at every real zero.** -/
theorem memLp_vD {l : ℝ} (hl : xiLine l = 0) : MemLp (vD l) 2 :=
  (memLp_two_iff_integrable_sq_norm (differentiable_vD l).continuous.aestronglyMeasurable).mpr
    (integrable_norm_vD_sq hl)

theorem memLp_hD (l : ℝ) : MemLp (hD l) 2 :=
  (memLp_two_iff_integrable_sq_norm (differentiable_hD l).continuous.aestronglyMeasurable).mpr
    (integrable_kernelF.congr (Eventually.of_forall fun x => (norm_hD_sq l x).symm))

/-- **Laugesen's eigenfunction `Y = (u, v)` is in `L²(ℝ; ℂ²)` at every real zero.** -/
theorem eigenfunction_memL2 {l : ℝ} (hl : xiLine l = 0) : MemLp (hD l) 2 ∧ MemLp (vD l) 2 :=
  ⟨memLp_hD l, memLp_vD hl⟩

/-! ### Square integrability selects the zeros -/

theorem WD_eq_sub_Ioi (l x : ℝ) : WD l x = xiLine l - ∫ s in Ioi x, wD l s := by
  have hint := integrable_wD l
  have h := intervalIntegral.integral_Iic_add_Ioi (b := x) hint.integrableOn hint.integrableOn
  rw [integral_wD] at h
  unfold WD
  linear_combination h

theorem tendsto_kernelF_atTop : Tendsto kernelF atTop (𝓝 0) := by
  obtain ⟨C, hC0, hC⟩ := Phi_le_exp
  have hb : Tendsto (fun x : ℝ => 4 * C * Real.exp (-|x|)) atTop (𝓝 0) := by
    simpa using tendsto_exp_neg_abs_atTop.const_mul (4 * C)
  refine squeeze_zero (fun x => (kernelF_pos x).le) (fun x => ?_) hb
  have := norm_wD_le hC0 hC 0 x
  rwa [norm_wD] at this

theorem tendsto_WD_atTop (l : ℝ) : Tendsto (WD l) atTop (𝓝 (xiLine l)) := by
  have htail : Tendsto (fun x => ∫ s in Ioi x, wD l s) atTop (𝓝 0) := by
    have hb : Tendsto (fun x => kernelF x / (2 * kappa)) atTop (𝓝 0) := by
      simpa using tendsto_kernelF_atTop.div_const (2 * kappa)
    refine squeeze_zero_norm' ?_ hb
    filter_upwards [eventually_ge_atTop (1 / 2 : ℝ)] with x hx
    calc ‖∫ s in Ioi x, wD l s‖ ≤ ∫ s in Ioi x, ‖wD l s‖ := norm_integral_le_integral_norm _
      _ = tailF x := setIntegral_congr_fun measurableSet_Ioi fun s _ => norm_wD l s
      _ ≤ kernelF x / (2 * kappa) := tailF_le hx
  have e : WD l = fun x => xiLine l - ∫ s in Ioi x, wD l s := funext (WD_eq_sub_Ioi l)
  rw [e]
  simpa using htail.const_sub (xiLine l)

/-- **For real `λ`, the solution `v_λ` of Laugesen's equation is in `L²` exactly when `Ξ(λ) = 0`.** -/
theorem memLp_vD_iff (l : ℝ) : MemLp (vD l) 2 ↔ xiLine l = 0 := by
  refine ⟨fun hv => ?_, memLp_vD⟩
  by_contra hne
  have hint := (memLp_two_iff_integrable_sq_norm hv.aestronglyMeasurable).mp hv
  -- off a zero, `|v|² = |W|²/F → ∞`
  have hW : Tendsto (fun x => ‖WD l x‖ ^ 2) atTop (𝓝 (‖xiLine l‖ ^ 2)) :=
    ((tendsto_WD_atTop l).norm).pow 2
  have hpos : 0 < ‖xiLine l‖ ^ 2 := by positivity
  have hev1 : ∀ᶠ x in atTop, ‖xiLine l‖ ^ 2 / 2 ≤ ‖WD l x‖ ^ 2 :=
    hW.eventually (le_mem_nhds (by linarith))
  have hev2 : ∀ᶠ x in atTop, kernelF x ≤ ‖xiLine l‖ ^ 2 / 2 :=
    tendsto_kernelF_atTop.eventually (ge_mem_nhds (by linarith))
  have hev : ∀ᶠ x in atTop, 1 ≤ ‖vD l x‖ ^ 2 := by
    filter_upwards [hev1, hev2] with x h1 h2
    rw [norm_vD_sq, le_div_iff₀ (kernelF_pos x), one_mul]
    linarith
  obtain ⟨R, hR⟩ := eventually_atTop.mp hev
  have hfin := hint.measure_norm_ge_lt_top (ε := 1) one_pos
  have hsub : Ici R ⊆ {x | 1 ≤ ‖‖vD l x‖ ^ 2‖} := fun x hx => by
    show 1 ≤ ‖‖vD l x‖ ^ 2‖
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    exact hR x hx
  have := (measure_mono hsub).trans_lt hfin
  rw [Real.volume_Ici] at this
  exact (lt_irrefl _ this).elim

end

end RH.ZetaDirac
