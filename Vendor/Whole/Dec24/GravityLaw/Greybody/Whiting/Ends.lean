import Vendor.Whole.Dec24.GravityLaw.Greybody.Whiting.Transform
import Vendor.Whole.Dec24.GravityLaw.Greybody.Phase
import Vendor.Whole.Dec24.GravityLaw.Bogoliubov.Gamma

/-!
# The two ends of the transformed solution, and the conclusion

Hypotheses throughout: `0 ≤ a < M`, `ω > 0`, and `ContourMode M a om m lam L Rc Pc`, what `Whiting/Contour.lean` asks of a mode on the
contour `r₊ + i t`. `ũ = ut M a om (Gw 0)` is the transformed solution of `Whiting/Transform.lean`, in the tortoise coordinate `y`;
`d = r₊ − r₋`, `x = rOf M a y`.

* `Ends.watson`: Watson's lemma at leading order, for any `s` with `Re s > 0` and any `ψ` continuous on `(0, ∞)`, of at most polynomial
  growth, with a limit `ℓ` at `0⁺`: `μ^s ∫_0^∞ e^{−μt} t^{s−1} ψ(t) dt → Γ(s) ℓ` as `μ → +∞`. It does not use the hole.
* `transform_asymp_horizon`: at `y → −∞`, `ũ ~ Ã e^{−i(dω/r₊)y}`, together with the derivative: one ingoing plane wave.
* `transform_asymp_infinity`: at `y → +∞`, `ũ ~ c L e^{iθ(y)}` with `c ≠ 0`, together with the derivative: one outgoing wave.
  The statement is that some phase `θ` and some `c ≠ 0` exist; in the proof the phase is `Ends.farPhase`,
  `θ = ωx − 2Mω log(x − r₊) + 2(K₊/d) log((2ω/d)(x − M))`.
* `contourMode_eq_zero`: `L = 0`.

The method. At the horizon the transform is continuous, and the factor `(x − r₊)^{−2iMω}` of `pref` is `e^{−i(dω/r₊)y}` times a function
continuous at `r₊`. At the far end the integrand of the transform is, on the contour, a factor that does not depend on `t` times
`e^{−μt} t^{2ξ} ψ_j(t)` with `μ = (2ω/d)(x − M)` and `ψ_j(0⁺)` a nonzero multiple of `L`; Watson's lemma with `s = 2ξ + 1`, `Re s = 1`,
gives the size `1/μ`, which the factor `√(x² + a²)` of `pref` cancels, and `Γ(2ξ + 1) ≠ 0`. The transformed equation has a real
coefficient, so the flux is the same at both ends: `−ω |c L|² = (dω/r₊) |Ã|²`. Both frequencies are positive, so `L = 0`.

On the proof path: `ModeStability.lean` builds a `ContourMode` from a mode on the line (`HorizonEnd.lean`, `InfinityEnd.lean`) and
applies `contourMode_eq_zero`.
-/

set_option autoImplicit false

noncomputable section

namespace RH.GravityLaw.Greybody.Whiting

open Filter Topology Set Complex MeasureTheory RH.GravityLaw.Greybody RH.GravityLaw.Bogoliubov
open RH.GravityLaw.Horizon (Del Del_eq rm_lt_rp rp_pos')
open RH.KerrComplexTime (rp rm kp km rp_add_rm rp_sq_add)

variable {M a : ℝ}

namespace Ends

/-! ## Watson's lemma -/

/-- **Watson's lemma, leading order.** For `Re s > 0` and `ψ` continuous on `(0, ∞)` with `‖ψ t‖ ≤ C (1 + t)^k` there and `ψ → ℓ` at
`0⁺`: `μ^s ∫_0^∞ e^{−μt} t^{s−1} ψ(t) dt → Γ(s) ℓ` as `μ → +∞`. -/
theorem watson {s : ℂ} (hs : 0 < s.re) {ψ : ℝ → ℂ} (hψ : ContinuousOn ψ (Ioi 0)) {C : ℝ} {k : ℕ}
    (hb : ∀ t, 0 < t → ‖ψ t‖ ≤ C * (1 + t) ^ k) {l : ℂ} (hl : Tendsto ψ (𝓝[>] 0) (𝓝 l)) :
    Tendsto (fun μ : ℝ => (μ : ℂ) ^ s * ∫ t in Ioi (0 : ℝ), cexp (-(μ * t)) * (t : ℂ) ^ (s - 1) * ψ t) atTop
      (𝓝 (Gamma s * l)) := by
  have hC : 0 ≤ C := by
    have h1 := (norm_nonneg _).trans (hb 1 one_pos)
    exact nonneg_of_mul_nonneg_left h1 (by positivity)
  obtain ⟨K, hK, hp⟩ := Transform.pow_le_exp (one_half_pos (α := ℝ)) k
  -- the scaled integral
  have key : Tendsto (fun μ : ℝ => ∫ τ in Ioi (0 : ℝ), cexp (-τ) * (τ : ℂ) ^ (s - 1) * ψ (μ⁻¹ * τ)) atTop
      (𝓝 (∫ τ in Ioi (0 : ℝ), cexp (-τ) * (τ : ℂ) ^ (s - 1) * l)) := by
    refine tendsto_integral_filter_of_dominated_convergence
      (fun τ => C * K * (τ ^ (s.re - 1) * Real.exp (-(1 / 2 * τ)))) ?_ ?_
      ((integrableOn_rpow_exp (by linarith) (by norm_num)).const_mul _) ?_
    · filter_upwards [eventually_gt_atTop 0] with μ hμ
      refine ContinuousOn.aestronglyMeasurable (fun τ hτ => ?_) measurableSet_Ioi
      have hτ' : (0 : ℝ) < τ := hτ
      have h1 : ContinuousAt (fun τ : ℝ => (τ : ℂ) ^ (s - 1)) τ :=
        continuousAt_ofReal_cpow_const _ _ (Or.inr hτ'.ne')
      have h2 : ContinuousAt (fun τ : ℝ => ψ (μ⁻¹ * τ)) τ :=
        ContinuousAt.comp (f := fun τ : ℝ => μ⁻¹ * τ) (g := ψ)
          (hψ.continuousAt (Ioi_mem_nhds (by positivity))) (by fun_prop)
      have h0 : ContinuousAt (fun τ : ℝ => cexp (-τ)) τ := by fun_prop
      exact ((h0.mul h1).mul h2).continuousWithinAt
    · filter_upwards [eventually_ge_atTop 1] with μ hμ
      filter_upwards [self_mem_ae_restrict measurableSet_Ioi] with τ hτ
      have hτ' : (0 : ℝ) < τ := hτ
      have hμ0 : 0 < μ := one_pos.trans_le hμ
      have h1 : ‖cexp (-(τ : ℂ))‖ = Real.exp (-τ) := by rw [Complex.norm_exp]; simp
      have h2 : ‖(τ : ℂ) ^ (s - 1)‖ = τ ^ (s.re - 1) := by rw [norm_cpow_eq_rpow_re_of_pos hτ']; simp
      have h3 : μ⁻¹ * τ ≤ τ := mul_le_of_le_one_left hτ'.le (inv_le_one_of_one_le₀ hμ)
      have h4 : ‖ψ (μ⁻¹ * τ)‖ ≤ C * (K * Real.exp (1 / 2 * τ)) :=
        (hb _ (by positivity)).trans (mul_le_mul_of_nonneg_left
          ((pow_le_pow_left₀ (by positivity) (by linarith) k).trans (hp τ hτ'.le)) hC)
      have he : Real.exp (-τ) * Real.exp (1 / 2 * τ) = Real.exp (-(1 / 2 * τ)) := by
        rw [← Real.exp_add]; congr 1; ring
      rw [norm_mul, norm_mul, h1, h2]
      calc _ ≤ Real.exp (-τ) * τ ^ (s.re - 1) * (C * (K * Real.exp (1 / 2 * τ))) := by gcongr
        _ = C * K * (τ ^ (s.re - 1) * (Real.exp (-τ) * Real.exp (1 / 2 * τ))) := by ring
        _ = _ := by rw [he]
    · filter_upwards [self_mem_ae_restrict measurableSet_Ioi] with τ hτ
      have hτ' : (0 : ℝ) < τ := hτ
      refine Tendsto.const_mul _ (hl.comp (tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩))
      · simpa using (tendsto_inv_atTop_zero (𝕜 := ℝ)).mul_const τ
      · filter_upwards [eventually_gt_atTop 0] with μ hμ
        exact mul_pos (inv_pos.2 hμ) hτ'
  have e : ∫ τ in Ioi (0 : ℝ), cexp (-τ) * (τ : ℂ) ^ (s - 1) * l = Gamma s * l := by
    rw [integral_mul_const, Complex.Gamma_eq_integral hs, Complex.GammaIntegral]
    simp
  rw [e] at key
  refine key.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with μ hμ
  have hμ' : (μ : ℂ) ≠ 0 := by exact_mod_cast hμ.ne'
  have h1 := integral_comp_mul_left_Ioi' (fun τ : ℝ => cexp (-τ) * (τ : ℂ) ^ (s - 1) * ψ (μ⁻¹ * τ)) 0 hμ
  rw [mul_zero] at h1
  rw [← h1, Complex.real_smul, ← integral_const_mul, ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
  have ht' : (0 : ℝ) < t := ht
  have h2 : ((μ * t : ℝ) : ℂ) ^ (s - 1) = (μ : ℂ) ^ (s - 1) * (t : ℂ) ^ (s - 1) := by
    rw [ofReal_mul]; exact mul_cpow_ofReal_nonneg hμ.le ht'.le _
  have h3 : (μ : ℂ) ^ s = μ * (μ : ℂ) ^ (s - 1) := by
    rw [cpow_sub _ _ hμ', cpow_one]; field_simp
  have h4 : μ⁻¹ * (μ * t) = t := by field_simp
  simp only [h2, h3, h4]
  push_cast
  ring

/-! ## Limits in the radius -/

/-- A factor of modulus one does not disturb a limit `0`. -/
theorem ph_mul_tendsto {l : Filter ℝ} {f : ℝ → ℂ} (θ : ℝ → ℝ) (hf : Tendsto f l (𝓝 0)) :
    Tendsto (fun y => ph (θ y) * f y) l (𝓝 0) :=
  isBoundedUnder_le_mul_tendsto_zero (isBoundedUnder_of ⟨1, fun x => by simp [norm_ph]⟩) hf

theorem pW_tendsto_atTop (M a : ℝ) : Tendsto (pW M a) atTop (𝓝 1) := by
  have hc : ContinuousAt (fun t : ℝ => (1 - 2 * M * t + a ^ 2 * t ^ 2) / (1 + a ^ 2 * t ^ 2)) 0 := by
    have : (1 + a ^ 2 * (0 : ℝ) ^ 2) ≠ 0 := by simp
    fun_prop (disch := assumption)
  have t0 := hc.tendsto.comp (tendsto_inv_atTop_zero (𝕜 := ℝ))
  simp only [mul_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, sub_zero, add_zero, div_one] at t0
  refine t0.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with x hx
  have h1 : x ^ 2 + a ^ 2 ≠ 0 := by positivity
  have h2 : 1 + a ^ 2 * x⁻¹ ^ 2 ≠ 0 := by positivity
  simp only [Function.comp_apply, pW, Del]
  field_simp

theorem Lp_tendsto_atTop (M a om : ℝ) : Tendsto (Lp M a om) atTop (𝓝 (-(I * om))) := by
  have h1 : Tendsto (fun x : ℝ => x / (x ^ 2 + a ^ 2)) atTop (𝓝 0) := by
    have hc : ContinuousAt (fun t : ℝ => t / (1 + a ^ 2 * t ^ 2)) 0 := by
      have : (1 + a ^ 2 * (0 : ℝ) ^ 2) ≠ 0 := by simp
      fun_prop (disch := assumption)
    have t0 := hc.tendsto.comp (tendsto_inv_atTop_zero (𝕜 := ℝ))
    rw [zero_div] at t0
    refine t0.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with x hx
    have h1 : x ^ 2 + a ^ 2 ≠ 0 := by positivity
    have h2 : 1 + a ^ 2 * x⁻¹ ^ 2 ≠ 0 := by positivity
    simp only [Function.comp_apply]
    field_simp
  have h2 : Tendsto (fun x : ℝ => 2 * M * om / (x - rp M a) + om) atTop (𝓝 om) := by
    have := ((tendsto_atTop_add_const_right atTop (-(rp M a)) tendsto_id).const_div_atTop (2 * M * om)).add_const om
    simpa [sub_eq_add_neg] using this
  have h3 := ((continuous_ofReal.tendsto _).comp h1).sub (((continuous_ofReal.tendsto _).comp h2).const_mul I)
  have h4 : Tendsto (Lp M a om) atTop (𝓝 (((0 : ℝ) : ℂ) - I * om)) := h3
  simpa using h4

/-- The rate `μ = (2ω/d)(x − M)` of the Laplace integral. -/
def rate (M a om x : ℝ) : ℝ := 2 * om / gap M a * (x - M)

theorem M_lt_rp (ha : 0 ≤ a) (h : a < M) : M < rp M a := by
  have h1 := rm_lt_rp ha h
  have h2 := rp_add_rm (M := M) (a := a)
  linarith

theorem rate_pos (ha : 0 ≤ a) (h : a < M) {om : ℝ} (hom : 0 < om) {x : ℝ} (hx : rp M a < x) : 0 < rate M a om x := by
  have h1 := gap_pos ha h
  have h2 : 0 < x - M := by linarith [M_lt_rp ha h]
  unfold rate; positivity

theorem rate_tendsto (ha : 0 ≤ a) (h : a < M) {om : ℝ} (hom : 0 < om) : Tendsto (rate M a om) atTop atTop := by
  have h1 := gap_pos ha h
  exact (tendsto_atTop_add_const_right atTop (-M) tendsto_id).const_mul_atTop (by positivity : 0 < 2 * om / gap M a)

theorem sqrt_div_rate (ha : 0 ≤ a) (h : a < M) {om : ℝ} (hom : 0 < om) :
    Tendsto (fun x => √(x ^ 2 + a ^ 2) / rate M a om x) atTop (𝓝 (gap M a / (2 * om))) := by
  have hg := gap_pos ha h
  have hc : ContinuousAt (fun t : ℝ => √(1 + a ^ 2 * t ^ 2) / (2 * om / gap M a * (1 - M * t))) 0 := by
    have : 2 * om / gap M a * (1 - M * 0) ≠ 0 := by simp [hom.ne', hg.ne']
    fun_prop (disch := assumption)
  have t0 := hc.tendsto.comp (tendsto_inv_atTop_zero (𝕜 := ℝ))
  have e0 : √(1 + a ^ 2 * (0 : ℝ) ^ 2) / (2 * om / gap M a * (1 - M * 0)) = gap M a / (2 * om) := by simp
  rw [e0] at t0
  refine t0.congr' ?_
  filter_upwards [eventually_gt_atTop (rp M a)] with x hx
  have hx0 : 0 < x := (rp_pos' ha h).trans hx
  have h2 : x - M ≠ 0 := by linarith [M_lt_rp ha h]
  have e1 : √(x ^ 2 + a ^ 2) = x * √(1 + a ^ 2 * x⁻¹ ^ 2) := by
    rw [show x ^ 2 + a ^ 2 = x ^ 2 * (1 + a ^ 2 * x⁻¹ ^ 2) by field_simp, Real.sqrt_mul (by positivity), Real.sqrt_sq hx0.le]
  have e2 : 1 - M * x⁻¹ = (x - M) / x := by field_simp
  simp only [Function.comp_apply, rate]
  rw [e1, e2]
  field_simp

/-! ## The integrand at the far end -/

variable {om m lam : ℝ} {L : ℂ} {Rc Pc : ℝ → ℂ}

/-- The exponent `s = 2ξ + 1`. -/
def sW (M a om m : ℝ) : ℂ := 2 * xiW M a om m + 1

theorem sW_re (M a om m : ℝ) : (sW M a om m).re = 1 := by
  have e3 : xiW M a om m = ((-(Kp M a om m / gap M a) : ℝ) : ℂ) * I := by unfold xiW; push_cast; ring
  unfold sW; rw [e3]; simp

/-- The slowly varying factor `(d + it)^η ((2iω/d)(d + it))^j Rc/(it)^ξ`. -/
def psi (M a om m : ℝ) (Rc : ℝ → ℂ) (j : ℕ) (t : ℝ) : ℂ :=
  cexp (etaW M a om m * Complex.log (gap M a + I * t)) * ((2 * I * om / gap M a) * (gap M a + I * t)) ^ j *
    (Rc t / Eh M a om m t)

theorem log_I_mul {t : ℝ} (ht : 0 < t) : Complex.log (I * t) = Real.log t + Real.pi / 2 * I := by
  rw [mul_comm, Complex.log_ofReal_mul ht I_ne_zero, Complex.log_I]

/-- **The integrand on the contour**: a factor free of `t`, times `e^{−μt} t^{s−1} ψ_j(t)`. -/
theorem Gint_eq (ha : 0 ≤ a) (h : a < M) (om m : ℝ) (Rc : ℝ → ℂ) (j : ℕ) (x : ℝ) {t : ℝ} (ht : 0 < t) :
    Gint M a om m Rc j x t = I * cexp (2 * I * om * (x - rm M a) - I * om * rp M a + I * Real.pi * xiW M a om m) *
      (cexp (-(rate M a om x * t)) * (t : ℂ) ^ (sW M a om m - 1) * psi M a om m Rc j t) := by
  have hg : (gap M a : ℂ) ≠ 0 := by exact_mod_cast (gap_pos ha h).ne'
  have ht0 : (t : ℂ) ≠ 0 := by exact_mod_cast ht.ne'
  have hE : Eh M a om m t ≠ 0 := Complex.exp_ne_zero _
  have hR : Rc t = Eh M a om m t * (Rc t / Eh M a om m t) := by field_simp
  have hM : (M : ℂ) = rm M a + gap M a / 2 := by
    have h1 : (2 * M : ℂ) = rp M a + rm M a := by exact_mod_cast (rp_add_rm (M := M) (a := a)).symm
    unfold gap; push_cast; linear_combination (1 / 2 : ℂ) * h1
  have ex : cexp ((2 * I * om / gap M a) * (x - rm M a) * (gap M a + I * t)) * cexp (xiW M a om m * Complex.log (I * t)) *
      cexp (-(I * om * cpt M a t)) * Eh M a om m t =
      cexp (2 * I * om * (x - rm M a) - I * om * rp M a + I * Real.pi * xiW M a om m) *
        (cexp (-(rate M a om x * t)) * (t : ℂ) ^ (sW M a om m - 1)) := by
    rw [cpow_def_of_ne_zero ht0, ← ofReal_log ht.le]
    unfold Eh
    rw [log_I_mul ht]
    simp only [← Complex.exp_add]
    congr 1
    unfold rate sW cpt
    push_cast
    rw [hM]
    field_simp
    linear_combination (2 * om * t * (2 * (x - rm M a) - gap M a) : ℂ) * I_sq
  unfold Gint
  conv_lhs => rw [hR]
  unfold kern psi
  rw [cpt_sub_rm, cpt_sub_rp]
  linear_combination (cexp (etaW M a om m * Complex.log (gap M a + I * t)) *
    ((2 * I * om / gap M a) * (gap M a + I * t)) ^ j * (Rc t / Eh M a om m t) * I) * ex

theorem psi_continuousOn (ha : 0 ≤ a) (h : a < M) (hc : ContourMode M a om m lam L Rc Pc) (j : ℕ) :
    ContinuousOn (psi M a om m Rc j) (Ioi 0) := fun t ht => by
  have m1 := cpt_sub_rm_mem (t := t) ha h ht
  have m2 := cpt_sub_rp_mem (t := t) ha h ht
  rw [cpt_sub_rm] at m1
  rw [cpt_sub_rp] at m2
  have c1 : ContinuousAt (fun t : ℝ => (gap M a + I * t : ℂ)) t := by fun_prop
  have c2 : ContinuousAt (fun t : ℝ => (I * t : ℂ)) t := by fun_prop
  have h1 := (continuousAt_const (y := etaW M a om m)).mul (c1.clog m1)
  have h2 := (continuousAt_const (y := xiW M a om m)).mul (c2.clog m2)
  have h3 := (hc.ode_R t ht).continuousAt
  exact ((h1.cexp.mul ((continuousAt_const.mul c1).pow j)).mul (h3.div h2.cexp (Complex.exp_ne_zero _))).continuousWithinAt

/-- `ψ_j(0⁺) = d^η (2iω)^j L`. -/
theorem psi_tendsto (ha : 0 ≤ a) (h : a < M) (hc : ContourMode M a om m lam L Rc Pc) (j : ℕ) :
    Tendsto (psi M a om m Rc j) (𝓝[>] 0) (𝓝 (cexp (etaW M a om m * Complex.log (gap M a)) * (2 * I * om) ^ j * L)) := by
  have hg := gap_pos ha h
  have hg' : (gap M a : ℂ) ≠ 0 := by exact_mod_cast hg.ne'
  have c1 : ContinuousAt (fun t : ℝ => (gap M a + I * t : ℂ)) 0 := by fun_prop
  have m1 : (gap M a + I * (0 : ℝ) : ℂ) ∈ slitPlane := by simpa using hg
  have h1 := ((continuousAt_const (y := etaW M a om m)).mul (c1.clog m1)).cexp.mul
    ((continuousAt_const (y := (2 * I * om / gap M a : ℂ))).mul c1 |>.pow j)
  have h2 := h1.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi 0))
  have e : (2 * I * om / gap M a : ℂ) * gap M a = 2 * I * om := by field_simp
  simp only [Pi.mul_apply, Pi.pow_apply, ofReal_zero, mul_zero, add_zero, e] at h2
  exact h2.mul hc.horizon_R

theorem psi_bound (ha : 0 ≤ a) (h : a < M) (hom : 0 < om) (hc : ContourMode M a om m lam L Rc Pc) (j : ℕ) :
    ∃ (C : ℝ) (k : ℕ), ∀ t, 0 < t → ‖psi M a om m Rc j t‖ ≤ C * (1 + t) ^ k := by
  obtain ⟨C, N, hC, hb⟩ := Transform.mode_bound hom hc
  have hg := gap_pos ha h
  set E := Real.exp (Kp M a om m / gap M a * (Real.pi / 2)) with hE
  have hE0 : 0 < E := Real.exp_pos _
  set B := Real.exp (|Km M a om m / gap M a| * Real.pi) with hB
  set A := 2 * om / gap M a * (1 + gap M a) with hA
  refine ⟨B * A ^ j * (C / E), j + N, fun t ht => ?_⟩
  have h1 : ‖cexp (etaW M a om m * Complex.log (gap M a + I * t))‖ ≤ B := by
    have e2 : etaW M a om m = ((Km M a om m / gap M a : ℝ) : ℂ) * I := by unfold etaW; push_cast; ring
    rw [e2, Complex.norm_exp, hB, Real.exp_le_exp]
    have : (((Km M a om m / gap M a : ℝ) : ℂ) * I * Complex.log (gap M a + I * t)).re =
        -(Km M a om m / gap M a * Complex.arg (gap M a + I * t)) := by
      simp only [Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.log_im]
      ring
    rw [this]
    refine (neg_le_abs _).trans ?_
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (Complex.abs_arg_le_pi _) (abs_nonneg _)
  have h2 : ‖(2 * I * om / gap M a) * (gap M a + I * t : ℂ)‖ ≤ A * (1 + t) := by
    have e : ‖(2 * I * om / gap M a : ℂ)‖ = 2 * om / gap M a := by simp [abs_of_pos hom, abs_of_pos hg]
    rw [norm_mul, e, hA, mul_assoc]
    exact mul_le_mul_of_nonneg_left (Transform.norm_gap_add_le ha h ht) (by positivity)
  have h3 : ‖Rc t / Eh M a om m t‖ ≤ C / E * (1 + t) ^ N := by
    rw [norm_div, norm_Eh M a om m ht, ← hE, div_mul_eq_mul_div]
    refine div_le_div_of_nonneg_right ?_ hE0.le
    calc ‖Rc t‖ ≤ ‖Rc t‖ + ‖Pc t‖ := le_add_of_nonneg_right (norm_nonneg _)
      _ ≤ C * (1 + t) ^ N * Real.exp (-(om * t)) := hb t ht
      _ ≤ C * (1 + t) ^ N * 1 := by
        gcongr
        exact Real.exp_le_one_iff.2 (neg_nonpos.2 (by positivity))
      _ = _ := mul_one _
  unfold psi
  rw [norm_mul, norm_mul, norm_pow]
  calc _ ≤ B * (A * (1 + t)) ^ j * (C / E * (1 + t) ^ N) := by gcongr
    _ = _ := by rw [mul_pow, pow_add]; ring

/-- The Laplace integral at the far end. -/
def lapl (M a om m : ℝ) (Rc : ℝ → ℂ) (j : ℕ) (x : ℝ) : ℂ :=
  (rate M a om x : ℂ) ^ sW M a om m *
    ∫ t in Ioi (0 : ℝ), cexp (-(rate M a om x * t)) * (t : ℂ) ^ (sW M a om m - 1) * psi M a om m Rc j t

/-- Watson's lemma for the transform. -/
theorem lapl_tendsto (ha : 0 ≤ a) (h : a < M) (hom : 0 < om) (hc : ContourMode M a om m lam L Rc Pc) (j : ℕ) :
    Tendsto (lapl M a om m Rc j) atTop
      (𝓝 (Gamma (sW M a om m) * (cexp (etaW M a om m * Complex.log (gap M a)) * (2 * I * om) ^ j * L))) := by
  obtain ⟨C, k, hb⟩ := psi_bound ha h hom hc j
  exact (watson (by rw [sW_re]; exact one_pos) (psi_continuousOn ha h hc j) hb (psi_tendsto ha h hc j)).comp
    (rate_tendsto ha h hom)

/-- The phase at the far end, `ωx − 2Mω log(x − r₊) + 2(K₊/d) log μ(x)`. -/
def farPhase (M a om m x : ℝ) : ℝ :=
  om * x - 2 * M * om * Real.log (x - rp M a) + 2 * (Kp M a om m / gap M a) * Real.log (rate M a om x)

/-- The constant `i e^{−2iωr₋ − iωr₊ + iπξ}`. -/
def farC (M a om m : ℝ) : ℂ := I * cexp (-(2 * I * om * rm M a) - I * om * rp M a + I * Real.pi * xiW M a om m)

/-- **`pref · Gw j` at the far end**: the phase, the constant, `√(x² + a²)/μ`, and the Laplace integral. -/
theorem pref_mul_Gw (ha : 0 ≤ a) (h : a < M) (hom : 0 < om) (m : ℝ) (Rc : ℝ → ℂ) (j : ℕ) {x : ℝ} (hx : rp M a < x) :
    pref M a om x * Gw M a om m Rc j x = ph (farPhase M a om m x) *
      (((√(x ^ 2 + a ^ 2) / rate M a om x : ℝ) : ℂ) * farC M a om m * lapl M a om m Rc j x) := by
  have hr := rate_pos ha h hom hx
  have hr' : (rate M a om x : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  have e1 : Gw M a om m Rc j x = I * cexp (2 * I * om * (x - rm M a) - I * om * rp M a + I * Real.pi * xiW M a om m) *
      ∫ t in Ioi (0 : ℝ), cexp (-(rate M a om x * t)) * (t : ℂ) ^ (sW M a om m - 1) * psi M a om m Rc j t := by
    rw [Gw, ← integral_const_mul]
    exact setIntegral_congr_fun measurableSet_Ioi fun t ht => Gint_eq ha h om m Rc j x ht
  have e2 : (rate M a om x : ℂ) ^ sW M a om m =
      rate M a om x * cexp (2 * xiW M a om m * Real.log (rate M a om x)) := by
    rw [sW, cpow_add _ _ hr', cpow_one, cpow_def_of_ne_zero hr', ← ofReal_log hr.le]
    ring_nf
  have e3 : cexp (-(2 * I * M * om) * Real.log (x - rp M a)) * cexp (-(I * om * x)) *
      cexp (2 * I * om * (x - rm M a) - I * om * rp M a + I * Real.pi * xiW M a om m) =
      ph (farPhase M a om m x) * cexp (-(2 * I * om * rm M a) - I * om * rp M a + I * Real.pi * xiW M a om m) *
        cexp (2 * xiW M a om m * Real.log (rate M a om x)) := by
    unfold ph farPhase
    simp only [← Complex.exp_add]
    congr 1
    unfold xiW
    push_cast
    ring
  rw [e1, lapl, e2, pref, farC]
  generalize (∫ t in Ioi (0 : ℝ), cexp (-(rate M a om x * t)) * (t : ℂ) ^ (sW M a om m - 1) * psi M a om m Rc j t) = J
  have e4 : ((√(x ^ 2 + a ^ 2) / rate M a om x : ℝ) : ℂ) * rate M a om x = ((√(x ^ 2 + a ^ 2) : ℝ) : ℂ) := by
    rw [ofReal_div]; exact div_mul_cancel₀ _ hr'
  linear_combination (((√(x ^ 2 + a ^ 2) : ℝ) : ℂ) * I * J) * e3 - (I * J * ph (farPhase M a om m x) *
    cexp (-(2 * I * om * rm M a) - I * om * rp M a + I * Real.pi * xiW M a om m) *
    cexp (2 * xiW M a om m * Real.log (rate M a om x))) * e4

/-! ## The horizon end -/

/-- `pref` without its oscillation at the horizon. -/
def horC (M a om x : ℝ) : ℂ :=
  ((√(x ^ 2 + a ^ 2) : ℝ) : ℂ) *
    ph (gap M a * om / rp M a * (x - 1 / (2 * km M a) * Real.log (x - rm M a)) - om * x)

/-- `pref = e^{−i(dω/r₊) r*} · horC`: this is `(dω/r₊)/(2κ₊) = 2Mω`. -/
theorem pref_horizon (ha : 0 ≤ a) (h : a < M) (om x : ℝ) :
    pref M a om x = ph (-(gap M a * om / rp M a * tort M a x)) * horC M a om x := by
  have hg := (gap_pos ha h).ne'
  have hp := (rp_pos' ha h).ne'
  have hc : gap M a * om / rp M a * (1 / (2 * kp M a)) = 2 * M * om := by
    have : kp M a = gap M a / (2 * (2 * M * rp M a)) := by rw [kp, rp_sq_add h.le ha, gap]
    have hM : M ≠ 0 := (ha.trans_lt h).ne'
    rw [this]; field_simp
  have e : -(gap M a * om / rp M a * tort M a x) + (gap M a * om / rp M a * (x - 1 / (2 * km M a) * Real.log (x - rm M a)) - om * x) =
      -(2 * M * om * Real.log (x - rp M a)) - om * x := by
    unfold tort; rw [← hc]; ring
  rw [horC, mul_left_comm, ← ph_add, e, pref, mul_assoc, ← Complex.exp_add, ph]
  congr 2
  push_cast; ring

theorem horC_continuousAt (ha : 0 ≤ a) (h : a < M) (om : ℝ) : ContinuousAt (horC M a om) (rp M a) := by
  have h1 : rp M a - rm M a ≠ 0 := (gap_pos ha h).ne'
  have h2 : ContinuousAt (fun x : ℝ => gap M a * om / rp M a * (x - 1 / (2 * km M a) * Real.log (x - rm M a)) - om * x)
      (rp M a) := by fun_prop (disch := assumption)
  have h3 : ContinuousAt (fun x : ℝ => ((√(x ^ 2 + a ^ 2) : ℝ) : ℂ)) (rp M a) := by fun_prop
  exact h3.mul (ContinuousAt.comp (g := ph) ph_continuous.continuousAt h2)

theorem pW_tendsto_horizon (ha : 0 ≤ a) (h : a < M) : Tendsto (pW M a) (𝓝[>] rp M a) (𝓝 0) := by
  have h1 : rp M a ^ 2 + a ^ 2 ≠ 0 := by have := rp_pos' ha h; positivity
  have hc : ContinuousAt (pW M a) (rp M a) := by
    unfold pW Del; fun_prop (disch := assumption)
  have := hc.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi (rp M a)))
  rwa [show pW M a (rp M a) = 0 by rw [pW, Del_eq ha h.le]; simp] at this

/-- `pW · Lp → −i dω/r₊` at the horizon. -/
theorem pW_mul_Lp_tendsto (ha : 0 ≤ a) (h : a < M) (om : ℝ) :
    Tendsto (fun x => (pW M a x : ℂ) * Lp M a om x) (𝓝[>] rp M a) (𝓝 (-(I * (gap M a * om / rp M a : ℝ)))) := by
  have hp := rp_pos' ha h
  have h1 : rp M a ^ 2 + a ^ 2 ≠ 0 := by positivity
  have c1 : ContinuousAt (fun x : ℝ => x / (x ^ 2 + a ^ 2)) (rp M a) := by fun_prop (disch := assumption)
  have c2 : ContinuousAt (fun x : ℝ => om * (x ^ 2 - rm M a ^ 2) / (x ^ 2 + a ^ 2)) (rp M a) := by
    fun_prop (disch := assumption)
  have t1 := (pW_tendsto_horizon ha h).mul (c1.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi (rp M a))))
  have t2 := c2.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi (rp M a)))
  rw [zero_mul] at t1
  have e : om * (rp M a ^ 2 - rm M a ^ 2) / (rp M a ^ 2 + a ^ 2) = gap M a * om / rp M a := by
    have hM : M ≠ 0 := (ha.trans_lt h).ne'
    have h2 := rp_add_rm (M := M) (a := a)
    rw [rp_sq_add h.le ha, show rp M a ^ 2 - rm M a ^ 2 = 2 * M * gap M a by rw [← h2, gap]; ring]
    field_simp
  rw [e] at t2
  have t3 := ((continuous_ofReal.tendsto _).comp t1).sub (((continuous_ofReal.tendsto _).comp t2).const_mul I)
  rw [ofReal_zero, zero_sub] at t3
  refine t3.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with x hx
  simp only [Function.comp_apply]
  rw [← pW_mul_g ha h om hx, Lp]
  push_cast
  ring

end Ends

open Ends

/-! ## The two ends -/

/-- **The horizon end of the transformed solution**, for `0 ≤ a < M`, `ω > 0` and a mode on the contour: with its derivative it is a single
ingoing plane wave of frequency `dω/r₊`, `d = r₊ − r₋`. -/
theorem transform_asymp_horizon (ha : 0 ≤ a) (h : a < M) {om m lam : ℝ} (hom : 0 < om) {L : ℂ} {Rc Pc : ℝ → ℂ}
    (hc : ContourMode M a om m lam L Rc Pc) :
    ∃ At : ℂ, Asymp atBot (gap M a * om / rp M a) At 0 (ut M a om (Gw M a om m Rc 0))
      (ut' M a om (Gw M a om m Rc 0) (Gw M a om m Rc 1)) := by
  set q := gap M a * om / rp M a with hq
  set At := horC M a om (rp M a) * Gw M a om m Rc 0 (rp M a) with hAt
  have g0 := Gw_tendsto_horizon ha h hom hc (j := 0) (by norm_num)
  have g1 := Gw_tendsto_horizon ha h hom hc (j := 1) (by norm_num)
  have hh := (horC_continuousAt ha h om).tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi (rp M a)))
  have hy := rOf_tendsto_atBot ha h
  have pp : ∀ y, pref M a om (rOf M a y) = ph (-(q * y)) * horC M a om (rOf M a y) := fun y => by
    rw [pref_horizon ha h, tort_rOf ha h]
  refine ⟨At, ?_, ?_⟩
  · have t := ((hh.mul g0).sub_const At).comp hy
    rw [← hAt, sub_self] at t
    refine (ph_mul_tendsto (fun y => -(q * y)) t).congr fun y => ?_
    simp only [Function.comp_apply, ut, pp, wave, outProfile_eq_ph, neg_mul]
    ring
  · have p0 := (continuous_ofReal.tendsto _).comp (pW_tendsto_horizon ha h)
    have t := ((hh.mul (((pW_mul_Lp_tendsto ha h om).mul g0).add (p0.mul g1))).sub_const (-(I * q) * At)).comp hy
    have e : horC M a om (rp M a) * (-(I * (gap M a * om / rp M a : ℝ)) * Gw M a om m Rc 0 (rp M a) +
        ((0 : ℝ) : ℂ) * Gw M a om m Rc 1 (rp M a)) - -(I * q) * At = 0 := by
      rw [hAt, ← hq, ofReal_zero]; ring
    rw [e] at t
    refine (ph_mul_tendsto (fun y => -(q * y)) t).congr fun y => ?_
    simp only [Function.comp_apply, ut', pp, wave', outProfile_eq_ph, neg_mul]
    ring

/-- **The far end of the transformed solution**, for `0 ≤ a < M`, `ω > 0` and a mode on the contour: with its derivative it is a single
outgoing wave of frequency `ω`, with a phase `θ` that is not linear, and its amplitude is a nonzero constant times `L`. -/
theorem transform_asymp_infinity (ha : 0 ≤ a) (h : a < M) {om m lam : ℝ} (hom : 0 < om) {L : ℂ} {Rc Pc : ℝ → ℂ}
    (hc : ContourMode M a om m lam L Rc Pc) :
    ∃ (θ : ℝ → ℝ) (c : ℂ), c ≠ 0 ∧ AsympP atTop θ om 0 (c * L) (ut M a om (Gw M a om m Rc 0))
      (ut' M a om (Gw M a om m Rc 0) (Gw M a om m Rc 1)) := by
  have hg := gap_pos ha h
  have hy := rOf_tendsto_atTop ha h
  have w0 := lapl_tendsto ha h hom hc 0
  have w1 := lapl_tendsto ha h hom hc 1
  have sr := ((continuous_ofReal.tendsto _).comp (sqrt_div_rate ha h hom)).mul_const (farC M a om m)
  have p1 := (continuous_ofReal.tendsto _).comp (pW_tendsto_atTop M a)
  have lp := Lp_tendsto_atTop M a om
  set c : ℂ := ((gap M a / (2 * om) : ℝ) : ℂ) * farC M a om m *
    (Gamma (sW M a om m) * cexp (etaW M a om m * Complex.log (gap M a))) with hcdef
  refine ⟨fun y => farPhase M a om m (rOf M a y), c, ?_, ?_, ?_⟩
  · have h1 : gap M a / (2 * om) ≠ 0 := by positivity
    have h2 : Gamma (sW M a om m) ≠ 0 := Gamma_ne_zero_of_re_pos (by rw [sW_re]; exact one_pos)
    exact mul_ne_zero (mul_ne_zero (by exact_mod_cast h1) (mul_ne_zero I_ne_zero (Complex.exp_ne_zero _)))
      (mul_ne_zero h2 (Complex.exp_ne_zero _))
  · have t := ((sr.mul w0).sub_const (c * L)).comp hy
    rw [show ((gap M a / (2 * om) : ℝ) : ℂ) * farC M a om m * (Gamma (sW M a om m) *
      (cexp (etaW M a om m * Complex.log (gap M a)) * (2 * I * om) ^ 0 * L)) - c * L = 0 by rw [hcdef]; ring] at t
    refine (ph_mul_tendsto (fun y => farPhase M a om m (rOf M a y)) t).congr fun y => ?_
    simp only [Function.comp_apply, ut, pref_mul_Gw ha h hom m Rc 0 (rp_lt_rOf ha h y), pwave]
    ring
  · have t := ((sr.mul (p1.mul ((lp.mul w0).add w1))).sub_const (I * om * (c * L))).comp hy
    rw [show ((gap M a / (2 * om) : ℝ) : ℂ) * farC M a om m * (((1 : ℝ) : ℂ) * (-(I * om) * (Gamma (sW M a om m) *
      (cexp (etaW M a om m * Complex.log (gap M a)) * (2 * I * om) ^ 0 * L)) + Gamma (sW M a om m) *
      (cexp (etaW M a om m * Complex.log (gap M a)) * (2 * I * om) ^ 1 * L))) - I * om * (c * L) = 0 by
        rw [hcdef, ofReal_one]; ring] at t
    refine (ph_mul_tendsto (fun y => farPhase M a om m (rOf M a y)) t).congr fun y => ?_
    have e0 := pref_mul_Gw ha h hom m Rc 0 (rp_lt_rOf ha h y)
    have e1 := pref_mul_Gw ha h hom m Rc 1 (rp_lt_rOf ha h y)
    simp only [Function.comp_apply, ut', pwave']
    linear_combination (-(pW M a (rOf M a y) * Lp M a om (rOf M a y)) : ℂ) * e0 - (pW M a (rOf M a y) : ℂ) * e1

/-- **The conclusion.** For `0 ≤ a < M`, `ω > 0`, and any real `m`, `lam`: a mode on the contour has `L = 0`. The flux of the transformed
solution is the same at both ends, and there its two frequencies `dω/r₊` and `ω` are both positive. -/
theorem contourMode_eq_zero (ha : 0 ≤ a) (h : a < M) {om m lam : ℝ} (hom : 0 < om) {L : ℂ} {Rc Pc : ℝ → ℂ}
    (hc : ContourMode M a om m lam L Rc Pc) : L = 0 := by
  obtain ⟨At, hm⟩ := transform_asymp_horizon ha h hom hc
  obtain ⟨θ, c, hc0, hp⟩ := transform_asymp_infinity ha h hom hc
  have e := flux_identityP (transform_solves ha h hom hc) (asympP_linear.2 hm) hp
  have hq : 0 < gap M a * om / rp M a := div_pos (mul_pos (gap_pos ha h) hom) (rp_pos' ha h)
  simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_sub, sub_zero] at e
  have h1 : 0 ≤ gap M a * om / rp M a * ‖At‖ ^ 2 := by positivity
  have h2 : om * ‖c * L‖ ^ 2 ≤ 0 := by linarith
  have h3 : ‖c * L‖ ^ 2 ≤ 0 := nonpos_of_mul_nonpos_right h2 hom
  have h4 : ‖c * L‖ = 0 := pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm h3 (sq_nonneg _))
  exact (mul_eq_zero.1 (norm_eq_zero.1 h4)).resolve_left hc0

end RH.GravityLaw.Greybody.Whiting
