import Vendor.Whole.Dec24.GravityLaw.Greybody.Whiting.Contour
import Mathlib.Analysis.ODE.ExistUnique

/-!
# The horizon end of the contour

For the Kerr hole with `0 ≤ a < M` and real `ω`, `m`, `lam`.

* `exists_continued`: every solution `u″ + Qx u = 0` on the line has a continuation to `Hdom` in the sense of `Continued`: holomorphic
  `R`, `P` that solve the radial system on `Hdom` and are `Rr`, `Pr` on the real ray `r > r₊`.
* `horizon_limits`: if moreover `q = ω − mΩ₊ ≠ 0` and `u ∼ T e^{−iqx}`, `u′ ∼ −iq T e^{−iqx}` at `x → −∞`, then along `r₊ + i t`, `t → 0⁺`,
  the quotient `R/(it)^ξ` has a limit, which is zero only if `T = 0`; `P − ξ d R → 0`; and `R`, `P` are bounded on `0 < t ≤ 1`.
  The case `a = 0` is included.

Method. The continuation is the holomorphic solution of the radial system with the values of `Rr`, `Pr` at `r₊ + 1`; on the real ray
it agrees with them by uniqueness for linear systems. At the horizon, with `E = exp(ξ (Log(r − r₊) − Log(r − r₋)))`, the amplitudes
`aa = (R + P/(ξd))/(2E)` and `bb = (R − P/(ξd)) E/2` solve a linear system on `Hdom` whose coefficients are bounded near `r₊`, because
`K² − K₊²` vanishes at `r₊` and `E^{±1}` is bounded (`ξ` is purely imaginary). Gronwall's estimate on the segment from `r₊ + t` to
`r₊ + i t`, of length at most `2t`, carries the limits `aa → a₀`, `bb → 0` from the real ray, where the asymptotics of `u` give them,
to the contour.

On the proof path: `ModeStability.lean` combines `horizon_limits` with `contour_decay` (`Whiting/InfinityEnd.lean`) into a `ContourMode`.
-/

set_option autoImplicit false

noncomputable section

namespace RH.GravityLaw.Greybody.Whiting

open Filter Topology Set Complex RH.GravityLaw.Bogoliubov RH.GravityLaw.Greybody
open RH.GravityLaw.Horizon (Del Del_eq rm_lt_rp rp_pos')
open RH.KerrComplexTime (rp rm kp km omp)

namespace HorizonEnd

variable {M a : ℝ}

/-! ## Step 1: the continuation -/

theorem DelC_differentiable (M a : ℝ) : Differentiable ℂ (DelC M a) := by unfold DelC; fun_prop

theorem Kc_differentiable (a om m : ℝ) : Differentiable ℂ (Kc a om m) := by unfold Kc; fun_prop

/-- Two pairs on the real ray `(r₊, ∞)` that solve `R′ = f P`, `P′ = g R` with `f`, `g` continuous there and agree at one point agree. -/
theorem real_pair_unique {c : ℝ} {f g : ℝ → ℂ} (hf : ContinuousOn f (Ioi c)) (hg : ContinuousOn g (Ioi c))
    {R₁ P₁ R₂ P₂ : ℝ → ℂ} (h₁ : ∀ r, c < r → HasDerivAt R₁ (f r * P₁ r) r ∧ HasDerivAt P₁ (g r * R₁ r) r)
    (h₂ : ∀ r, c < r → HasDerivAt R₂ (f r * P₂ r) r ∧ HasDerivAt P₂ (g r * R₂ r) r) {r₀ : ℝ} (h0 : c < r₀)
    (hR : R₁ r₀ = R₂ r₀) (hP : P₁ r₀ = P₂ r₀) {r : ℝ} (hr : c < r) : R₁ r = R₂ r ∧ P₁ r = P₂ r := by
  obtain ⟨p, hp, hp'⟩ := exists_between (lt_min h0 hr)
  obtain ⟨hp0, hpr⟩ := lt_min_iff.1 hp'
  set b := max r₀ r + 1 with hb
  have hb0 : r₀ < b := (le_max_left _ _).trans_lt (lt_add_one _)
  have hbr : r < b := (le_max_right _ _).trans_lt (lt_add_one _)
  have hsub : Icc p b ⊆ Ioi c := fun x hx => hp.trans_le hx.1
  have hA : ContinuousOn (fun r => pairCoeff (f r) (g r)) (Icc p b) :=
    ((hf.mono hsub).smul continuousOn_const).add ((hg.mono hsub).smul continuousOn_const)
  obtain ⟨K, hK⟩ := isCompact_Icc.exists_bound_of_continuousOn hA
  have hI : ∀ x ∈ Ioo p b, c < x := fun x hx => hp.trans hx.1
  have := ODE_solution_unique_of_mem_Ioo (v := fun r Y => pairCoeff (f r) (g r) Y) (s := fun _ => univ) (K := K.toNNReal)
    (f := fun r => (R₁ r, P₁ r)) (g := fun r => (R₂ r, P₂ r)) (t₀ := r₀) (a := p) (b := b)
    (fun t ht => ((pairCoeff (f t) (g t)).lipschitz.weaken (by
      rw [← NNReal.coe_le_coe]
      exact (hK t (Ioo_subset_Icc_self ht)).trans (Real.le_coe_toNNReal K))).lipschitzOnWith)
    ⟨hp0, hb0⟩
    (fun t ht => ⟨by rw [pairCoeff_apply]; exact (h₁ t (hI t ht)).1.prodMk (h₁ t (hI t ht)).2, mem_univ _⟩)
    (fun t ht => ⟨by rw [pairCoeff_apply]; exact (h₂ t (hI t ht)).1.prodMk (h₂ t (hI t ht)).2, mem_univ _⟩)
    (by simp [hR, hP]) (⟨hpr, hbr⟩ : r ∈ Ioo p b)
  exact Prod.mk.inj this

end HorizonEnd

open HorizonEnd

/-- **Step 1. A solution on the line continues to `Hdom`**, for `0 ≤ a < M` and real `ω`, `m`, `lam`: there are `R`, `P` that solve the
radial system on `Hdom` and are the pair `Rr`, `Pr` of `u` on the real ray `r > r₊`. -/
theorem exists_continued {M a : ℝ} (ha : 0 ≤ a) (h : a < M) (om m lam : ℝ) {u u' : ℝ → ℂ}
    (hu : Solves (Qx M a om m lam) u u') : ∃ R P : ℂ → ℂ, Continued M a om m lam u u' R P := by
  set f : ℂ → ℂ := fun r => (DelC M a r)⁻¹ with hf
  set g : ℂ → ℂ := fun r => -((Kc a om m r ^ 2 - lam * DelC M a r) / DelC M a r) with hg
  have hfd : DifferentiableOn ℂ f (Hdom M a) :=
    (DelC_differentiable M a).differentiableOn.inv fun r hr => DelC_ne_zero_of_Hdom ha h hr
  have hgd : DifferentiableOn ℂ g (Hdom M a) :=
    ((((Kc_differentiable a om m).pow 2).sub ((DelC_differentiable M a).const_mul _)).differentiableOn.div
      (DelC_differentiable M a).differentiableOn fun r hr => DelC_ne_zero_of_Hdom ha h hr).neg
  have h1 : rp M a < rp M a + 1 := lt_add_one _
  obtain ⟨R, P, hR0, hP0, hRP⟩ := exists_pair_solution (Hdom_isOpen M a) (Hdom_convex M a) hfd hgd (ofReal_mem_Hdom ha h h1)
    (Rr M a u (rp M a + 1)) (Pr M a u u' (rp M a + 1))
  have hmaps : MapsTo (fun r : ℝ => (r : ℂ)) (Ioi (rp M a)) (Hdom M a) := fun r hr => ofReal_mem_Hdom ha h hr
  have key : ∀ r : ℝ, rp M a < r → R r = Rr M a u r ∧ P r = Pr M a u u' r := fun r hr =>
    real_pair_unique (f := fun r : ℝ => f r) (g := fun r : ℝ => g r) (R₁ := fun r : ℝ => R r) (P₁ := fun r : ℝ => P r)
      (hfd.continuousOn.comp Complex.continuous_ofReal.continuousOn hmaps)
      (hgd.continuousOn.comp Complex.continuous_ofReal.continuousOn hmaps)
      (fun r hr => ⟨(hRP r (ofReal_mem_Hdom ha h hr)).1.comp_ofReal, (hRP r (ofReal_mem_Hdom ha h hr)).2.comp_ofReal⟩)
      (fun r hr => by
        obtain ⟨h1, h2⟩ := radial_system ha h hu hr
        refine ⟨h1.congr_deriv ?_, h2.congr_deriv ?_⟩
        · simp only [hf]; rw [DelC_ofReal ha h.le, div_eq_inv_mul]
        · simp only [hg]; rw [DelC_ofReal ha h.le]; unfold Kc; push_cast; ring) h1 hR0 hP0 hr
  refine ⟨R, P, fun r hr => ?_, fun r hr => ?_, fun r hr => (key r hr).1, fun r hr => (key r hr).2⟩
  · exact (hRP r hr).1.congr_deriv (by simp only [hf]; rw [div_eq_inv_mul])
  · exact (hRP r hr).2.congr_deriv (by simp only [hg]; ring)

namespace HorizonEnd

variable {M a : ℝ}

/-! ## Step 2: the exponential factors -/

/-- `Log(r − r₊) − Log(r − r₋)`. -/
def Sl (M a : ℝ) (r : ℂ) : ℂ := Complex.log (r - rp M a) - Complex.log (r - rm M a)

/-- `E = exp(ξ (Log(r − r₊) − Log(r − r₋)))`. -/
def Ef (M a om m : ℝ) (r : ℂ) : ℂ := cexp (xiW M a om m * Sl M a r)

/-- `E⁻¹`. -/
def Gf (M a om m : ℝ) (r : ℂ) : ℂ := cexp (-(xiW M a om m * Sl M a r))

theorem Ef_mul_Gf (M a om m : ℝ) (r : ℂ) : Ef M a om m r * Gf M a om m r = 1 := by
  unfold Ef Gf; rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero]

theorem xiW_eq (M a om m : ℝ) : xiW M a om m = -(I * ((Kp M a om m / gap M a : ℝ) : ℂ)) := by
  unfold xiW; push_cast; ring

theorem xiW_mul_gap (ha : 0 ≤ a) (h : a < M) (om m : ℝ) : xiW M a om m * gap M a = -(I * Kp M a om m) := by
  have hg : (gap M a : ℂ) ≠ 0 := by exact_mod_cast (gap_pos ha h).ne'
  unfold xiW; field_simp

/-- `ξ` is purely imaginary, so `exp(ξ l)` is bounded where `Im l` is. -/
theorem norm_exp_xi_le (M a om m : ℝ) {l : ℂ} {c : ℝ} (hl : |l.im| ≤ c) :
    ‖cexp (xiW M a om m * l)‖ ≤ Real.exp (|Kp M a om m / gap M a| * c) := by
  rw [Complex.norm_exp, xiW_eq]
  refine Real.exp_le_exp.2 ?_
  have e : (-(I * ((Kp M a om m / gap M a : ℝ) : ℂ)) * l).re = Kp M a om m / gap M a * l.im := by
    simp only [Complex.mul_re, Complex.neg_re, Complex.neg_im, Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re,
      Complex.ofReal_im]
    ring
  rw [e]
  refine (le_abs_self _).trans ?_
  rw [abs_mul]
  gcongr

/-- The common bound of `‖E‖` and `‖E⁻¹‖`. -/
def ce (M a om m : ℝ) : ℝ := Real.exp (|Kp M a om m / gap M a| * (2 * Real.pi))

theorem one_le_ce (M a om m : ℝ) : 1 ≤ ce M a om m := Real.one_le_exp (by positivity)

theorem abs_Sl_im (M a : ℝ) (r : ℂ) : |(Sl M a r).im| ≤ 2 * Real.pi := by
  unfold Sl
  rw [Complex.sub_im, Complex.log_im, Complex.log_im]
  have h1 := Complex.abs_arg_le_pi (r - rp M a)
  have h2 := Complex.abs_arg_le_pi (r - rm M a)
  refine (abs_sub _ _).trans ?_
  linarith

theorem norm_Ef_le (M a om m : ℝ) (r : ℂ) : ‖Ef M a om m r‖ ≤ ce M a om m := norm_exp_xi_le M a om m (abs_Sl_im M a r)

theorem norm_Gf_le (M a om m : ℝ) (r : ℂ) : ‖Gf M a om m r‖ ≤ ce M a om m := by
  unfold Gf
  rw [← mul_neg]
  exact norm_exp_xi_le M a om m (by rw [Complex.neg_im, abs_neg]; exact abs_Sl_im M a r)

theorem Sl_hasDerivAt (ha : 0 ≤ a) (h : a < M) {r : ℂ} (hr : r ∈ Hdom M a) :
    HasDerivAt (Sl M a) (gap M a / DelC M a r) r := by
  have hp := sub_rp_mem_of_Hdom hr
  have hm := sub_rm_mem_of_Hdom ha h hr
  have i := hasDerivAt_id' r
  refine (((i.sub_const (rp M a : ℂ)).clog hp).fun_sub ((i.sub_const (rm M a : ℂ)).clog hm)).congr_deriv ?_
  have p0 := slitPlane_ne_zero hp
  have m0 := slitPlane_ne_zero hm
  unfold DelC gap
  push_cast
  field_simp
  ring

theorem Ef_hasDerivAt (ha : 0 ≤ a) (h : a < M) (om m : ℝ) {r : ℂ} (hr : r ∈ Hdom M a) :
    HasDerivAt (Ef M a om m) (Ef M a om m r * (xiW M a om m * gap M a / DelC M a r)) r :=
  (((Sl_hasDerivAt ha h hr).const_mul (xiW M a om m)).cexp).congr_deriv (by unfold Ef; ring)

theorem Gf_hasDerivAt (ha : 0 ≤ a) (h : a < M) (om m : ℝ) {r : ℂ} (hr : r ∈ Hdom M a) :
    HasDerivAt (Gf M a om m) (-(Gf M a om m r * (xiW M a om m * gap M a / DelC M a r))) r :=
  (((Sl_hasDerivAt ha h hr).const_mul (xiW M a om m)).fun_neg.cexp).congr_deriv (by unfold Gf; ring)

/-! ## The amplitudes and their system -/

/-- `(K² − K₊² − lam Δ)/Δ` without its removable singularity at `r₊`. -/
def Vr (M a om m lam : ℝ) (r : ℂ) : ℂ := (r + rp M a) * om * (Kc a om m r + Kp M a om m) / (r - rm M a) - lam

theorem Vr_continuousAt (ha : 0 ≤ a) (h : a < M) (om m lam : ℝ) : ContinuousAt (Vr M a om m lam) (rp M a) := by
  have h1 : ((rp M a : ℝ) : ℂ) - rm M a ≠ 0 := by
    have := (sub_pos.2 (rm_lt_rp ha h)).ne'
    exact_mod_cast this
  unfold Vr Kc
  fun_prop (disch := assumption)

/-- `(K² − lam Δ)/Δ = K₊²/Δ + Vr`. -/
theorem coeff_split (ha : 0 ≤ a) (h : a < M) (om m lam : ℝ) {r : ℂ} (hr : r ∈ Hdom M a) :
    (Kc a om m r ^ 2 - lam * DelC M a r) / DelC M a r = (Kp M a om m : ℂ) ^ 2 / DelC M a r + Vr M a om m lam r := by
  have p0 := slitPlane_ne_zero (sub_rp_mem_of_Hdom hr)
  have m0 := slitPlane_ne_zero (sub_rm_mem_of_Hdom ha h hr)
  unfold Vr DelC Kc Kp
  push_cast
  field_simp
  ring

/-- The linear map with matrix `(p₁ p₂; p₃ p₄)` on `ℂ × ℂ`. -/
def mat (p₁ p₂ p₃ p₄ : ℂ) : ℂ × ℂ →L[ℂ] ℂ × ℂ :=
  (p₁ • ContinuousLinearMap.fst ℂ ℂ ℂ + p₂ • ContinuousLinearMap.snd ℂ ℂ ℂ).prod
    (p₃ • ContinuousLinearMap.fst ℂ ℂ ℂ + p₄ • ContinuousLinearMap.snd ℂ ℂ ℂ)

theorem mat_apply (p₁ p₂ p₃ p₄ : ℂ) (Y : ℂ × ℂ) : mat p₁ p₂ p₃ p₄ Y = (p₁ * Y.1 + p₂ * Y.2, p₃ * Y.1 + p₄ * Y.2) := by
  simp [mat]

theorem norm_mat_le {p₁ p₂ p₃ p₄ : ℂ} {B : ℝ} (h1 : ‖p₁‖ ≤ B) (h2 : ‖p₂‖ ≤ B) (h3 : ‖p₃‖ ≤ B) (h4 : ‖p₄‖ ≤ B) :
    ‖mat p₁ p₂ p₃ p₄‖ ≤ 2 * B := by
  have hB : 0 ≤ B := (norm_nonneg _).trans h1
  have aux : ∀ (p q : ℂ) (Y : ℂ × ℂ), ‖p‖ ≤ B → ‖q‖ ≤ B → ‖p * Y.1 + q * Y.2‖ ≤ 2 * B * ‖Y‖ := fun p q Y hp hq => by
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_mul]
    have := mul_le_mul hp (norm_fst_le Y) (norm_nonneg _) hB
    have := mul_le_mul hq (norm_snd_le Y) (norm_nonneg _) hB
    linarith
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun Y => ?_
  rw [mat_apply]
  exact norm_prod_le_iff.2 ⟨aux _ _ Y h1 h2, aux _ _ Y h3 h4⟩

/-- The pair of amplitudes `((R + P/x) E⁻¹/2, (R − P/x) E/2)`, `x = ξ d`. -/
def amp (M a om m : ℝ) (R P : ℂ → ℂ) (r : ℂ) : ℂ × ℂ :=
  ((R r + P r / (xiW M a om m * gap M a)) * Gf M a om m r / 2, (R r - P r / (xiW M a om m * gap M a)) * Ef M a om m r / 2)

/-- The coefficient of the system of the amplitudes. -/
def ampA (M a om m lam : ℝ) (r : ℂ) : ℂ × ℂ →L[ℂ] ℂ × ℂ :=
  mat (-(Vr M a om m lam r / (2 * (xiW M a om m * gap M a))))
    (-(Vr M a om m lam r / (2 * (xiW M a om m * gap M a)) * Gf M a om m r ^ 2))
    (Vr M a om m lam r / (2 * (xiW M a om m * gap M a)) * Ef M a om m r ^ 2)
    (Vr M a om m lam r / (2 * (xiW M a om m * gap M a)))

/-- **The amplitudes solve a linear system on `Hdom`** whose coefficient has no pole at `r₊`. -/
theorem amp_hasDerivAt (ha : 0 ≤ a) (h : a < M) {om m lam : ℝ} (hK : Kp M a om m ≠ 0) {u u' : ℝ → ℂ} {R P : ℂ → ℂ}
    (hc : Continued M a om m lam u u' R P) {r : ℂ} (hr : r ∈ Hdom M a) :
    HasDerivAt (amp M a om m R P) (ampA M a om m lam r (amp M a om m R P r)) r := by
  have hx := xiW_mul_gap ha h om m
  have hx0 : xiW M a om m * gap M a ≠ 0 := by
    rw [hx]; exact neg_ne_zero.2 (mul_ne_zero I_ne_zero (by exact_mod_cast hK))
  have hx2 : (Kp M a om m : ℂ) ^ 2 = -(xiW M a om m * gap M a) ^ 2 := by
    rw [hx, neg_sq, mul_pow, I_sq]; ring
  have hD := DelC_ne_zero_of_Hdom ha h hr
  have hEG := Ef_mul_Gf M a om m r
  have dR := hc.hR r hr
  have dP := hc.hP r hr
  rw [coeff_split ha h om m lam hr, hx2] at dP
  have dE := Ef_hasDerivAt ha h om m hr
  have dG := Gf_hasDerivAt ha h om m hr
  have d1 := ((dR.fun_add (dP.div_const (xiW M a om m * gap M a))).fun_mul dG).div_const 2
  have d2 := ((dR.fun_sub (dP.div_const (xiW M a om m * gap M a))).fun_mul dE).div_const 2
  refine (d1.prodMk d2).congr_deriv ?_
  unfold ampA amp
  rw [mat_apply]
  generalize xiW M a om m * gap M a = x at *
  generalize Ef M a om m r = E at *
  generalize Gf M a om m r = G at *
  generalize DelC M a r = D at *
  generalize Vr M a om m lam r = V at *
  refine Prod.ext ?_ ?_
  · field_simp
    linear_combination (D * V * G * (R r * x - P r)) * hEG
  · field_simp
    linear_combination (-(D * V * E * (R r * x + P r))) * hEG

/-- The coefficient is bounded near `r₊`. -/
theorem ampA_bound (ha : 0 ≤ a) (h : a < M) (om m lam : ℝ) :
    ∃ L δ : ℝ, 0 ≤ L ∧ 0 < δ ∧ ∀ r : ℂ, dist r (rp M a) < δ → ‖ampA M a om m lam r‖ ≤ L := by
  obtain ⟨δ, hδ, hb⟩ := Metric.eventually_nhds_iff.1
    ((Vr_continuousAt ha h om m lam).norm.eventually (gt_mem_nhds (lt_add_one ‖Vr M a om m lam (rp M a)‖)))
  set B := ‖Vr M a om m lam (rp M a)‖ + 1
  set x := xiW M a om m * gap M a
  have hc1 := one_le_ce M a om m
  have hc2 : 1 ≤ ce M a om m ^ 2 := one_le_pow₀ hc1
  have hB : 0 ≤ B := by positivity
  refine ⟨2 * (B / ‖2 * x‖ * ce M a om m ^ 2), δ, by positivity, hδ, fun r hr => ?_⟩
  have hV : ‖Vr M a om m lam r / (2 * x)‖ ≤ B / ‖2 * x‖ := by
    rw [norm_div]; gcongr; exact (hb hr).le
  have h0 : 0 ≤ B / ‖2 * x‖ := by positivity
  have hV' : ‖Vr M a om m lam r / (2 * x)‖ ≤ B / ‖2 * x‖ * ce M a om m ^ 2 := hV.trans (le_mul_of_one_le_right h0 hc2)
  have hmul : ∀ e : ℂ, ‖e‖ ≤ ce M a om m → ‖Vr M a om m lam r / (2 * x) * e ^ 2‖ ≤ B / ‖2 * x‖ * ce M a om m ^ 2 := fun e he => by
    rw [norm_mul, norm_pow]; gcongr
  exact norm_mat_le (by rw [norm_neg]; exact hV') (by rw [norm_neg]; exact hmul _ (norm_Gf_le M a om m r))
    (hmul _ (norm_Ef_le M a om m r)) hV'

/-! ## The limits on the real ray -/

theorem tendsto_mul_bdd {α : Type*} {l : Filter α} {f g : α → ℂ} {C : ℝ} (hf : Tendsto f l (𝓝 0)) (hg : ∀ᶠ x in l, ‖g x‖ ≤ C) :
    Tendsto (fun x => f x * g x) l (𝓝 0) := by
  have h1 : Tendsto (fun x => ‖f x‖ * C) l (𝓝 0) := by simpa using hf.norm.mul_const C
  refine squeeze_zero_norm' ?_ h1
  filter_upwards [hg] with x hx
  rw [norm_mul]; gcongr

/-- `P − ξ d R → 0` on the real ray, for a solution that is purely ingoing at the horizon. -/
theorem real_defect (ha : 0 ≤ a) (h : a < M) {om m : ℝ} {u u' : ℝ → ℂ} {T : ℂ}
    (hm : Asymp atBot (om - m * omp M a) T 0 u u') :
    Tendsto (fun r => Pr M a u u' r - xiW M a om m * gap M a * Rr M a u r) (𝓝[>] rp M a) (𝓝 0) := by
  have hrp := rp_pos' ha h
  have hs0 : rp M a ^ 2 + a ^ 2 ≠ 0 := by positivity
  have hq0 : √(rp M a ^ 2 + a ^ 2) ≠ 0 := (Real.sqrt_pos.2 (by positivity)).ne'
  have hx := xiW_mul_gap ha h om m
  rw [Kp_eq_omp ha h] at hx
  set q := om - m * omp M a
  have ht := tort_atBot ha h
  have h0 := hm.1.comp ht
  have h1 := hm.2.comp ht
  have h2 : Tendsto (fun r => u' (tort M a r) + I * q * u (tort M a r)) (𝓝[>] rp M a) (𝓝 0) := by
    have := h1.add (h0.const_mul (I * q))
    simp only [mul_zero, add_zero] at this
    refine this.congr fun r => ?_
    simp only [Function.comp_apply, wave, wave']; ring
  have hbd : ∀ᶠ r in 𝓝[>] rp M a, ‖u (tort M a r)‖ ≤ ‖T‖ + 1 := by
    filter_upwards [h0.norm.eventually (gt_mem_nhds (by simp : ‖(0 : ℂ)‖ < 1))] with r hr
    have e1 := norm_wave_le q T 0 (tort M a r)
    have e2 := norm_add_le (u (tort M a r) - wave q T 0 (tort M a r)) (wave q T 0 (tort M a r))
    simp only [Function.comp_apply, sub_add_cancel, norm_zero, add_zero] at hr e1 e2
    linarith
  set θ : ℝ → ℝ := fun r => (rp M a ^ 2 + a ^ 2) * q * (√(r ^ 2 + a ^ 2))⁻¹ - q * √(r ^ 2 + a ^ 2) with hθ
  set κ : ℝ → ℝ := fun r => r * Del M a r * ((√(r ^ 2 + a ^ 2))⁻¹ / (r ^ 2 + a ^ 2)) with hκ
  have cθ : Tendsto θ (𝓝[>] rp M a) (𝓝 0) := by
    have c : ContinuousAt θ (rp M a) := by simp only [hθ]; fun_prop (disch := assumption)
    have e : θ (rp M a) = 0 := by
      have := Real.sq_sqrt (by positivity : 0 ≤ rp M a ^ 2 + a ^ 2)
      simp only [hθ]; field_simp; rw [this]; ring
    have := c.tendsto; rw [e] at this
    exact this.mono_left nhdsWithin_le_nhds
  have cκ : Tendsto κ (𝓝[>] rp M a) (𝓝 0) := by
    have c : ContinuousAt κ (rp M a) := by simp only [hκ]; unfold Del; fun_prop (disch := assumption)
    have e : κ (rp M a) = 0 := by simp only [hκ]; rw [Del_eq ha h.le]; simp
    have := c.tendsto; rw [e] at this
    exact this.mono_left nhdsWithin_le_nhds
  have cs : Tendsto (fun r : ℝ => ((√(r ^ 2 + a ^ 2) : ℝ) : ℂ)) (𝓝[>] rp M a) (𝓝 ((√(rp M a ^ 2 + a ^ 2) : ℝ) : ℂ)) := by
    have c : Continuous (fun r : ℝ => ((√(r ^ 2 + a ^ 2) : ℝ) : ℂ)) := by fun_prop
    exact (c.tendsto _).mono_left nhdsWithin_le_nhds
  have cc : Tendsto (fun r => I * ((θ r : ℝ) : ℂ) - ((κ r : ℝ) : ℂ)) (𝓝[>] rp M a) (𝓝 0) := by
    have e1 := (Complex.continuous_ofReal.tendsto 0).comp cθ
    have e2 := (Complex.continuous_ofReal.tendsto 0).comp cκ
    simpa using (e1.const_mul I).sub e2
  have := (cs.mul h2).add (tendsto_mul_bdd cc hbd)
  rw [mul_zero, add_zero] at this
  refine this.congr fun r => ?_
  rw [hx]
  simp only [Pr, Rr, hθ, hκ]
  push_cast
  ring

/-- `R/E → c₀ T` on the real ray, with `c₀ ≠ 0`. -/
theorem real_amplitude (ha : 0 ≤ a) (h : a < M) {om m : ℝ} {u u' : ℝ → ℂ} {T : ℂ}
    (hm : Asymp atBot (om - m * omp M a) T 0 u u') :
    ∃ c₀ : ℂ, c₀ ≠ 0 ∧ Tendsto (fun r : ℝ => Rr M a u r * Gf M a om m r) (𝓝[>] rp M a) (𝓝 (c₀ * T)) := by
  have hrp := rp_pos' ha h
  have hs0 : rp M a ^ 2 + a ^ 2 ≠ 0 := by positivity
  have hq0 : √(rp M a ^ 2 + a ^ 2) ≠ 0 := (Real.sqrt_pos.2 (by positivity)).ne'
  have hg0 := gap_pos ha h
  have hgr : rp M a - rm M a ≠ 0 := hg0.ne'
  have hxi : xiW M a om m = -(I * (om - m * omp M a : ℝ) * (1 / (2 * kp M a) : ℝ)) := by
    rw [xiW_eq, Kp_eq_omp ha h]
    have : (rp M a ^ 2 + a ^ 2) * (om - m * omp M a) / gap M a = (om - m * omp M a) * (1 / (2 * kp M a)) := by
      unfold RH.KerrComplexTime.kp gap; field_simp
    rw [this]; push_cast; ring
  set q := om - m * omp M a
  set ν : ℂ := I * q * (1 / (2 * km M a) : ℝ) + xiW M a om m with hν
  have h0 := hm.1.comp (tort_atBot ha h)
  have cs : Tendsto (fun r : ℝ => (((√(r ^ 2 + a ^ 2))⁻¹ : ℝ) : ℂ)) (𝓝[>] rp M a)
      (𝓝 (((√(rp M a ^ 2 + a ^ 2))⁻¹ : ℝ) : ℂ)) := by
    have c : ContinuousAt (fun r : ℝ => (√(r ^ 2 + a ^ 2))⁻¹) (rp M a) := by fun_prop (disch := assumption)
    exact ((Complex.continuous_ofReal.tendsto _).comp c.tendsto).mono_left nhdsWithin_le_nhds
  have cw : Tendsto (fun r : ℝ => cexp (-(I * q * r) + ν * (Real.log (r - rm M a) : ℝ))) (𝓝[>] rp M a)
      (𝓝 (cexp (-(I * q * rp M a) + ν * (Real.log (rp M a - rm M a) : ℝ)))) := by
    have c1 : ContinuousAt (fun r : ℝ => Real.log (r - rm M a)) (rp M a) := by fun_prop (disch := assumption)
    have c2 : ContinuousAt (fun r : ℝ => ((Real.log (r - rm M a) : ℝ) : ℂ)) (rp M a) :=
      Complex.continuous_ofReal.continuousAt.comp c1
    have c : ContinuousAt (fun r : ℝ => cexp (-(I * q * r) + ν * (Real.log (r - rm M a) : ℝ))) (rp M a) := by fun_prop
    exact c.tendsto.mono_left nhdsWithin_le_nhds
  have he : ∀ r, rp M a < r → outProfile (-q) (tort M a r) * Gf M a om m r =
      cexp (-(I * q * r) + ν * (Real.log (r - rm M a) : ℝ)) := fun r hr => by
    have hr' : rm M a < r := (rm_lt_rp ha h).trans hr
    have l1 : Complex.log ((r : ℂ) - rp M a) = (Real.log (r - rp M a) : ℝ) := by
      rw [Complex.ofReal_log (by linarith)]; push_cast; ring_nf
    have l2 : Complex.log ((r : ℂ) - rm M a) = (Real.log (r - rm M a) : ℝ) := by
      rw [Complex.ofReal_log (by linarith)]; push_cast; ring_nf
    unfold outProfile Gf Sl
    rw [← Complex.exp_add, l1, l2, hν, hxi]
    congr 1
    unfold tort
    push_cast
    ring
  refine ⟨(((√(rp M a ^ 2 + a ^ 2))⁻¹ : ℝ) : ℂ) * cexp (-(I * q * rp M a) + ν * (Real.log (rp M a - rm M a) : ℝ)),
    mul_ne_zero (by exact_mod_cast inv_ne_zero hq0) (Complex.exp_ne_zero _), ?_⟩
  have t1 := tendsto_mul_bdd (g := fun r : ℝ => Gf M a om m r) h0 (Eventually.of_forall fun r => norm_Gf_le M a om m r)
  have := cs.mul (t1.add (cw.const_mul T))
  rw [zero_add] at this
  rw [show ∀ x y : ℂ, x * y * T = x * (T * y) from fun x y => by ring]
  refine this.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with r hr
  rw [← he r hr]
  simp only [Function.comp_apply, wave, Rr]
  ring

/-! ## From the real ray to the contour -/

/-- The amplitudes on the real ray tend to `(c₀ T, 0)`. -/
theorem amp_real (ha : 0 ≤ a) (h : a < M) {om m lam : ℝ} (hK : Kp M a om m ≠ 0) {u u' : ℝ → ℂ} {T : ℂ} {R P : ℂ → ℂ}
    (hc : Continued M a om m lam u u' R P) (hm : Asymp atBot (om - m * omp M a) T 0 u u') :
    ∃ c₀ : ℂ, c₀ ≠ 0 ∧ Tendsto (fun r : ℝ => amp M a om m R P r) (𝓝[>] rp M a) (𝓝 (c₀ * T, 0)) := by
  obtain ⟨c₀, hc0, hA⟩ := real_amplitude ha h (om := om) (m := m) hm
  have hD := real_defect ha h (om := om) (m := m) hm
  have hx0 : xiW M a om m * gap M a ≠ 0 := by
    rw [xiW_mul_gap ha h]; exact neg_ne_zero.2 (mul_ne_zero I_ne_zero (by exact_mod_cast hK))
  refine ⟨c₀, hc0, ?_⟩
  set x := xiW M a om m * gap M a
  have hG := tendsto_mul_bdd (g := fun r : ℝ => Gf M a om m r) hD (Eventually.of_forall fun r => norm_Gf_le M a om m r)
  have hE := tendsto_mul_bdd (g := fun r : ℝ => Ef M a om m r) hD (Eventually.of_forall fun r => norm_Ef_le M a om m r)
  have t1 := hA.add (hG.const_mul (1 / (2 * x)))
  have t2 := hE.const_mul (-(1 / (2 * x)))
  rw [mul_zero] at t1 t2
  rw [add_zero] at t1
  refine (t1.prodMk_nhds t2).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with r hr
  unfold amp
  rw [hc.real_R r hr, hc.real_P r hr]
  refine Prod.ext ?_ ?_
  · change _ = (_ + _ / x) * _ / 2
    field_simp
    ring
  · change _ = (_ - _ / x) * _ / 2
    field_simp
    ring

/-- **The amplitudes have the same limit along the contour.** -/
theorem amp_contour (ha : 0 ≤ a) (h : a < M) {om m lam : ℝ} (hK : Kp M a om m ≠ 0) {u u' : ℝ → ℂ} {R P : ℂ → ℂ}
    (hc : Continued M a om m lam u u' R P) {l : ℂ × ℂ}
    (hl : Tendsto (fun r : ℝ => amp M a om m R P r) (𝓝[>] rp M a) (𝓝 l)) :
    Tendsto (fun t : ℝ => amp M a om m R P (cpt M a t)) (𝓝[>] 0) (𝓝 l) := by
  obtain ⟨L, δ, hL, hδ, hb⟩ := ampA_bound ha h om m lam
  have hshift : Tendsto (fun t : ℝ => rp M a + t) (𝓝[>] 0) (𝓝[>] rp M a) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have c : Continuous (fun t : ℝ => rp M a + t) := by fun_prop
      have := c.tendsto 0
      rw [add_zero] at this
      exact this.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with t ht
      exact lt_add_of_pos_right (rp M a) (show (0 : ℝ) < t from ht)
  have h1 := hl.comp hshift
  have hexp : Tendsto (fun t : ℝ => Real.exp (L * (2 * t)) - 1) (𝓝[>] 0) (𝓝 0) := by
    have c : Continuous (fun t : ℝ => Real.exp (L * (2 * t)) - 1) := by fun_prop
    have := c.tendsto 0
    simp only [mul_zero, Real.exp_zero, sub_self] at this
    exact this.mono_left nhdsWithin_le_nhds
  have hz := h1.norm.mul hexp
  rw [mul_zero] at hz
  have hdiff : Tendsto (fun t : ℝ => amp M a om m R P (cpt M a t) - amp M a om m R P ((rp M a + t : ℝ) : ℂ)) (𝓝[>] 0) (𝓝 0) := by
    refine squeeze_zero_norm' ?_ hz
    filter_upwards [Ioo_mem_nhdsGT hδ] with t ht
    have ht0 : 0 < t := ht.1
    have m1 := ofReal_mem_Hdom ha h (lt_add_of_pos_right (rp M a) ht0)
    have m2 := cpt_mem_Hdom ha h ht0
    have b1 : ((rp M a + t : ℝ) : ℂ) ∈ Metric.closedBall ((rp M a : ℝ) : ℂ) t := by
      rw [mem_closedBall_iff_norm]; push_cast; rw [add_sub_cancel_left, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht0]
    have b2 : cpt M a t ∈ Metric.closedBall ((rp M a : ℝ) : ℂ) t := by
      rw [mem_closedBall_iff_norm, cpt_sub_rp, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos ht0]
    have hseg := (convex_closedBall ((rp M a : ℝ) : ℂ) t).segment_subset b1 b2
    have hG := (norm_sub_le_of_segment (fun z hz => amp_hasDerivAt ha h hK hc hz) ((Hdom_convex M a).segment_subset m1 m2)
      (L := L) fun z hz => hb z ((Metric.mem_closedBall.1 (hseg hz)).trans_lt ht.2)).1
    refine hG.trans ?_
    have hlen : ‖cpt M a t - ((rp M a + t : ℝ) : ℂ)‖ ≤ 2 * t := by
      have := dist_triangle_right (cpt M a t) ((rp M a + t : ℝ) : ℂ) ((rp M a : ℝ) : ℂ)
      rw [dist_eq_norm] at this
      have e1 := Metric.mem_closedBall.1 b1
      have e2 := Metric.mem_closedBall.1 b2
      linarith
    simp only [Function.comp_apply]
    gcongr
  have := hdiff.add h1
  rw [zero_add] at this
  exact this.congr fun t => by simp only [Function.comp_apply, sub_add_cancel]

/-- On the contour `E = (it)^ξ (d + it)^{−ξ}`. -/
theorem Ef_cpt (M a om m t : ℝ) :
    Ef M a om m (cpt M a t) = Eh M a om m t * cexp (-(xiW M a om m * Complex.log (gap M a + I * t))) := by
  unfold Ef Sl Eh
  rw [cpt_sub_rp, cpt_sub_rm, ← Complex.exp_add]
  congr 1
  ring

theorem norm_inv_Eh_le (M a om m t : ℝ) : ‖(Eh M a om m t)⁻¹‖ ≤ ce M a om m := by
  unfold Eh ce
  rw [← Complex.exp_neg, ← mul_neg]
  refine norm_exp_xi_le M a om m ?_
  rw [Complex.neg_im, abs_neg, Complex.log_im]
  have := Complex.abs_arg_le_pi (I * t)
  linarith [Real.pi_pos]

/-- A continuous function on `(0, ∞)` that is bounded near `0` is bounded on `(0, 1]`. -/
theorem bdd_Ioc {f : ℝ → ℝ} {C : ℝ} (hf : ContinuousOn f (Ioi 0)) (hC : ∀ᶠ t in 𝓝[>] (0 : ℝ), f t ≤ C) :
    ∃ C' : ℝ, ∀ t, 0 < t → t ≤ 1 → f t ≤ C' := by
  obtain ⟨ε, hε, hb⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 hC
  have hε0 : 0 < ε := hε
  obtain ⟨B, hB⟩ := (isCompact_Icc (a := ε) (b := 1)).exists_bound_of_continuousOn
    (hf.mono fun t ht => hε0.trans_le ht.1)
  refine ⟨max C B, fun t ht ht1 => ?_⟩
  rcases lt_or_ge t ε with h1 | h1
  · exact (hb ⟨ht, h1⟩ : f t ≤ C).trans (le_max_left _ _)
  · exact ((le_abs_self _).trans (hB t ⟨h1, ht1⟩)).trans (le_max_right _ _)

end HorizonEnd

/-- **Step 2. The horizon end of the contour**, for `0 ≤ a < M`. For a solution that is purely ingoing at the horizon
(`Asymp atBot q T 0`, `q = ω − mΩ₊ ≠ 0`) and a continuation `R`, `P` of it, along the contour `r₊ + i t`, `t → 0⁺`: `R/(it)^ξ` has a limit
`L` that vanishes only if `T` does, `P − ξ d R → 0`, and `R`, `P` are bounded on `0 < t ≤ 1`. -/
theorem horizon_limits {M a : ℝ} (ha : 0 ≤ a) (h : a < M) {om m lam : ℝ} (hq : om - m * omp M a ≠ 0) {u u' : ℝ → ℂ} {T : ℂ}
    {R P : ℂ → ℂ} (hc : Continued M a om m lam u u' R P) (hm : Asymp atBot (om - m * omp M a) T 0 u u') :
    ∃ L : ℂ, (L = 0 → T = 0) ∧
      Tendsto (fun t : ℝ => R (cpt M a t) / Eh M a om m t) (𝓝[>] 0) (𝓝 L) ∧
      Tendsto (fun t : ℝ => P (cpt M a t) - xiW M a om m * gap M a * R (cpt M a t)) (𝓝[>] 0) (𝓝 0) ∧
      ∃ C : ℝ, ∀ t, 0 < t → t ≤ 1 → ‖R (cpt M a t)‖ + ‖P (cpt M a t)‖ ≤ C := by
  have hK : Kp M a om m ≠ 0 := by
    have := rp_pos' ha h
    rw [Kp_eq_omp ha h]; exact mul_ne_zero (by positivity) hq
  have hx0 : xiW M a om m * gap M a ≠ 0 := by
    rw [xiW_mul_gap ha h]; exact neg_ne_zero.2 (mul_ne_zero I_ne_zero (by exact_mod_cast hK))
  obtain ⟨c₀, hc0, hr⟩ := amp_real ha h hK hc hm
  have hY := amp_contour ha h hK hc hr
  have hA : Tendsto (fun t : ℝ => (amp M a om m R P (cpt M a t)).1) (𝓝[>] 0) (𝓝 (c₀ * T)) := (continuous_fst.tendsto _).comp hY
  have hB : Tendsto (fun t : ℝ => (amp M a om m R P (cpt M a t)).2) (𝓝[>] 0) (𝓝 0) := (continuous_snd.tendsto _).comp hY
  set x := xiW M a om m * gap M a with hx
  have eR : ∀ r : ℂ, R r = (amp M a om m R P r).1 * Ef M a om m r + (amp M a om m R P r).2 * Gf M a om m r := fun r => by
    have hEG := Ef_mul_Gf M a om m r
    unfold amp
    linear_combination (-(R r)) * hEG
  have eP : ∀ r : ℂ, P r = x * ((amp M a om m R P r).1 * Ef M a om m r - (amp M a om m R P r).2 * Gf M a om m r) := fun r => by
    have hEG := Ef_mul_Gf M a om m r
    have : x * (P r / x) = P r := mul_div_cancel₀ _ hx0
    unfold amp
    rw [← hx]
    linear_combination (-(P r)) * hEG - (Ef M a om m r * Gf M a om m r) * this
  have hBG := tendsto_mul_bdd (g := fun t : ℝ => Gf M a om m (cpt M a t)) hB (Eventually.of_forall fun t => norm_Gf_le M a om m _)
  have hJ : Tendsto (fun t : ℝ => cexp (-(xiW M a om m * Complex.log (gap M a + I * t)))) (𝓝[>] 0)
      (𝓝 (cexp (-(xiW M a om m * Complex.log (gap M a))))) := by
    have hs : (gap M a : ℂ) + I * ((0 : ℝ) : ℂ) ∈ slitPlane := by
      simpa using Complex.ofReal_mem_slitPlane.2 (gap_pos ha h)
    have c0 : ContinuousAt (fun t : ℝ => (gap M a : ℂ) + I * t) 0 := by fun_prop
    have c1 := (c0.clog hs).const_mul (xiW M a om m) |>.neg.cexp
    have : Tendsto (fun t : ℝ => cexp (-(xiW M a om m * Complex.log (gap M a + I * t)))) (𝓝 0)
        (𝓝 (cexp (-(xiW M a om m * Complex.log (gap M a + I * ((0 : ℝ) : ℂ)))))) := c1.tendsto
    rw [show (gap M a : ℂ) + I * ((0 : ℝ) : ℂ) = gap M a by simp] at this
    exact this.mono_left nhdsWithin_le_nhds
  refine ⟨c₀ * T * cexp (-(xiW M a om m * Complex.log (gap M a))), fun h0 => ?_, ?_, ?_, ?_⟩
  · simpa [hc0, Complex.exp_ne_zero] using h0
  · have := (hA.mul hJ).add
      (tendsto_mul_bdd hBG (Eventually.of_forall fun t : ℝ => norm_inv_Eh_le M a om m t))
    rw [add_zero] at this
    refine this.congr fun t => ?_
    have hE0 : Eh M a om m t ≠ 0 := Complex.exp_ne_zero _
    rw [eR, Ef_cpt]
    field_simp
  · have := hBG.const_mul (-(2 * x))
    rw [mul_zero] at this
    refine this.congr fun t => ?_
    rw [eP, eR (cpt M a t)]
    ring
  · have hcR : ContinuousOn (fun t : ℝ => ‖R (cpt M a t)‖ + ‖P (cpt M a t)‖) (Ioi 0) := fun t ht =>
      ((hc.contour_ode ha h ht).1.continuousAt.norm.add (hc.contour_ode ha h ht).2.continuousAt.norm).continuousWithinAt
    refine bdd_Ioc hcR (C := (1 + ‖x‖) * ((‖c₀ * T‖ + 1 + 1) * ce M a om m)) ?_
    filter_upwards [hA.norm.eventually (gt_mem_nhds (lt_add_one _)), hB.norm.eventually (gt_mem_nhds (by simp : ‖(0 : ℂ)‖ < 1))]
      with t h1 h2
    have hE := norm_Ef_le M a om m (cpt M a t)
    have hG := norm_Gf_le M a om m (cpt M a t)
    have p1 := mul_le_mul h1.le hE (norm_nonneg _) (by positivity)
    have p2 := mul_le_mul h2.le hG (norm_nonneg _) zero_le_one
    rw [← norm_mul] at p1 p2
    have q1 := norm_add_le ((amp M a om m R P (cpt M a t)).1 * Ef M a om m (cpt M a t))
      ((amp M a om m R P (cpt M a t)).2 * Gf M a om m (cpt M a t))
    have q2 := norm_sub_le ((amp M a om m R P (cpt M a t)).1 * Ef M a om m (cpt M a t))
      ((amp M a om m R P (cpt M a t)).2 * Gf M a om m (cpt M a t))
    rw [← eR] at q1
    have q3 : ‖P (cpt M a t)‖ ≤ ‖x‖ * ((‖c₀ * T‖ + 1 + 1) * ce M a om m) := by
      rw [eP, norm_mul]; gcongr; linarith
    linarith

end RH.GravityLaw.Greybody.Whiting
