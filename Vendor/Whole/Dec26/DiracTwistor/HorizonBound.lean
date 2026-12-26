import Vendor.Whole.Dec26.DiracTwistor.ChargedElectron

/-!
# A horizon lets no electron stay

Tom, 2026-12-26: "that should tell you exactly about alpha", on the bound electron.

`BoundPainleve.lean` and `BoundZero.lean` are about the angular equation for an electron with less energy than its rest mass. Whether such an electron stays is decided by the radial pair. Around a hole with a horizon it does not.

* **`horizon_none`**: `a² < M²`. A wave of a real energy that solves the radial pair, with or without a charge on the hole, and has a finite size beside the horizon, is zero. It does not matter whether `ω < μ`.
* **`hole_holds_none`**: so for every value of the electron's constant there is no state of finite size around the hole, and none sits on the zeros of `bound_vanishes`.
* `no_horizon`: when the spin is larger than the mass, `M² < a²`, there is no horizon: `Δ > 0` everywhere, and the proof has nothing to hold on to.

**What it teaches.** The hole takes in what it does not let out. `|R₋|² − Δ|R₊|²` is what flows through a sphere, and it is the same at every `r`. If something flows, it flows into the horizon for ever, and the wave there is not finite. If nothing
flows, the two waves have the same size, and then neither can die away at the horizon. An electron can be held for good only by something with no horizon. That is where `α` decides (`ChargedElectron.lean`).

**Triviality check.** The size used is `(|R₋|² + Δ|R₊|²)/Δ` beside the horizon, the density of the electron on a slice of constant time up to factors that stay between two positive numbers there. That is a reading; the theorem is about the integral
as written. The integral is asked to be finite only on `r₊ < r < R`, so nothing is assumed far away. The result is known for the charged spinning hole (Finster, Kamran, Smoller and Yau, arXiv:gr-qc/9905047); new here is the proof in Lean from
the tree's radial pair, one wave at a time.

What is not here: a sum of infinitely many waves; how long an electron with `ω < μ` lasts before it falls in; the hole at `a² = M²`; the charge's own pull on the metric, `Q²` in `Δ`.
-/

set_option autoImplicit false

noncomputable section

namespace RH.DiracTwistor

open Set Filter Topology MeasureTheory RH.GravityLaw RH.GravityLaw.Horizon RH.KerrComplexTime
open scoped ComplexConjugate

variable {M a α ω κ μ ℓ : ℝ} {Rm Rp : ℝ → ℂ}

theorem horizon_factor (h : a ^ 2 < M ^ 2) (r : ℝ) : Del M a r = (r - rm M a) * (r - rp M a) := by
  have hs : D M a ^ 2 = M ^ 2 - a ^ 2 := Real.sq_sqrt (by linarith)
  unfold Del rp rm; linear_combination hs

theorem horizon_gap (h : a ^ 2 < M ^ 2) : rm M a < rp M a := by
  have hs : 0 < D M a := Real.sqrt_pos.2 (by linarith)
  unfold rp rm; linarith

theorem horizon_pos (h : a ^ 2 < M ^ 2) {r : ℝ} (hr : rp M a < r) : 0 < Del M a r := by
  rw [horizon_factor h]; have := horizon_gap h; exact mul_pos (by linarith) (by linarith)

/-- Nothing that is at least `g/(r − c)` has a finite integral beside `c`. -/
theorem not_finite_beside {f : ℝ → ℝ} {c d g : ℝ} (hd : c < d) (hg : 0 < g) (h : ∀ r ∈ Ioo c d, g / (r - c) ≤ f r) : ¬IntegrableOn f (Ioo c d) := fun hf => by
  have h1 : IntegrableOn (fun r : ℝ => g / (r - c)) (Ioo c d) := by
    refine Integrable.mono' hf (measurable_const.div (measurable_id.sub_const c)).aestronglyMeasurable ((ae_restrict_iff' measurableSet_Ioo).2 (Eventually.of_forall fun r hr => ?_))
    rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg hg.le (by linarith [hr.1]))]
    exact h r hr
  have h2 : IntegrableOn (fun r : ℝ => (r - c)⁻¹) (Ioo c d) := by
    refine (h1.const_mul g⁻¹).congr (Eventually.of_forall fun r => ?_)
    show g⁻¹ * (g / (r - c)) = (r - c)⁻¹
    field_simp
  rcases intervalIntegrable_sub_inv_iff.1 ((intervalIntegrable_iff_integrableOn_Ioo_of_le hd.le).2 h2) with h3 | h3
  · exact hd.ne h3
  · exact h3 left_mem_uIcc

/-- The exchange between the two radial waves. -/
def swapRate (μ ℓ : ℝ) (Rm Rp : ℝ → ℂ) (r : ℝ) : ℝ :=
  2 * ((Rm r).re * (μ * r * (Rp r).re - ℓ * (Rp r).im) + (Rm r).im * (μ * r * (Rp r).im + ℓ * (Rp r).re))

theorem size_m {r : ℝ} (hD : 0 < Del M a r) (d : DifferentiableAt ℝ Rm r) (e : radC0 M a α ω κ Rm r = (μ * (r : ℝ) + Complex.I * ℓ) * Rp r) :
    HasDerivAt (fun x => ‖Rm x‖ ^ 2) (swapRate μ ℓ Rm Rp r) r := by
  have h := d.hasDerivAt.norm_sq
  refine h.congr_deriv ?_
  have hD' : ((Del M a r : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hD.ne'
  have e' : deriv Rm r = Complex.I * ((((r ^ 2 + a ^ 2) * ω - a * κ + α * r) / Del M a r : ℝ) : ℂ) * Rm r + ((μ * r : ℝ) + Complex.I * ℓ) * Rp r := by
    rw [radC0, rad0] at e
    push_cast
    linear_combination e
  rw [Complex.inner, e', swapRate]
  simp only [Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im, Complex.conj_re, Complex.conj_im, Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im]
  ring

theorem size_p {r : ℝ} (hD : 0 < Del M a r) (d : DifferentiableAt ℝ Rp r) (e : radC1 M a α ω κ Rp r = (μ * (r : ℝ) - Complex.I * ℓ) * Rm r) :
    HasDerivAt (fun x => Del M a x * ‖Rp x‖ ^ 2) (swapRate μ ℓ Rm Rp r) r := by
  have hd : HasDerivAt (fun x => Del M a x) (2 * r - 2 * M) r := by
    have h1 : HasDerivAt (fun x : ℝ => x ^ 2 - 2 * M * x + a ^ 2) (2 * r - 2 * M) r := by
      simpa using ((hasDerivAt_pow 2 r).sub ((hasDerivAt_id' r).const_mul (2 * M))).add_const (a ^ 2)
    exact h1
  have h := hd.mul d.hasDerivAt.norm_sq
  refine h.congr_deriv ?_
  have hD' : ((Del M a r : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hD.ne'
  have e' : ((Del M a r : ℝ) : ℂ) * deriv Rp r = -(Complex.I * (((r ^ 2 + a ^ 2) * ω - a * κ + α * r : ℝ) : ℂ) * Rp r) - ((r - M : ℝ) : ℂ) * Rp r + ((μ * r : ℝ) - Complex.I * ℓ) * Rm r := by
    rw [radC1, rad1] at e
    field_simp at e
    push_cast
    linear_combination e
  have e1 := congrArg Complex.re e'
  have e2 := congrArg Complex.im e'
  simp only [Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.neg_re, Complex.neg_im, Complex.I_re, Complex.I_im,
    Complex.ofReal_re, Complex.ofReal_im] at e1 e2
  rw [Complex.inner, swapRate, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  simp only [Complex.mul_re, Complex.conj_re, Complex.conj_im]
  linear_combination 2 * (Rp r).re * e1 + 2 * (Rp r).im * e2

/-- The exchange is at most twice the size of its coefficient times the two waves. -/
theorem swapRate_le (r : ℝ) : swapRate μ ℓ Rm Rp r ≤ 2 * (|μ * r| + |ℓ|) * (‖Rm r‖ * ‖Rp r‖) := by
  have e : swapRate μ ℓ Rm Rp r = 2 * (conj (Rm r) * (((μ * r : ℝ) + Complex.I * ℓ) * Rp r)).re := by
    rw [swapRate]
    simp only [Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im, Complex.conj_re, Complex.conj_im, Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im]
    ring
  have h1 := Complex.re_le_norm (conj (Rm r) * (((μ * r : ℝ) + Complex.I * ℓ) * Rp r))
  have h2 : ‖(((μ * r : ℝ) : ℂ) + Complex.I * ℓ)‖ ≤ |μ * r| + |ℓ| := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs]
  rw [norm_mul, norm_mul, RCLike.norm_conj] at h1
  have h3 := mul_le_mul_of_nonneg_right h2 (mul_nonneg (norm_nonneg (Rm r)) (norm_nonneg (Rp r)))
  rw [e]
  nlinarith

/-- **A horizon lets no electron stay.** Around a hole with a horizon, `a² < M²`, with or without a charge: a wave of a real energy `ω`, bound or not, that solves the radial pair and has a finite size beside the horizon is zero. -/
theorem horizon_none (h : a ^ 2 < M ^ 2) (dm : ∀ r, rp M a < r → DifferentiableAt ℝ Rm r) (dp : ∀ r, rp M a < r → DifferentiableAt ℝ Rp r)
    (e0 : ∀ r, rp M a < r → radC0 M a α ω κ Rm r = (μ * (r : ℝ) + Complex.I * ℓ) * Rp r) (e1 : ∀ r, rp M a < r → radC1 M a α ω κ Rp r = (μ * (r : ℝ) - Complex.I * ℓ) * Rm r)
    {R : ℝ} (hR : rp M a < R) (fin : IntegrableOn (fun r => (‖Rm r‖ ^ 2 + Del M a r * ‖Rp r‖ ^ 2) / Del M a r) (Ioo (rp M a) R)) :
    ∀ r, rp M a < r → Rm r = 0 ∧ Rp r = 0 := by
  set c := rp M a with hc
  have hgap : 0 < c - rm M a := by have := horizon_gap h; linarith
  have hD : ∀ r, c < r → 0 < Del M a r := fun r hr => horizon_pos h hr
  have hGd : ∀ r, c < r → HasDerivAt (fun x => ‖Rm x‖ ^ 2) (swapRate μ ℓ Rm Rp r) r := fun r hr => size_m (hD r hr) (dm r hr) (e0 r hr)
  have hPd : ∀ r, c < r → HasDerivAt (fun x => Del M a x * ‖Rp x‖ ^ 2) (swapRate μ ℓ Rm Rp r) r := fun r hr => size_p (hD r hr) (dp r hr) (e1 r hr)
  -- a lower bound beside the horizon is impossible
  have key : ∀ g r₁, 0 < g → c < r₁ → (∀ r, c < r → r < r₁ → g ≤ ‖Rm r‖ ^ 2 + Del M a r * ‖Rp r‖ ^ 2) → False := fun g r₁ hg hr₁ hlow => by
    set d := min R r₁ with hd
    have hcd : c < d := lt_min hR hr₁
    have hW : 0 < d - rm M a := by linarith
    refine not_finite_beside hcd (div_pos hg hW) (fun r hr => ?_) (fin.mono_set (Ioo_subset_Ioo_right (min_le_left _ _)))
    have hr0 : 0 < r - c := by linarith [hr.1]
    have hDr := hD r hr.1
    have h1 : Del M a r ≤ (d - rm M a) * (r - c) := by
      rw [horizon_factor h]; exact mul_le_mul_of_nonneg_right (by linarith [hr.2]) hr0.le
    rw [div_div]
    exact div_le_div₀ (by positivity) (hlow r hr.1 (hr.2.trans_le (min_le_right _ _))) hDr h1
  -- the difference of the two sizes does not depend on `r`
  have hF : ∀ r r', c < r → c < r' → ‖Rm r‖ ^ 2 - Del M a r * ‖Rp r‖ ^ 2 = ‖Rm r'‖ ^ 2 - Del M a r' * ‖Rp r'‖ ^ 2 := fun r r' hr hr' =>
    isOpen_Ioi.is_const_of_deriv_eq_zero (s := Ioi c) (f := fun x => ‖Rm x‖ ^ 2 - Del M a x * ‖Rp x‖ ^ 2) isPreconnected_Ioi
      (fun x hx => ((hGd x hx).sub (hPd x hx)).differentiableAt.differentiableWithinAt) (fun x hx => by
        have h2 := ((hGd x hx).sub (hPd x hx)).deriv
        rw [sub_self] at h2
        exact h2) hr hr'
  -- so the two sizes are equal
  have hEq : ∀ r, c < r → ‖Rm r‖ ^ 2 = Del M a r * ‖Rp r‖ ^ 2 := fun r₁ hr₁ => by
    by_contra hne
    refine key |‖Rm r₁‖ ^ 2 - Del M a r₁ * ‖Rp r₁‖ ^ 2| r₁ (abs_pos.2 (sub_ne_zero.2 hne)) hr₁ fun r hr _ => ?_
    rw [← hF r r₁ hr hr₁]
    have h1 := sq_nonneg ‖Rm r‖
    have h2 : 0 ≤ Del M a r * ‖Rp r‖ ^ 2 := mul_nonneg (hD r hr).le (sq_nonneg _)
    rw [abs_le]; constructor <;> linarith
  -- and near the horizon neither can shrink to nothing
  have hzero : ∀ r, c < r → ‖Rm r‖ ^ 2 = 0 := fun r₁ hr₁ => by
    by_contra hne
    have hpos : 0 < ‖Rm r₁‖ ^ 2 := lt_of_le_of_ne (sq_nonneg _) (Ne.symm hne)
    set B : ℝ := |μ| * (|c| + |r₁|) + |ℓ| with hB
    have hB0 : 0 ≤ B := by positivity
    set C : ℝ := 2 * B / √(c - rm M a) with hC
    have hC0 : 0 ≤ C := by positivity
    let H : ℝ → ℝ := fun r => ‖Rm r‖ ^ 2 * Real.exp (-(2 * C) * √(r - c))
    have hHd : ∀ r, c < r → HasDerivAt H (swapRate μ ℓ Rm Rp r * Real.exp (-(2 * C) * √(r - c)) + ‖Rm r‖ ^ 2 * (Real.exp (-(2 * C) * √(r - c)) * (-(2 * C) * (1 / (2 * √(r - c)))))) r := fun r hr => by
      have h1 : HasDerivAt (fun x : ℝ => √(x - c)) (1 / (2 * √(r - c))) r := ((hasDerivAt_id' r).sub_const c).sqrt (sub_pos.2 hr).ne'
      exact (hGd r hr).mul (h1.const_mul (-(2 * C))).exp
    have hHn : ∀ r, c < r → r ≤ r₁ → deriv H r ≤ 0 := fun r hr hr' => by
      rw [(hHd r hr).deriv]
      have hs0 : 0 < √(r - c) := Real.sqrt_pos.2 (by linarith)
      have hg0 : 0 < √(c - rm M a) := Real.sqrt_pos.2 hgap
      have hDr := hD r hr
      have hp : √(Del M a r) * ‖Rp r‖ = ‖Rm r‖ := by
        rw [← Real.sqrt_sq (norm_nonneg (Rp r)), ← Real.sqrt_mul hDr.le, ← hEq r hr, Real.sqrt_sq (norm_nonneg _)]
      have hsD : √(c - rm M a) * √(r - c) ≤ √(Del M a r) := by
        rw [← Real.sqrt_mul hgap.le, horizon_factor h]
        exact Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right (by linarith) (by linarith))
      have hrB : |μ * r| + |ℓ| ≤ B := by
        have : |r| ≤ |c| + |r₁| := by
          rw [abs_le]; constructor
          · linarith [neg_abs_le c, abs_nonneg r₁]
          · linarith [le_abs_self r₁, abs_nonneg c]
        rw [abs_mul, hB]
        linarith [mul_le_mul_of_nonneg_left this (abs_nonneg μ)]
      have h1 : swapRate μ ℓ Rm Rp r ≤ 2 * B * (‖Rm r‖ * ‖Rp r‖) :=
        (swapRate_le r).trans (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
      have h2 : ‖Rp r‖ * (√(c - rm M a) * √(r - c)) ≤ ‖Rm r‖ := by
        rw [← hp, mul_comm (√(Del M a r))]; exact mul_le_mul_of_nonneg_left hsD (norm_nonneg _)
      have h3 : 2 * B * (‖Rm r‖ * ‖Rp r‖) ≤ ‖Rm r‖ ^ 2 * (C * (1 / √(r - c))) := by
        have h4 : ‖Rp r‖ ≤ ‖Rm r‖ / (√(c - rm M a) * √(r - c)) := (le_div_iff₀ (by positivity)).2 h2
        calc 2 * B * (‖Rm r‖ * ‖Rp r‖) ≤ 2 * B * (‖Rm r‖ * (‖Rm r‖ / (√(c - rm M a) * √(r - c)))) := by gcongr
          _ = ‖Rm r‖ ^ 2 * (C * (1 / √(r - c))) := by rw [hC]; field_simp
      have h5 : swapRate μ ℓ Rm Rp r * Real.exp (-(2 * C) * √(r - c)) + ‖Rm r‖ ^ 2 * (Real.exp (-(2 * C) * √(r - c)) * (-(2 * C) * (1 / (2 * √(r - c))))) =
          (swapRate μ ℓ Rm Rp r - ‖Rm r‖ ^ 2 * (C * (1 / √(r - c)))) * Real.exp (-(2 * C) * √(r - c)) := by field_simp; ring
      rw [h5]
      exact mul_nonpos_of_nonpos_of_nonneg (by linarith) (Real.exp_pos _).le
    have hanti : AntitoneOn H (Ioc c r₁) := antitoneOn_of_deriv_nonpos (convex_Ioc c r₁) (fun x hx => (hHd x hx.1).continuousAt.continuousWithinAt)
      (fun x hx => by rw [interior_Ioc] at hx; exact (hHd x hx.1).differentiableAt.differentiableWithinAt) (fun x hx => by rw [interior_Ioc] at hx; exact hHn x hx.1 hx.2.le)
    refine key (H r₁) r₁ (mul_pos hpos (Real.exp_pos _)) hr₁ fun r hr hr' => ?_
    have h1 : H r₁ ≤ H r := hanti ⟨hr, hr'.le⟩ ⟨hr₁, le_rfl⟩ hr'.le
    have h2 : H r ≤ ‖Rm r‖ ^ 2 := mul_le_of_le_one_right (sq_nonneg _) (Real.exp_le_one_iff.2 (by have := mul_nonneg hC0 (Real.sqrt_nonneg (r - c)); linarith))
    have h3 : 0 ≤ Del M a r * ‖Rp r‖ ^ 2 := mul_nonneg (hD r hr).le (sq_nonneg _)
    linarith
  intro r hr
  have h1 := hzero r hr
  have h2 := hEq r hr
  rw [h1] at h2
  have h3 : ‖Rp r‖ ^ 2 = 0 := (mul_eq_zero.1 h2.symm).resolve_left (hD r hr).ne'
  exact ⟨norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 h1), norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 h3)⟩

/-- **A spinning hole holds no electron**: for every value `l` of the electron's constant, at every real energy. -/
theorem hole_holds_none (h : a ^ 2 < M ^ 2) {k : ℝ} {m : ℕ} (hk : |k| = m + 1 / 2) {l : ℂ} {Sm Sp : ℝ → ℂ} (hA : AngSol a ω k μ l Sm Sp)
    (dm : ∀ r, rp M a < r → DifferentiableAt ℝ Rm r) (dp : ∀ r, rp M a < r → DifferentiableAt ℝ Rp r)
    (e0 : ∀ r, rp M a < r → radC0 M a α ω k Rm r = (μ * (r : ℝ) + Complex.I * l) * Rp r) (e1 : ∀ r, rp M a < r → radC1 M a α ω k Rp r = (μ * (r : ℝ) - Complex.I * l) * Rm r)
    {R : ℝ} (hR : rp M a < R) (fin : IntegrableOn (fun r => (‖Rm r‖ ^ 2 + Del M a r * ‖Rp r‖ ^ 2) / Del M a r) (Ioo (rp M a) R)) :
    ∀ r, rp M a < r → Rm r = 0 ∧ Rp r = 0 := by
  obtain ⟨j, rfl⟩ := (allValue_iff hk a ω μ l).1 ⟨Sm, Sp, hA⟩
  exact horizon_none h dm dp e0 e1 hR fin

/-- With more spin than mass there is no horizon. -/
theorem no_horizon (h : M ^ 2 < a ^ 2) (r : ℝ) : 0 < Del M a r := by unfold Del; nlinarith [sq_nonneg (r - M)]

end RH.DiracTwistor
