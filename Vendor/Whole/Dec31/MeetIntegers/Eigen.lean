import Vendor.Whole.Dec31.WeilGap.Gap

/-!
# The zeros as eigenvalues of a unitary flow, with the Weil form as the inner product

Tom, 2026-12-31: "make the zeros eigenvalues with a positive inner product".

`OneSpace.lean` has the zeros as notes the line loses: absorbed. Here they are emitted. The Hilbert space is `ℓ²` over the zeros of `ξ`. A window `g` of the Weil form (smooth, even, in `[−log x/2, log x/2]`) goes to the sequence of its values at the zeros, `√m_ρ ĝ(γ_ρ)` (`toH`).

* **`norm_sq_toH`**: the squared norm of `toH g` is the Weil form `W_x(g)`, the geometric side: the two poles, less the infinite place, less the primes. So the Weil form is the inner product of a Hilbert space.
* **`weilForm_definite`**: and it is positive definite on windows: `W_x(g) = 0` only when `∫ g² = 0`. By the tree's count of distinct ordinates (Zeta23's Theorem A) and the injectivity of the cosine transform (`RH.WeilGap`).
* **`flow`**, `norm_flow`, `flow_add`: the flow turns the coordinate of each zero `½ + iγ` by `e^{iγt}`. It is unitary and a group in `t`.
* **`eigen_single`**, **`eigen_iff`**: its eigenvalues are exactly the zeros: `flow t v = e^{iλt} v` for every `t`, with `v ≠ 0`, if and only if `½ + iλ` is a zero of `ξ`; the eigenvector is the coordinate of the zero, and the weight of a window on it is `√m_ρ` times its value there (`toH_apply`).

**Where RH enters.** Every zero is `½ + iγ` with `γ` real (`RH.SorryFill.TowerLimitClosed.eq_half_add`, from the proved `RH.riemann_hypothesis`). That is what makes each term of the Weil form a square, so the form positive, so `toH` an isometry. Weil's criterion runs the other way: positivity of the form gives RH. Here RH is proved, and the construction is its consequence.

**What this is not.** The flow is defined on the zeros' side. On windows it would be the translation of the line, but windows are even and a translate is not; so the translates are not shown to act. And the windows are not shown to be dense in the space: this is the space on which the Weil form is a norm, not yet shown to be its completion.
-/

set_option autoImplicit false

noncomputable section

namespace RH.MeetIntegers

open MeasureTheory Set Filter Topology Complex RH.Thesis
open RiemannHypothesis.Xi (XiZeros xiDivisor)

/-- The zeros of `ξ`. -/
abbrev Z : Type := XiZeros

/-- **The Hilbert space**: square-summable families over the zeros. -/
abbrev H : Type := lp (fun _ : Z => ℂ) 2

/-- The multiplicity of a zero. -/
def mult (ρ : Z) : ℝ := (xiDivisor ρ.val : ℝ)

theorem mult_pos (ρ : Z) : 0 < mult ρ := by
  have := RiemannHypothesis.xiDivisor_pos_of_zero ρ.property
  unfold mult; exact_mod_cast this

/-- The ordinate of a zero. -/
def ord (ρ : Z) : ℝ := ρ.val.im

theorem two_toReal : (2 : ENNReal).toReal = 2 := by norm_num

/-- The Weil form is a sum of `m ĝ(γ)²` over the zeros. -/
theorem weil_sum {x : ℝ} (hx : 1 < x) {g : ℝ → ℝ} (hg : IsWindow x g) : HasSum (fun ρ : Z => mult ρ * cosTransform g (ord ρ) ^ 2) (weilForm x g) := by
  obtain ⟨hsum, heq⟩ := RiemannHypothesis.Assembly.explicit_formula_windows_weighted x hx g (RH.WeilGap.layoutWindow hg)
  rw [RH.WeilGap.layout_weilForm] at heq
  have e : ∀ ρ : Z, (xiDivisor ρ.val : ℝ) * (RiemannHypothesis.ExplicitFormulaWindows.zeroTransform g ρ.val).re = mult ρ * cosTransform g (ord ρ) ^ 2 :=
    fun ρ => RH.SorryFill.TowerLimitClosed.term_eq (RH.WeilGap.layoutWindow hg) ρ
  simp only [e] at hsum heq
  rw [heq]; exact hsum.hasSum

/-- A window, as a family over the zeros. -/
def toFun (g : ℝ → ℝ) (ρ : Z) : ℂ := ((Real.sqrt (mult ρ) * cosTransform g (ord ρ) : ℝ) : ℂ)

theorem norm_toFun_sq (g : ℝ → ℝ) (ρ : Z) : ‖toFun g ρ‖ ^ (2 : ℝ) = mult ρ * cosTransform g (ord ρ) ^ 2 := by
  rw [toFun, Complex.norm_real, Real.norm_eq_abs, Real.rpow_two, sq_abs, mul_pow, Real.sq_sqrt (mult_pos ρ).le]

/-- **A window as a vector of the Hilbert space.** -/
def toH {x : ℝ} (hx : 1 < x) {g : ℝ → ℝ} (hg : IsWindow x g) : H :=
  ⟨toFun g, (memℓp_gen_iff (by rw [two_toReal]; norm_num)).2 (by rw [two_toReal]; simp only [norm_toFun_sq]; exact (weil_sum hx hg).summable)⟩

theorem toH_apply {x : ℝ} (hx : 1 < x) {g : ℝ → ℝ} (hg : IsWindow x g) (ρ : Z) : toH hx hg ρ = ((Real.sqrt (mult ρ) * cosTransform g (ord ρ) : ℝ) : ℂ) := rfl

/-- **The Weil form is the squared norm.** -/
theorem norm_sq_toH {x : ℝ} (hx : 1 < x) {g : ℝ → ℝ} (hg : IsWindow x g) : ‖toH hx hg‖ ^ 2 = weilForm x g := by
  have h := lp.norm_rpow_eq_tsum (p := 2) (by rw [two_toReal]; norm_num) (toH hx hg)
  rw [two_toReal, Real.rpow_two] at h
  rw [h, ← (weil_sum hx hg).tsum_eq]
  exact tsum_congr fun ρ => by rw [← norm_toFun_sq]; rfl

/-- **It is positive definite on windows**: `W_x(g) = 0` only for `∫ g² = 0`. -/
theorem weilForm_definite {x : ℝ} (hx : 1 < x) {g : ℝ → ℝ} (hg : IsWindow x g) (h0 : weilForm x g = 0) : ∫ w, g w ^ 2 = 0 := by
  have hc : Continuous g := hg.smooth.continuous
  have hcs : HasCompactSupport g := HasCompactSupport.intro (isCompact_closedBall 0 (Real.log x / 2)) fun w hw => hg.support w (by
    rw [Metric.mem_closedBall, Real.dist_eq, sub_zero, not_le] at hw; exact hw)
  have hz : ∀ γ ∈ RH.WeilGap.Ordinates, cosTransform g γ = 0 := fun γ hγ => by
    have := RH.WeilGap.term_le_weilForm hx hg hγ.2
    rw [h0] at this
    exact pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm this (sq_nonneg _))
  have hall := RH.WeilGap.cosTransform_eq_zero_of_ordinates RH.WeilGap.ordinatesSuperlinear (hc.integrable_of_hasCompactSupport hcs) hg.support hz
  exact RH.WeilGap.integral_sq_eq_zero_of_cosTransform (hc.memLp_of_hasCompactSupport hcs) hg.even hg.support hall

/-! ## The flow -/

theorem norm_phase (γ t : ℝ) : ‖Complex.exp ((γ * t : ℝ) * I)‖ = 1 := Complex.norm_exp_ofReal_mul_I _

/-- **The flow**: it turns the coordinate of the zero `½ + iγ` by `e^{iγt}`. -/
def flow (t : ℝ) (a : H) : H :=
  ⟨fun ρ => Complex.exp ((ord ρ * t : ℝ) * I) * a ρ, (memℓp_gen_iff (by rw [two_toReal]; norm_num)).2 (by
    have h := (memℓp_gen_iff (p := 2) (by rw [two_toReal]; norm_num)).1 a.2
    simpa only [norm_mul, norm_phase, one_mul] using h)⟩

theorem flow_apply (t : ℝ) (a : H) (ρ : Z) : flow t a ρ = Complex.exp ((ord ρ * t : ℝ) * I) * a ρ := rfl

/-- **It is unitary.** -/
theorem norm_flow (t : ℝ) (a : H) : ‖flow t a‖ = ‖a‖ := by
  have h1 := lp.norm_rpow_eq_tsum (p := 2) (by rw [two_toReal]; norm_num) (flow t a)
  have h2 := lp.norm_rpow_eq_tsum (p := 2) (by rw [two_toReal]; norm_num) a
  have e : ‖flow t a‖ ^ (2 : ENNReal).toReal = ‖a‖ ^ (2 : ENNReal).toReal := by
    rw [h1, h2]; exact tsum_congr fun ρ => by rw [flow_apply, norm_mul, norm_phase, one_mul]
  rw [two_toReal] at e
  exact (Real.rpow_left_injOn (by norm_num : (2 : ℝ) ≠ 0) |>.eq_iff (norm_nonneg _) (norm_nonneg _)).1 e

/-- **It is a group in `t`.** -/
theorem flow_add (s t : ℝ) (a : H) : flow (s + t) a = flow s (flow t a) := by
  ext ρ
  simp only [flow_apply, ← mul_assoc, ← Complex.exp_add]
  congr 2; push_cast; ring

theorem flow_zero (a : H) : flow 0 a = a := by
  ext ρ; simp [flow_apply]

/-! ## Its eigenvalues are the zeros -/

noncomputable instance : DecidableEq Z := Classical.decEq _

/-- The coordinate of a zero. -/
def basis (ρ : Z) : H := lp.single 2 ρ (1 : ℂ)

/-- **The coordinate of a zero is an eigenvector.** -/
theorem eigen_single (ρ : Z) (t : ℝ) : flow t (basis ρ) = Complex.exp ((ord ρ * t : ℝ) * I) • basis ρ := by
  ext σ
  rw [flow_apply, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, basis, lp.single_apply]
  by_cases h : σ = ρ
  · subst h; simp
  · simp [Pi.single_apply, h]

theorem phase_eq {γ l : ℝ} (h : ∀ t : ℝ, Complex.exp ((γ * t : ℝ) * I) = Complex.exp ((l * t : ℝ) * I)) : γ = l := by
  by_contra hne
  have hd : γ - l ≠ 0 := sub_ne_zero.2 hne
  have h1 := h (Real.pi / (γ - l))
  have h2 : Complex.exp (((γ - l) * (Real.pi / (γ - l)) : ℝ) * I) = 1 := by
    have e : ((γ - l) * (Real.pi / (γ - l)) : ℝ) = γ * (Real.pi / (γ - l)) - l * (Real.pi / (γ - l)) := by ring
    rw [e, Complex.ofReal_sub, sub_mul, Complex.exp_sub, h1, div_self (Complex.exp_ne_zero _)]
  rw [mul_div_cancel₀ _ hd, Complex.exp_pi_mul_I] at h2
  norm_num at h2

/-- **The eigenvalues of the flow are exactly the zeros**: `flow t v = e^{iλt} v` for every `t`, with `v ≠ 0`, exactly when `½ + iλ` is a zero of `ξ`. -/
theorem eigen_iff (l : ℝ) : (∃ v : H, v ≠ 0 ∧ ∀ t, flow t v = Complex.exp ((l * t : ℝ) * I) • v) ↔ RiemannHypothesis.Xi.xi (1 / 2 + (l : ℂ) * I) = 0 := by
  constructor
  · rintro ⟨v, hv, h⟩
    obtain ⟨ρ, hρ⟩ : ∃ ρ, v ρ ≠ 0 := by
      by_contra hc; push Not at hc; exact hv (lp.ext (funext hc))
    have hγ : ord ρ = l := phase_eq fun t => by
      have h1 := congrArg (fun w : H => w ρ) (h t)
      simp only [flow_apply, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul] at h1
      exact mul_right_cancel₀ hρ h1
    have e := RH.SorryFill.TowerLimitClosed.eq_half_add ρ
    rw [show ρ.val.im = l from hγ] at e
    rw [← e]; exact ρ.property
  · intro h
    let ρ : Z := ⟨_, h⟩
    have hγ : ord ρ = l := by simp [ord, ρ]
    refine ⟨basis ρ, fun h0 => ?_, fun t => by rw [eigen_single, hγ]⟩
    have := congrArg (fun w : H => w ρ) h0
    simp [basis, lp.single_apply] at this

end RH.MeetIntegers

end

#print axioms RH.MeetIntegers.norm_sq_toH
#print axioms RH.MeetIntegers.weilForm_definite
#print axioms RH.MeetIntegers.norm_flow
#print axioms RH.MeetIntegers.flow_add
#print axioms RH.MeetIntegers.eigen_single
#print axioms RH.MeetIntegers.eigen_iff
