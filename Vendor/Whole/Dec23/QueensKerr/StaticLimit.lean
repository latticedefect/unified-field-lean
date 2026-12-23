import Vendor.Whole.Dec23.QueensKerr.OblateSurface
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Algebra.Order.Ring.Pow
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Analysis.Calculus.ContDiff.Polynomial

/-!
# The radius of the ergosurface of an equal-spin hole

The hole with `k + 1` equal spins `a` and outer horizon `R` (`a² ≤ (2k + 1) R²`, equality at the extremal spin) has mass parameter
`mpMass k R a = (R² + a²)^(k+1)/R`. Its static limit is `statF r = a² sin²θ` with `statF r = r² + a² − μ r/(r² + a²)ᵏ`; for `k ≥ 1`
the root `r` has no closed form.

* `statF_strictMonoOn`, `exists_statF`: `statF` increases on `[R, ∞)` from `0` past `a²`, so the outer root exists and is unique at
  every latitude: `ergoRad`, with `ergoRad_spec` and `ergoRad_unique`.
* `exists_smooth_radius`: it extends to a `C²` function past both poles, at the extremal spin too, where `statF` is the square of a
  smooth function with slope `√(2k + 1)` at the horizon (`exists_root_extremal`).

On the proof path: the radius along which `MyersPerryErgo.lean` integrates the ergosurface's curvature in every even dimension.
-/

set_option autoImplicit false

noncomputable section

namespace RH.QueensKerr

open Real Set Filter Topology

/-- The mass parameter of the hole with `k + 1` equal spins `a` and a horizon at `R`: `(R² + a²)^(k+1) = μ R`. -/
def mpMass (k : ℕ) (R a : ℝ) : ℝ := (R ^ 2 + a ^ 2) ^ (k + 1) / R

/-- `r² + a² − μ r/(r² + a²)ᵏ`, which is `a² sin²θ` on the ergosurface and `0` on the horizon. -/
def statF (k : ℕ) (R a r : ℝ) : ℝ := r ^ 2 + a ^ 2 - mpMass k R a * r / (r ^ 2 + a ^ 2) ^ k

/-- Its derivative. -/
def statF' (k : ℕ) (R a r : ℝ) : ℝ := 2 * r - mpMass k R a * (r ^ 2 + a ^ 2 - 2 * k * r ^ 2) / (r ^ 2 + a ^ 2) ^ (k + 1)

variable {k : ℕ} {R a : ℝ}

theorem mpMass_mul (k : ℕ) (hR : 0 < R) (a : ℝ) : mpMass k R a * R = (R ^ 2 + a ^ 2) ^ (k + 1) := by
  unfold mpMass; field_simp

theorem mpMass_pos (k : ℕ) (hR : 0 < R) (a : ℝ) : 0 < mpMass k R a := by unfold mpMass; positivity

theorem hasDerivAt_statF (ha : 0 < a) (r : ℝ) : HasDerivAt (statF k R a) (statF' k R a r) r := by
  have hB : 0 < r ^ 2 + a ^ 2 := by positivity
  have h1 : HasDerivAt (fun s : ℝ => s ^ 2 + a ^ 2) (2 * r) r := ((hasDerivAt_pow 2 r).add_const _).congr_deriv (by simp)
  have h2 := h1.sub ((((hasDerivAt_id r).const_mul (mpMass k R a))).div (h1.pow k) (pow_ne_zero k hB.ne'))
  refine h2.congr_deriv ?_
  rw [statF']
  rcases k with _ | k
  · simp; field_simp
  · simp only [id_eq, Nat.add_sub_cancel, Pi.pow_apply]
    push_cast
    field_simp
    ring

theorem contDiff_statF (ha : 0 < a) : ContDiff ℝ 2 (statF k R a) := by
  have h1 : ContDiff ℝ 2 fun r : ℝ => r ^ 2 + a ^ 2 := (contDiff_id.pow 2).add contDiff_const
  exact h1.sub ((contDiff_const.mul contDiff_id).div (h1.pow k) fun r => pow_ne_zero k (by positivity))

theorem contDiff_statF' (ha : 0 < a) : ContDiff ℝ 2 (statF' k R a) := by
  have h1 : ContDiff ℝ 2 fun r : ℝ => r ^ 2 + a ^ 2 := (contDiff_id.pow 2).add contDiff_const
  exact (contDiff_const.mul contDiff_id).sub ((contDiff_const.mul (h1.sub (contDiff_const.mul (contDiff_id.pow 2)))).div
    (h1.pow (k + 1)) fun r => pow_ne_zero _ (by positivity))

theorem deriv_statF (ha : 0 < a) : deriv (statF k R a) = statF' k R a := funext fun r => (hasDerivAt_statF ha r).deriv

/-- The horizon is where `statF` vanishes. -/
theorem statF_horizon (hR : 0 < R) (a : ℝ) : statF k R a R = 0 := by
  rw [statF, mpMass_mul k hR a, pow_succ]; field_simp; ring

/-- The slope at the horizon, `((2k + 1) R² − a²)/R`, zero at the extremal spin. -/
theorem statF'_horizon (hR : 0 < R) (a : ℝ) : statF' k R a R = ((2 * k + 1) * R ^ 2 - a ^ 2) / R := by
  rw [statF', mpMass]; field_simp; ring

theorem mass_div_le (hR : 0 < R) (a : ℝ) {r : ℝ} (hr : R ≤ r) : mpMass k R a / (r ^ 2 + a ^ 2) ^ k ≤ (R ^ 2 + a ^ 2) / R := by
  have e : (R ^ 2 + a ^ 2) / R = mpMass k R a / (R ^ 2 + a ^ 2) ^ k := by
    rw [mpMass]; field_simp; ring
  rw [e]
  exact div_le_div_of_nonneg_left (mpMass_pos k hR a).le (by positivity)
    (pow_le_pow_left₀ (by positivity) (by nlinarith) k)

/-- **`statF` increases outside the outer horizon.** -/
theorem statF'_pos (hR : 0 < R) (ha : 0 < a) (hout : a ^ 2 ≤ (2 * k + 1) * R ^ 2) {r : ℝ} (hr : R < r) : 0 < statF' k R a r := by
  have hr0 : 0 < r := hR.trans hr
  have hB : 0 < r ^ 2 + a ^ 2 := by positivity
  have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hx := mass_div_le (k := k) hR a hr.le
  have hx0 : 0 < mpMass k R a / (r ^ 2 + a ^ 2) ^ k := div_pos (mpMass_pos k hR a) (by positivity)
  have e : statF' k R a r = (2 * r * (r ^ 2 + a ^ 2)
      - mpMass k R a / (r ^ 2 + a ^ 2) ^ k * (r ^ 2 + a ^ 2 - 2 * k * r ^ 2)) / (r ^ 2 + a ^ 2) := by
    rw [statF']; field_simp; ring
  rw [e]
  apply div_pos _ hB
  generalize mpMass k R a / (r ^ 2 + a ^ 2) ^ k = x at *
  have hx1 : x < (2 * k + 2) * r := by
    have : (R ^ 2 + a ^ 2) / R ≤ (2 * k + 2) * R := by rw [div_le_iff₀ hR]; nlinarith
    nlinarith
  have hrR : R ^ 2 ≤ r ^ 2 := pow_le_pow_left₀ hR.le hr.le 2
  have ha2 : a ^ 2 ≤ (2 * k + 1) * r ^ 2 := hout.trans (mul_le_mul_of_nonneg_left hrR (by positivity))
  rcases le_or_gt (r ^ 2 + a ^ 2 - 2 * k * r ^ 2) 0 with h | h
  · nlinarith [mul_nonneg hx0.le (neg_nonneg.2 h), mul_pos hr0 hB]
  · have h1 := mul_lt_mul_of_pos_right hx1 h
    have h2 : 0 ≤ 2 * k * r * ((2 * k + 1) * r ^ 2 - a ^ 2) := mul_nonneg (by positivity) (by linarith)
    nlinarith

theorem statF_strictMonoOn (hR : 0 < R) (ha : 0 < a) (hout : a ^ 2 ≤ (2 * k + 1) * R ^ 2) :
    StrictMonoOn (statF k R a) (Ici R) := by
  refine strictMonoOn_of_deriv_pos (convex_Ici R) (contDiff_statF ha).continuous.continuousOn fun r hr => ?_
  rw [interior_Ici] at hr
  rw [deriv_statF ha]; exact statF'_pos hR ha hout hr

/-- Every value in `[0, a²]` is taken outside the horizon, before the radius `(R² + a²)/R`. -/
theorem exists_statF (hR : 0 < R) (ha : 0 < a) {s : ℝ} (h0 : 0 ≤ s) (h1 : s ≤ a ^ 2) : ∃ r, R ≤ r ∧ statF k R a r = s := by
  have hle : R ≤ (R ^ 2 + a ^ 2) / R := by rw [le_div_iff₀ hR]; nlinarith
  have hpos : 0 < (R ^ 2 + a ^ 2) / R := by positivity
  have hx := mass_div_le (k := k) hR a hle
  have h2 : a ^ 2 ≤ statF k R a ((R ^ 2 + a ^ 2) / R) := by
    generalize (R ^ 2 + a ^ 2) / R = r₁ at *
    have : mpMass k R a * r₁ / (r₁ ^ 2 + a ^ 2) ^ k = mpMass k R a / (r₁ ^ 2 + a ^ 2) ^ k * r₁ := by ring
    rw [statF, this]; nlinarith
  obtain ⟨r, hr, e⟩ := intermediate_value_Icc hle (contDiff_statF (k := k) (R := R) ha).continuous.continuousOn
    ⟨(statF_horizon hR a).le.trans h0, h1.trans h2⟩
  exact ⟨r, hr.1, e⟩

/-- **The outer ergosurface**: the radius `r ≥ R` with `statF r = a² sin²θ`. -/
def ergoRad (k : ℕ) (R a θ : ℝ) : ℝ := Function.invFunOn (statF k R a) (Ici R) (a ^ 2 * sin θ ^ 2)

theorem ergoRad_spec (hR : 0 < R) (ha : 0 < a) (θ : ℝ) :
    R ≤ ergoRad k R a θ ∧ statF k R a (ergoRad k R a θ) = a ^ 2 * sin θ ^ 2 := by
  obtain ⟨r, hr, e⟩ := exists_statF (k := k) hR ha (s := a ^ 2 * sin θ ^ 2) (by positivity)
    (mul_le_of_le_one_right (by positivity) (sin_sq_le_one θ))
  exact ⟨Function.invFunOn_mem ⟨r, hr, e⟩, Function.invFunOn_eq ⟨r, hr, e⟩⟩

theorem ergoRad_unique (hR : 0 < R) (ha : 0 < a) (hout : a ^ 2 ≤ (2 * k + 1) * R ^ 2) {θ r : ℝ} (hr : R ≤ r)
    (h : statF k R a r = a ^ 2 * sin θ ^ 2) : r = ergoRad k R a θ :=
  (statF_strictMonoOn hR ha hout).injOn hr (ergoRad_spec hR ha θ).1 (h.trans (ergoRad_spec hR ha θ).2.symm)

theorem ergoRad_pos (hR : 0 < R) (ha : 0 < a) (θ : ℝ) : 0 < ergoRad k R a θ := hR.trans_le (ergoRad_spec hR ha θ).1

/-- At a pole the ergosurface meets the horizon. -/
theorem ergoRad_pole (hR : 0 < R) (ha : 0 < a) (hout : a ^ 2 ≤ (2 * k + 1) * R ^ 2) {θ : ℝ} (h : sin θ = 0) :
    ergoRad k R a θ = R := (ergoRad_unique hR ha hout le_rfl (by rw [statF_horizon hR, h]; ring)).symm

/-- Between the poles it is outside the horizon. -/
theorem ergoRad_gt (hR : 0 < R) (ha : 0 < a) {θ : ℝ} (hθ : θ ∈ Ioo 0 π) : R < ergoRad k R a θ := by
  obtain ⟨h1, h2⟩ := ergoRad_spec (k := k) hR ha θ
  have hs := sin_pos_of_mem_Ioo hθ
  refine lt_of_le_of_ne h1 fun e => ?_
  rw [← e, statF_horizon hR] at h2
  have : 0 < a ^ 2 * sin θ ^ 2 := by positivity
  linarith

/-! ## Smoothness past the poles -/

/-- A `C²` function with positive derivative on `(m, ∞)` has a `C²` inverse on its image, which is open. -/
theorem exists_smooth_inverse {J : ℝ → ℝ} {m : ℝ} (hJ : ContDiff ℝ 2 J) (hd : ∀ x, m < x → 0 < deriv J x) :
    ∃ g : ℝ → ℝ, IsOpen (J '' Ioi m) ∧ ContDiffOn ℝ 2 g (J '' Ioi m) ∧ ∀ x, m < x → g (J x) = x := by
  have hmono : StrictMonoOn J (Ioi m) := strictMonoOn_of_deriv_pos (convex_Ioi m) hJ.continuous.continuousOn fun x hx => by
    rw [interior_Ioi] at hx; exact hd x hx
  have hinv : ∀ x, m < x → Function.invFunOn J (Ioi m) (J x) = x := fun x hx => hmono.injOn.leftInvOn_invFunOn hx
  have key : ∀ x, m < x → ∃ L : ℝ → ℝ, ContDiffAt ℝ 2 L (J x) ∧ ∀ᶠ y in 𝓝 (J x), L y ∈ Ioi m ∧ J (L y) = y := by
    intro x hx
    have h1 : HasDerivAt J (deriv J x) x := ((hJ.differentiable (by norm_num)) x).hasDerivAt
    have h2 := h1.hasFDerivAt_equiv (hd x hx).ne'
    refine ⟨hJ.contDiffAt.localInverse h2 two_ne_zero, hJ.contDiffAt.to_localInverse h2 two_ne_zero, ?_⟩
    have S := hJ.contDiffAt.hasStrictFDerivAt' h2 two_ne_zero
    exact (S.localInverse_tendsto.eventually (Ioi_mem_nhds hx)).and S.eventually_right_inverse
  refine ⟨Function.invFunOn J (Ioi m), ?_, ?_, hinv⟩
  · rw [isOpen_iff_mem_nhds]
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨L, -, hL⟩ := key x hx
    filter_upwards [hL] with y hy using ⟨L y, hy.1, hy.2⟩
  · rintro _ ⟨x, hx, rfl⟩
    obtain ⟨L, h1, hL⟩ := key x hx
    refine (h1.congr_of_eventuallyEq ?_).contDiffWithinAt
    filter_upwards [hL] with y hy
    conv_lhs => rw [← hy.2]
    exact hinv _ hy.1

/-- From a `C²` coordinate `J`, increasing on `[R, ∞)`, in which the ergosurface is `J r = φ θ`, a `C²` radius past the poles. -/
theorem exists_radius_of_coordinate (hR : 0 < R)
    {J φ : ℝ → ℝ} (hJ : ContDiff ℝ 2 J) (hd : ∀ r, R ≤ r → 0 < deriv J r) (hφ : ContDiff ℝ 2 φ)
    (hrep : ∀ θ ∈ Icc 0 π, R ≤ ergoRad k R a θ ∧ J (ergoRad k R a θ) = φ θ) :
    ∃ (ρ : ℝ → ℝ) (U : Set ℝ), IsOpen U ∧ Icc 0 π ⊆ U ∧ ContDiffOn ℝ 2 ρ U ∧ (∀ θ ∈ U, 0 < ρ θ ∧ J (ρ θ) = φ θ) ∧
      ∀ θ ∈ Icc 0 π, ρ θ = ergoRad k R a θ := by
  have hc : Continuous (deriv J) := (hJ.continuous_deriv (by norm_num))
  obtain ⟨δ, hδ, h1⟩ : ∃ δ > 0, ∀ r, |r - R| < δ → 0 < r ∧ 0 < deriv J r := by
    have := (eventually_gt_nhds hR).and ((hc.tendsto R).eventually (eventually_gt_nhds (hd R le_rfl)))
    obtain ⟨δ, h0, h1⟩ := Metric.eventually_nhds_iff.1 this
    exact ⟨δ, h0, fun r hr => h1 (by rwa [Real.dist_eq])⟩
  have h2 : ∀ r, R - δ < r → 0 < r ∧ 0 < deriv J r := fun r hr => by
    rcases lt_or_ge r R with h | h
    · exact h1 r (by rw [abs_lt]; constructor <;> linarith)
    · exact ⟨hR.trans_le h, hd r h⟩
  obtain ⟨g, hO, hg, hinv⟩ := exists_smooth_inverse hJ fun x hx => (h2 x hx).2
  refine ⟨fun θ => g (φ θ), φ ⁻¹' (J '' Ioi (R - δ)), hO.preimage hφ.continuous, fun θ hθ => ?_, ?_, ?_, fun θ hθ => ?_⟩
  · exact ⟨_, show R - δ < _ by linarith [(hrep θ hθ).1], (hrep θ hθ).2⟩
  · exact hg.comp hφ.contDiffOn fun θ hθ => hθ
  · rintro θ ⟨r, hr, e⟩
    show 0 < g (φ θ) ∧ J (g (φ θ)) = φ θ
    rw [← e, hinv r hr]; exact ⟨(h2 r hr).1, rfl⟩
  · show g (φ θ) = _
    rw [← (hrep θ hθ).2, hinv _ (by linarith [(hrep θ hθ).1])]

/-- **At the extremal spin `statF` is a square**, `J²`, of a smooth function that increases through `0` at the horizon with slope
`√(2k + 1)`. -/
theorem exists_root_extremal (hR : 0 < R) (ha : 0 < a) (hext : a ^ 2 = (2 * k + 1) * R ^ 2) :
    ∃ J : ℝ → ℝ, ContDiff ℝ 3 J ∧ (∀ r, J r ^ 2 = statF k R a r) ∧ (∀ r, R < r → 0 < J r) ∧ 0 < deriv J R ∧
      deriv J R ^ 2 = 2 * k + 1 := by
  have hB0 : 0 < R ^ 2 + a ^ 2 := by positivity
  have hB : ∀ r : ℝ, 0 < r ^ 2 + a ^ 2 := fun r => by positivity
  have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have e0 : R ^ 2 + a ^ 2 = 2 * (k + 1) * R ^ 2 := by rw [hext]; ring
  obtain ⟨p, hp⟩ : ∃ p : Polynomial ℝ, p = (Polynomial.X ^ 2 + Polynomial.C (a ^ 2)) ^ (k + 1)
      - Polynomial.C (mpMass k R a) * Polynomial.X := ⟨_, rfl⟩
  have ev : ∀ r, p.eval r = (r ^ 2 + a ^ 2) ^ (k + 1) - mpMass k R a * r := fun r => by rw [hp]; simp
  have ev1 : p.derivative.eval R = 0 := by
    have : p.derivative.eval R = (k + 1) * (R ^ 2 + a ^ 2) ^ k * (2 * R) - mpMass k R a := by
      rw [hp]; simp [Polynomial.derivative_pow]
    rw [this, mpMass, pow_succ]
    field_simp
    linear_combination -(R ^ 2 + a ^ 2) ^ k * e0
  have ev2 : p.derivative.derivative.eval R * (R ^ 2 + a ^ 2)
      = 2 * (k + 1) * (R ^ 2 + a ^ 2) ^ k * (2 * k * R ^ 2 + (R ^ 2 + a ^ 2)) := by
    rw [hp]
    rcases k with _ | k
    · simp [Polynomial.derivative_pow]
    · simp [Polynomial.derivative_pow]; ring
  obtain ⟨q₁, h1⟩ := Polynomial.dvd_iff_isRoot.2 (show p.IsRoot R by
    rw [Polynomial.IsRoot, ev, mpMass_mul k hR a, sub_self])
  have h2 : q₁.eval R = 0 := by
    have := ev1; rw [h1] at this; simpa using this
  obtain ⟨q, h3⟩ := Polynomial.dvd_iff_isRoot.2 (show q₁.IsRoot R from h2)
  have hq : ∀ r, p.eval r = (r - R) ^ 2 * q.eval r := fun r => by rw [h1, h3]; simp; ring
  have hqR : q.eval R = (2 * k + 1) * (R ^ 2 + a ^ 2) ^ k := by
    have h4 : p.derivative.derivative.eval R = 2 * q.eval R := by rw [h1, h3]; simp; ring
    rw [h4] at ev2
    apply mul_right_cancel₀ hB0.ne'
    linear_combination ev2 / 2 + (-(2 * k + 1) * (R ^ 2 + a ^ 2) ^ k + (k + 1) * (R ^ 2 + a ^ 2) ^ k) * e0
  have hqpos : ∀ r, 0 < q.eval r := fun r => by
    rcases eq_or_ne r R with rfl | hne
    · rw [hqR]; positivity
    · have h5 : 0 < (r - R) ^ 2 := by have := sub_ne_zero.2 hne; positivity
      have hx : -2 ≤ (r ^ 2 - R ^ 2) / (R ^ 2 + a ^ 2) := by rw [le_div_iff₀ hB0]; nlinarith [sq_nonneg r, sq_nonneg a]
      have b := one_add_mul_le_pow hx (k + 1)
      have b1 : (1 + (r ^ 2 - R ^ 2) / (R ^ 2 + a ^ 2)) ^ (k + 1) * (R ^ 2 + a ^ 2) ^ (k + 1) = (r ^ 2 + a ^ 2) ^ (k + 1) := by
        rw [← mul_pow]; congr 1; field_simp; ring
      have b2 := mul_le_mul_of_nonneg_right b (show 0 ≤ (R ^ 2 + a ^ 2) ^ (k + 1) by positivity)
      rw [b1] at b2
      have b3 : (1 + ((k + 1 : ℕ) : ℝ) * ((r ^ 2 - R ^ 2) / (R ^ 2 + a ^ 2))) * (R ^ 2 + a ^ 2) ^ (k + 1) - mpMass k R a * r
          = (k + 1) * (R ^ 2 + a ^ 2) ^ k * (r - R) ^ 2 := by
        rw [mpMass, pow_succ]; push_cast; field_simp
        linear_combination (R ^ 2 + a ^ 2) ^ k * (R ^ 2 + a ^ 2) * (R - r) * e0
      have h6 : 0 < (r - R) ^ 2 * q.eval r := by
        rw [← hq, ev]
        have : 0 < (k + 1) * (R ^ 2 + a ^ 2) ^ k * (r - R) ^ 2 := by positivity
        linarith
      exact (mul_pos_iff_of_pos_left h5).1 h6
  have hv : ∀ r, 0 < q.eval r / (r ^ 2 + a ^ 2) ^ k := fun r => div_pos (hqpos r) (pow_pos (hB r) k)
  have hqs : ContDiff ℝ 3 fun r : ℝ => q.eval r := by simpa [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map] using q.contDiff_aeval (𝕜 := ℝ) 3
  have sm : ContDiff ℝ 3 fun r => √(q.eval r / (r ^ 2 + a ^ 2) ^ k) :=
    ContDiff.sqrt (hqs.div (((contDiff_id.pow 2).add contDiff_const).pow k) fun r => pow_ne_zero k (hB r).ne')
      fun r => (hv r).ne'
  refine ⟨fun r => (r - R) * √(q.eval r / (r ^ 2 + a ^ 2) ^ k), (contDiff_id.sub contDiff_const).mul sm, fun r => ?_,
    fun r hr => mul_pos (sub_pos.2 hr) (Real.sqrt_pos.2 (hv r)), ?_⟩
  · rw [mul_pow, Real.sq_sqrt (hv r).le, statF, ← mul_div_assoc, ← hq, ev, pow_succ]
    have := (pow_pos (hB r) k).ne'
    field_simp
  · have hd : deriv (fun r => (r - R) * √(q.eval r / (r ^ 2 + a ^ 2) ^ k)) R = √(2 * k + 1) := by
      have h7 := ((hasDerivAt_id R).sub_const R).mul ((sm.differentiable (by norm_num)) R).hasDerivAt
      have h8 : q.eval R / (R ^ 2 + a ^ 2) ^ k = 2 * k + 1 := by rw [hqR]; field_simp
      refine h7.deriv.trans ?_
      simp only [id_eq, sub_self, zero_mul, add_zero, one_mul, h8]
    rw [hd]
    exact ⟨Real.sqrt_pos.2 (by positivity), Real.sq_sqrt (by positivity)⟩

/-- The square root of `statF` at the extremal spin increases on `[R, ∞)`, and it is `a sin θ` on the ergosurface. -/
theorem extremal_coordinate (hR : 0 < R) (ha : 0 < a) (hext : a ^ 2 = (2 * k + 1) * R ^ 2) {J : ℝ → ℝ} (hJ : ContDiff ℝ 3 J)
    (h1 : ∀ r, J r ^ 2 = statF k R a r) (h2 : ∀ r, R < r → 0 < J r) (h3 : 0 < deriv J R) :
    (∀ r, statF' k R a r = 2 * J r * deriv J r) ∧ (∀ r, R ≤ r → 0 < deriv J r) ∧
      ∀ θ ∈ Icc 0 π, R ≤ ergoRad k R a θ ∧ J (ergoRad k R a θ) = a * sin θ := by
  have hd : ∀ r, statF' k R a r = 2 * J r * deriv J r := fun r => by
    have e : statF k R a = fun s => J s ^ 2 := funext fun s => (h1 s).symm
    have d := (((hJ.differentiable (by norm_num)) r).hasDerivAt.pow 2)
    rw [← (hasDerivAt_statF ha r).deriv, e]
    exact d.deriv.trans (by push_cast; ring)
  refine ⟨hd, fun r hr => ?_, fun θ hθ => ?_⟩
  · rcases hr.eq_or_lt with rfl | hr
    · exact h3
    · have h4 := statF'_pos hR ha hext.le hr
      rw [hd r] at h4
      have h5 := h2 r hr
      exact (mul_pos_iff_of_pos_left (by positivity)).1 h4
  · obtain ⟨g1, g2⟩ := ergoRad_spec (k := k) hR ha θ
    refine ⟨g1, ?_⟩
    have hs := sin_nonneg_of_mem_Icc hθ
    have h0 : 0 ≤ J (ergoRad k R a θ) := by
      rcases g1.eq_or_lt with e | h
      · have := h1 R; rw [statF_horizon hR] at this
        rw [← e, pow_eq_zero_iff two_ne_zero |>.1 this]
      · exact (h2 _ h).le
    exact (sq_eq_sq₀ h0 (by positivity)).1 (by rw [h1, g2]; ring)

/-- **The radius of the ergosurface extends to a `C²` function past both poles**, for every spin up to the extremal one. -/
theorem exists_smooth_radius (hR : 0 < R) (ha : 0 < a) (hout : a ^ 2 ≤ (2 * k + 1) * R ^ 2) :
    ∃ (ρ : ℝ → ℝ) (U : Set ℝ), IsOpen U ∧ Icc 0 π ⊆ U ∧ ContDiffOn ℝ 2 ρ U ∧ (∀ θ ∈ U, 0 < ρ θ) ∧
      ∀ θ ∈ Icc 0 π, ρ θ = ergoRad k R a θ := by
  rcases hout.eq_or_lt with hext | hlt
  · obtain ⟨J, hJ, h1, h2, h3, -⟩ := exists_root_extremal hR ha hext
    obtain ⟨-, h5, h6⟩ := extremal_coordinate hR ha hext hJ h1 h2 h3
    obtain ⟨ρ, U, g1, g2, g3, g4, g5⟩ := exists_radius_of_coordinate hR (hJ.of_le (by norm_num)) h5
      (contDiff_const.mul contDiff_sin) h6
    exact ⟨ρ, U, g1, g2, g3, fun θ hθ => (g4 θ hθ).1, g5⟩
  · obtain ⟨ρ, U, g1, g2, g3, g4, g5⟩ := exists_radius_of_coordinate (k := k) (a := a) hR (contDiff_statF (k := k) (R := R) ha)
      (φ := fun θ => a ^ 2 * sin θ ^ 2) (fun r hr => by
        rw [deriv_statF ha]
        rcases hr.eq_or_lt with rfl | hr
        · rw [statF'_horizon hR]; exact div_pos (by linarith) hR
        · exact statF'_pos hR ha hlt.le hr)
      (contDiff_const.mul (contDiff_sin.pow 2)) fun θ _ => ergoRad_spec hR ha θ
    exact ⟨ρ, U, g1, g2, g3, fun θ hθ => (g4 θ hθ).1, g5⟩

end RH.QueensKerr
