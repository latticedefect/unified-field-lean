import Mathlib

/-!
# Selberg's ¼, part Q1a: the radial eigenfunction of the hyperbolic plane

Tom, 2027-01-01: "Do Selberg's ¼". Plan: `dag/plans/2027-01-01_selberg_quarter_plan.md`, part Q1.

For `λ = s(1 − s)` the radial equation of the hyperbolic Laplacian is `ω'' + coth r · ω' + λ ω = 0`; here it is used multiplied
by `sinh r`, `sinh r · ω'' + cosh r · ω' + λ sinh r · ω = 0` (`RadialSol`), which at `r = 0` says `ω'(0) = 0`.

* `radial_unique`: a solution with `D(0) = 0` vanishes on `r ≥ 0`. So a radial eigenfunction is determined by its value at the
  centre. The proof integrates `(sinh r · D')' = −λ sinh r · D` from `0` and steps along `[0, ∞)` by `1/(2(|λ| + 1))`.
* `omega s r = (1/π) ∫₀^π (cosh r − sinh r cos θ)^{−s} dθ`, Harish-Chandra's integral, the Legendre function `P_{−s}(cosh r)`.
  `omega_radialSol`: it solves the radial equation, with derivatives `omega1`, `omega2` under the integral; the integrand of
  the equation is `s · ∂_θ(sin θ (cosh r − sinh r cos θ)^{−s−1})`. `omega_zero`: `ω_s(0) = 1`.
* `omega_symm`: `ω_s = ω_{1−s}` on `r ≥ 0`, from `radial_unique`.
* `omega_lower`: for real `s ≤ 1` and `r ≥ 0`, `ω_s(r)` is real and `ω_s(r) ≥ e^{−(1−s) r}`. For `s ∈ (½, 1)` the exponent
  `1 − s` is below `½`. Proof: `ω_s = ω_{1−s}` and `cosh r − sinh r cos θ ≤ e^r`.
* `omega_lower_big`, `omega_unbounded`: for real `s ≥ 1`, `ω_s(r) ≥ ½ e^{(s−1)(r − log 2)}`; for `s > 1`, `ω_s` is unbounded.

Reuses Mathlib only: `intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le` (derivative under the integral,
packaged for continuous integrands as `hasDerivAt_integral_of_continuous`), the mean value inequality
`norm_image_sub_le_of_norm_deriv_le_segment'`, the fundamental theorem of calculus.

No `sorry`, no `axiom`.
-/

set_option autoImplicit false

noncomputable section

namespace RH.SelbergQuarter

open Real MeasureTheory Set Filter Topology intervalIntegral

/-! ## 1. Derivatives under an interval integral -/

theorem slice_continuous {G : ℝ → ℝ → ℂ} (hG : Continuous fun p : ℝ × ℝ => G p.1 p.2) (x : ℝ) :
    Continuous (G x) :=
  hG.comp (continuous_const.prodMk continuous_id)

/-- The derivative of a parametric interval integral of a jointly continuous function with jointly continuous partial
derivative. -/
theorem hasDerivAt_integral_of_continuous {F F' : ℝ → ℝ → ℂ} (hF : Continuous fun p : ℝ × ℝ => F p.1 p.2)
    (hF' : Continuous fun p : ℝ × ℝ => F' p.1 p.2) (hd : ∀ x t, HasDerivAt (fun x => F x t) (F' x t) x)
    (a b x₀ : ℝ) : HasDerivAt (fun x => ∫ t in a..b, F x t) (∫ t in a..b, F' x₀ t) x₀ := by
  have hK : IsCompact (Metric.closedBall x₀ 1 ×ˢ uIcc a b) := (isCompact_closedBall x₀ 1).prod isCompact_uIcc
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hF'.continuousOn
  refine (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le (bound := fun _ => C)
    (Metric.closedBall_mem_nhds x₀ one_pos)
    (Eventually.of_forall fun x => (slice_continuous hF x).aestronglyMeasurable)
    ((slice_continuous hF x₀).intervalIntegrable _ _) (slice_continuous hF' x₀).aestronglyMeasurable ?_
    intervalIntegrable_const (ae_of_all _ fun t _ x _ => hd x t)).2
  exact ae_of_all _ fun t ht x hx => hC (x, t) ⟨hx, uIoc_subset_uIcc ht⟩

theorem integral_comb3 {f g h : ℝ → ℂ} (hf : Continuous f) (hg : Continuous g) (hh : Continuous h) (a b c : ℂ)
    (x y : ℝ) : a * (∫ t in x..y, f t) + b * (∫ t in x..y, g t) + c * (∫ t in x..y, h t) =
      ∫ t in x..y, (a * f t + b * g t + c * h t) := by
  rw [intervalIntegral.integral_add, intervalIntegral.integral_add, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  · exact (continuous_const.mul hf).intervalIntegrable _ _
  · exact (continuous_const.mul hg).intervalIntegrable _ _
  · exact ((continuous_const.mul hf).add (continuous_const.mul hg)).intervalIntegrable _ _
  · exact (continuous_const.mul hh).intervalIntegrable _ _

/-! ## 2. The radial equation and uniqueness -/

/-- `D` solves `sinh r · D'' + cosh r · D' + λ sinh r · D = 0` on `ℝ`, with `D1`, `D2` its first two derivatives. -/
def RadialSol (lam : ℂ) (D D1 D2 : ℝ → ℂ) : Prop :=
  ∀ r : ℝ, HasDerivAt D (D1 r) r ∧ HasDerivAt D1 (D2 r) r ∧
    (sinh r : ℂ) * D2 r + (cosh r : ℂ) * D1 r + lam * (sinh r : ℂ) * D r = 0

theorem RadialSol.sub {lam : ℂ} {D D1 D2 E E1 E2 : ℝ → ℂ} (hD : RadialSol lam D D1 D2)
    (hE : RadialSol lam E E1 E2) : RadialSol lam (fun r => D r - E r) (fun r => D1 r - E1 r) (fun r => D2 r - E2 r) :=
  fun r => by
    obtain ⟨a1, a2, a3⟩ := hD r
    obtain ⟨b1, b2, b3⟩ := hE r
    exact ⟨a1.sub b1, a2.sub b2, by linear_combination a3 - b3⟩

theorem RadialSol.const_mul {lam : ℂ} {D D1 D2 : ℝ → ℂ} (hD : RadialSol lam D D1 D2) (c : ℂ) :
    RadialSol lam (fun r => c * D r) (fun r => c * D1 r) (fun r => c * D2 r) := fun r => by
  obtain ⟨a1, a2, a3⟩ := hD r
  exact ⟨a1.const_mul c, a2.const_mul c, by linear_combination c * a3⟩

/-- **Uniqueness for the radial equation.** A solution of `sinh r · D'' + cosh r · D' + λ sinh r · D = 0` with `D(0) = 0`
vanishes for `r ≥ 0`: a radial eigenfunction is determined by its value at the centre. -/
theorem radial_unique {lam : ℂ} {D D1 D2 : ℝ → ℂ} (h : RadialSol lam D D1 D2) (h0 : D 0 = 0) {r : ℝ} (hr : 0 ≤ r) :
    D r = 0 := by
  have hc : Continuous D := continuous_iff_continuousAt.2 fun r => (h r).1.continuousAt
  set L := ‖lam‖ with hL
  have hsinh : ∀ t : ℝ, HasDerivAt (fun t : ℝ => (sinh t : ℂ)) (cosh t : ℂ) t :=
    fun t => (Real.hasDerivAt_sinh t).ofReal_comp
  have hP : ∀ t, HasDerivAt (fun t : ℝ => (sinh t : ℂ) * D1 t) (-(lam * (sinh t : ℂ) * D t)) t := fun t => by
    refine ((hsinh t).mul (h t).2.1).congr_deriv ?_
    linear_combination (h t).2.2
  have hPc : Continuous fun t : ℝ => -(lam * (sinh t : ℂ) * D t) := by
    have : Continuous fun t : ℝ => (sinh t : ℂ) := Complex.continuous_ofReal.comp Real.continuous_sinh
    exact ((continuous_const.mul this).mul hc).neg
  have hPi : ∀ t, (sinh t : ℂ) * D1 t = ∫ u in (0 : ℝ)..t, -(lam * (sinh u : ℂ) * D u) := fun t => by
    rw [integral_eq_sub_of_hasDerivAt (fun u _ => hP u) (hPc.intervalIntegrable _ _)]
    simp
  set h' : ℝ := 1 / (2 * (L + 1)) with hh'
  have hL0 : 0 ≤ L := norm_nonneg _
  have hh'pos : 0 < h' := by positivity
  have hLh : L * h' ≤ 1 / 2 := by
    rw [hh', mul_one_div, div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  have step : ∀ a : ℝ, 0 ≤ a → (∀ t ∈ Icc 0 a, D t = 0) → ∀ t ∈ Icc 0 (a + h'), D t = 0 := by
    intro a ha hza
    obtain ⟨r0, hr0, hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.2 (by linarith : (0 : ℝ) ≤ a + h'))
      (continuous_norm.comp hc).continuousOn
    set M := ‖D r0‖ with hMdef
    have hM0 : 0 ≤ M := norm_nonneg _
    have hle : ∀ t ∈ Icc 0 (a + h'), ‖D t‖ ≤ M := fun t ht => hmax ht
    have hD1 : ∀ t ∈ Icc 0 (a + h'), ‖D1 t‖ ≤ L * M := by
      intro t ht
      rcases eq_or_lt_of_le ht.1 with h0t | h0t
      · subst h0t
        have e := (h 0).2.2
        simp only [Real.sinh_zero, Real.cosh_zero, Complex.ofReal_zero, Complex.ofReal_one, zero_mul, one_mul,
          zero_add, mul_zero, add_zero] at e
        rw [e, norm_zero]
        positivity
      · have hs : 0 < sinh t := Real.sinh_pos_iff.2 h0t
        have hb : ‖(sinh t : ℂ) * D1 t‖ ≤ L * M * (cosh t - 1) := by
          rw [hPi t]
          have hi : ‖∫ u in (0 : ℝ)..t, -(lam * (sinh u : ℂ) * D u)‖ ≤ ∫ u in (0 : ℝ)..t, L * M * sinh u := by
            refine norm_integral_le_of_norm_le h0t.le (ae_of_all _ fun u hu => ?_)
              ((continuous_const.mul Real.continuous_sinh).intervalIntegrable _ _)
            have hu0 : 0 ≤ sinh u := Real.sinh_nonneg_iff.2 hu.1.le
            rw [norm_neg, norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hu0]
            have := hle u ⟨hu.1.le, hu.2.trans ht.2⟩
            calc L * sinh u * ‖D u‖ ≤ L * sinh u * M := by gcongr
              _ = L * M * sinh u := by ring
          refine hi.trans (le_of_eq ?_)
          rw [intervalIntegral.integral_const_mul, integral_eq_sub_of_hasDerivAt (fun x _ => Real.hasDerivAt_cosh x)
            (Real.continuous_sinh.intervalIntegrable _ _), Real.cosh_zero]
        have hcs : cosh t - 1 ≤ sinh t := by
          have e1 := Real.cosh_sub_sinh t
          have e2 : Real.exp (-t) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
          linarith
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hs.le] at hb
        have hLM : 0 ≤ L * M := by positivity
        have : sinh t * ‖D1 t‖ ≤ sinh t * (L * M) := by nlinarith
        exact le_of_mul_le_mul_left this hs
    have hM : M = 0 := by
      by_cases hra : r0 ≤ a
      · rw [hMdef, hza r0 ⟨hr0.1, hra⟩, norm_zero]
      · rw [not_le] at hra
        have hmv := norm_image_sub_le_of_norm_deriv_le_segment' (f := D) (a := a) (b := r0) (C := L * M)
          (fun x _ => (h x).1.hasDerivWithinAt)
          (fun x hx => hD1 x ⟨ha.trans hx.1, hx.2.le.trans hr0.2⟩) r0 ⟨hra.le, le_rfl⟩
        rw [hza a ⟨ha, le_rfl⟩, sub_zero] at hmv
        have h1 : r0 - a ≤ h' := by linarith [hr0.2]
        have hLM : 0 ≤ L * M := by positivity
        have : M ≤ M / 2 := by
          calc M ≤ L * M * (r0 - a) := hmv
            _ ≤ L * M * h' := by gcongr
            _ = (L * h') * M := by ring
            _ ≤ 1 / 2 * M := by gcongr
            _ = M / 2 := by ring
        linarith
    intro t ht
    have := hle t ht
    rw [hM] at this
    exact norm_le_zero_iff.1 this
  have hall : ∀ n : ℕ, ∀ t ∈ Icc 0 (n * h'), D t = 0 := by
    intro n
    induction n with
    | zero =>
      intro t ht
      simp only [Nat.cast_zero, zero_mul, mem_Icc] at ht
      rw [le_antisymm ht.2 ht.1, h0]
    | succ n ih =>
      intro t ht
      have e : ((n + 1 : ℕ) : ℝ) * h' = n * h' + h' := by push_cast; ring
      rw [e] at ht
      exact step (n * h') (by positivity) ih t ht
  obtain ⟨n, hn⟩ := exists_nat_ge (r / h')
  exact hall n r ⟨hr, by rwa [div_le_iff₀ hh'pos] at hn⟩

/-! ## 3. Harish-Chandra's integral -/

/-- `cosh r − sinh r cos θ`. -/
def qq (r θ : ℝ) : ℝ := cosh r - sinh r * cos θ

/-- `∂_r qq`. -/
def qr (r θ : ℝ) : ℝ := sinh r - cosh r * cos θ

/-- `∂_r log qq`. -/
def L1 (r θ : ℝ) : ℝ := qr r θ / qq r θ

/-- `∂_r² log qq`. -/
def L2 (r θ : ℝ) : ℝ := (qq r θ * qq r θ - qr r θ * qr r θ) / qq r θ ^ 2

theorem qq_pos (r θ : ℝ) : 0 < qq r θ := by
  have h1 : sinh r * cos θ ≤ |sinh r| := by
    calc sinh r * cos θ ≤ |sinh r * cos θ| := le_abs_self _
      _ = |sinh r| * |cos θ| := abs_mul _ _
      _ ≤ |sinh r| * 1 := by gcongr; exact abs_cos_le_one θ
      _ = |sinh r| := mul_one _
  have h2 : |sinh r| < cosh r := by
    rw [Real.abs_sinh, ← Real.cosh_abs]
    have e1 := Real.cosh_sub_sinh |r|
    have e2 := Real.exp_pos (-|r|)
    linarith
  unfold qq
  linarith

theorem qq_zero (θ : ℝ) : qq 0 θ = 1 := by simp [qq]

theorem hasDerivAt_qq (r θ : ℝ) : HasDerivAt (fun r => qq r θ) (qr r θ) r := by
  unfold qq qr
  exact (Real.hasDerivAt_cosh r).sub ((Real.hasDerivAt_sinh r).mul_const (cos θ))

theorem hasDerivAt_qr (r θ : ℝ) : HasDerivAt (fun r => qr r θ) (qq r θ) r := by
  unfold qq qr
  exact (Real.hasDerivAt_sinh r).sub ((Real.hasDerivAt_cosh r).mul_const (cos θ))

theorem hasDerivAt_qq_θ (r θ : ℝ) : HasDerivAt (fun θ => qq r θ) (sinh r * sin θ) θ := by
  unfold qq
  exact (((Real.hasDerivAt_cos θ).const_mul (sinh r)).const_sub (cosh r)).congr_deriv (by ring)

theorem continuous_qq : Continuous fun p : ℝ × ℝ => qq p.1 p.2 := by unfold qq; fun_prop

theorem continuous_qr : Continuous fun p : ℝ × ℝ => qr p.1 p.2 := by unfold qr; fun_prop

theorem continuous_L1 : Continuous fun p : ℝ × ℝ => L1 p.1 p.2 :=
  continuous_qr.div continuous_qq fun _ => (qq_pos _ _).ne'

theorem continuous_L2 : Continuous fun p : ℝ × ℝ => L2 p.1 p.2 :=
  ((continuous_qq.mul continuous_qq).sub (continuous_qr.mul continuous_qr)).div (continuous_qq.pow 2)
    fun _ => (pow_pos (qq_pos _ _) 2).ne'

/-- The integrand `(cosh r − sinh r cos θ)^{−s}`. -/
def ker (s : ℂ) (r θ : ℝ) : ℂ := Complex.exp (-s * (Real.log (qq r θ) : ℂ))

/-- `∂_r ker`. -/
def ker1 (s : ℂ) (r θ : ℝ) : ℂ := -s * ((L1 r θ : ℂ) * ker s r θ)

/-- `∂_r² ker`. -/
def ker2 (s : ℂ) (r θ : ℝ) : ℂ := -s * ((L2 r θ : ℂ) * ker s r θ + (L1 r θ : ℂ) * ker1 s r θ)

theorem hasDerivAt_ker (s : ℂ) (r θ : ℝ) : HasDerivAt (fun r => ker s r θ) (ker1 s r θ) r := by
  have h1 : HasDerivAt (fun r => (Real.log (qq r θ) : ℂ)) (L1 r θ : ℂ) r :=
    ((hasDerivAt_qq r θ).log (qq_pos r θ).ne').ofReal_comp
  have h2 := (h1.const_mul (-s)).cexp
  unfold ker1 ker
  exact h2.congr_deriv (by ring)

theorem hasDerivAt_ker1 (s : ℂ) (r θ : ℝ) : HasDerivAt (fun r => ker1 s r θ) (ker2 s r θ) r := by
  have hL : HasDerivAt (fun r => (L1 r θ : ℂ)) (L2 r θ : ℂ) r :=
    ((hasDerivAt_qr r θ).div (hasDerivAt_qq r θ) (qq_pos r θ).ne').ofReal_comp
  exact (hL.mul (hasDerivAt_ker s r θ)).const_mul (-s)

theorem continuous_ker (s : ℂ) : Continuous fun p : ℝ × ℝ => ker s p.1 p.2 := by
  have : Continuous fun p : ℝ × ℝ => Real.log (qq p.1 p.2) := continuous_qq.log fun p => (qq_pos _ _).ne'
  exact Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp this))

theorem continuous_ker1 (s : ℂ) : Continuous fun p : ℝ × ℝ => ker1 s p.1 p.2 :=
  continuous_const.mul ((Complex.continuous_ofReal.comp continuous_L1).mul (continuous_ker s))

theorem continuous_ker2 (s : ℂ) : Continuous fun p : ℝ × ℝ => ker2 s p.1 p.2 :=
  continuous_const.mul (((Complex.continuous_ofReal.comp continuous_L2).mul (continuous_ker s)).add
    ((Complex.continuous_ofReal.comp continuous_L1).mul (continuous_ker1 s)))

/-- **The radial eigenfunction**, Harish-Chandra's integral `ω_s(r) = (1/π) ∫₀^π (cosh r − sinh r cos θ)^{−s} dθ`. -/
def omega (s : ℂ) (r : ℝ) : ℂ := (π : ℂ)⁻¹ * ∫ θ in (0 : ℝ)..π, ker s r θ

/-- `ω_s'`. -/
def omega1 (s : ℂ) (r : ℝ) : ℂ := (π : ℂ)⁻¹ * ∫ θ in (0 : ℝ)..π, ker1 s r θ

/-- `ω_s''`. -/
def omega2 (s : ℂ) (r : ℝ) : ℂ := (π : ℂ)⁻¹ * ∫ θ in (0 : ℝ)..π, ker2 s r θ

theorem hasDerivAt_omega (s : ℂ) (r : ℝ) : HasDerivAt (omega s) (omega1 s r) r :=
  (hasDerivAt_integral_of_continuous (continuous_ker s) (continuous_ker1 s) (fun x t => hasDerivAt_ker s x t) 0 π
    r).const_mul _

theorem hasDerivAt_omega1 (s : ℂ) (r : ℝ) : HasDerivAt (omega1 s) (omega2 s r) r :=
  (hasDerivAt_integral_of_continuous (continuous_ker1 s) (continuous_ker2 s) (fun x t => hasDerivAt_ker1 s x t) 0 π
    r).const_mul _

theorem omega_zero (s : ℂ) : omega s 0 = 1 := by
  simp only [omega, ker, qq_zero, Real.log_one, Complex.ofReal_zero, mul_zero, Complex.exp_zero]
  have : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 Real.pi_ne_zero
  rw [intervalIntegral.integral_const, sub_zero, Complex.real_smul, mul_one]
  exact inv_mul_cancel₀ this

/-- The `θ`-primitive of the radial equation, `sin θ · (cosh r − sinh r cos θ)^{−s−1}`. -/
def prim (s : ℂ) (r θ : ℝ) : ℂ := (sin θ : ℂ) * ker s r θ / (qq r θ : ℂ)

theorem hasDerivAt_ker_θ (s : ℂ) (r θ : ℝ) :
    HasDerivAt (fun θ => ker s r θ) (-s * ((sinh r * sin θ / qq r θ : ℝ) : ℂ) * ker s r θ) θ := by
  have h1 : HasDerivAt (fun θ => (Real.log (qq r θ) : ℂ)) ((sinh r * sin θ / qq r θ : ℝ) : ℂ) θ :=
    ((hasDerivAt_qq_θ r θ).log (qq_pos r θ).ne').ofReal_comp
  have h2 := (h1.const_mul (-s)).cexp
  unfold ker
  exact h2.congr_deriv (by ring)

theorem hasDerivAt_prim (s : ℂ) (r θ : ℝ) : HasDerivAt (fun θ => prim s r θ)
    ((((cos θ : ℂ) * ker s r θ + (sin θ : ℂ) * (-s * ((sinh r * sin θ / qq r θ : ℝ) : ℂ) * ker s r θ)) *
      (qq r θ : ℂ) - (sin θ : ℂ) * ker s r θ * ((sinh r * sin θ : ℝ) : ℂ)) / (qq r θ : ℂ) ^ 2) θ := by
  have hs := (Real.hasDerivAt_sin θ).ofReal_comp
  have hq := (hasDerivAt_qq_θ r θ).ofReal_comp
  exact (hs.mul (hasDerivAt_ker_θ s r θ)).div hq (by exact_mod_cast (qq_pos r θ).ne')

/-- The algebra of the radial equation for Harish-Chandra's integrand. -/
theorem key_identity (s k S C c n : ℂ) (h1 : C ^ 2 - S ^ 2 = 1) (h2 : c ^ 2 + n ^ 2 = 1) (hq : C - S * c ≠ 0) :
    S * (-s * (((C - S * c) * (C - S * c) - (S - C * c) * (S - C * c)) / (C - S * c) ^ 2 * k +
        (S - C * c) / (C - S * c) * (-s * ((S - C * c) / (C - S * c)) * k))) +
      C * (-s * ((S - C * c) / (C - S * c)) * k) + s * (1 - s) * S * k =
    s * (((c * k + n * (-s * (S * n / (C - S * c)) * k)) * (C - S * c) - n * k * (S * n)) / (C - S * c) ^ 2) := by
  have e1 : C ^ 2 - S ^ 2 - 1 = 0 := by linear_combination h1
  have e2 : c ^ 2 + n ^ 2 - 1 = 0 := by linear_combination h2
  have h : S * (-s * (((C - S * c) * (C - S * c) - (S - C * c) * (S - C * c)) / (C - S * c) ^ 2 * k +
        (S - C * c) / (C - S * c) * (-s * ((S - C * c) / (C - S * c)) * k))) +
      C * (-s * ((S - C * c) / (C - S * c)) * k) + s * (1 - s) * S * k -
      s * (((c * k + n * (-s * (S * n / (C - S * c)) * k)) * (C - S * c) - n * k * (S * n)) / (C - S * c) ^ 2) =
      k * s * ((s + 1) * S * (c ^ 2 + n ^ 2 - 1) - (s * S * (1 - c ^ 2) + (S - C * c)) * (C ^ 2 - S ^ 2 - 1)) /
        (C - S * c) ^ 2 := by
    field_simp
    ring
  rw [e1, e2] at h
  simp only [mul_zero, zero_div, sub_self] at h
  exact sub_eq_zero.1 h

/-- **Harish-Chandra's integral solves the radial equation** with `λ = s(1 − s)`. -/
theorem omega_radialSol (s : ℂ) : RadialSol (s * (1 - s)) (omega s) (omega1 s) (omega2 s) := fun r => by
  refine ⟨hasDerivAt_omega s r, hasDerivAt_omega1 s r, ?_⟩
  have hcont : ∀ {G : ℝ → ℝ → ℂ}, Continuous (fun p : ℝ × ℝ => G p.1 p.2) → Continuous (G r) :=
    fun hG => slice_continuous hG r
  have e : (sinh r : ℂ) * omega2 s r + (cosh r : ℂ) * omega1 s r + s * (1 - s) * (sinh r : ℂ) * omega s r =
      (π : ℂ)⁻¹ * ((sinh r : ℂ) * (∫ θ in (0 : ℝ)..π, ker2 s r θ) + (cosh r : ℂ) * (∫ θ in (0 : ℝ)..π, ker1 s r θ) +
        (s * (1 - s) * (sinh r : ℂ)) * ∫ θ in (0 : ℝ)..π, ker s r θ) := by
    simp only [omega, omega1, omega2]
    ring
  rw [e, integral_comb3 (hcont (continuous_ker2 s)) (hcont (continuous_ker1 s)) (hcont (continuous_ker s))]
  have hint : ∀ θ, (sinh r : ℂ) * ker2 s r θ + (cosh r : ℂ) * ker1 s r θ + s * (1 - s) * (sinh r : ℂ) * ker s r θ =
      s * ((((cos θ : ℂ) * ker s r θ + (sin θ : ℂ) * (-s * ((sinh r * sin θ / qq r θ : ℝ) : ℂ) * ker s r θ)) *
        (qq r θ : ℂ) - (sin θ : ℂ) * ker s r θ * ((sinh r * sin θ : ℝ) : ℂ)) / (qq r θ : ℂ) ^ 2) := fun θ => by
    have hq : ((cosh r : ℝ) : ℂ) - (sinh r : ℂ) * (cos θ : ℂ) ≠ 0 := by
      have := (qq_pos r θ).ne'
      unfold qq at this
      exact_mod_cast this
    have h1 : ((cosh r : ℝ) : ℂ) ^ 2 - (sinh r : ℂ) ^ 2 = 1 := by exact_mod_cast Real.cosh_sq_sub_sinh_sq r
    have h2 : ((cos θ : ℝ) : ℂ) ^ 2 + (sin θ : ℂ) ^ 2 = 1 := by exact_mod_cast Real.cos_sq_add_sin_sq θ
    have := key_identity s (ker s r θ) (sinh r) (cosh r) (cos θ) (sin θ) h1 h2 hq
    push_cast at this
    simp only [ker2, ker1, L2, L1, qr, qq]
    push_cast
    linear_combination this
  rw [intervalIntegral.integral_congr (g := fun θ => s * _) (fun θ _ => hint θ)]
  have hd : ∀ θ ∈ uIcc 0 π, HasDerivAt (fun θ => s * prim s r θ) (s * ((((cos θ : ℂ) * ker s r θ +
      (sin θ : ℂ) * (-s * ((sinh r * sin θ / qq r θ : ℝ) : ℂ) * ker s r θ)) * (qq r θ : ℂ) -
      (sin θ : ℂ) * ker s r θ * ((sinh r * sin θ : ℝ) : ℂ)) / (qq r θ : ℂ) ^ 2)) θ :=
    fun θ _ => (hasDerivAt_prim s r θ).const_mul s
  have hic : Continuous fun θ => (sinh r : ℂ) * ker2 s r θ + (cosh r : ℂ) * ker1 s r θ +
      s * (1 - s) * (sinh r : ℂ) * ker s r θ :=
    ((continuous_const.mul (hcont (continuous_ker2 s))).add (continuous_const.mul (hcont (continuous_ker1 s)))).add
      (continuous_const.mul (hcont (continuous_ker s)))
  rw [integral_eq_sub_of_hasDerivAt hd ((hic.congr hint).intervalIntegrable _ _)]
  simp [prim, Real.sin_pi]

/-! ## 4. `ω_s = ω_{1−s}` and the bounds -/

/-- **`ω_s = ω_{1−s}`** on `r ≥ 0`: both solve the same equation and equal `1` at the centre. -/
theorem omega_symm (s : ℂ) {r : ℝ} (hr : 0 ≤ r) : omega s r = omega (1 - s) r := by
  have h2 := omega_radialSol (1 - s)
  rw [show (1 - s) * (1 - (1 - s)) = s * (1 - s) by ring] at h2
  have := radial_unique ((omega_radialSol s).sub h2) (by simp [omega_zero]) hr
  exact sub_eq_zero.1 this

theorem ker_ofReal (t r θ : ℝ) : ker (t : ℂ) r θ = (Real.exp (-t * Real.log (qq r θ)) : ℂ) := by
  simp only [ker]
  push_cast
  ring_nf

/-- For real `s`, `ω_s(r)` is the real integral. -/
theorem omega_ofReal (t r : ℝ) :
    omega t r = ((π⁻¹ * ∫ θ in (0 : ℝ)..π, Real.exp (-t * Real.log (qq r θ)) : ℝ) : ℂ) := by
  simp only [omega, ker_ofReal, intervalIntegral.integral_ofReal]
  push_cast
  ring

theorem continuous_kerR (t r : ℝ) : Continuous fun θ => Real.exp (-t * Real.log (qq r θ)) := by
  have : Continuous fun θ => qq r θ := by unfold qq; fun_prop
  exact Real.continuous_exp.comp (continuous_const.mul (this.log fun θ => (qq_pos r θ).ne'))

theorem qq_le_exp {r : ℝ} (hr : 0 ≤ r) (θ : ℝ) : qq r θ ≤ Real.exp r := by
  have hs := Real.sinh_nonneg_iff.2 hr
  have : -(sinh r * cos θ) ≤ sinh r := by nlinarith [Real.neg_one_le_cos θ]
  unfold qq
  rw [← Real.cosh_add_sinh]
  linarith

theorem omegaR_lower {t r : ℝ} (ht : 0 ≤ t) (hr : 0 ≤ r) :
    Real.exp (-t * r) ≤ π⁻¹ * ∫ θ in (0 : ℝ)..π, Real.exp (-t * Real.log (qq r θ)) := by
  have hm : ∫ _θ in (0 : ℝ)..π, Real.exp (-t * r) ≤ ∫ θ in (0 : ℝ)..π, Real.exp (-t * Real.log (qq r θ)) := by
    refine integral_mono_on Real.pi_pos.le intervalIntegrable_const ((continuous_kerR t r).intervalIntegrable _ _)
      fun θ _ => Real.exp_le_exp.2 ?_
    have : Real.log (qq r θ) ≤ r := (Real.log_le_iff_le_exp (qq_pos r θ)).2 (qq_le_exp hr θ)
    nlinarith
  rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero] at hm
  calc Real.exp (-t * r) = π⁻¹ * (π * Real.exp (-t * r)) := by field_simp
    _ ≤ _ := by gcongr

/-- **The lower bound.** For real `s ≤ 1` and `r ≥ 0`, `ω_s(r)` is real and at least `e^{−(1−s) r}`. For `s ∈ (½, 1)` the
exponent `1 − s` is below `½`. -/
theorem omega_lower {s r : ℝ} (hs : s ≤ 1) (hr : 0 ≤ r) :
    (omega s r).im = 0 ∧ Real.exp (-(1 - s) * r) ≤ (omega s r).re := by
  rw [omega_symm _ hr, show (1 : ℂ) - s = ((1 - s : ℝ) : ℂ) by push_cast; ring, omega_ofReal]
  simp only [Complex.ofReal_im, Complex.ofReal_re, true_and]
  exact omegaR_lower (by linarith) hr

theorem norm_omega_lower {s r : ℝ} (hs : s ≤ 1) (hr : 0 ≤ r) : Real.exp (-(1 - s) * r) ≤ ‖omega s r‖ :=
  (omega_lower hs hr).2.trans (Complex.re_le_norm _)

theorem omegaR_lower_big {t r : ℝ} (ht : t ≤ 0) (hr : 0 ≤ r) :
    Real.exp (-t * (r - Real.log 2)) / 2 ≤ π⁻¹ * ∫ θ in (0 : ℝ)..π, Real.exp (-t * Real.log (qq r θ)) := by
  have hi : ∀ a b : ℝ, IntervalIntegrable (fun θ => Real.exp (-t * Real.log (qq r θ))) volume a b :=
    fun a b => (continuous_kerR t r).intervalIntegrable a b
  rw [← integral_add_adjacent_intervals (hi 0 (π / 2)) (hi (π / 2) π)]
  have h1 : 0 ≤ ∫ θ in (0 : ℝ)..π / 2, Real.exp (-t * Real.log (qq r θ)) :=
    integral_nonneg (by positivity) fun θ _ => (Real.exp_pos _).le
  have h2 : ∫ _θ in π / 2..π, Real.exp (-t * (r - Real.log 2)) ≤
      ∫ θ in π / 2..π, Real.exp (-t * Real.log (qq r θ)) := by
    refine integral_mono_on (by linarith [Real.pi_pos]) intervalIntegrable_const (hi _ _) fun θ hθ => ?_
    refine Real.exp_le_exp.2 ?_
    have hc : cos θ ≤ 0 := Real.cos_nonpos_of_pi_div_two_le_of_le hθ.1 (by linarith [hθ.2, Real.pi_pos])
    have hs := Real.sinh_nonneg_iff.2 hr
    have hq : Real.exp r / 2 ≤ qq r θ := by
      have : Real.exp r / 2 ≤ cosh r := by rw [Real.cosh_eq]; linarith [Real.exp_pos (-r)]
      unfold qq
      nlinarith
    have hl : r - Real.log 2 ≤ Real.log (qq r θ) := by
      have := Real.log_le_log (by positivity) hq
      rwa [Real.log_div (Real.exp_pos r).ne' two_ne_zero, Real.log_exp] at this
    nlinarith
  rw [intervalIntegral.integral_const, smul_eq_mul] at h2
  have hπ : 0 < π := Real.pi_pos
  calc Real.exp (-t * (r - Real.log 2)) / 2 = π⁻¹ * ((π - π / 2) * Real.exp (-t * (r - Real.log 2))) := by
        field_simp; ring
    _ ≤ π⁻¹ * ((∫ θ in (0 : ℝ)..π / 2, Real.exp (-t * Real.log (qq r θ))) +
        ∫ θ in π / 2..π, Real.exp (-t * Real.log (qq r θ))) := by gcongr; linarith

/-- For real `s ≥ 1` and `r ≥ 0`, `ω_s(r) ≥ ½ e^{(s−1)(r − log 2)}`. -/
theorem omega_lower_big {s r : ℝ} (hs : 1 ≤ s) (hr : 0 ≤ r) :
    (omega s r).im = 0 ∧ Real.exp ((s - 1) * (r - Real.log 2)) / 2 ≤ (omega s r).re := by
  rw [omega_symm _ hr, show (1 : ℂ) - s = ((1 - s : ℝ) : ℂ) by push_cast; ring, omega_ofReal]
  simp only [Complex.ofReal_im, Complex.ofReal_re, true_and]
  have := omegaR_lower_big (t := 1 - s) (by linarith) hr
  rw [show (s - 1) * (r - Real.log 2) = -(1 - s) * (r - Real.log 2) by ring]
  exact this

/-- **For real `s > 1`, `ω_s` is unbounded** on `r ≥ 0`. -/
theorem omega_unbounded {s : ℝ} (hs : 1 < s) (M : ℝ) : ∃ r : ℝ, 0 ≤ r ∧ M < ‖omega s r‖ := by
  have hs1 : 0 < s - 1 := by linarith
  set A : ℝ := 2 * (|M| + 1) with hA
  have hA1 : 2 ≤ A := by rw [hA]; linarith [abs_nonneg M]
  have hlog : 0 ≤ Real.log A := Real.log_nonneg (by linarith)
  refine ⟨Real.log 2 + Real.log A / (s - 1), by positivity, ?_⟩
  have hr : 0 ≤ Real.log 2 + Real.log A / (s - 1) := by positivity
  have h := (omega_lower_big hs.le hr).2
  have e : (s - 1) * (Real.log 2 + Real.log A / (s - 1) - Real.log 2) = Real.log A := by field_simp; ring
  rw [e, Real.exp_log (by linarith)] at h
  have : M < A / 2 := by rw [hA]; linarith [le_abs_self M]
  exact this.trans_le (h.trans (Complex.re_le_norm _))

end RH.SelbergQuarter

#print axioms RH.SelbergQuarter.radial_unique
#print axioms RH.SelbergQuarter.omega_radialSol
#print axioms RH.SelbergQuarter.omega_zero
#print axioms RH.SelbergQuarter.omega_symm
#print axioms RH.SelbergQuarter.omega_lower
#print axioms RH.SelbergQuarter.norm_omega_lower
#print axioms RH.SelbergQuarter.omega_lower_big
#print axioms RH.SelbergQuarter.omega_unbounded
