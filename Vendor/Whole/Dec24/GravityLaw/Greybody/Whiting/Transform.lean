import Vendor.Whole.Dec24.GravityLaw.Greybody.Whiting.Contour

/-!
# Whiting's transform of a mode: convergence, derivatives, and the transformed equation

Hypotheses throughout: `0 ≤ a < M`, `ω > 0`, and `ContourMode M a om m lam L Rc Pc`, what `Whiting/Contour.lean` asks of a mode on the
contour `r₊ + i t`.

* `norm_kern_cpt`, `norm_Eh`: the exact sizes of the kernel and of `(it)^ξ` on the contour (these two do not use the mode).
* `exists_Gint_bound`: one integrable function of `t` bounds the integrands of the transform and of its first two `x`-derivatives
  for every `x ≥ r₊`. `Gint_integrableOn`: they are integrable.
* `Gw_tendsto_horizon`: the integrals `Gw 0`, `Gw 1`, `Gw 2` have their values at `r₊` as limits from the right.
* `Gw_hasDerivAt`: `(Gw j)′ = Gw (j + 1)` on `x > r₊`, for `j = 0, 1`.
* `Gw_equation`: `A₂ Gw 2 + A₁ Gw 1 + A₀ Gw 0 = 0` on `x > r₊`.
* `transform_solves`: `pref · Gw 0`, in the tortoise coordinate, solves `ũ″ + PhiW ũ = 0` on the line.

The method. For `x ≥ r₊` the kernel is `O(e^{−ωt})` on the contour, uniformly in `x`, and the mode is `O((1 + t)^N e^{−ωt})`, which
gives the bound; the rest of the first four items is dominated convergence. For the equation, `kernel_identity` turns the left side
into `c(x) ∫ rhoL · kern · Rc · i dt`, and the integrand is the `t`-derivative of `Δ ∂_r kern · Rc − kern · Pc` (`Transform.flux_hasDerivAt`).
That function tends to `0` at `t = ∞` by the decay, and at `t = 0⁺` because `Δ ∂_r kern/kern → ξ d` and `Pc − ξ d Rc → 0`.

Not in this file: the behaviour of `pref · Gw 0` at the two ends of the line, and that a mode vanishes.

On the proof path: `Whiting/Ends.lean` reads off the two ends of `ut` and concludes with the flux identity.
-/

set_option autoImplicit false

noncomputable section

namespace RH.GravityLaw.Greybody.Whiting

open Filter Topology Set Complex MeasureTheory RH.GravityLaw.Greybody
open RH.KerrComplexTime (rp rm)

variable {M a : ℝ}

/-! ## Sizes on the contour -/

/-- **The size of the kernel on the contour**, for `0 ≤ a < M`, `t > 0` and every real `x` (exact). -/
theorem norm_kern_cpt (ha : 0 ≤ a) (h : a < M) (om m x : ℝ) {t : ℝ} (ht : 0 < t) :
    ‖kern M a om m x (cpt M a t)‖ = Real.exp (-(2 * om / gap M a * (x - rm M a) * t) + om * t
      - Km M a om m / gap M a * Complex.arg (gap M a + I * t) + Kp M a om m / gap M a * (Real.pi / 2)) := by
  have hg : (gap M a : ℂ) ≠ 0 := by exact_mod_cast (gap_pos ha h).ne'
  have hl : (Complex.log (I * t)).im = Real.pi / 2 := by
    rw [Complex.log_im, mul_comm, Complex.arg_real_mul _ ht, Complex.arg_I]
  have e1 : ((2 * I * om / gap M a) * (x - rm M a) * (gap M a + I * t) : ℂ) =
      ((-(2 * om / gap M a * (x - rm M a) * t) : ℝ) : ℂ) + ((2 * om * (x - rm M a) : ℝ) : ℂ) * I := by
    push_cast; field_simp; linear_combination (om * (x - rm M a) * t : ℂ) * I_sq
  have e2 : etaW M a om m = ((Km M a om m / gap M a : ℝ) : ℂ) * I := by unfold etaW; push_cast; ring
  have e3 : xiW M a om m = ((-(Kp M a om m / gap M a) : ℝ) : ℂ) * I := by unfold xiW; push_cast; ring
  have e4 : (-(I * om * cpt M a t) : ℂ) = ((om * t : ℝ) : ℂ) + ((-(om * rp M a) : ℝ) : ℂ) * I := by
    unfold cpt; push_cast; linear_combination (-(om * t : ℂ)) * I_sq
  unfold kern
  rw [cpt_sub_rm, cpt_sub_rp, e1, e2, e3, e4]
  simp only [norm_mul, Complex.norm_exp, ← Real.exp_add]
  congr 1
  simp only [Complex.add_re, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, hl,
    Complex.log_im]
  ring

/-- **The size of `(it)^ξ`** for `t > 0`: a constant. -/
theorem norm_Eh (M a om m : ℝ) {t : ℝ} (ht : 0 < t) : ‖Eh M a om m t‖ = Real.exp (Kp M a om m / gap M a * (Real.pi / 2)) := by
  have hl : (Complex.log (I * t)).im = Real.pi / 2 := by
    rw [Complex.log_im, mul_comm, Complex.arg_real_mul _ ht, Complex.arg_I]
  have e3 : xiW M a om m = ((-(Kp M a om m / gap M a) : ℝ) : ℂ) * I := by unfold xiW; push_cast; ring
  unfold Eh
  rw [e3, Complex.norm_exp]
  congr 1
  simp only [Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, hl]
  ring

namespace Transform

/-- A power of `1 + t` is at most a multiple of `e^{ωt}`. -/
theorem pow_le_exp {om : ℝ} (hom : 0 < om) (k : ℕ) : ∃ K : ℝ, 0 ≤ K ∧ ∀ t : ℝ, 0 ≤ t → (1 + t) ^ k ≤ K * Real.exp (om * t) := by
  refine ⟨k.factorial / om ^ k * Real.exp om, by positivity, fun t ht => ?_⟩
  have h1 := Real.pow_div_factorial_le_exp (om * (1 + t)) (by positivity) k
  rw [div_le_iff₀ (by positivity), mul_pow, mul_add, mul_one, Real.exp_add] at h1
  have h2 : 0 < om ^ k := by positivity
  rw [show (k.factorial : ℝ) / om ^ k * Real.exp om * Real.exp (om * t) =
    Real.exp om * Real.exp (om * t) * k.factorial / om ^ k by ring, le_div_iff₀ h2]
  linarith

/-- On the contour the kernel is at most `C e^{−ωt}`, with one `C` for all `x ≥ r₊`. -/
theorem kern_bound (ha : 0 ≤ a) (h : a < M) {om : ℝ} (hom : 0 < om) (m : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x, rp M a ≤ x → ∀ t, 0 < t → ‖kern M a om m x (cpt M a t)‖ ≤ C * Real.exp (-(om * t)) := by
  refine ⟨Real.exp (|Km M a om m / gap M a| * Real.pi + Kp M a om m / gap M a * (Real.pi / 2)), (Real.exp_pos _).le,
    fun x hx t ht => ?_⟩
  have hg := gap_pos ha h
  rw [norm_kern_cpt ha h om m x ht, ← Real.exp_add, Real.exp_le_exp]
  have h1 : 2 * om ≤ 2 * om / gap M a * (x - rm M a) := by
    calc 2 * om = 2 * om / gap M a * gap M a := by field_simp
      _ ≤ _ := by
        have : gap M a ≤ x - rm M a := by unfold gap; linarith
        gcongr
  have h2 := mul_le_mul_of_nonneg_right h1 ht.le
  have h3 : -(Km M a om m / gap M a * Complex.arg (gap M a + I * t)) ≤ |Km M a om m / gap M a| * Real.pi := by
    refine (neg_le_abs _).trans ?_
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (Complex.abs_arg_le_pi _) (abs_nonneg _)
  linarith

variable {om m lam : ℝ} {L : ℂ} {Rc Pc : ℝ → ℂ}

/-- The two bounds of a `ContourMode` in one, on all of `t > 0`. -/
theorem mode_bound (hom : 0 < om) (hc : ContourMode M a om m lam L Rc Pc) :
    ∃ (C : ℝ) (N : ℕ), 0 ≤ C ∧ ∀ t, 0 < t → ‖Rc t‖ + ‖Pc t‖ ≤ C * (1 + t) ^ N * Real.exp (-(om * t)) := by
  obtain ⟨C1, h1⟩ := hc.bounded
  obtain ⟨C2, N, h2⟩ := hc.decay
  refine ⟨|C1| * Real.exp om + |C2|, N, by positivity, fun t ht => ?_⟩
  have hp : 1 ≤ (1 + t) ^ N := one_le_pow₀ (by linarith)
  rcases le_total t 1 with h' | h'
  · have he : 1 ≤ Real.exp om * Real.exp (-(om * t)) := by
      rw [← Real.exp_add]; exact Real.one_le_exp (by nlinarith)
    calc ‖Rc t‖ + ‖Pc t‖ ≤ |C1| := (h1 t ht h').trans (le_abs_self _)
      _ ≤ |C1| * ((1 + t) ^ N * (Real.exp om * Real.exp (-(om * t)))) :=
        le_mul_of_one_le_right (abs_nonneg _) (one_le_mul_of_one_le_of_one_le hp he)
      _ = |C1| * Real.exp om * (1 + t) ^ N * Real.exp (-(om * t)) := by ring
      _ ≤ _ := by gcongr; exact le_add_of_nonneg_right (abs_nonneg _)
  · calc ‖Rc t‖ + ‖Pc t‖ ≤ C2 * t ^ N * Real.exp (-(om * t)) := h2 t h'
      _ ≤ |C2| * (1 + t) ^ N * Real.exp (-(om * t)) := by
        gcongr
        · exact le_abs_self _
        · linarith
      _ ≤ _ := by gcongr; exact le_add_of_nonneg_left (by positivity)

/-- `kern · (mode) · (1 + t)^k ≤ K e^{−ωt}`, uniformly in `x ≥ r₊`. -/
theorem weighted_bound (ha : 0 ≤ a) (h : a < M) (hom : 0 < om) (hc : ContourMode M a om m lam L Rc Pc) (k : ℕ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ x, rp M a ≤ x → ∀ t, 0 < t →
      ‖kern M a om m x (cpt M a t)‖ * (1 + t) ^ k * (‖Rc t‖ + ‖Pc t‖) ≤ K * Real.exp (-(om * t)) := by
  obtain ⟨C0, hC0, h0⟩ := kern_bound (M := M) (a := a) ha h hom m
  obtain ⟨C, N, hC, h1⟩ := mode_bound hom hc
  obtain ⟨K, hK, h2⟩ := pow_le_exp hom (k + N)
  refine ⟨C0 * C * K, by positivity, fun x hx t ht => ?_⟩
  have he : Real.exp (om * t) * Real.exp (-(om * t)) = 1 := by rw [← Real.exp_add]; simp
  calc ‖kern M a om m x (cpt M a t)‖ * (1 + t) ^ k * (‖Rc t‖ + ‖Pc t‖)
      ≤ (C0 * Real.exp (-(om * t))) * (1 + t) ^ k * (C * (1 + t) ^ N * Real.exp (-(om * t))) := by
        gcongr
        · exact h0 x hx t ht
        · exact h1 t ht
    _ = C0 * C * (1 + t) ^ (k + N) * (Real.exp (-(om * t)) * Real.exp (-(om * t))) := by rw [pow_add]; ring
    _ ≤ C0 * C * (K * Real.exp (om * t)) * (Real.exp (-(om * t)) * Real.exp (-(om * t))) := by gcongr; exact h2 t ht.le
    _ = C0 * C * K * Real.exp (-(om * t)) * (Real.exp (om * t) * Real.exp (-(om * t))) := by ring
    _ = _ := by rw [he, mul_one]

theorem norm_gap_add_le (ha : 0 ≤ a) (h : a < M) {t : ℝ} (ht : 0 < t) : ‖(gap M a + I * t : ℂ)‖ ≤ (1 + gap M a) * (1 + t) := by
  have hg := gap_pos ha h
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, Complex.norm_I, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg hg.le, Real.norm_of_nonneg ht.le]
  nlinarith [mul_pos hg ht]

theorem kern_cpt_hasDerivAt (ha : 0 ≤ a) (h : a < M) (om m x : ℝ) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun t : ℝ => kern M a om m x (cpt M a t))
      (I * (kern M a om m x (cpt M a t) * logD M a om m x (cpt M a t))) t :=
  (kern_hasDerivAt M a om m x (cpt_sub_rp_mem ha h ht) (cpt_sub_rm_mem ha h ht)).scomp t (cpt_hasDerivAt M a t)

theorem cpt_continuous (M a : ℝ) : Continuous (fun t : ℝ => cpt M a t) := by unfold cpt; fun_prop

theorem Gint_continuousOn (ha : 0 ≤ a) (h : a < M) (hc : ContourMode M a om m lam L Rc Pc) (j : ℕ) (x : ℝ) :
    ContinuousOn (Gint M a om m Rc j x) (Ioi 0) := fun t ht => by
  have h1 := (kern_cpt_hasDerivAt ha h om m x ht).continuousAt
  have h2 := (hc.ode_R t ht).continuousAt
  have h3 := (cpt_continuous M a).continuousAt (x := t)
  exact (((h1.mul ((continuousAt_const.mul (h3.sub continuousAt_const)).pow j)).mul h2).mul continuousAt_const).continuousWithinAt

theorem Gint_meas (ha : 0 ≤ a) (h : a < M) (hc : ContourMode M a om m lam L Rc Pc) (j : ℕ) (x : ℝ) :
    AEStronglyMeasurable (Gint M a om m Rc j x) (volume.restrict (Ioi 0)) :=
  (Gint_continuousOn ha h hc j x).aestronglyMeasurable measurableSet_Ioi

theorem Gint_hasDerivAt_x (M a om m : ℝ) (Rc : ℝ → ℂ) (j : ℕ) (x t : ℝ) :
    HasDerivAt (fun x => Gint M a om m Rc j x t) (Gint M a om m Rc (j + 1) x t) x := by
  refine ((((kern_hasDerivAt_x M a om m x (cpt M a t)).mul_const _).mul_const (Rc t)).mul_const I).congr_deriv ?_
  unfold Gint; rw [pow_succ]; ring

end Transform

open Transform

/-! ## The integrals -/

/-- **One integrable function bounds the integrand and its first two `x`-derivatives for every `x ≥ r₊`**, for `0 ≤ a < M`, `ω > 0` and a
mode on the contour. -/
theorem exists_Gint_bound (ha : 0 ≤ a) (h : a < M) {om m lam : ℝ} (hom : 0 < om) {L : ℂ} {Rc Pc : ℝ → ℂ}
    (hc : ContourMode M a om m lam L Rc Pc) :
    ∃ g : ℝ → ℝ, IntegrableOn g (Ioi 0) ∧ ∀ j ≤ 2, ∀ x, rp M a ≤ x → ∀ t, 0 < t → ‖Gint M a om m Rc j x t‖ ≤ g t := by
  obtain ⟨K, hK, hb⟩ := weighted_bound ha h hom hc 2
  have hg := gap_pos ha h
  set A : ℝ := 1 + 2 * om / gap M a * (1 + gap M a) with hA
  have hA1 : 1 ≤ A := by rw [hA]; exact le_add_of_nonneg_right (by positivity)
  refine ⟨fun t => A ^ 2 * K * Real.exp (-om * t), (exp_neg_integrableOn_Ioi 0 hom).const_mul _, fun j hj x hx t ht => ?_⟩
  have hk : ‖(2 * I * om / gap M a) * (cpt M a t - rm M a)‖ ≤ A * (1 + t) := by
    have e : ‖(2 * I * om / gap M a : ℂ)‖ = 2 * om / gap M a := by
      simp [abs_of_pos hom, abs_of_pos hg]
    rw [norm_mul, e, cpt_sub_rm]
    calc 2 * om / gap M a * ‖(gap M a + I * t : ℂ)‖ ≤ 2 * om / gap M a * ((1 + gap M a) * (1 + t)) := by
          gcongr; exact norm_gap_add_le ha h ht
      _ ≤ _ := by rw [hA]; nlinarith
  have hAt : 1 ≤ A * (1 + t) := one_le_mul_of_one_le_of_one_le hA1 (by linarith)
  have hj' : ‖(2 * I * om / gap M a) * (cpt M a t - rm M a)‖ ^ j ≤ (A * (1 + t)) ^ 2 :=
    (pow_le_pow_left₀ (norm_nonneg _) hk j).trans (pow_le_pow_right₀ hAt hj)
  unfold Gint
  rw [norm_mul, norm_mul, norm_mul, norm_pow, Complex.norm_I, mul_one]
  calc _ ≤ ‖kern M a om m x (cpt M a t)‖ * (A * (1 + t)) ^ 2 * (‖Rc t‖ + ‖Pc t‖) := by
        gcongr; exact le_add_of_nonneg_right (norm_nonneg _)
    _ = A ^ 2 * (‖kern M a om m x (cpt M a t)‖ * (1 + t) ^ 2 * (‖Rc t‖ + ‖Pc t‖)) := by ring
    _ ≤ A ^ 2 * (K * Real.exp (-(om * t))) := mul_le_mul_of_nonneg_left (hb x hx t ht) (by positivity)
    _ = _ := by simp only [neg_mul]; ring

/-- **The integrals `Gw 0`, `Gw 1`, `Gw 2` converge absolutely** for `x ≥ r₊`, under the same hypotheses. -/
theorem Gint_integrableOn (ha : 0 ≤ a) (h : a < M) {om m lam : ℝ} (hom : 0 < om) {L : ℂ} {Rc Pc : ℝ → ℂ}
    (hc : ContourMode M a om m lam L Rc Pc) {j : ℕ} (hj : j ≤ 2) {x : ℝ} (hx : rp M a ≤ x) :
    IntegrableOn (Gint M a om m Rc j x) (Ioi 0) := by
  obtain ⟨g, hg, hb⟩ := exists_Gint_bound ha h hom hc
  refine Integrable.mono' hg (Gint_meas ha h hc j x) ?_
  filter_upwards [self_mem_ae_restrict measurableSet_Ioi] with t ht using hb j hj x hx t ht

/-- **`Gw j`, `j ≤ 2`, has its value at `r₊` as limit from the right**, under the same hypotheses. -/
theorem Gw_tendsto_horizon (ha : 0 ≤ a) (h : a < M) {om m lam : ℝ} (hom : 0 < om) {L : ℂ} {Rc Pc : ℝ → ℂ}
    (hc : ContourMode M a om m lam L Rc Pc) {j : ℕ} (hj : j ≤ 2) :
    Tendsto (Gw M a om m Rc j) (𝓝[>] rp M a) (𝓝 (Gw M a om m Rc j (rp M a))) := by
  obtain ⟨g, hg, hb⟩ := exists_Gint_bound ha h hom hc
  refine tendsto_integral_filter_of_dominated_convergence g (Eventually.of_forall fun x => Gint_meas ha h hc j x) ?_ hg ?_
  · filter_upwards [self_mem_nhdsWithin] with x hx
    filter_upwards [self_mem_ae_restrict measurableSet_Ioi] with t ht using hb j hj x (le_of_lt hx) t ht
  · exact Eventually.of_forall fun t => (Gint_hasDerivAt_x M a om m Rc j (rp M a) t).continuousAt.tendsto.mono_left nhdsWithin_le_nhds

/-- **Differentiation under the integral sign**: `(Gw j)′ = Gw (j + 1)` at `x > r₊`, for `j ≤ 1`, under the same hypotheses. -/
theorem Gw_hasDerivAt (ha : 0 ≤ a) (h : a < M) {om m lam : ℝ} (hom : 0 < om) {L : ℂ} {Rc Pc : ℝ → ℂ}
    (hc : ContourMode M a om m lam L Rc Pc) {j : ℕ} (hj : j ≤ 1) {x : ℝ} (hx : rp M a < x) :
    HasDerivAt (Gw M a om m Rc j) (Gw M a om m Rc (j + 1) x) x := by
  obtain ⟨g, hg, hb⟩ := exists_Gint_bound ha h hom hc
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := fun x t => Gint M a om m Rc j x t)
    (F' := fun x t => Gint M a om m Rc (j + 1) x t) (bound := g) (Ioi_mem_nhds hx)
    (Eventually.of_forall fun x => Gint_meas ha h hc j x) (Gint_integrableOn ha h hom hc (by omega) hx.le)
    (Gint_meas ha h hc (j + 1) x) ?_ hg ?_).2
  · filter_upwards [self_mem_ae_restrict measurableSet_Ioi] with t ht y hy using hb (j + 1) (by omega) y (le_of_lt hy) t ht
  · exact Eventually.of_forall fun t y _ => Gint_hasDerivAt_x M a om m Rc j y t

/-! ## The transformed equation -/

namespace Transform

variable {om m lam : ℝ} {L : ℂ} {Rc Pc : ℝ → ℂ}

/-- The boundary term `Δ ∂_r kern · R − kern · P` on the contour. -/
def flux (M a om m : ℝ) (Rc Pc : ℝ → ℂ) (x t : ℝ) : ℂ :=
  DelC M a (cpt M a t) * (kern M a om m x (cpt M a t) * logD M a om m x (cpt M a t)) * Rc t - kern M a om m x (cpt M a t) * Pc t

/-- Its derivative along the contour is `i · rhoL · kern · R`: the terms with `K²/Δ − lam` cancel. -/
theorem flux_hasDerivAt (ha : 0 ≤ a) (h : a < M) (hc : ContourMode M a om m lam L Rc Pc) (x : ℝ) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (flux M a om m Rc Pc x)
      (I * (kern M a om m x (cpt M a t) * rhoL M a om m lam x (cpt M a t) * Rc t)) t := by
  have hD := DelC_ne_zero_of_Hdom ha h (cpt_mem_Hdom ha h ht)
  have h1 := (kern_radial ha h om m lam x (cpt_sub_rp_mem ha h ht) (cpt_sub_rm_mem ha h ht)).scomp t (cpt_hasDerivAt M a t)
  have h2 := kern_cpt_hasDerivAt ha h om m x ht
  refine ((h1.fun_mul (hc.ode_R t ht)).fun_sub (h2.fun_mul (hc.ode_P t ht))).congr_deriv ?_
  simp only [smul_eq_mul, Function.comp_apply]
  field_simp
  ring

/-- On the contour `Δ ∂_r kern = kern · bdry`. -/
theorem flux_eq (ha : 0 ≤ a) (h : a < M) (x : ℝ) {t : ℝ} (ht : 0 < t) :
    flux M a om m Rc Pc x t = kern M a om m x (cpt M a t) * (bdry M a om m x (cpt M a t) * Rc t - Pc t) := by
  unfold flux
  rw [← DelC_mul_logD ha h om m x (slitPlane_ne_zero (cpt_sub_rp_mem ha h ht)) (slitPlane_ne_zero (cpt_sub_rm_mem ha h ht))]
  ring

/-- `bdry = ξ d` at `r₊`. -/
theorem bdry_rp (ha : 0 ≤ a) (h : a < M) (om m x : ℝ) : bdry M a om m x (rp M a) = xiW M a om m * gap M a := by
  have hg : (gap M a : ℂ) ≠ 0 := by exact_mod_cast (gap_pos ha h).ne'
  have hd : (rp M a : ℂ) - rm M a = gap M a := by unfold gap; push_cast; ring
  unfold bdry DelC xiW
  rw [Kp_eq, hd]
  push_cast
  field_simp
  ring

/-- `bdry` grows at most quadratically along the contour. -/
theorem bdry_bound (ha : 0 ≤ a) (h : a < M) (om m x : ℝ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ t, 0 < t → ‖bdry M a om m x (cpt M a t)‖ ≤ B * (1 + t) ^ 2 := by
  have hg := gap_pos ha h
  set c1 : ℂ := om * (2 * (x - rm M a) - gap M a) / gap M a with h1
  set c3 : ℂ := 2 * M * om with h3
  refine ⟨(‖c1‖ + ‖(Km M a om m : ℂ)‖ + ‖c3‖) * (1 + gap M a), by positivity, fun t ht => ?_⟩
  have hz := norm_gap_add_le ha h ht
  have ht1 : 1 ≤ 1 + t := by linarith
  have hw : ‖DelC M a (cpt M a t)‖ ≤ (1 + gap M a) * (1 + t) ^ 2 := by
    unfold DelC
    rw [cpt_sub_rp, cpt_sub_rm, norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_of_nonneg ht.le]
    calc t * ‖(gap M a + I * t : ℂ)‖ ≤ (1 + t) * ((1 + gap M a) * (1 + t)) := by gcongr; linarith
      _ = _ := by ring
  have hz' : ‖(gap M a + I * t : ℂ)‖ ≤ (1 + gap M a) * (1 + t) ^ 2 :=
    hz.trans (by gcongr; exact le_self_pow₀ ht1 two_ne_zero)
  have hone : 1 ≤ (1 + gap M a) * (1 + t) ^ 2 := one_le_mul_of_one_le_of_one_le (by linarith) (one_le_pow₀ ht1)
  have e : bdry M a om m x (cpt M a t) =
      I * (c1 * DelC M a (cpt M a t) - Km M a om m - c3 * (gap M a + I * t)) := by
    unfold bdry; rw [cpt_sub_rm]
  rw [e, norm_mul, Complex.norm_I, one_mul]
  calc _ ≤ ‖c1‖ * ‖DelC M a (cpt M a t)‖ + ‖(Km M a om m : ℂ)‖ * 1 + ‖c3‖ * ‖(gap M a + I * t : ℂ)‖ := by
        rw [mul_one, ← norm_mul, ← norm_mul]
        exact (norm_sub_le _ _).trans (by gcongr; exact norm_sub_le _ _)
    _ ≤ ‖c1‖ * ((1 + gap M a) * (1 + t) ^ 2) + ‖(Km M a om m : ℂ)‖ * ((1 + gap M a) * (1 + t) ^ 2) +
        ‖c3‖ * ((1 + gap M a) * (1 + t) ^ 2) := by gcongr
    _ = _ := by ring

/-- The boundary term vanishes at the far end of the contour, for `x ≥ r₊`. -/
theorem flux_tendsto_atTop (ha : 0 ≤ a) (h : a < M) (hom : 0 < om) (hc : ContourMode M a om m lam L Rc Pc) {x : ℝ}
    (hx : rp M a ≤ x) : Tendsto (flux M a om m Rc Pc x) atTop (𝓝 0) := by
  obtain ⟨B, hB, hb⟩ := bdry_bound ha h om m x
  obtain ⟨K, hK, hk⟩ := weighted_bound ha h hom hc 2
  have t0 : Tendsto (fun t : ℝ => (B + 1) * (K * Real.exp (-(om * t)))) atTop (𝓝 0) := by
    have := (Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.const_mul_atTop hom)).const_mul ((B + 1) * K)
    rw [mul_zero] at this
    exact this.congr fun t => by simp only [Function.comp_apply, id]; ring
  refine squeeze_zero_norm' ?_ t0
  filter_upwards [eventually_gt_atTop 0] with t ht
  have h1 : 1 ≤ (1 + t) ^ 2 := one_le_pow₀ (by linarith)
  rw [flux_eq ha h x ht, norm_mul]
  calc _ ≤ ‖kern M a om m x (cpt M a t)‖ * ((B * (1 + t) ^ 2 + (1 + t) ^ 2) * (‖Rc t‖ + ‖Pc t‖)) := by
        gcongr
        refine (norm_sub_le _ _).trans ?_
        rw [norm_mul]
        have h2 := mul_le_mul_of_nonneg_right (hb t ht) (norm_nonneg (Rc t))
        have h3 := le_mul_of_one_le_left (norm_nonneg (Pc t)) h1
        have h4 : 0 ≤ B * (1 + t) ^ 2 * ‖Pc t‖ := by positivity
        have h5 : 0 ≤ (1 + t) ^ 2 * ‖Rc t‖ := by positivity
        linarith
    _ = (B + 1) * (‖kern M a om m x (cpt M a t)‖ * (1 + t) ^ 2 * (‖Rc t‖ + ‖Pc t‖)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (hk x hx t ht) (by positivity)

/-- The boundary term vanishes at the horizon end of the contour, for `x ≥ r₊`: this is where `Pc − ξ d Rc → 0` is used. -/
theorem flux_tendsto_zero (ha : 0 ≤ a) (h : a < M) (hom : 0 < om) (hc : ContourMode M a om m lam L Rc Pc) {x : ℝ}
    (hx : rp M a ≤ x) : Tendsto (flux M a om m Rc Pc x) (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨C0, hC0, h0⟩ := kern_bound (M := M) (a := a) ha h hom m
  obtain ⟨C, hC⟩ := hc.bounded
  have hbd : Tendsto (fun t : ℝ => bdry M a om m x (cpt M a t) - xiW M a om m * gap M a) (𝓝[>] 0) (𝓝 0) := by
    have c1 : ContinuousAt (fun t : ℝ => bdry M a om m x (cpt M a t)) 0 :=
      (bdry_hasDerivAt M a om m x _).continuousAt.comp (cpt_continuous M a).continuousAt
    have c2 := c1.tendsto
    rw [show cpt M a 0 = rp M a by simp [cpt], bdry_rp ha h] at c2
    simpa using (c2.mono_left nhdsWithin_le_nhds).sub_const (xiW M a om m * gap M a)
  have t0 := ((hbd.norm.mul_const C).add hc.horizon_P.norm).const_mul C0
  simp only [norm_zero, zero_mul, add_zero, mul_zero] at t0
  refine squeeze_zero_norm' ?_ t0
  filter_upwards [Ioc_mem_nhdsGT (zero_lt_one' ℝ)] with t ht
  have hR : ‖Rc t‖ ≤ C := (le_add_of_nonneg_right (norm_nonneg _)).trans (hC t ht.1 ht.2)
  have hk : ‖kern M a om m x (cpt M a t)‖ ≤ C0 :=
    (h0 x hx t ht.1).trans (mul_le_of_le_one_right hC0 (Real.exp_le_one_iff.2 (by nlinarith [mul_pos hom ht.1])))
  rw [flux_eq ha h x ht.1, norm_mul]
  refine mul_le_mul hk ?_ (norm_nonneg _) hC0
  rw [show bdry M a om m x (cpt M a t) * Rc t - Pc t = (bdry M a om m x (cpt M a t) - xiW M a om m * gap M a) * Rc t -
    (Pc t - xiW M a om m * gap M a * Rc t) by ring]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_mul]
  gcongr

end Transform

/-- **The transform satisfies the transformed equation**: `A₂ Gw 2 + A₁ Gw 1 + A₀ Gw 0 = 0` at every `x > r₊`, for `0 ≤ a < M`, `ω > 0`
and a mode on the contour. -/
theorem Gw_equation (ha : 0 ≤ a) (h : a < M) {om m lam : ℝ} (hom : 0 < om) {L : ℂ} {Rc Pc : ℝ → ℂ}
    (hc : ContourMode M a om m lam L Rc Pc) {x : ℝ} (hx : rp M a < x) :
    A2 M a x * Gw M a om m Rc 2 x + A1 M a om x * Gw M a om m Rc 1 x + A0 M a om m lam x * Gw M a om m Rc 0 x = 0 := by
  have i2 := (Gint_integrableOn ha h hom hc le_rfl hx.le).const_mul (A2 M a x)
  have i1 := (Gint_integrableOn ha h hom hc one_le_two hx.le).const_mul (A1 M a om x)
  have i0 := (Gint_integrableOn ha h hom hc zero_le_two hx.le).const_mul (A0 M a om m lam x)
  have key := integral_Ioi_of_hasDerivAt_of_tendsto
    (f := Function.update (fun t => (cW M a x : ℂ) * flux M a om m Rc Pc x t) 0 0)
    (f' := fun t => A2 M a x * Gint M a om m Rc 2 x t + A1 M a om x * Gint M a om m Rc 1 x t + A0 M a om m lam x * Gint M a om m Rc 0 x t)
    (a := 0) (m := 0) ?_ ?_ ((i2.add i1).add i0) ?_
  · have e1 := integral_add (i2.add i1) i0
    have e2 := integral_add i2 i1
    simp only [Pi.add_apply] at e1 e2
    rw [e1, e2, integral_const_mul, integral_const_mul, integral_const_mul,
      Function.update_self, sub_zero] at key
    exact key
  · rw [continuousWithinAt_update_same, Ici_sdiff_left]
    simpa using (flux_tendsto_zero ha h hom hc hx.le).const_mul (cW M a x : ℂ)
  · intro t ht
    have ev : Function.update (fun t => (cW M a x : ℂ) * flux M a om m Rc Pc x t) 0 0 =ᶠ[𝓝 t]
        fun t => (cW M a x : ℂ) * flux M a om m Rc Pc x t := by
      filter_upwards [Ioi_mem_nhds ht] with s hs
      exact Function.update_of_ne (ne_of_gt hs) _ _
    refine (((flux_hasDerivAt ha h hc x ht).const_mul (cW M a x : ℂ)).congr_of_eventuallyEq ev).congr_deriv ?_
    unfold Gint
    linear_combination (-(kern M a om m x (cpt M a t) * Rc t * I)) * kernel_identity ha h om m lam hx (cpt M a t)
  · have t0 := (flux_tendsto_atTop ha h hom hc hx.le).const_mul (cW M a x : ℂ)
    rw [mul_zero] at t0
    refine t0.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with t ht
    rw [Function.update_of_ne ht.ne']

/-- **`ũ = pref · Gw 0`, in the tortoise coordinate, solves `ũ″ + PhiW ũ = 0` on the line**, for `0 ≤ a < M`, `ω > 0` and a mode on the
contour. -/
theorem transform_solves (ha : 0 ≤ a) (h : a < M) {om m lam : ℝ} (hom : 0 < om) {L : ℂ} {Rc Pc : ℝ → ℂ}
    (hc : ContourMode M a om m lam L Rc Pc) :
    Solves (fun y => PhiW M a om m lam (rOf M a y)) (ut M a om (Gw M a om m Rc 0))
      (ut' M a om (Gw M a om m Rc 0) (Gw M a om m Rc 1)) :=
  solves_of_transformed ha h (fun _ hx => Gw_hasDerivAt ha h hom hc zero_le_one hx)
    (fun _ hx => Gw_hasDerivAt ha h hom hc le_rfl hx) (fun _ hx => Gw_equation ha h hom hc hx)

end RH.GravityLaw.Greybody.Whiting
