import Vendor.Whole.Nov22.HeckeTouch.HawkingRungs

/-!
# The Gamma integral with a complex rate, and the transform of the horizon mode

`∫₀^∞ t^{a−1} e^{−ct} dt = c^{−a} Γ(a)` for `Re c > 0`, and from it the Fourier transform in the Kruskal coordinate `U` of the
mode `(−U)^{iν}`, `U < 0`, with the convergence factor `e^{εU}`; the ratio of the transform at `−k` to that at `k`.

On the proof path: this is where the factor `e^{−πω/κ}` of Hawking's radiation comes from.
-/

set_option autoImplicit false

noncomputable section

namespace RH.GravityLaw.Bogoliubov

open Complex MeasureTheory Set Filter Topology

/-- `t ↦ t^s e^{−δt}` is integrable on `(0, ∞)` for `s > −1`, `δ > 0`. -/
theorem integrableOn_rpow_exp {s δ : ℝ} (hs : -1 < s) (hδ : 0 < δ) :
    IntegrableOn (fun t : ℝ => t ^ s * Real.exp (-(δ * t))) (Ioi 0) := by
  have h := integrableOn_rpow_mul_exp_neg_mul_rpow (p := 1) hs one_pos hδ
  refine h.congr_fun (fun t _ => ?_) measurableSet_Ioi
  simp only [Real.rpow_one, neg_mul]

theorem norm_cpow_mul_cexp {t : ℝ} (ht : 0 < t) (a c : ℂ) :
    ‖(t : ℂ) ^ (a - 1) * cexp (-(c * t))‖ = t ^ (a.re - 1) * Real.exp (-(c.re * t)) := by
  rw [norm_mul, norm_cpow_eq_rpow_re_of_pos ht, Complex.norm_exp]
  simp

theorem measurable_cpow_cexp (a c : ℂ) :
    Measurable (fun t : ℝ => (t : ℂ) ^ (a - 1) * cexp (-(c * t))) := by
  fun_prop

/-- `t ↦ t^{a−1} e^{−ct}` is integrable on `(0, ∞)` for `Re a > 0`, `Re c > 0`. -/
theorem integrableOn_cpow_cexp {a c : ℂ} (ha : 0 < a.re) (hc : 0 < c.re) :
    IntegrableOn (fun t : ℝ => (t : ℂ) ^ (a - 1) * cexp (-(c * t))) (Ioi 0) := by
  refine (integrableOn_rpow_exp (s := a.re - 1) (by linarith) hc).mono'
    (measurable_cpow_cexp a c).aestronglyMeasurable ?_
  filter_upwards [self_mem_ae_restrict measurableSet_Ioi] with t ht
  rw [norm_cpow_mul_cexp ht]

/-- The Laplace transform `c ↦ ∫₀^∞ t^{a−1} e^{−ct} dt` is holomorphic on `Re c > 0`. -/
theorem differentiableAt_laplace {a c : ℂ} (ha : 0 < a.re) (hc : 0 < c.re) :
    DifferentiableAt ℂ (fun c : ℂ => ∫ t in Ioi (0 : ℝ), (t : ℂ) ^ (a - 1) * cexp (-(c * t))) c := by
  have hs : {z : ℂ | c.re / 2 < z.re} ∈ 𝓝 c :=
    (isOpen_lt continuous_const continuous_re).mem_nhds (by simp; linarith)
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F' := fun z (t : ℝ) => (t : ℂ) ^ (a - 1) * (cexp (-(z * t)) * (-t)))
    (bound := fun t : ℝ => t ^ a.re * Real.exp (-(c.re / 2 * t))) hs
    (Eventually.of_forall fun z => (measurable_cpow_cexp a z).aestronglyMeasurable)
    (integrableOn_cpow_cexp ha hc) ?_ ?_ (integrableOn_rpow_exp (by linarith) (by linarith)) ?_).2.differentiableAt
  · exact Measurable.aestronglyMeasurable (by fun_prop)
  · filter_upwards [self_mem_ae_restrict measurableSet_Ioi] with t ht z hz
    have ht' : (0 : ℝ) < t := ht
    rw [← mul_assoc, norm_mul, norm_cpow_mul_cexp ht', norm_neg, norm_real, Real.norm_of_nonneg ht'.le,
      show t ^ a.re = t ^ (a.re - 1) * t by
        rw [← Real.rpow_add_one ht'.ne']; congr 1; ring]
    have : Real.exp (-(z.re * t)) ≤ Real.exp (-(c.re / 2 * t)) :=
      Real.exp_le_exp.2 (by nlinarith [show c.re / 2 < z.re from hz])
    calc t ^ (a.re - 1) * Real.exp (-(z.re * t)) * t
        ≤ t ^ (a.re - 1) * Real.exp (-(c.re / 2 * t)) * t := by gcongr
      _ = _ := by ring
  · refine Eventually.of_forall fun t z _ => ?_
    have h1 : HasDerivAt (fun z : ℂ => -(z * (t : ℂ))) (-(t : ℂ)) z := by
      have := ((hasDerivAt_id z).mul_const (t : ℂ)).fun_neg
      simpa only [id, one_mul] using this
    exact h1.cexp.const_mul _

/-- **The Gamma integral with a complex rate**: `∫₀^∞ t^{a−1} e^{−ct} dt = c^{−a} Γ(a)` for `Re a > 0`, `Re c > 0`. It is the
integral behind the Fourier transform of the horizon mode. -/
theorem gammaLaplace {a c : ℂ} (ha : 0 < a.re) (hc : 0 < c.re) :
    ∫ t in Ioi (0 : ℝ), (t : ℂ) ^ (a - 1) * cexp (-(c * t)) = c ^ (-a) * Gamma a := by
  set U : Set ℂ := {z | 0 < z.re} with hU
  have hUo : IsOpen U := isOpen_lt continuous_const continuous_re
  have hconv : IsPreconnected U := (convex_halfSpace_re_gt 0).isPreconnected
  have h1 : AnalyticOnNhd ℂ (fun c : ℂ => ∫ t in Ioi (0 : ℝ), (t : ℂ) ^ (a - 1) * cexp (-(c * t))) U :=
    DifferentiableOn.analyticOnNhd (fun z hz => (differentiableAt_laplace ha hz).differentiableWithinAt) hUo
  have h2 : AnalyticOnNhd ℂ (fun c : ℂ => c ^ (-a) * Gamma a) U := by
    refine DifferentiableOn.analyticOnNhd (fun z hz => ?_) hUo
    have hz' : z ∈ slitPlane := Or.inl hz
    exact ((differentiableAt_id.cpow_const hz').mul_const _).differentiableWithinAt
  refine h1.eqOn_of_preconnected_of_frequently_eq h2 hconv (z₀ := 1) (by simp [hU]) ?_ hc
  have hreal : ∀ r : ℝ, 0 < r →
      (∫ t in Ioi (0 : ℝ), (t : ℂ) ^ (a - 1) * cexp (-((r : ℂ) * t))) = (r : ℂ) ^ (-a) * Gamma a := by
    intro r hr
    rw [Complex.integral_cpow_mul_exp_neg_mul_Ioi ha hr, one_div, Complex.inv_cpow _ _ (by
      rw [Complex.arg_ofReal_of_nonneg hr.le]; exact Real.pi_pos.ne), Complex.cpow_neg]
  have hseq : Tendsto (fun n : ℕ => (((1 + 1 / ((n : ℝ) + 1)) : ℝ) : ℂ)) atTop (𝓝[≠] 1) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall fun n => ?_⟩
    · have : Tendsto (fun n : ℕ => (1 + 1 / ((n : ℝ) + 1) : ℝ)) atTop (𝓝 (1 + 0)) :=
        tendsto_const_nhds.add tendsto_one_div_add_atTop_nhds_zero_nat
      rw [add_zero] at this
      exact_mod_cast (continuous_ofReal.tendsto 1).comp this
    · have : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
      simp only [mem_compl_iff, mem_singleton_iff]
      intro h
      have h' : (1 + 1 / ((n : ℝ) + 1) : ℝ) = 1 := by exact_mod_cast h
      linarith
  exact hseq.frequently (Frequently.of_forall fun n => hreal _ (by positivity))

/-! ## The mode and its transform in the Kruskal coordinate -/

/-- The Kruskal coordinate of the outgoing ray `u`: `U = −e^{−κu}`. -/
def kruskalU (κ u : ℝ) : ℝ := -Real.exp (-(κ * u))

/-- The outgoing mode of frequency `ω`: `e^{−iωu}`, `u = t − r*`. -/
def outMode (ω u : ℝ) : ℂ := cexp (-(I * ω * u))

/-- **The mode in the Kruskal coordinate**: `e^{−iωu} = (−U)^{iω/κ}` with `U = −e^{−κu}`. It turns the mode an outside observer
calls a pure frequency into a pure imaginary power of the coordinate that is regular on the horizon. -/
theorem outMode_kruskal {κ : ℝ} (hκ : κ ≠ 0) (ω u : ℝ) :
    outMode ω u = ((-kruskalU κ u : ℝ) : ℂ) ^ (((ω / κ : ℝ) : ℂ) * I) := by
  have hκ' : (κ : ℂ) ≠ 0 := by exact_mod_cast hκ
  rw [kruskalU, neg_neg, cpow_def_of_ne_zero (by exact_mod_cast (Real.exp_pos _).ne'), ← ofReal_log (Real.exp_pos _).le,
    Real.log_exp, outMode]
  congr 1
  push_cast
  field_simp

/-- The Fourier transform in `U` of the horizon mode `(−U)^{iν}`, `U < 0`, with the convergence factor `e^{εU}`. -/
def modeFT (ν ε k : ℝ) : ℂ :=
  ∫ U in Iio (0 : ℝ), ((-U : ℝ) : ℂ) ^ ((ν : ℂ) * I) * cexp (ε * U) * cexp (I * k * U)

/-- The transform is a Gamma value: `(ε + ik)^{−(1 + iν)} Γ(1 + iν)`. -/
theorem modeFT_eq {ε : ℝ} (hε : 0 < ε) (ν k : ℝ) :
    modeFT ν ε k = ((ε : ℂ) + k * I) ^ (-(1 + (ν : ℂ) * I)) * Gamma (1 + (ν : ℂ) * I) := by
  rw [← gammaLaplace (by simp) (by simpa using hε), modeFT]
  have h := integral_comp_neg_Ioi (0 : ℝ)
    (fun U : ℝ => ((-U : ℝ) : ℂ) ^ ((ν : ℂ) * I) * cexp (ε * U) * cexp (I * k * U))
  rw [neg_zero, integral_Iic_eq_integral_Iio] at h
  rw [← h]
  refine setIntegral_congr_fun measurableSet_Ioi fun t _ => ?_
  simp only [neg_neg, add_sub_cancel_left, mul_assoc, ← Complex.exp_add]
  congr 2
  push_cast; ring

theorem gamma_one_add_ne_zero (ν : ℝ) : Gamma (1 + (ν : ℂ) * I) ≠ 0 :=
  Gamma_ne_zero_of_re_pos (by simp)

/-- `(σik)^{−(1+iν)}` on the two sides: the logarithms of `ik` and `−ik` differ by `iπ`. -/
theorem cpow_ratio {k : ℝ} (hk : 0 < k) (ν : ℝ) :
    (-(k : ℂ) * I) ^ (-(1 + (ν : ℂ) * I)) / ((k : ℂ) * I) ^ (-(1 + (ν : ℂ) * I)) = -(Real.exp (-(Real.pi * ν)) : ℂ) := by
  have hk' : (k : ℂ) ≠ 0 := by exact_mod_cast hk.ne'
  have l1 : log ((k : ℂ) * I) = Real.log k + (Real.pi / 2) * I := by
    rw [Complex.log_ofReal_mul hk I_ne_zero, log_I]
  have l2 : log (-(k : ℂ) * I) = Real.log k - (Real.pi / 2) * I := by
    rw [show -(k : ℂ) * I = (k : ℂ) * (-I) by ring, Complex.log_ofReal_mul hk (neg_ne_zero.2 I_ne_zero), log_neg_I]; ring
  rw [cpow_def_of_ne_zero (mul_ne_zero (neg_ne_zero.2 hk') I_ne_zero), cpow_def_of_ne_zero (mul_ne_zero hk' I_ne_zero), l1, l2,
    ← Complex.exp_sub,
    show (Real.log k - (Real.pi / 2) * I) * (-(1 + (ν : ℂ) * I)) - (Real.log k + (Real.pi / 2) * I) * (-(1 + (ν : ℂ) * I))
      = Real.pi * I + ((-(Real.pi * ν) : ℝ) : ℂ) by push_cast; linear_combination (Real.pi * ν : ℂ) * I_sq,
    Complex.exp_add, exp_pi_mul_I, ofReal_exp]
  ring

/-- **Hawking's ratio from the Gamma integral**: for `k > 0`, as the convergence factor is removed, the transform of the horizon
mode at `−k` divided by the one at `k` tends to `−e^{−πν}`, `ν = ω/κ`. The mode of an outside observer has both signs of the
Kruskal frequency, in this proportion. -/
theorem modeFT_ratio {k : ℝ} (hk : 0 < k) (ν : ℝ) :
    Tendsto (fun ε : ℝ => modeFT ν ε (-k) / modeFT ν ε k) (𝓝[>] 0) (𝓝 (-(Real.exp (-(Real.pi * ν)) : ℂ))) := by
  have key : ∀ j : ℝ, j ≠ 0 → Tendsto (fun ε : ℝ => ((ε : ℂ) + j * I) ^ (-(1 + (ν : ℂ) * I))) (𝓝[>] 0)
      (𝓝 (((j : ℂ) * I) ^ (-(1 + (ν : ℂ) * I)))) := by
    intro j hj
    have hs : ((0 : ℝ) : ℂ) + j * I ∈ slitPlane := Or.inr (by simpa using hj)
    have hc : ContinuousAt (fun ε : ℝ => ((ε : ℂ) + j * I) ^ (-(1 + (ν : ℂ) * I))) 0 :=
      ContinuousAt.cpow (by fun_prop) continuousAt_const hs
    have := hc.tendsto
    simp only [ofReal_zero, zero_add] at this
    exact this.mono_left nhdsWithin_le_nhds
  have h1 := key (-k) (by linarith)
  have h2 := key k hk.ne'
  have hne : ((k : ℂ) * I) ^ (-(1 + (ν : ℂ) * I)) ≠ 0 := by
    rw [cpow_def_of_ne_zero (mul_ne_zero (by exact_mod_cast hk.ne') I_ne_zero)]; exact Complex.exp_ne_zero _
  have h3 := h1.div h2 hne
  rw [ofReal_neg, cpow_ratio hk ν] at h3
  refine h3.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε hε
  rw [modeFT_eq hε, modeFT_eq hε, Pi.div_apply, mul_div_mul_right _ _ (gamma_one_add_ne_zero ν), ofReal_neg]

/-- The size of the ratio is the size of the tree's continued clock: `|(−k)^{iν}|/|k^{iν}| = e^{−πν}`
(`RH.HawkingRungs.hawking_continuation`), so the squared sizes stand in the ratio `e^{−2πν}`. -/
theorem modeFT_ratio_norm {k : ℝ} (hk : 0 < k) (ν : ℝ) :
    Tendsto (fun ε : ℝ => ‖modeFT ν ε (-k)‖ / ‖modeFT ν ε k‖) (𝓝[>] 0)
        (𝓝 (‖((-k : ℝ) : ℂ) ^ ((ν : ℂ) * I)‖ / ‖(k : ℂ) ^ ((ν : ℂ) * I)‖)) ∧
      Tendsto (fun ε : ℝ => ‖modeFT ν ε (-k)‖ ^ 2 / ‖modeFT ν ε k‖ ^ 2) (𝓝[>] 0) (𝓝 (Real.exp (-(2 * Real.pi * ν)))) := by
  have h := (modeFT_ratio hk ν).norm
  simp only [norm_div, norm_neg, norm_real, Real.norm_of_nonneg (Real.exp_pos _).le] at h
  obtain ⟨h1, h2⟩ := RH.HawkingRungs.hawking_continuation hk ν
  refine ⟨by rw [h1, h2, div_one]; exact h, ?_⟩
  have h3 := h.pow 2
  rw [← Real.exp_nat_mul] at h3
  simp only [div_pow] at h3
  convert h3 using 3
  push_cast; ring

end RH.GravityLaw.Bogoliubov
