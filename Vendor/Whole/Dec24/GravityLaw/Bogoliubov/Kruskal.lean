import Vendor.Whole.Dec24.GravityLaw.Bogoliubov.Modes
import Vendor.Whole.Dec24.GravityLaw.Bogoliubov.Packets

/-!
# The Kruskal coordinate is the regular one, and its rate is the surface gravity

* `lapse_kruskal`, `kruskal_rate`: `(Δ/(r² + a²)) e^{−2κr*}` has a nonzero limit at the outer horizon of Kerr exactly when
  `κ = RH.KerrComplexTime.kp M a`. In the null coordinates `U = −e^{−κ(t − r*)}`, `V = e^{κ(t + r*)}` one has `−UV = e^{2κr*}`, so this is the
  only rate at which the `(t, r*)` part of the metric is finite and nondegenerate at `U = 0`.
* `kruskal_pullback`: the `(t, r)` part of Schwarzschild's metric is the pullback of `−F dU dV`, `F = 16M² e^{−r/2M}/r`, where `r` is a
  smooth function of `UV` through the horizon (`kruskalR_smooth`) and `F ≠ 0` there.

On the proof path: why the vacuum is taken with respect to the frequencies of `U`, and where `κ` in Hawking's temperature comes from.
-/

set_option autoImplicit false

noncomputable section

namespace RH.GravityLaw.Bogoliubov

open Filter Topology Function Set RH.GravityLaw.Calculus
open RH.GravityLaw.Horizon (kerrBL Sig Del Del_eq rm_lt_rp rp_pos')
open RH.KerrComplexTime (rp rm kp km)

theorem kp_pos {M a : ℝ} (ha : 0 ≤ a) (h : a < M) : 0 < kp M a := by
  have h1 := rm_lt_rp ha h
  have h2 := rp_pos' ha h
  unfold RH.KerrComplexTime.kp
  exact div_pos (by linarith) (by positivity)

/-- `(Δ/(r² + a²)) e^{−2κ₊r*}` in closed form outside the horizon. -/
def lapseReg (M a r : ℝ) : ℝ :=
  (r - rm M a) / (r ^ 2 + a ^ 2) * Real.exp (-(2 * kp M a * r)) *
    Real.exp (2 * kp M a * (1 / (2 * km M a)) * Real.log (r - rm M a))

theorem lapse_eq {M a : ℝ} (ha : 0 ≤ a) (h : a < M) {r : ℝ} (hr : rp M a < r) :
    Del M a r / (r ^ 2 + a ^ 2) = lapseReg M a r * Real.exp (2 * kp M a * tort M a r) := by
  have hk := (kp_pos ha h).ne'
  have e : 2 * kp M a * tort M a r = 2 * kp M a * r + Real.log (r - rp M a) -
      2 * kp M a * (1 / (2 * km M a)) * Real.log (r - rm M a) := by
    unfold tort
    have : 2 * kp M a * (1 / (2 * kp M a) * Real.log (r - rp M a)) = Real.log (r - rp M a) := by field_simp
    linear_combination this
  rw [e, Real.exp_sub, Real.exp_add, Real.exp_log (by linarith), Del_eq ha h.le, lapseReg, Real.exp_neg]
  have h1 := Real.exp_ne_zero (2 * kp M a * r)
  have h2 := Real.exp_ne_zero (2 * kp M a * (1 / (2 * km M a)) * Real.log (r - rm M a))
  generalize Real.exp (2 * kp M a * r) = x at *
  generalize Real.exp (2 * kp M a * (1 / (2 * km M a)) * Real.log (r - rm M a)) = y at *
  field_simp

theorem lapseReg_tendsto {M a : ℝ} (ha : 0 ≤ a) (h : a < M) :
    Tendsto (lapseReg M a) (𝓝[>] rp M a) (𝓝 (lapseReg M a (rp M a))) ∧ 0 < lapseReg M a (rp M a) := by
  have h1 := rm_lt_rp ha h
  have h2 := rp_pos' ha h
  have hρ : rp M a ^ 2 + a ^ 2 ≠ 0 := by positivity
  have h3 : rp M a - rm M a ≠ 0 := by linarith
  constructor
  · have c0 : ContinuousAt (fun r : ℝ => r - rm M a) (rp M a) := by fun_prop
    have c1 : ContinuousAt (fun r : ℝ => (r - rm M a) / (r ^ 2 + a ^ 2)) (rp M a) := c0.div (by fun_prop) hρ
    have c2 : ContinuousAt (fun r : ℝ => Real.exp (-(2 * kp M a * r))) (rp M a) := by fun_prop
    have c3 : ContinuousAt (fun r : ℝ => Real.exp (2 * kp M a * (1 / (2 * km M a)) * Real.log (r - rm M a))) (rp M a) :=
      Real.continuous_exp.continuousAt.comp (continuousAt_const.mul (c0.log h3))
    exact ((c1.mul c2).mul c3).tendsto.mono_left nhdsWithin_le_nhds
  · have : 0 < rp M a - rm M a := by linarith
    unfold lapseReg; positivity

/-- **At the rate `κ₊` the metric in `(U, V)` is finite and nondegenerate at the horizon**: `(Δ/(r² + a²)) e^{−2κ₊r*}` has a positive
limit at `r₊`. -/
theorem lapse_kruskal {M a : ℝ} (ha : 0 ≤ a) (h : a < M) :
    ∃ c : ℝ, 0 < c ∧
      Tendsto (fun r => Del M a r / (r ^ 2 + a ^ 2) / Real.exp (2 * kp M a * tort M a r)) (𝓝[>] rp M a) (𝓝 c) := by
  obtain ⟨h1, h2⟩ := lapseReg_tendsto ha h
  refine ⟨_, h2, h1.congr' ?_⟩
  filter_upwards [self_mem_nhdsWithin] with r hr
  rw [lapse_eq ha h hr, mul_div_cancel_right₀ _ (Real.exp_ne_zero _)]

/-- The horizon is at `r* = −∞`. -/
theorem tort_atBot {M a : ℝ} (ha : 0 ≤ a) (h : a < M) : Tendsto (tort M a) (𝓝[>] rp M a) atBot := by
  obtain ⟨h1, h2⟩ := lapseReg_tendsto ha h
  have hk := kp_pos ha h
  have hp := rp_pos' ha h
  have hD : Tendsto (fun r => Del M a r / (r ^ 2 + a ^ 2)) (𝓝[>] rp M a) (𝓝 0) := by
    have hne : rp M a ^ 2 + a ^ 2 ≠ 0 := by positivity
    have c : ContinuousAt (fun r => Del M a r / (r ^ 2 + a ^ 2)) (rp M a) := by
      have : ContinuousAt (Del M a) (rp M a) := by unfold Del; fun_prop
      exact this.div (by fun_prop) hne
    have := c.tendsto
    rw [Del_horizon ha h, zero_div] at this
    exact this.mono_left nhdsWithin_le_nhds
  have h3 := hD.div h1 h2.ne'
  rw [zero_div] at h3
  have h4 : Tendsto (fun r => Real.exp (2 * kp M a * tort M a r)) (𝓝[>] rp M a) (𝓝 0) := by
    refine h3.congr' ?_
    filter_upwards [self_mem_nhdsWithin, h1.eventually (lt_mem_nhds h2)] with r hr hpos
    rw [Pi.div_apply, lapse_eq ha h hr, mul_div_cancel_left₀ _ hpos.ne']
  have h5 := Real.tendsto_exp_comp_nhds_zero.1 h4
  exact (tendsto_const_mul_atBot_of_pos (by positivity)).1 h5

/-- **The surface gravity is the only rate**: if `(Δ/(r² + a²)) e^{−2κr*}` has a nonzero limit at `r₊`, then `κ = κ₊`, the tree's
`RH.KerrComplexTime.kp`. -/
theorem kruskal_rate {M a : ℝ} (ha : 0 ≤ a) (h : a < M) {κ c : ℝ} (hc : c ≠ 0)
    (hl : Tendsto (fun r => Del M a r / (r ^ 2 + a ^ 2) / Real.exp (2 * κ * tort M a r)) (𝓝[>] rp M a) (𝓝 c)) :
    κ = kp M a := by
  obtain ⟨h1, h2⟩ := lapseReg_tendsto ha h
  have hb := tort_atBot ha h
  have hl' : Tendsto (fun r => lapseReg M a r * Real.exp (2 * (kp M a - κ) * tort M a r)) (𝓝[>] rp M a) (𝓝 c) := by
    refine hl.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with r hr
    rw [lapse_eq ha h hr, mul_div_assoc, ← Real.exp_sub]; congr 2; ring
  rcases lt_trichotomy κ (kp M a) with hk | hk | hk
  · have e : Tendsto (fun r => Real.exp (2 * (kp M a - κ) * tort M a r)) (𝓝[>] rp M a) (𝓝 0) :=
      Real.tendsto_exp_atBot.comp (hb.const_mul_atBot (by linarith))
    have := h1.mul e
    rw [mul_zero] at this
    exact absurd (tendsto_nhds_unique hl' this) hc
  · exact hk
  · have e : Tendsto (fun r => Real.exp (2 * (kp M a - κ) * tort M a r)) (𝓝[>] rp M a) atTop :=
      Real.tendsto_exp_atTop.comp (hb.const_mul_atBot_of_neg (by linarith))
    exact absurd hl' (not_tendsto_nhds_of_tendsto_atTop (h1.pos_mul_atTop h2 e) c)

/-! ## Schwarzschild in the Kruskal coordinates -/

/-- `−UV` as a function of `r`: `(r − 2M) e^{r/2M}`. -/
def kruskalX (M r : ℝ) : ℝ := (r - 2 * M) * Real.exp (r / (2 * M))

theorem kruskalX_hasDerivAt {M : ℝ} (hM : 0 < M) (r : ℝ) :
    HasDerivAt (kruskalX M) (r / (2 * M) * Real.exp (r / (2 * M))) r := by
  have h1 := ((hasDerivAt_id r).sub_const (2 * M)).mul ((hasDerivAt_id r).div_const (2 * M)).exp
  refine h1.congr_deriv ?_
  simp only [id]; field_simp; ring

theorem kruskalX_smooth (M : ℝ) : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (kruskalX M) := by
  unfold kruskalX; exact (contDiff_id.sub contDiff_const).mul (contDiff_id.div_const _).exp

theorem kruskalX_injOn {M : ℝ} (hM : 0 < M) : InjOn (kruskalX M) (Ioi 0) := by
  refine (strictMonoOn_of_deriv_pos (convex_Ioi 0) (kruskalX_smooth M).continuous.continuousOn fun r hr => ?_).injOn
  rw [interior_Ioi] at hr
  have : (0 : ℝ) < r := hr
  rw [(kruskalX_hasDerivAt hM r).deriv]; positivity

/-- `r` as a function of `x = −UV`. -/
def kruskalR (M : ℝ) : ℝ → ℝ := invFunOn (kruskalX M) (Ioi 0)

theorem kruskalR_eq {M r : ℝ} (hM : 0 < M) (hr : 0 < r) : kruskalR M (kruskalX M r) = r :=
  (kruskalX_injOn hM).leftInvOn_invFunOn hr

/-- **`r` is a smooth function of `UV` for `r > 0`, the horizon `r = 2M` included.** -/
theorem kruskalR_smooth {M r : ℝ} (hM : 0 < M) (hr : 0 < r) :
    ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (kruskalR M) (kruskalX M r) := by
  have hn : ((⊤ : ℕ∞) : WithTop ℕ∞) ≠ 0 := by simp
  have hs := (kruskalX_smooth M).contDiffAt (x := r)
  have hne : r / (2 * M) * Real.exp (r / (2 * M)) ≠ 0 := by positivity
  have hd := (kruskalX_hasDerivAt hM r).hasFDerivAt_equiv hne
  have hloc := hs.to_localInverse hd hn
  set g := hs.localInverse hd hn with hg
  have g0 : g (kruskalX M r) = r := hs.localInverse_apply_image hd hn
  have hr1 : ∀ᶠ y in 𝓝 (kruskalX M r), kruskalX M (g y) = y :=
    (hs.hasStrictFDerivAt' hd hn).eventually_right_inverse
  have hr2 : ∀ᶠ y in 𝓝 (kruskalX M r), 0 < g y := by
    have := hloc.continuousAt.tendsto
    rw [g0] at this
    exact this.eventually (lt_mem_nhds hr)
  refine hloc.congr_of_eventuallyEq ?_
  filter_upwards [hr1, hr2] with y h1 h2
  conv_lhs => rw [← h1]
  exact kruskalR_eq hM h2

/-- The metric `−F dU dV` with `F = 16M² e^{−r/2M}/r`, `r` the function `kruskalR` of `−UV`. -/
def kruskalMetric (M : ℝ) : MetricField 2 := fun q =>
  let F := 16 * M ^ 2 * Real.exp (-(kruskalR M (-(q 0 * q 1)) / (2 * M))) / kruskalR M (-(q 0 * q 1))
  !![0, -(F / 2); -(F / 2), 0]

/-- On the horizon `UV = 0` the metric `kruskalMetric` is nondegenerate: `F = 8M/e`. -/
theorem kruskalMetric_horizon {M : ℝ} (hM : 0 < M) {q : Coord 2} (hq : q 0 * q 1 = 0) :
    kruskalMetric M q = !![0, -(4 * M * Real.exp (-1)); -(4 * M * Real.exp (-1)), 0] ∧ (kruskalMetric M q).det ≠ 0 := by
  have h0 : kruskalR M (-(q 0 * q 1)) = 2 * M := by
    have : -(q 0 * q 1) = kruskalX M (2 * M) := by rw [hq, kruskalX]; simp
    rw [this]; exact kruskalR_eq hM (by linarith)
  have e : kruskalMetric M q = !![0, -(4 * M * Real.exp (-1)); -(4 * M * Real.exp (-1)), 0] := by
    have h1 : 16 * M ^ 2 * Real.exp (-(2 * M / (2 * M))) / (2 * M) / 2 = 4 * M * Real.exp (-1) := by
      rw [div_self (by positivity : (2 * M) ≠ 0)]; field_simp; ring
    simp only [kruskalMetric, h0, h1]
  refine ⟨e, ?_⟩
  rw [e, Matrix.det_fin_two_of]
  have := Real.exp_pos (-1)
  have h2 : 0 < 4 * M * Real.exp (-1) := by positivity
  nlinarith

/-- The `(t, r)` part of the Schwarzschild metric `kerrBL M 0`, on the equator. -/
def schwTR (M : ℝ) : MetricField 2 := fun p =>
  Matrix.of fun i j => kerrBL M 0 ![p 0, p 1, Real.pi / 2, 0] (Fin.castLE (by norm_num) i) (Fin.castLE (by norm_num) j)

/-- The Kruskal coordinates `U = −e^{−(t − r*)/4M}`, `V = e^{(t + r*)/4M}` of a point outside the horizon. -/
def kruskalMap (M : ℝ) (p : Coord 2) : Coord 2 :=
  ![kruskalU (1 / (4 * M)) (p 0 - tort M 0 (p 1)), -kruskalU (1 / (4 * M)) (-(p 0 + tort M 0 (p 1)))]

theorem kruskalMap_zero (M : ℝ) (p : Coord 2) :
    kruskalMap M p 0 = kruskalU (1 / (4 * M)) (p 0 - tort M 0 (p 1)) := rfl

theorem kruskalMap_one (M : ℝ) (p : Coord 2) :
    kruskalMap M p 1 = -kruskalU (1 / (4 * M)) (-(p 0 + tort M 0 (p 1))) := rfl

theorem kruskalMap_mul {M : ℝ} (hM : 0 < M) {p : Coord 2} (hp : 2 * M < p 1) :
    -(kruskalMap M p 0 * kruskalMap M p 1) = kruskalX M (p 1) := by
  have e : -(kruskalMap M p 0 * kruskalMap M p 1) =
      Real.exp (-(1 / (4 * M) * (p 0 - tort M 0 (p 1)))) * Real.exp (-(1 / (4 * M) * -(p 0 + tort M 0 (p 1)))) := by
    simp [kruskalMap, kruskalU]
  rw [e, ← Real.exp_add, kruskalX, tort_zero hM]
  have : -(1 / (4 * M) * (p 0 - (p 1 + 2 * M * Real.log (p 1 - 2 * M)))) +
      -(1 / (4 * M) * -(p 0 + (p 1 + 2 * M * Real.log (p 1 - 2 * M)))) = Real.log (p 1 - 2 * M) + p 1 / (2 * M) := by
    field_simp; ring
  rw [this, Real.exp_add, Real.exp_log (by linarith)]

/-- **Schwarzschild's metric is the pullback of the Kruskal metric**: outside the horizon the `(t, r)` part of `kerrBL M 0` is the
pullback of `−F dU dV` under `(t, r) ↦ (U, V)`, with the rate `1/4M` in `U = −e^{−(t − r*)/4M}`. -/
theorem kruskal_pullback {M : ℝ} (hM : 0 < M) {p : Coord 2} (hp : 2 * M < p 1) :
    pullback (kruskalMap M) (kruskalMetric M) p = schwTR M p := by
  have hr0 : 0 < p 1 := by linarith
  have hrp : rp M 0 < p 1 := by rw [(rp_zero hM).1]; exact hp
  have hR : kruskalR M (-(kruskalMap M p 0 * kruskalMap M p 1)) = p 1 := by
    rw [kruskalMap_mul hM hp]; exact kruskalR_eq hM hr0
  set κ := 1 / (4 * M) with hκ
  set u := p 0 - tort M 0 (p 1) with hu
  set v := p 0 + tort M 0 (p 1) with hv
  set τ := (p 1 ^ 2 + 0 ^ 2) / Del M 0 (p 1) with hτ
  have dT := tort_hasDerivAt le_rfl hM hrp
  have DT : DifferentiableAt ℝ (fun q : Coord 2 => tort M 0 (q 1)) p :=
    dT.differentiableAt.comp (𝕜 := ℝ) p (f := fun q : Coord 2 => q 1) (by fun_prop)
  have DU : DifferentiableAt ℝ (fun q : Coord 2 => kruskalMap M q 0) p := by
    simp only [kruskalMap_zero, kruskalU]; fun_prop
  have DV : DifferentiableAt ℝ (fun q : Coord 2 => kruskalMap M q 1) p := by
    simp only [kruskalMap_one, kruskalU]; fun_prop
  have j00 : coordPartial 0 (fun q => kruskalMap M q 0) p = κ * Real.exp (-(κ * u)) := by
    rw [coordPartial_eq_deriv_update DU]
    have : HasDerivAt (fun s : ℝ => s - tort M 0 (p 1)) 1 (p 0) := (hasDerivAt_id _).sub_const _
    have h := (hasDerivAt_kruskalU κ u).comp (p 0) this
    rw [mul_one] at h
    simp only [kruskalMap_zero, update_self, update_of_ne (show (1 : Fin 2) ≠ 0 by decide)]
    exact h.deriv
  have j01 : coordPartial 1 (fun q => kruskalMap M q 0) p = -(κ * Real.exp (-(κ * u)) * τ) := by
    rw [coordPartial_eq_deriv_update DU]
    have : HasDerivAt (fun s : ℝ => p 0 - tort M 0 s) (-τ) (p 1) := dT.const_sub _
    have h := (hasDerivAt_kruskalU κ u).comp (p 1) this
    have := h.deriv
    rw [mul_neg] at this
    simp only [kruskalMap_zero, update_self, update_of_ne (show (0 : Fin 2) ≠ 1 by decide)]
    exact this
  have j10 : coordPartial 0 (fun q => kruskalMap M q 1) p = κ * Real.exp (κ * v) := by
    rw [coordPartial_eq_deriv_update DV]
    have : HasDerivAt (fun s : ℝ => -(s + tort M 0 (p 1))) (-1) (p 0) := ((hasDerivAt_id _).add_const _).neg
    have h := ((hasDerivAt_kruskalU κ (-v)).comp (p 0) this).neg
    have := h.deriv
    rw [show -(κ * Real.exp (-(κ * -v)) * -1) = κ * Real.exp (κ * v) by rw [mul_neg, neg_neg]; ring_nf] at this
    rw [← this]
    refine congrArg (fun f => deriv f (p 0)) (funext fun s => ?_)
    simp [kruskalMap, update_of_ne, hκ]
  have j11 : coordPartial 1 (fun q => kruskalMap M q 1) p = κ * Real.exp (κ * v) * τ := by
    rw [coordPartial_eq_deriv_update DV]
    have : HasDerivAt (fun s : ℝ => -(p 0 + tort M 0 s)) (-τ) (p 1) := (dT.const_add _).neg
    have h := ((hasDerivAt_kruskalU κ (-v)).comp (p 1) this).neg
    have := h.deriv
    rw [show -(κ * Real.exp (-(κ * -v)) * -τ) = κ * Real.exp (κ * v) * τ by rw [mul_neg, neg_neg]; ring_nf] at this
    rw [← this]
    refine congrArg (fun f => deriv f (p 1)) (funext fun s => ?_)
    simp [kruskalMap, update_of_ne, hκ]
  have hne : p 1 - 2 * M ≠ 0 := by linarith
  have hDel : Del M 0 (p 1) = p 1 * (p 1 - 2 * M) := by unfold Del; ring
  -- `e^{−κu} e^{κv} = e^{2κr*}`
  have hE : Real.exp (-(κ * u)) * Real.exp (κ * v) * Real.exp (-(p 1 / (2 * M))) = p 1 - 2 * M := by
    rw [← Real.exp_add, ← Real.exp_add, hu, hv, tort_zero hM, hκ,
      show -(1 / (4 * M) * (p 0 - (p 1 + 2 * M * Real.log (p 1 - 2 * M)))) +
        1 / (4 * M) * (p 0 + (p 1 + 2 * M * Real.log (p 1 - 2 * M))) + -(p 1 / (2 * M)) = Real.log (p 1 - 2 * M) by
          field_simp; ring, Real.exp_log (by linarith)]
  have hκ2 : κ ^ 2 * (16 * M ^ 2) = 1 := by rw [hκ]; field_simp; norm_num
  have hG : kruskalMetric M (kruskalMap M p) =
      !![0, -(16 * M ^ 2 * Real.exp (-(p 1 / (2 * M))) / p 1 / 2); -(16 * M ^ 2 * Real.exp (-(p 1 / (2 * M))) / p 1 / 2), 0] := by
    simp only [kruskalMetric, hR]
  have hJ : jacobian (kruskalMap M) p = !![κ * Real.exp (-(κ * u)), -(κ * Real.exp (-(κ * u)) * τ);
      κ * Real.exp (κ * v), κ * Real.exp (κ * v) * τ] := by
    ext i j
    fin_cases i <;> fin_cases j
    · exact j00
    · exact j01
    · exact j10
    · exact j11
  have hS : schwTR M p = !![-(1 - 2 * M / p 1), 0; 0, p 1 / (p 1 - 2 * M)] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [schwTR, kerrBL, Sig, hDel]
    · field_simp
    · field_simp
  have hτ' : τ = p 1 / (p 1 - 2 * M) := by rw [hτ, hDel]; field_simp; ring
  rw [pullback, hG, hJ, hS, hτ']
  clear hG hJ hS hτ' j00 j01 j10 j11 DU DV DT dT hR
  clear_value τ u v κ
  generalize Real.exp (-(κ * u)) = X at *
  generalize Real.exp (κ * v) = Y at *
  generalize Real.exp (-(p 1 / (2 * M))) = Z at *
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  · field_simp
    linear_combination (-(2 * X * Y * Z)) * hκ2 - 2 * hE
  · field_simp; ring_nf
  · field_simp; ring_nf
  · field_simp
    linear_combination (2 * X * Y * Z) * hκ2 + 2 * hE

end RH.GravityLaw.Bogoliubov
