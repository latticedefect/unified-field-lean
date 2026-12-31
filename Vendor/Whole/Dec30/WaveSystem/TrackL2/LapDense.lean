import Vendor.Whole.Dec30.WaveSystem.TrackE1.Transform

/-!
# Track L2 (L6b), module 7: the Laplacian of the pseudo-Eisenstein series has dense range in the continuous subspace

The found table for Track L2 is in `TrackL2/Packet.lean`. Used here by name: Track E1's **`denseRange_QcL`**, `QcL`, `coe_QcL`,
`Qv`, **`norm_sq_Qv_le`** (`‖Ψ_Q − c_Q‖² ≤ ∫ ‖k_Q‖² e^{−u}`), `wt`, **`shift`**, `hhat_shift_one`, `wt_shift`, `hhat_add`,
`hhat_smul`, the vector space of profiles (`k_sub`); `Profile.lap` (`k ↦ k′ − k″`); Track D1's `exists_support`; Mathlib
`Continuous.integral_hasStrictDerivAt`, `Real.smoothTransition`, `integral_sub_right_eq_self`.

## The argument

`Δ Ψ_Q = Ψ_{Q.lap}` with `Q.lap = k′ − k″`. Given a profile `P` with `ĥ_P(1) = ∫ k e^{−u} = 0`, the equation `m′ − m″ = k` has
the solution `m(u) = ∫_{−S}^u w`, `w(u) = −e^u ∫_{−S}^u k(v) e^{−v} dv`: `w` vanishes for `|u| ≥ S` (the second because
`ĥ(1) = 0`), so `m` is `0` below `−S` and a constant `c` above `S`. Cutting the constant off with a smooth step at height `a`,
`m_a = m − c θ(· − a)`, gives a profile with `m_a.lap − P = −c (θ′ − θ″)(· − a)`, whose weighted norm is `|c|² e^{−a} K`. So
`Ψ_{m_a.lap} → Ψ_P − c_P` as `a → ∞` (`norm_sq_Qv_le`). The profiles with `ĥ(1) = 0` are dense among the mean-free
pseudo-Eisenstein vectors (push `P` down the cusp: `Ψ_{shift P a} − c → 0`), and these are dense in `Hc` (`denseRange_QcL`).

## Here

* `fI`, `Ifun`, `wfun`, `mfun`: the solution; `hasDerivAt_Ifun`, `deriv_wfun` (`w′ = w − k`), `mfun_low`, `mfun_high`.
* `theta`, `psiT = θ′ − θ″`; `mA P S a`, the cut-off solution, a profile; **`lap_mA_sub`**: `(m_a.lap − P).k = −c ψ(· − a)`.
* **`norm_QcL_lap_mA_le`**: `‖Q(m_a.lap) − Q P‖² ≤ |c|² e^{−a} ∫ |ψ|² e^{−v}`.
* **`dense_lap`**: for every `y ∈ Hc` and `ε > 0` there is a profile `Q` with `‖Q(Q.lap) − y‖ < ε` (`Q(R) = Ψ_R − c_R·1`).

**What it teaches.** On the continuous spectrum the Laplacian is multiplication by `¼ + t² ≥ ¼`, so it should be onto; on the
dense family it is, up to the one obstruction `ĥ(1)`: the constant mode `e^{u}` that solves `m′ − m″ = 0` and is not compactly
supported. Pushing the profile down the cusp removes that mode at no cost in `Hc`.
-/

set_option autoImplicit false

noncomputable section

namespace RH.WaveSystem.TrackL2

open Complex MeasureTheory Set Filter
open scoped Topology Real ContDiff
open RH.BilliardBound (H)
open RH.WaveSystem (Profile hhat)
open RH.WaveSystem.TrackE1 (Hc)

/-! ## 1. The solution of `m′ − m″ = k` -/

/-- `k(v) e^{−v}`. -/
def fI (P : Profile) (v : ℝ) : ℂ := P.k v * cexp (-(v : ℂ))

theorem contDiff_fI (P : Profile) : ContDiff ℝ ∞ (fI P) :=
  P.smooth.mul (Complex.contDiff_exp.comp (Complex.ofRealCLM.contDiff.neg))

theorem continuous_fI (P : Profile) : Continuous (fI P) := (contDiff_fI P).continuous

/-- `I(u) = ∫_{−S}^u k(v) e^{−v} dv`. -/
def Ifun (P : Profile) (S u : ℝ) : ℂ := ∫ v in (-S)..u, fI P v

/-- `w(u) = −e^u I(u)`. -/
def wfun (P : Profile) (S u : ℝ) : ℂ := -cexp (u : ℂ) * Ifun P S u

/-- `m(u) = ∫_{−S}^u w`. -/
def mfun (P : Profile) (S u : ℝ) : ℂ := ∫ v in (-S)..u, wfun P S v

theorem hasDerivAt_Ifun (P : Profile) (S u : ℝ) : HasDerivAt (Ifun P S) (fI P u) u :=
  ((continuous_fI P).integral_hasStrictDerivAt (-S) u).hasDerivAt

theorem deriv_Ifun (P : Profile) (S : ℝ) : deriv (Ifun P S) = fI P := funext fun u => (hasDerivAt_Ifun P S u).deriv

theorem contDiff_Ifun (P : Profile) (S : ℝ) : ContDiff ℝ ∞ (Ifun P S) :=
  contDiff_infty_iff_deriv.2 ⟨fun u => (hasDerivAt_Ifun P S u).differentiableAt, by rw [deriv_Ifun]; exact contDiff_fI P⟩

theorem contDiff_cexp_real : ContDiff ℝ ∞ (fun u : ℝ => cexp (u : ℂ)) :=
  Complex.contDiff_exp.comp Complex.ofRealCLM.contDiff

theorem contDiff_wfun (P : Profile) (S : ℝ) : ContDiff ℝ ∞ (wfun P S) :=
  contDiff_cexp_real.neg.mul (contDiff_Ifun P S)

theorem hasDerivAt_cexp_real (u : ℝ) : HasDerivAt (fun u : ℝ => cexp (u : ℂ)) (cexp (u : ℂ)) u := by
  simpa using (Complex.hasDerivAt_exp (u : ℂ)).comp_ofReal

/-- **`w′ = w − k`.** -/
theorem hasDerivAt_wfun (P : Profile) (S u : ℝ) : HasDerivAt (wfun P S) (wfun P S u - P.k u) u := by
  have h := ((hasDerivAt_cexp_real u).neg).mul (hasDerivAt_Ifun P S u)
  refine h.congr_deriv ?_
  simp only [wfun, fI, Pi.neg_apply]
  have e : cexp (u : ℂ) * cexp (-(u : ℂ)) = 1 := by rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
  linear_combination (-(P.k u)) * e

theorem continuous_wfun (P : Profile) (S : ℝ) : Continuous (wfun P S) := (contDiff_wfun P S).continuous

theorem hasDerivAt_mfun (P : Profile) (S u : ℝ) : HasDerivAt (mfun P S) (wfun P S u) u :=
  ((continuous_wfun P S).integral_hasStrictDerivAt (-S) u).hasDerivAt

theorem deriv_mfun (P : Profile) (S : ℝ) : deriv (mfun P S) = wfun P S :=
  funext fun u => (hasDerivAt_mfun P S u).deriv

theorem contDiff_mfun (P : Profile) (S : ℝ) : ContDiff ℝ ∞ (mfun P S) :=
  contDiff_infty_iff_deriv.2 ⟨fun u => (hasDerivAt_mfun P S u).differentiableAt, by rw [deriv_mfun]; exact contDiff_wfun P S⟩

/-- A profile vanishing for `|u| ≥ S`. -/
def Supp (P : Profile) (S : ℝ) : Prop := 0 < S ∧ ∀ u : ℝ, S ≤ |u| → P.k u = 0

theorem exists_supp (P : Profile) : ∃ S : ℝ, Supp P S := by
  obtain ⟨R, hR0, hR⟩ := RH.WaveSystem.TrackD1.exists_support P
  exact ⟨R + 1, by linarith, fun u hu => hR u (by linarith)⟩

theorem intervalIntegral_eq_zero_of_low {g : ℝ → ℂ} {S u : ℝ} (hu : u ≤ -S)
    (hg : ∀ v : ℝ, v ≤ -S → g v = 0) : ∫ v in (-S)..u, g v = 0 := by
  rw [intervalIntegral.integral_congr (g := fun _ => (0 : ℂ)) (fun v hv => ?_), intervalIntegral.integral_zero]
  rw [uIcc_of_ge hu] at hv
  exact hg v hv.2

theorem Ifun_low (P : Profile) {S : ℝ} (hS : Supp P S) {u : ℝ} (hu : u ≤ -S) : Ifun P S u = 0 :=
  intervalIntegral_eq_zero_of_low hu fun v hv => by
    rw [fI, hS.2 v (by rw [abs_of_neg (by linarith [hS.1])]; linarith), zero_mul]

theorem integral_fI (P : Profile) {S : ℝ} (hS : Supp P S) : ∫ v in (-S)..S, fI P v = hhat P 1 := by
  rw [intervalIntegral.integral_of_le (by linarith [hS.1]), RH.WaveSystem.hhat,
    setIntegral_eq_integral_of_forall_compl_eq_zero]
  · congr 1
    funext v
    rw [fI, one_mul]
  · intro v hv
    rw [fI]
    have hv' : S ≤ |v| := by
      simp only [mem_Ioc, not_and_or, not_lt, not_le] at hv
      rcases hv with h | h
      · rw [abs_of_neg (by linarith [hS.1])]; linarith
      · rw [abs_of_pos (by linarith [hS.1])]; linarith
    rw [hS.2 v hv', zero_mul]

theorem Ifun_high (P : Profile) {S : ℝ} (hS : Supp P S) (h1 : hhat P 1 = 0) {u : ℝ} (hu : S ≤ u) : Ifun P S u = 0 := by
  rw [Ifun, ← intervalIntegral.integral_add_adjacent_intervals (b := S)
    ((continuous_fI P).intervalIntegrable _ _) ((continuous_fI P).intervalIntegrable _ _), integral_fI P hS, h1,
    zero_add]
  rw [intervalIntegral.integral_congr (g := fun _ => (0 : ℂ)) (fun v hv => ?_), intervalIntegral.integral_zero]
  rw [uIcc_of_le hu] at hv
  rw [fI, hS.2 v (by rw [abs_of_pos (by linarith [hS.1, hv.1])]; exact hv.1), zero_mul]

theorem wfun_zero (P : Profile) {S : ℝ} (hS : Supp P S) (h1 : hhat P 1 = 0) {u : ℝ} (hu : S ≤ |u|) :
    wfun P S u = 0 := by
  rcases le_or_gt 0 u with h | h
  · rw [abs_of_nonneg h] at hu
    rw [wfun, Ifun_high P hS h1 hu, mul_zero]
  · rw [abs_of_neg h] at hu
    rw [wfun, Ifun_low P hS (by linarith), mul_zero]

theorem mfun_low (P : Profile) {S : ℝ} (hS : Supp P S) (h1 : hhat P 1 = 0) {u : ℝ} (hu : u ≤ -S) : mfun P S u = 0 :=
  intervalIntegral_eq_zero_of_low hu fun v hv =>
    wfun_zero P hS h1 (by rw [abs_of_neg (by linarith [hS.1])]; linarith)

/-- The constant value of `m` above `S`. -/
def cA (P : Profile) (S : ℝ) : ℂ := mfun P S S

theorem mfun_high (P : Profile) {S : ℝ} (hS : Supp P S) (h1 : hhat P 1 = 0) {u : ℝ} (hu : S ≤ u) :
    mfun P S u = cA P S := by
  have h0 : ∫ v in S..u, wfun P S v = 0 := by
    rw [intervalIntegral.integral_congr (g := fun _ => (0 : ℂ)) (fun v hv => ?_), intervalIntegral.integral_zero]
    rw [uIcc_of_le hu] at hv
    exact wfun_zero P hS h1 (by rw [abs_of_pos (by linarith [hS.1, hv.1])]; exact hv.1)
  rw [mfun, ← intervalIntegral.integral_add_adjacent_intervals (b := S)
    ((continuous_wfun P S).intervalIntegrable _ _) ((continuous_wfun P S).intervalIntegrable _ _), h0, add_zero, cA, mfun]

/-! ## 2. The smooth step and the cut-off solution -/

/-- The smooth step `θ`: `0` for `u ≤ 0`, `1` for `u ≥ 1`. -/
def theta (u : ℝ) : ℂ := (Real.smoothTransition u : ℂ)

theorem contDiff_theta : ContDiff ℝ ∞ theta :=
  Complex.ofRealCLM.contDiff.comp (Real.smoothTransition.contDiff (n := ⊤))

theorem theta_low {u : ℝ} (hu : u ≤ 0) : theta u = 0 := by
  rw [theta, Real.smoothTransition.zero_of_nonpos hu, Complex.ofReal_zero]

theorem theta_high {u : ℝ} (hu : 1 ≤ u) : theta u = 1 := by
  rw [theta, Real.smoothTransition.one_of_one_le hu, Complex.ofReal_one]

theorem contDiff_dtheta : ContDiff ℝ ∞ (deriv theta) := (contDiff_infty_iff_deriv.1 contDiff_theta).2

/-- `ψ = θ′ − θ″`. -/
def psiT (v : ℝ) : ℂ := deriv theta v - deriv (deriv theta) v

/-- **The cut-off solution**: `m_a = m − c θ(· − a)`, a profile for `a ≥ S`. -/
def mA (P : Profile) {S : ℝ} (hS : Supp P S) (h1 : hhat P 1 = 0) (a : ℝ) (ha : S ≤ a) : Profile where
  k u := mfun P S u - cA P S * theta (u - a)
  smooth := (contDiff_mfun P S).sub (contDiff_const.mul (contDiff_theta.comp (contDiff_id.sub contDiff_const)))
  compact := by
    refine HasCompactSupport.intro (K := Icc (-S) (a + 1)) isCompact_Icc fun u hu => ?_
    simp only [mem_Icc, not_and_or, not_le] at hu
    rcases hu with h | h
    · rw [mfun_low P hS h1 h.le, theta_low (by linarith [hS.1]), mul_zero, sub_zero]
    · rw [mfun_high P hS h1 (by linarith), theta_high (by linarith), mul_one, sub_self]

theorem hasDerivAt_theta (v : ℝ) : HasDerivAt theta (deriv theta v) v :=
  ((contDiff_theta.differentiable (by simp)) v).hasDerivAt

theorem hasDerivAt_dtheta (v : ℝ) : HasDerivAt (deriv theta) (deriv (deriv theta) v) v :=
  ((contDiff_dtheta.differentiable (by simp)) v).hasDerivAt

/-- **`(m_a.lap − P).k = −c ψ(· − a)`.** -/
theorem lap_mA_sub (P : Profile) {S : ℝ} (hS : Supp P S) (h1 : hhat P 1 = 0) (a : ℝ) (ha : S ≤ a) (u : ℝ) :
    ((mA P hS h1 a ha).lap - P).k u = -(cA P S * psiT (u - a)) := by
  have hd1 : ∀ u, HasDerivAt (mA P hS h1 a ha).k (wfun P S u - cA P S * deriv theta (u - a)) u := fun u =>
    (hasDerivAt_mfun P S u).sub (((hasDerivAt_theta (u - a)).comp_sub_const u a).const_mul (cA P S))
  have e1 : deriv (mA P hS h1 a ha).k = fun u => wfun P S u - cA P S * deriv theta (u - a) :=
    funext fun u => (hd1 u).deriv
  have hd2 : ∀ u, HasDerivAt (fun u => wfun P S u - cA P S * deriv theta (u - a))
      (wfun P S u - P.k u - cA P S * deriv (deriv theta) (u - a)) u := fun u =>
    (hasDerivAt_wfun P S u).sub (((hasDerivAt_dtheta (u - a)).comp_sub_const u a).const_mul (cA P S))
  have e2 : deriv (deriv (mA P hS h1 a ha).k) =
      fun u => wfun P S u - P.k u - cA P S * deriv (deriv theta) (u - a) := by
    rw [e1]
    exact funext fun u => (hd2 u).deriv
  change deriv (mA P hS h1 a ha).k u - deriv (deriv (mA P hS h1 a ha).k) u - P.k u = _
  rw [e2, e1, psiT]
  beta_reduce
  ring

/-! ## 3. The weighted norm of the error -/

theorem wt_lap_mA_sub (P : Profile) {S : ℝ} (hS : Supp P S) (h1 : hhat P 1 = 0) (a : ℝ) (ha : S ≤ a) :
    RH.WaveSystem.TrackE1.wt ((mA P hS h1 a ha).lap - P) =
      ‖cA P S‖ ^ 2 * Real.exp (-a) * ∫ v : ℝ, ‖psiT v‖ ^ 2 * Real.exp (-v) := by
  rw [RH.WaveSystem.TrackE1.wt]
  simp_rw [lap_mA_sub P hS h1 a ha]
  have e : ∀ u : ℝ, ‖-(cA P S * psiT (u - a))‖ ^ 2 * Real.exp (-u) =
      ‖cA P S‖ ^ 2 * Real.exp (-a) * (‖psiT (u - a)‖ ^ 2 * Real.exp (-(u - a))) := by
    intro u
    rw [norm_neg, norm_mul, mul_pow, show -u = -a + -(u - a) by ring, Real.exp_add]
    ring
  simp_rw [e]
  rw [integral_const_mul, integral_sub_right_eq_self (fun v : ℝ => ‖psiT v‖ ^ 2 * Real.exp (-v)) a]

/-- **`‖Q(m_a.lap) − Q P‖² ≤ |c|² e^{−a} K`.** -/
theorem norm_QcL_lap_mA_le (P : Profile) {S : ℝ} (hS : Supp P S) (h1 : hhat P 1 = 0) (a : ℝ) (ha : S ≤ a) :
    ‖TrackE1.QcL (mA P hS h1 a ha).lap - TrackE1.QcL P‖ ^ 2 ≤
      ‖cA P S‖ ^ 2 * Real.exp (-a) * ∫ v : ℝ, ‖psiT v‖ ^ 2 * Real.exp (-v) := by
  rw [← map_sub, ← wt_lap_mA_sub P hS h1 a ha]
  have h := RH.WaveSystem.TrackE1.norm_sq_Qv_le ((mA P hS h1 a ha).lap - P)
  rw [← TrackE1.coe_QcL] at h
  exact h

/-! ## 4. Density -/

theorem hhat_sub (P Q : Profile) (s : ℂ) : hhat (P - Q) s = hhat P s - hhat Q s := by
  rw [sub_eq_add_neg, ← neg_one_smul ℂ Q, RH.WaveSystem.TrackE1.hhat_add, RH.WaveSystem.TrackE1.hhat_smul]
  ring

/-- **Each mean-free pseudo-Eisenstein vector of a profile with `ĥ(1) = 0` is a limit of `Δ` of others.** -/
theorem approx_lap_of_hhat_one (P : Profile) (h1 : hhat P 1 = 0) {ε : ℝ} (hε : 0 < ε) :
    ∃ Q : Profile, ‖TrackE1.QcL Q.lap - TrackE1.QcL P‖ < ε := by
  obtain ⟨S, hS⟩ := exists_supp P
  set K := ‖cA P S‖ ^ 2 * ∫ v : ℝ, ‖psiT v‖ ^ 2 * Real.exp (-v) with hK
  have hT : Tendsto (fun a : ℝ => K * Real.exp (-a)) atTop (𝓝 (K * 0)) :=
    Real.tendsto_exp_neg_atTop_nhds_zero.const_mul K
  rw [mul_zero] at hT
  obtain ⟨a₀, ha₀⟩ := (eventually_atTop.1 (hT.eventually (gt_mem_nhds (pow_pos hε 2))))
  set a := max a₀ S
  have hb := norm_QcL_lap_mA_le P hS h1 a (le_max_right _ _)
  have hlt : K * Real.exp (-a) < ε ^ 2 := ha₀ a (le_max_left _ _)
  refine ⟨mA P hS h1 a (le_max_right _ _), ?_⟩
  have h2 : ‖TrackE1.QcL (mA P hS h1 a (le_max_right _ _)).lap - TrackE1.QcL P‖ ^ 2 < ε ^ 2 := by
    refine lt_of_le_of_lt hb ?_
    calc ‖cA P S‖ ^ 2 * Real.exp (-a) * ∫ v : ℝ, ‖psiT v‖ ^ 2 * Real.exp (-v) = K * Real.exp (-a) := by
          rw [hK]; ring
      _ < ε ^ 2 := hlt
  exact lt_of_pow_lt_pow_left₀ 2 hε.le h2

/-- **Pushing down the cusp**: `Q(shift P a) → 0` in `Hc`. -/
theorem exists_shift_small (P : Profile) {ε : ℝ} (hε : 0 < ε) :
    ∃ a : ℝ, ‖TrackE1.QcL (RH.WaveSystem.TrackE1.shift P a)‖ < ε := by
  have hT : Tendsto (fun a : ℝ => Real.exp (-a) * RH.WaveSystem.TrackE1.wt P) atTop (𝓝 (0 * RH.WaveSystem.TrackE1.wt P)) :=
    Real.tendsto_exp_neg_atTop_nhds_zero.mul_const _
  rw [zero_mul] at hT
  obtain ⟨a, ha⟩ := (hT.eventually (gt_mem_nhds (pow_pos hε 2))).exists
  refine ⟨a, ?_⟩
  have h := RH.WaveSystem.TrackE1.norm_sq_Qv_le (RH.WaveSystem.TrackE1.shift P a)
  rw [RH.WaveSystem.TrackE1.wt_shift] at h
  have h2 : ‖(TrackE1.QcL (RH.WaveSystem.TrackE1.shift P a) : H)‖ ^ 2 < ε ^ 2 := by
    rw [TrackE1.coe_QcL]
    exact lt_of_le_of_lt h ha
  exact lt_of_pow_lt_pow_left₀ 2 hε.le h2

/-- **`Δ` of the pseudo-Eisenstein series is dense in the continuous subspace**: for every `y ∈ Hc` and `ε > 0` there is
a profile `Q` with `‖(Ψ_{Q.lap} − c_{Q.lap}·1) − y‖ < ε`. -/
theorem dense_lap (y : Hc) {ε : ℝ} (hε : 0 < ε) : ∃ Q : Profile, ‖TrackE1.QcL Q.lap - y‖ < ε := by
  have h3 : 0 < ε / 3 := by positivity
  obtain ⟨P₀, hP₀⟩ := (Metric.denseRange_iff.1 TrackE1.denseRange_QcL) y (ε / 3) h3
  rw [dist_comm, dist_eq_norm] at hP₀
  obtain ⟨a, ha⟩ := exists_shift_small P₀ h3
  set P₁ := P₀ - RH.WaveSystem.TrackE1.shift P₀ a
  have h1 : hhat P₁ 1 = 0 := by rw [hhat_sub, RH.WaveSystem.TrackE1.hhat_shift_one, sub_self]
  obtain ⟨Q, hQ⟩ := approx_lap_of_hhat_one P₁ h1 h3
  refine ⟨Q, ?_⟩
  have e : TrackE1.QcL Q.lap - y = (TrackE1.QcL Q.lap - TrackE1.QcL P₁) +
      (-TrackE1.QcL (RH.WaveSystem.TrackE1.shift P₀ a)) + (TrackE1.QcL P₀ - y) := by
    rw [map_sub]
    abel
  rw [e]
  calc _ ≤ ‖TrackE1.QcL Q.lap - TrackE1.QcL P₁‖ + ‖-TrackE1.QcL (RH.WaveSystem.TrackE1.shift P₀ a)‖ +
        ‖TrackE1.QcL P₀ - y‖ := norm_add₃_le
    _ < ε / 3 + ε / 3 + ε / 3 := by rw [norm_neg]; gcongr
    _ = ε := by ring

end RH.WaveSystem.TrackL2
