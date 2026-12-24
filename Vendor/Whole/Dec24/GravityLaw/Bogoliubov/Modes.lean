import Vendor.Whole.Dec24.GravityLaw.Bogoliubov.KerrWave
import Vendor.Whole.Dec24.GravityLaw.Bogoliubov.Gamma

/-!
# The modes near the horizon

With the tortoise coordinate `r*` of the tree (`tort`, the function of `RH.KerrComplexTime.tortoise_hasDerivAt`):

* `kerr_mode`: on `Φ = e^{−iωt} u(r*)/√(r² + a²) S(θ) e^{imφ}`, `S` a spheroidal function of eigenvalue `lam`, the wave operator of
  `kerrBL M a` is `u″ + ((ω − ma/(r² + a²))² − V) u` up to a nonvanishing factor, `V = pot M a lam` with the factor `Δ`.
* `schwarzschild_mode`: at `a = 0`, for every `χ(t, r*)`: `□Φ` is `−∂_t²χ + ∂_{r*}²χ − Vχ` up to a nonvanishing factor.
* `pot_horizon`: `V → 0` at the horizon. `horizon_outgoing`: there the mode `e^{−ip(t − r*)}`, `p = ω − mΩ₊`, solves the equation in
  the limit; `outgoing_unique`: it is the only outgoing one.

On the proof path: these are the modes whose Kruskal frequencies `Bogoliubov.Planck` computes, and `ω − mΩ₊` is their frequency.
-/

set_option autoImplicit false

noncomputable section

namespace RH.GravityLaw.Bogoliubov

open Filter Topology Function RH.GravityLaw.Calculus
open RH.GravityLaw.Horizon (kerrBL Sig Del kerrDomain kerrExterior exterior_subset Del_eq rm_lt_rp rp_pos')
open RH.KerrComplexTime (rp rm kp km omp)

/-! ## The tortoise coordinate -/

/-- The tree's tortoise coordinate `r* = r + (1/2κ₊) log(r − r₊) − (1/2κ₋) log(r − r₋)`. -/
def tort (M a r : ℝ) : ℝ :=
  r + (1 / (2 * kp M a)) * Real.log (r - rp M a) - (1 / (2 * km M a)) * Real.log (r - rm M a)

theorem rp_zero {M : ℝ} (hM : 0 < M) : rp M 0 = 2 * M ∧ rm M 0 = 0 ∧ kp M 0 = 1 / (4 * M) ∧ km M 0 = 0 := by
  have hD : RH.KerrComplexTime.D M 0 = M := by
    unfold RH.KerrComplexTime.D; rw [show M ^ 2 - 0 ^ 2 = M ^ 2 by ring, Real.sqrt_sq hM.le]
  have h1 : rp M 0 = 2 * M := by unfold RH.KerrComplexTime.rp; rw [hD]; ring
  have h2 : rm M 0 = 0 := by unfold RH.KerrComplexTime.rm; rw [hD]; ring
  refine ⟨h1, h2, ?_, ?_⟩
  · unfold RH.KerrComplexTime.kp; rw [h1, h2]; field_simp; ring
  · unfold RH.KerrComplexTime.km; rw [h2]; simp

/-- For Schwarzschild `r* = r + 2M log(r − 2M)`. -/
theorem tort_zero {M : ℝ} (hM : 0 < M) (r : ℝ) : tort M 0 r = r + 2 * M * Real.log (r - 2 * M) := by
  obtain ⟨h1, h2, h3, h4⟩ := rp_zero hM
  unfold tort; rw [h1, h2, h3, h4]
  have : 1 / (2 * (1 / (4 * M))) = 2 * M := by field_simp; ring
  rw [this]; simp

/-- `dr*/dr = (r² + a²)/Δ` outside the horizon. -/
theorem tort_hasDerivAt {M a : ℝ} (ha : 0 ≤ a) (h : a < M) {r : ℝ} (hr : rp M a < r) :
    HasDerivAt (tort M a) ((r ^ 2 + a ^ 2) / Del M a r) r := by
  rcases ha.eq_or_lt with rfl | ha'
  · obtain ⟨h1, -, -, -⟩ := rp_zero h
    rw [h1] at hr
    have hr0 : 0 < r := by linarith
    have e : tort M 0 = fun r => r + 2 * M * Real.log (r - 2 * M) := funext (tort_zero h)
    rw [e]
    have hne : r - 2 * M ≠ 0 := by linarith
    have := (hasDerivAt_id r).add ((((hasDerivAt_id r).sub_const (2 * M)).log hne).const_mul (2 * M))
    refine this.congr_deriv ?_
    unfold Del
    simp only [id]
    have : r ^ 2 - 2 * M * r + 0 ^ 2 ≠ 0 := by
      rw [show r ^ 2 - 2 * M * r + 0 ^ 2 = r * (r - 2 * M) by ring]; exact mul_ne_zero hr0.ne' hne
    field_simp; ring
  · rw [Del_eq ha h.le]
    exact RH.KerrComplexTime.tortoise_hasDerivAt h ha' hr.ne' (lt_trans (rm_lt_rp ha h) hr).ne'

theorem Del_pos {M a : ℝ} (ha : 0 ≤ a) (h : a < M) {r : ℝ} (hr : rp M a < r) : 0 < Del M a r := by
  rw [Del_eq ha h.le]; have := rm_lt_rp ha h; exact mul_pos (by linarith) (by linarith)

/-! ## The radial operator in the tortoise coordinate -/

/-- First and second derivatives of `u(T(r)) W(r)`. -/
theorem deriv_comp_mul {u : ℝ → ℂ} {T τ W W1 : ℝ → ℝ} {r τ' W2 : ℝ} (hu : ContDiff ℝ 2 u)
    (hT : ∀ᶠ s in 𝓝 r, HasDerivAt T (τ s) s) (hτ : HasDerivAt τ τ' r) (hW : ∀ᶠ s in 𝓝 r, HasDerivAt W (W1 s) s)
    (hW1 : HasDerivAt W1 W2 r) :
    deriv (fun s => u (T s) * (W s : ℂ)) r = deriv u (T r) * (τ r * W r : ℝ) + u (T r) * (W1 r : ℝ) ∧
      deriv (deriv fun s => u (T s) * (W s : ℂ)) r =
        deriv (deriv u) (T r) * (τ r ^ 2 * W r : ℝ) + deriv u (T r) * (τ' * W r + 2 * τ r * W1 r : ℝ) +
          u (T r) * (W2 : ℝ) := by
  have du : Differentiable ℝ u := hu.differentiable (by norm_num)
  have ddu : Differentiable ℝ (deriv u) := (hu.iterate_deriv' 1 1).differentiable (by norm_num)
  have H : ∀ᶠ s in 𝓝 r, HasDerivAt (fun s => u (T s) * (W s : ℂ))
      (deriv u (T s) * (τ s * W s : ℝ) + u (T s) * (W1 s : ℝ)) s := by
    filter_upwards [hT, hW] with s h1 h2
    have h3 := ((du (T s)).hasDerivAt.scomp s h1).mul h2.ofReal_comp
    refine h3.congr_deriv ?_
    simp only [Complex.real_smul, comp_apply]; push_cast; ring
  refine ⟨H.self_of_nhds.deriv, ?_⟩
  have e : deriv (fun s => u (T s) * (W s : ℂ)) =ᶠ[𝓝 r]
      fun s => deriv u (T s) * (τ s * W s : ℝ) + u (T s) * (W1 s : ℝ) := H.mono fun s hs => hs.deriv
  rw [e.deriv_eq]
  have t := hT.self_of_nhds
  have w := hW.self_of_nhds
  have h1 := ((ddu (T r)).hasDerivAt.scomp r t).mul (hτ.mul w).ofReal_comp
  have h2 := ((du (T r)).hasDerivAt.scomp r t).mul hW1.ofReal_comp
  refine ((h1.add h2).congr_deriv ?_).deriv
  simp only [Complex.real_smul, comp_apply, Pi.mul_apply]; push_cast; ring

/-- The potential of the radial equation; it has the factor `Δ`. -/
def pot (M a lam r : ℝ) : ℝ :=
  Del M a r / (r ^ 2 + a ^ 2) ^ 2 *
    (lam + (Del M a r + 2 * r * (r - M)) / (r ^ 2 + a ^ 2) - 3 * r ^ 2 * Del M a r / (r ^ 2 + a ^ 2) ^ 2)

/-- `Δ R″ + 2(r − M) R′` for `R = u(r*)/√(r² + a²)` is `((r² + a²)²/Δ) (u″ − V₀ u)/√(r² + a²)`, `V₀` the potential with `lam = 0`. -/
theorem radial {M a : ℝ} (ha : 0 ≤ a) (h : a < M) {r : ℝ} (hr : rp M a < r) {u : ℝ → ℂ} (hu : ContDiff ℝ 2 u) :
    (Del M a r : ℝ) * deriv (deriv fun s => u (tort M a s) * (((√(s ^ 2 + a ^ 2))⁻¹ : ℝ) : ℂ)) r +
        (2 * (r - M) : ℝ) * deriv (fun s => u (tort M a s) * (((√(s ^ 2 + a ^ 2))⁻¹ : ℝ) : ℂ)) r =
      (((r ^ 2 + a ^ 2) ^ 2 / Del M a r * (√(r ^ 2 + a ^ 2))⁻¹ : ℝ) : ℂ) *
        (deriv (deriv u) (tort M a r) - (pot M a 0 r : ℝ) * u (tort M a r)) := by
  have hr0 : 0 < r := (rp_pos' ha h).trans hr
  have hD := (Del_pos ha h hr).ne'
  have hρ : ∀ s : ℝ, 0 < s → 0 < s ^ 2 + a ^ 2 := fun s hs => by positivity
  have hDd : HasDerivAt (Del M a) (2 * (r - M)) r := by
    unfold Del
    have := (((hasDerivAt_id r).pow 2).sub ((hasDerivAt_id r).const_mul (2 * M))).add_const (a ^ 2)
    refine this.congr_deriv ?_
    simp; ring
  have hρd : ∀ s, HasDerivAt (fun s : ℝ => s ^ 2 + a ^ 2) (2 * s) s := fun s => by
    simpa using (hasDerivAt_pow 2 s).add_const (a ^ 2)
  have hT : ∀ᶠ s in 𝓝 r, HasDerivAt (tort M a) ((s ^ 2 + a ^ 2) / Del M a s) s := by
    filter_upwards [lt_mem_nhds hr] with s hs using tort_hasDerivAt ha h hs
  have hW : ∀ s, 0 < s → HasDerivAt (fun s : ℝ => (√(s ^ 2 + a ^ 2))⁻¹) (-(s * ((√(s ^ 2 + a ^ 2))⁻¹ / (s ^ 2 + a ^ 2)))) s := by
    intro s hs
    have h1 := ((hρd s).sqrt (hρ s hs).ne').inv (Real.sqrt_pos.2 (hρ s hs)).ne'
    refine h1.congr_deriv ?_
    have hq := Real.sq_sqrt (hρ s hs).le
    have hq0 := (Real.sqrt_pos.2 (hρ s hs)).ne'
    have := (hρ s hs).ne'
    rw [hq]; field_simp
  have hW1 : HasDerivAt (fun s : ℝ => -(s * ((√(s ^ 2 + a ^ 2))⁻¹ / (s ^ 2 + a ^ 2))))
      ((√(r ^ 2 + a ^ 2))⁻¹ * (3 * r ^ 2 / (r ^ 2 + a ^ 2) ^ 2 - 1 / (r ^ 2 + a ^ 2))) r := by
    have h1 := ((hasDerivAt_id r).mul ((hW r hr0).div (hρd r) (hρ r hr0).ne')).neg
    refine h1.congr_deriv ?_
    have := (hρ r hr0).ne'
    have hq0 := (Real.sqrt_pos.2 (hρ r hr0)).ne'
    simp only [id, Pi.div_apply]
    field_simp; ring
  obtain ⟨d1, d2⟩ := deriv_comp_mul hu hT ((hρd r).div hDd hD)
    (by filter_upwards [lt_mem_nhds hr0] with s hs using hW s hs) hW1
  rw [d1, d2]
  have hρ0 := (hρ r hr0).ne'
  have c2 : Del M a r * (((r ^ 2 + a ^ 2) / Del M a r) ^ 2 * (√(r ^ 2 + a ^ 2))⁻¹) =
      (r ^ 2 + a ^ 2) ^ 2 / Del M a r * (√(r ^ 2 + a ^ 2))⁻¹ := by field_simp
  have c1 : Del M a r * ((2 * r * Del M a r - (r ^ 2 + a ^ 2) * (2 * (r - M))) / Del M a r ^ 2 * (√(r ^ 2 + a ^ 2))⁻¹ +
      2 * ((r ^ 2 + a ^ 2) / Del M a r) * -(r * ((√(r ^ 2 + a ^ 2))⁻¹ / (r ^ 2 + a ^ 2)))) +
      2 * (r - M) * ((r ^ 2 + a ^ 2) / Del M a r * (√(r ^ 2 + a ^ 2))⁻¹) = 0 := by field_simp; ring
  have c0 : Del M a r * ((√(r ^ 2 + a ^ 2))⁻¹ * (3 * r ^ 2 / (r ^ 2 + a ^ 2) ^ 2 - 1 / (r ^ 2 + a ^ 2))) +
      2 * (r - M) * -(r * ((√(r ^ 2 + a ^ 2))⁻¹ / (r ^ 2 + a ^ 2))) =
      -((r ^ 2 + a ^ 2) ^ 2 / Del M a r * (√(r ^ 2 + a ^ 2))⁻¹ * pot M a 0 r) := by
    unfold pot; field_simp; ring
  have c2' := congrArg (fun x : ℝ => (x : ℂ)) c2
  have c1' := congrArg (fun x : ℝ => (x : ℂ)) c1
  have c0' := congrArg (fun x : ℝ => (x : ℂ)) c0
  push_cast at c2' c1' c0' ⊢
  linear_combination (deriv (deriv u) (tort M a r)) * c2' + (deriv u (tort M a r)) * c1' + (u (tort M a r)) * c0'

theorem weight_smooth {a r : ℝ} (hr : 0 < r) : ContDiffAt ℝ 2 (fun s : ℝ => (((√(s ^ 2 + a ^ 2))⁻¹ : ℝ) : ℂ)) r := by
  have h0 : r ^ 2 + a ^ 2 ≠ 0 := by positivity
  have h1 : ContDiffAt ℝ 2 (fun s : ℝ => (√(s ^ 2 + a ^ 2))⁻¹) r :=
    ((show ContDiffAt ℝ 2 (fun s : ℝ => s ^ 2 + a ^ 2) r by fun_prop).sqrt h0).inv (Real.sqrt_ne_zero'.2 (by positivity))
  exact Complex.ofRealCLM.contDiff.contDiffAt.comp r h1

theorem tort_smooth {M a : ℝ} (ha : 0 ≤ a) (h : a < M) {r : ℝ} (hr : rp M a < r) : ContDiffAt ℝ 2 (tort M a) r := by
  have h1 : r - rp M a ≠ 0 := by linarith
  have h2 : r - rm M a ≠ 0 := by have := rm_lt_rp ha h; linarith
  unfold tort
  exact (contDiffAt_id.add (contDiffAt_const.mul ((contDiffAt_id.sub contDiffAt_const).log h1))).sub
    (contDiffAt_const.mul ((contDiffAt_id.sub contDiffAt_const).log h2))

/-! ## Kerr -/

/-- **The wave equation of Kerr on a mode**: for `Φ = e^{−iωt} u(r*)/√(r² + a²) S(θ) e^{imφ}` with the spheroidal equation
`S″ + cot θ S′ − (aω sin θ − m/sin θ)² S = −lam S` at the point, `Σ □Φ` is
`((r² + a²)²/Δ)/√(r² + a²) e^{−iωt} e^{imφ} S · (u″ + ((ω − ma/(r² + a²))² − V) u)`. -/
theorem kerr_mode {M a : ℝ} (ha : 0 ≤ a) (h : a < M) {p : Coord 4} (hp : p ∈ kerrExterior M a) (om m lam : ℝ) {u S : ℝ → ℂ}
    (hu : ContDiff ℝ 2 u) (hS : ContDiff ℝ 2 S)
    (hs : deriv (deriv S) (p 2) + (Real.cos (p 2) / Real.sin (p 2) : ℝ) * deriv S (p 2) -
      (((a * om * Real.sin (p 2) - m / Real.sin (p 2)) ^ 2 : ℝ) : ℂ) * S (p 2) = -(lam * S (p 2))) :
    (Sig a (p 1) (p 2) : ℂ) * waveOpC (kerrBL M a) (fun q => (Complex.exp (-(Complex.I * om * q 0)) *
        (u (tort M a (q 1)) * (((√(q 1 ^ 2 + a ^ 2))⁻¹ : ℝ) : ℂ))) * (S (q 2) * Complex.exp (Complex.I * m * q 3))) p =
      (((p 1 ^ 2 + a ^ 2) ^ 2 / Del M a (p 1) * (√(p 1 ^ 2 + a ^ 2))⁻¹ : ℝ) : ℂ) *
        (Complex.exp (-(Complex.I * om * p 0)) * (S (p 2) * Complex.exp (Complex.I * m * p 3))) *
        (deriv (deriv u) (tort M a (p 1)) +
          (((om - m * a / (p 1 ^ 2 + a ^ 2)) ^ 2 - pot M a lam (p 1) : ℝ) : ℂ) * u (tort M a (p 1))) := by
  have hr := hp.1
  have hsin := hp.2
  have hr0 : 0 < p 1 := (rp_pos' ha h).trans hr
  have hD := (Del_pos ha h hr).ne'
  have hρ0 : p 1 ^ 2 + a ^ 2 ≠ 0 := by positivity
  set ψ : ℝ → ℝ → ℂ := fun t r => Complex.exp (-(Complex.I * om * t)) * (u (tort M a r) * (((√(r ^ 2 + a ^ 2))⁻¹ : ℝ) : ℂ)) with hψ
  set Y : ℝ → ℝ → ℂ := fun θ φ => S θ * Complex.exp (Complex.I * m * φ) with hY
  have cR : ContDiffAt ℝ 2 (fun r => u (tort M a r) * (((√(r ^ 2 + a ^ 2))⁻¹ : ℝ) : ℂ)) (p 1) :=
    (hu.contDiffAt.comp (p 1) (tort_smooth ha h hr)).mul (weight_smooth hr0)
  have cψ : ContDiffAt ℝ 2 (fun q : ℝ × ℝ => ψ q.1 q.2) (p 0, p 1) := by
    have e1 : ContDiff ℝ 2 (fun t : ℝ => Complex.exp (-(Complex.I * om * t))) :=
      (contDiff_const.mul Complex.ofRealCLM.contDiff).neg.cexp
    exact (e1.contDiffAt.comp (p 0, p 1) contDiffAt_fst).mul (cR.comp (p 0, p 1) contDiffAt_snd)
  have cY : ContDiffAt ℝ 2 (fun q : ℝ × ℝ => Y q.1 q.2) (p 2, p 3) := by
    have e1 : ContDiff ℝ 2 (fun t : ℝ => Complex.exp (Complex.I * m * t)) :=
      (contDiff_const.mul Complex.ofRealCLM.contDiff).cexp
    exact (hS.contDiffAt.comp (p 2, p 3) contDiffAt_fst).mul (e1.contDiffAt.comp (p 2, p 3) contDiffAt_snd)
  have K := kerr_wave (exterior_subset ha h hp) cψ cY
  have dexp : ∀ c : ℂ, deriv (fun t : ℝ => Complex.exp (c * t)) = fun t : ℝ => c * Complex.exp (c * t) := fun c => by
    funext t
    have h1 : HasDerivAt (fun t : ℝ => c * (t : ℂ)) c t := by
      simpa using (Complex.ofRealCLM.hasDerivAt (x := t)).const_mul c
    rw [h1.cexp.deriv]; ring
  have ne : ∀ t : ℝ, Complex.exp (-(Complex.I * om * t)) = Complex.exp ((-(Complex.I * om)) * t) := fun t => by ring_nf
  have t1 : ∀ r, deriv (fun t => ψ t r) = fun t => -(Complex.I * om) * ψ t r := fun r => by
    funext t; simp only [hψ, ne]; rw [deriv_mul_const_field, dexp]; ring
  have t2 : deriv (deriv fun t => ψ t (p 1)) (p 0) = -(om ^ 2 : ℂ) * ψ (p 0) (p 1) := by
    rw [t1, deriv_const_mul_field, t1]; linear_combination (om ^ 2 * ψ (p 0) (p 1)) * Complex.I_sq
  have f1 : deriv (Y (p 2)) = fun φ => Complex.I * m * Y (p 2) φ := by
    funext φ; simp only [hY]; rw [deriv_const_mul_field, dexp]; ring
  have f2 : deriv (deriv (Y (p 2))) (p 3) = -(m ^ 2 : ℂ) * Y (p 2) (p 3) := by
    rw [f1, deriv_const_mul_field, f1]; linear_combination (m ^ 2 * Y (p 2) (p 3)) * Complex.I_sq
  have th1 : deriv (fun θ => Y θ (p 3)) = fun θ => deriv S θ * Complex.exp (Complex.I * m * p 3) := by
    funext θ; simp only [hY]; rw [deriv_mul_const_field]
  have th2 : deriv (deriv fun θ => Y θ (p 3)) (p 2) = deriv (deriv S) (p 2) * Complex.exp (Complex.I * m * p 3) := by
    rw [th1, deriv_mul_const_field]
  have r1 : deriv (ψ (p 0)) = fun r => Complex.exp (-(Complex.I * om * p 0)) *
      deriv (fun r => u (tort M a r) * (((√(r ^ 2 + a ^ 2))⁻¹ : ℝ) : ℂ)) r := by
    funext r; simp only [hψ]; rw [deriv_const_mul_field]
  have r2 : deriv (deriv (ψ (p 0))) (p 1) = Complex.exp (-(Complex.I * om * p 0)) *
      deriv (deriv fun r => u (tort M a r) * (((√(r ^ 2 + a ^ 2))⁻¹ : ℝ) : ℂ)) (p 1) := by
    rw [r1, deriv_const_mul_field]
  have R := radial ha h hr hu
  change (Sig a (p 1) (p 2) : ℂ) * waveOpC (kerrBL M a) (fun q => ψ (q 0) (q 1) * Y (q 2) (q 3)) p = _
  rw [K, t2, t1, f2, f1, th2, th1, r2, r1]
  simp only [hψ, hY]
  -- the scalar identity
  have hDD : 2 * M * p 1 = p 1 ^ 2 + a ^ 2 - Del M a (p 1) := by unfold Del; ring
  have sc : ((p 1 ^ 2 + a ^ 2) ^ 2 / Del M a (p 1) - a ^ 2 * Real.sin (p 2) ^ 2) * om ^ 2 -
      4 * M * a * p 1 / Del M a (p 1) * (om * m) -
      (Del M a (p 1) - a ^ 2 * Real.sin (p 2) ^ 2) / (Del M a (p 1) * Real.sin (p 2) ^ 2) * m ^ 2 =
      (p 1 ^ 2 + a ^ 2) ^ 2 / Del M a (p 1) * (om - m * a / (p 1 ^ 2 + a ^ 2)) ^ 2 -
        (a * om * Real.sin (p 2) - m / Real.sin (p 2)) ^ 2 := by
    rw [show 4 * M * a * p 1 = 2 * a * (2 * M * p 1) by ring, hDD]
    field_simp; ring
  have pt : (p 1 ^ 2 + a ^ 2) ^ 2 / Del M a (p 1) * pot M a lam (p 1) =
      lam + (p 1 ^ 2 + a ^ 2) ^ 2 / Del M a (p 1) * pot M a 0 (p 1) := by
    unfold pot; field_simp; ring
  have sc' := congrArg (fun x : ℝ => (x : ℂ)) sc
  have pt' := congrArg (fun x : ℝ => (x : ℂ)) pt
  push_cast at sc' pt' R hs ⊢
  generalize deriv (deriv fun r => u (tort M a r) * ((√(r ^ 2 + a ^ 2) : ℂ))⁻¹) (p 1) = R2 at *
  generalize deriv (fun r => u (tort M a r) * ((√(r ^ 2 + a ^ 2) : ℂ))⁻¹) (p 1) = R1 at *
  generalize deriv (deriv u) (tort M a (p 1)) = u2 at *
  generalize u (tort M a (p 1)) = u0 at *
  generalize deriv (deriv S) (p 2) = S2 at *
  generalize deriv S (p 2) = S1 at *
  generalize S (p 2) = S0 at *
  generalize Complex.exp (-(Complex.I * om * p 0)) = E at *
  generalize Complex.exp (Complex.I * m * p 3) = G at *
  generalize ((√(p 1 ^ 2 + a ^ 2) : ℝ) : ℂ)⁻¹ = W at *
  linear_combination (E * S0 * G) * R + (E * u0 * W * G) * hs + (E * u0 * W * S0 * G) * sc' +
    (E * u0 * W * S0 * G) * pt' +
    (4 * M * a * p 1 / (Del M a (p 1) : ℂ) * om * m * E * u0 * W * S0 * G) * Complex.I_sq

/-! ## Schwarzschild -/

/-- **The wave equation of Schwarzschild in `(t, r*)` on a spherical mode**: for `Φ = χ(t, r*)/r · Y(θ, φ)` with
`Y_θθ + cot θ Y_θ + Y_φφ/sin²θ = −lam Y` at the point, `r² □Φ = (r³/Δ) Y (−∂_t²χ + ∂_{r*}²χ − Vχ)`, and
`V = (1 − 2M/r)(lam/r² + 2M/r³)`. -/
theorem schwarzschild_mode {M : ℝ} (hM : 0 < M) {p : Coord 4} (hp : p ∈ kerrExterior M 0) (lam : ℝ) {χ Y : ℝ → ℝ → ℂ}
    (hχ : ContDiff ℝ 2 (fun q : ℝ × ℝ => χ q.1 q.2)) (hY : ContDiff ℝ 2 (fun q : ℝ × ℝ => Y q.1 q.2))
    (hs : deriv (deriv fun θ => Y θ (p 3)) (p 2) + (Real.cos (p 2) / Real.sin (p 2) : ℝ) * deriv (fun θ => Y θ (p 3)) (p 2) +
      ((1 / Real.sin (p 2) ^ 2 : ℝ) : ℂ) * deriv (deriv (Y (p 2))) (p 3) = -(lam * Y (p 2) (p 3))) :
    ((p 1 ^ 2 : ℝ) : ℂ) * waveOpC (kerrBL M 0)
        (fun q => (χ (q 0) (tort M 0 (q 1)) * (((√(q 1 ^ 2 + 0 ^ 2))⁻¹ : ℝ) : ℂ)) * Y (q 2) (q 3)) p =
      ((p 1 ^ 3 / Del M 0 (p 1) : ℝ) : ℂ) * Y (p 2) (p 3) *
        (-deriv (deriv fun t => χ t (tort M 0 (p 1))) (p 0) + deriv (deriv (χ (p 0))) (tort M 0 (p 1)) -
          (pot M 0 lam (p 1) : ℂ) * χ (p 0) (tort M 0 (p 1))) ∧
      pot M 0 lam (p 1) = (1 - 2 * M / p 1) * (lam / p 1 ^ 2 + 2 * M / p 1 ^ 3) := by
  have hr := hp.1
  have hsin := hp.2
  have hr0 : 0 < p 1 := (rp_pos' le_rfl hM).trans hr
  have hD := (Del_pos le_rfl hM hr).ne'
  have hsq : √(p 1 ^ 2 + 0 ^ 2) = p 1 := by rw [show p 1 ^ 2 + 0 ^ 2 = p 1 ^ 2 by ring, Real.sqrt_sq hr0.le]
  have pf : pot M 0 lam (p 1) = (1 - 2 * M / p 1) * (lam / p 1 ^ 2 + 2 * M / p 1 ^ 3) := by
    unfold pot Del; field_simp; ring
  refine ⟨?_, pf⟩
  set ψ : ℝ → ℝ → ℂ := fun t r => χ t (tort M 0 r) * (((√(r ^ 2 + 0 ^ 2))⁻¹ : ℝ) : ℂ) with hψ
  have cψ : ContDiffAt ℝ 2 (fun q : ℝ × ℝ => ψ q.1 q.2) (p 0, p 1) := by
    have e1 : ContDiffAt ℝ 2 (fun q : ℝ × ℝ => χ q.1 (tort M 0 q.2)) (p 0, p 1) :=
      ContDiffAt.comp (f := fun q : ℝ × ℝ => ((q.1, tort M 0 q.2) : ℝ × ℝ)) (p 0, p 1) hχ.contDiffAt
        (contDiffAt_fst.prodMk ((tort_smooth le_rfl hM hr).comp (p 0, p 1) contDiffAt_snd))
    exact e1.mul ((weight_smooth (a := 0) hr0).comp (p 0, p 1) contDiffAt_snd)
  have K := kerr_wave (exterior_subset le_rfl hM hp) cψ hY.contDiffAt
  have hS : Sig 0 (p 1) (p 2) = p 1 ^ 2 := by unfold Sig; ring
  have cχ : ContDiff ℝ 2 (χ (p 0)) := hχ.comp (contDiff_const.prodMk contDiff_id)
  have R := radial le_rfl hM hr cχ
  have t2 : deriv (deriv fun t => ψ t (p 1)) (p 0) = deriv (deriv fun t => χ t (tort M 0 (p 1))) (p 0) *
      (((√(p 1 ^ 2 + 0 ^ 2))⁻¹ : ℝ) : ℂ) := by
    have : deriv (fun t => ψ t (p 1)) = fun t => deriv (fun t => χ t (tort M 0 (p 1))) t * (((√(p 1 ^ 2 + 0 ^ 2))⁻¹ : ℝ) : ℂ) := by
      funext t; simp only [hψ]; rw [deriv_mul_const_field]
    rw [this, deriv_mul_const_field]
  rw [hS] at K
  change ((p 1 ^ 2 : ℝ) : ℂ) * waveOpC (kerrBL M 0) (fun q => ψ (q 0) (q 1) * Y (q 2) (q 3)) p = _
  rw [K, t2]
  change (((Del M 0 (p 1) : ℝ) : ℂ) * deriv (deriv fun s => χ (p 0) (tort M 0 s) * (((√(s ^ 2 + 0 ^ 2))⁻¹ : ℝ) : ℂ)) (p 1) +
    (2 * (p 1 - M) : ℝ) * deriv (fun s => χ (p 0) (tort M 0 s) * (((√(s ^ 2 + 0 ^ 2))⁻¹ : ℝ) : ℂ)) (p 1)) * _ + _ - _ - _ + _ = _
  rw [R]
  simp only [hψ, hsq]
  have pt : p 1 ^ 3 / Del M 0 (p 1) * pot M 0 lam (p 1) =
      lam * (p 1)⁻¹ + p 1 ^ 3 / Del M 0 (p 1) * pot M 0 0 (p 1) := by
    unfold pot; field_simp; ring
  have g1 : (p 1 ^ 2 + 0 ^ 2) ^ 2 / Del M 0 (p 1) * (p 1)⁻¹ = p 1 ^ 3 / Del M 0 (p 1) := by field_simp; ring
  have g2 : ((p 1 ^ 2 + 0 ^ 2) ^ 2 / Del M 0 (p 1) - 0 ^ 2 * Real.sin (p 2) ^ 2) * (p 1)⁻¹ = p 1 ^ 3 / Del M 0 (p 1) := by
    field_simp; ring
  have g3 : (Del M 0 (p 1) - 0 ^ 2 * Real.sin (p 2) ^ 2) / (Del M 0 (p 1) * Real.sin (p 2) ^ 2) = 1 / Real.sin (p 2) ^ 2 := by
    field_simp; ring
  have g4 : 4 * M * 0 * p 1 / Del M 0 (p 1) = 0 := by simp
  rw [g1, g3, g4]
  have pt' := congrArg (fun x : ℝ => (x : ℂ)) pt
  have g2' := congrArg (fun x : ℝ => (x : ℂ)) g2
  simp only [Complex.ofReal_mul, Complex.ofReal_add] at pt' g2'
  rw [Complex.ofReal_zero]
  linear_combination (χ (p 0) (tort M 0 (p 1)) * ((p 1)⁻¹ : ℝ)) * hs -
    (deriv (deriv fun t => χ t (tort M 0 (p 1))) (p 0) * Y (p 2) (p 3)) * g2' +
    (χ (p 0) (tort M 0 (p 1)) * Y (p 2) (p 3)) * pt'

/-! ## At the horizon -/

theorem Del_horizon {M a : ℝ} (ha : 0 ≤ a) (h : a < M) : Del M a (rp M a) = 0 := by
  rw [Del_eq ha h.le, sub_self, mul_zero]

/-- **The potential vanishes at the horizon.** -/
theorem pot_horizon {M a : ℝ} (ha : 0 ≤ a) (h : a < M) (lam : ℝ) : Tendsto (pot M a lam) (𝓝[>] rp M a) (𝓝 0) := by
  have h0 : pot M a lam (rp M a) = 0 := by unfold pot; rw [Del_horizon ha h]; simp
  have hp := rp_pos' ha h
  have hne : rp M a ^ 2 + a ^ 2 ≠ 0 := by positivity
  have hD : Continuous (Del M a) := by unfold Del; fun_prop
  have hc : ContinuousAt (pot M a lam) (rp M a) := by
    unfold pot
    have e1 : ContinuousAt (fun r : ℝ => (r ^ 2 + a ^ 2) ^ 2) (rp M a) := by fun_prop
    have e2 : ContinuousAt (fun r : ℝ => r ^ 2 + a ^ 2) (rp M a) := by fun_prop
    have dD := hD.continuousAt (x := rp M a)
    refine (dD.div e1 (pow_ne_zero 2 hne)).mul ((continuousAt_const.add ((dD.add (by fun_prop)).div e2 hne)).sub
      (((by fun_prop : ContinuousAt (fun r : ℝ => 3 * r ^ 2) (rp M a)).mul dD).div e1 (pow_ne_zero 2 hne)))
  have := hc.tendsto
  rw [h0] at this
  exact this.mono_left nhdsWithin_le_nhds

/-- The outgoing profile `e^{ip r*}`: with the time factor `e^{−ipt}` it is `outMode p (t − r*)`. -/
def outProfile (p x : ℝ) : ℂ := Complex.exp (Complex.I * p * x)

theorem outProfile_deriv (p : ℝ) : deriv (outProfile p) = fun x => Complex.I * p * outProfile p x := by
  funext x
  have h1 : HasDerivAt (fun t : ℝ => Complex.I * p * (t : ℂ)) (Complex.I * p) x := by
    simpa using (Complex.ofRealCLM.hasDerivAt (x := x)).const_mul (Complex.I * p)
  unfold outProfile; rw [h1.cexp.deriv]; ring

theorem outProfile_residual (p q x : ℝ) :
    deriv (deriv (outProfile p)) x + (q : ℂ) * outProfile p x = ((q - p ^ 2 : ℝ) : ℂ) * outProfile p x := by
  rw [outProfile_deriv, deriv_const_mul_field, outProfile_deriv]
  push_cast
  linear_combination (p ^ 2 * outProfile p x) * Complex.I_sq

theorem norm_outProfile (p x : ℝ) : ‖outProfile p x‖ = 1 := by
  rw [outProfile, Complex.norm_exp]; simp

/-- **Near the horizon the outgoing mode is `e^{−ip(t − r*)}` with `p = ω − mΩ₊`**: on it the radial operator of `kerr_mode` tends to
zero at `r₊`, for every `ω`, `m` and eigenvalue `lam`; `Ω₊` is the tree's `RH.KerrComplexTime.omp`. -/
theorem horizon_outgoing {M a : ℝ} (ha : 0 ≤ a) (h : a < M) (om m lam : ℝ) :
    Tendsto (fun r => deriv (deriv (outProfile (om - m * omp M a))) (tort M a r) +
        (((om - m * a / (r ^ 2 + a ^ 2)) ^ 2 - pot M a lam r : ℝ) : ℂ) * outProfile (om - m * omp M a) (tort M a r))
      (𝓝[>] rp M a) (𝓝 0) := by
  have hp0 := rp_pos' ha h
  have hne : rp M a ^ 2 + a ^ 2 ≠ 0 := by positivity
  simp only [outProfile_residual]
  rw [tendsto_zero_iff_norm_tendsto_zero]
  simp only [norm_mul, norm_outProfile, mul_one, Complex.norm_real]
  have c0 : ContinuousAt (fun r : ℝ => r ^ 2 + a ^ 2) (rp M a) := by fun_prop
  have c1 : ContinuousAt (fun r : ℝ => (om - m * a / (r ^ 2 + a ^ 2)) ^ 2) (rp M a) := by
    have c3 : ContinuousAt (fun r : ℝ => m * a / (r ^ 2 + a ^ 2)) (rp M a) := continuousAt_const.div c0 hne
    exact (continuousAt_const.sub c3).pow 2
  have c2 : om - m * a / (rp M a ^ 2 + a ^ 2) = om - m * omp M a :=
    congrArg (om - ·) (mul_div_assoc m a (rp M a ^ 2 + a ^ 2))
  have h1 := c1.tendsto
  simp only [c2] at h1
  have h2 := ((h1.mono_left nhdsWithin_le_nhds).sub (pot_horizon ha h lam)).sub_const ((om - m * omp M a) ^ 2)
  rw [sub_zero, sub_self] at h2
  simpa using h2.norm

/-- The mode of `kerr_mode` with the outgoing profile is `outMode p (t − r*)` in the co-rotating angle `φ − Ω₊t`. -/
theorem outgoing_corotating (M a om m t r φ : ℝ) :
    Complex.exp (-(Complex.I * om * t)) * outProfile (om - m * omp M a) (tort M a r) * Complex.exp (Complex.I * m * φ) =
      outMode (om - m * omp M a) (t - tort M a r) * Complex.exp (Complex.I * m * (φ - omp M a * t : ℝ)) := by
  rw [outProfile, outMode, ← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]
  congr 1; push_cast; ring

/-- **The outgoing solutions of the horizon equation**: if `e^{−ipt} u(x)` is a function of `t − x` (that is `(∂_t + ∂_x)` annihilates
it: `u′ = ip u`), then `u` is a multiple of `e^{ipx}`. -/
theorem outgoing_unique {p : ℝ} {u : ℝ → ℂ} (hu : ∀ x, HasDerivAt u (Complex.I * p * u x) x) (x : ℝ) :
    u x = u 0 * outProfile p x := by
  have h1 : ∀ x : ℝ, HasDerivAt (fun x => u x * outProfile (-p) x) 0 x := fun x => by
    have e2 : HasDerivAt (outProfile (-p)) (Complex.I * ((-p : ℝ) : ℂ) * outProfile (-p) x) x := by
      have : DifferentiableAt ℝ (outProfile (-p)) x := by unfold outProfile; fun_prop
      have h := this.hasDerivAt; rwa [outProfile_deriv] at h
    refine ((hu x).mul e2).congr_deriv ?_
    push_cast; ring
  have h2 := is_const_of_deriv_eq_zero (fun x => (h1 x).differentiableAt) (fun x => (h1 x).deriv) x 0
  have h3 : outProfile (-p) x * outProfile p x = 1 := by
    rw [outProfile, outProfile, ← Complex.exp_add]; simp
  have h4 : outProfile (-p) 0 = 1 := by simp [outProfile]
  simp only [h4, mul_one] at h2
  rw [← h2, mul_assoc, h3, mul_one]

end RH.GravityLaw.Bogoliubov
