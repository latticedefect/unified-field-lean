import Vendor.Whole.Dec24.GravityLaw.Greybody

/-!
# The radial operator and the wave equation on a mode, for any tortoise coordinate

`Bogoliubov.radial` and `Bogoliubov.kerr_mode` are stated for the tree's coordinate `tort M a` with `0 ≤ a < M`. Here they are proved
for every function `T` with `dT/dr = (r² + a²)/Δ` near the point, `Δ = Del M a r`, for all real `M` and `a`:

* `radial_of_tortoise`: the radial operator on `u(T(r))/√(r² + a²)`, at every `r` with `Δ ≠ 0`.
* `kerr_mode_of_tortoise`: `Σ □Φ` on `Φ = e^{−iωt} u(T(r))/√(r² + a²) S(θ) e^{imφ}`, at every point of `kerrDomain M a` where `S`
  satisfies the spheroidal equation.
* `wave_of_tortoise`: if moreover `u″ + Q u = 0` on the line, `Q` continuous, and `Q(T(r)) = Qr M a ω m lam r` at the point, then
  `□Φ = 0` there.
* `kerr_mode_eq_of_tortoise`: `Bogoliubov.kerr_mode` is the case `T = tort M a`.

The functions `u` and `S` are of class `C²`. No sign of `r`, `M` or `a` is assumed: `Δ ≠ 0` already gives `r² + a² > 0` (`rho_pos`).

On the proof path: `Extremal.lean` takes `T = tortE M` (`ExtremalTortoise.lean`) to show that the solutions of the extremal radial
equation are waves on the extremal Kerr metric `kerrBL M M`.
-/

set_option autoImplicit false

noncomputable section

namespace RH.GravityLaw.Greybody

open Filter Topology Function RH.GravityLaw.Calculus
open RH.GravityLaw.Bogoliubov (tort tort_hasDerivAt deriv_comp_mul pot kerr_wave)
open RH.GravityLaw.Horizon (kerrBL Sig Del kerrDomain kerrExterior exterior_subset)
open RH.KerrComplexTime (rp)

/-! ## Smoothness where `Δ ≠ 0` -/

/-- `r² + a² > 0` wherever `Δ ≠ 0`. -/
theorem rho_pos {M a r : ℝ} (hD : Del M a r ≠ 0) : 0 < r ^ 2 + a ^ 2 := by
  refine lt_of_le_of_ne (by positivity) fun h0 => hD ?_
  have hr : r = 0 := by nlinarith [sq_nonneg r, sq_nonneg a]
  have ha : a = 0 := by nlinarith [sq_nonneg r, sq_nonneg a]
  simp [Del, hr, ha]

/-- `1/√(r² + a²)` is `C²` where `r² + a² > 0` (`Bogoliubov.weight_smooth` is the case `r > 0`). -/
theorem weight_smooth_of_pos {a r : ℝ} (hr : 0 < r ^ 2 + a ^ 2) :
    ContDiffAt ℝ 2 (fun s : ℝ => (((√(s ^ 2 + a ^ 2))⁻¹ : ℝ) : ℂ)) r := by
  have h1 : ContDiffAt ℝ 2 (fun s : ℝ => (√(s ^ 2 + a ^ 2))⁻¹) r :=
    ((show ContDiffAt ℝ 2 (fun s : ℝ => s ^ 2 + a ^ 2) r by fun_prop).sqrt hr.ne').inv (Real.sqrt_ne_zero'.2 hr)
  exact Complex.ofRealCLM.contDiff.contDiffAt.comp r h1

/-- A function with derivative `(r² + a²)/Δ` near a point with `Δ ≠ 0` is `C²` there. -/
theorem tortoise_smooth {M a : ℝ} {T : ℝ → ℝ} {r : ℝ} (hD : Del M a r ≠ 0)
    (hT : ∀ᶠ s in 𝓝 r, HasDerivAt T ((s ^ 2 + a ^ 2) / Del M a s) s) : ContDiffAt ℝ 2 T r := by
  have c : ContDiffAt ℝ 1 (fun s : ℝ => (s ^ 2 + a ^ 2) / Del M a s) r := by
    refine ContDiffAt.div (by fun_prop) ?_ hD
    unfold Del; fun_prop
  rw [show (2 : WithTop ℕ∞) = ((1 : ℕ) : WithTop ℕ∞) + 1 by norm_num, contDiffAt_succ_iff_hasFDerivAt]
  refine ⟨fun s => ((s ^ 2 + a ^ 2) / Del M a s) • (1 : ℝ →L[ℝ] ℝ), ⟨_, hT, fun s hs => ?_⟩, c.smul contDiffAt_const⟩
  refine hs.hasFDerivAt.congr_fderiv ?_
  ext; simp

/-! ## The radial operator -/

/-- **`Bogoliubov.radial` for any coordinate `T` with `dT/dr = (r² + a²)/Δ` near `r`**, at a point with `Δ ≠ 0`, `u` of class `C²`:
`Δ R″ + 2(r − M) R′` for `R = u(T(r))/√(r² + a²)` is `((r² + a²)²/Δ) (u″ − V₀ u)/√(r² + a²)`, `V₀ = pot M a 0`. -/
theorem radial_of_tortoise {M a : ℝ} {T : ℝ → ℝ} {r : ℝ} (hD : Del M a r ≠ 0)
    (hT : ∀ᶠ s in 𝓝 r, HasDerivAt T ((s ^ 2 + a ^ 2) / Del M a s) s) {u : ℝ → ℂ} (hu : ContDiff ℝ 2 u) :
    (Del M a r : ℝ) * deriv (deriv fun s => u (T s) * (((√(s ^ 2 + a ^ 2))⁻¹ : ℝ) : ℂ)) r +
        (2 * (r - M) : ℝ) * deriv (fun s => u (T s) * (((√(s ^ 2 + a ^ 2))⁻¹ : ℝ) : ℂ)) r =
      (((r ^ 2 + a ^ 2) ^ 2 / Del M a r * (√(r ^ 2 + a ^ 2))⁻¹ : ℝ) : ℂ) *
        (deriv (deriv u) (T r) - (pot M a 0 r : ℝ) * u (T r)) := by
  have hr0 : 0 < r ^ 2 + a ^ 2 := rho_pos hD
  have hDd : HasDerivAt (Del M a) (2 * (r - M)) r := by
    unfold Del
    have := (((hasDerivAt_id r).pow 2).sub ((hasDerivAt_id r).const_mul (2 * M))).add_const (a ^ 2)
    refine this.congr_deriv ?_
    simp; ring
  have hρd : ∀ s, HasDerivAt (fun s : ℝ => s ^ 2 + a ^ 2) (2 * s) s := fun s => by
    simpa using (hasDerivAt_pow 2 s).add_const (a ^ 2)
  have hW : ∀ s, 0 < s ^ 2 + a ^ 2 → HasDerivAt (fun s : ℝ => (√(s ^ 2 + a ^ 2))⁻¹) (-(s * ((√(s ^ 2 + a ^ 2))⁻¹ / (s ^ 2 + a ^ 2)))) s := by
    intro s hs
    have h1 := ((hρd s).sqrt hs.ne').inv (Real.sqrt_pos.2 hs).ne'
    refine h1.congr_deriv ?_
    have hq := Real.sq_sqrt hs.le
    have hq0 := (Real.sqrt_pos.2 hs).ne'
    have := hs.ne'
    rw [hq]; field_simp
  have hW1 : HasDerivAt (fun s : ℝ => -(s * ((√(s ^ 2 + a ^ 2))⁻¹ / (s ^ 2 + a ^ 2))))
      ((√(r ^ 2 + a ^ 2))⁻¹ * (3 * r ^ 2 / (r ^ 2 + a ^ 2) ^ 2 - 1 / (r ^ 2 + a ^ 2))) r := by
    have h1 := ((hasDerivAt_id r).mul ((hW r hr0).div (hρd r) hr0.ne')).neg
    refine h1.congr_deriv ?_
    have := hr0.ne'
    have hq0 := (Real.sqrt_pos.2 hr0).ne'
    simp only [id, Pi.div_apply]
    field_simp; ring
  obtain ⟨d1, d2⟩ := deriv_comp_mul hu hT ((hρd r).div hDd hD)
    (by filter_upwards [(hρd r).continuousAt.eventually (lt_mem_nhds hr0)] with s hs using hW s hs) hW1
  rw [d1, d2]
  have hρ0 := hr0.ne'
  have hq0 := (Real.sqrt_pos.2 hr0).ne'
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
  linear_combination (deriv (deriv u) (T r)) * c2' + (deriv u (T r)) * c1' + (u (T r)) * c0'

/-! ## The wave equation -/

/-- **`Bogoliubov.kerr_mode` for any coordinate `T` with `dT/dr = (r² + a²)/Δ` near the point**, on the domain of the Boyer–Lindquist
chart, for all real `M`, `a`: with `u`, `S` of class `C²` and the spheroidal equation for `S` at the point, `Σ □Φ` is
`((r² + a²)²/Δ)/√(r² + a²) e^{−iωt} e^{imφ} S · (u″ + ((ω − ma/(r² + a²))² − V) u)`, `u″` and `u` at `T(r)`. -/
theorem kerr_mode_of_tortoise {M a : ℝ} {T : ℝ → ℝ} {p : Coord 4} (hp : p ∈ kerrDomain M a)
    (hT : ∀ᶠ s in 𝓝 (p 1), HasDerivAt T ((s ^ 2 + a ^ 2) / Del M a s) s) (om m lam : ℝ) {u S : ℝ → ℂ}
    (hu : ContDiff ℝ 2 u) (hS : ContDiff ℝ 2 S)
    (hs : deriv (deriv S) (p 2) + (Real.cos (p 2) / Real.sin (p 2) : ℝ) * deriv S (p 2) -
      (((a * om * Real.sin (p 2) - m / Real.sin (p 2)) ^ 2 : ℝ) : ℂ) * S (p 2) = -(lam * S (p 2))) :
    (Sig a (p 1) (p 2) : ℂ) * waveOpC (kerrBL M a) (fun q => (Complex.exp (-(Complex.I * om * q 0)) *
        (u (T (q 1)) * (((√(q 1 ^ 2 + a ^ 2))⁻¹ : ℝ) : ℂ))) * (S (q 2) * Complex.exp (Complex.I * m * q 3))) p =
      (((p 1 ^ 2 + a ^ 2) ^ 2 / Del M a (p 1) * (√(p 1 ^ 2 + a ^ 2))⁻¹ : ℝ) : ℂ) *
        (Complex.exp (-(Complex.I * om * p 0)) * (S (p 2) * Complex.exp (Complex.I * m * p 3))) *
        (deriv (deriv u) (T (p 1)) +
          (((om - m * a / (p 1 ^ 2 + a ^ 2)) ^ 2 - pot M a lam (p 1) : ℝ) : ℂ) * u (T (p 1))) := by
  have hsin := hp.2.2
  have hD := hp.2.1
  have hr0 : 0 < p 1 ^ 2 + a ^ 2 := rho_pos hD
  have hρ0 := hr0.ne'
  set ψ : ℝ → ℝ → ℂ := fun t r => Complex.exp (-(Complex.I * om * t)) * (u (T r) * (((√(r ^ 2 + a ^ 2))⁻¹ : ℝ) : ℂ)) with hψ
  set Y : ℝ → ℝ → ℂ := fun θ φ => S θ * Complex.exp (Complex.I * m * φ) with hY
  have cR : ContDiffAt ℝ 2 (fun r => u (T r) * (((√(r ^ 2 + a ^ 2))⁻¹ : ℝ) : ℂ)) (p 1) :=
    (hu.contDiffAt.comp (p 1) (tortoise_smooth hD hT)).mul (weight_smooth_of_pos hr0)
  have cψ : ContDiffAt ℝ 2 (fun q : ℝ × ℝ => ψ q.1 q.2) (p 0, p 1) := by
    have e1 : ContDiff ℝ 2 (fun t : ℝ => Complex.exp (-(Complex.I * om * t))) :=
      (contDiff_const.mul Complex.ofRealCLM.contDiff).neg.cexp
    exact (e1.contDiffAt.comp (p 0, p 1) contDiffAt_fst).mul (cR.comp (p 0, p 1) contDiffAt_snd)
  have cY : ContDiffAt ℝ 2 (fun q : ℝ × ℝ => Y q.1 q.2) (p 2, p 3) := by
    have e1 : ContDiff ℝ 2 (fun t : ℝ => Complex.exp (Complex.I * m * t)) :=
      (contDiff_const.mul Complex.ofRealCLM.contDiff).cexp
    exact (hS.contDiffAt.comp (p 2, p 3) contDiffAt_fst).mul (e1.contDiffAt.comp (p 2, p 3) contDiffAt_snd)
  have K := kerr_wave hp cψ cY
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
      deriv (fun r => u (T r) * (((√(r ^ 2 + a ^ 2))⁻¹ : ℝ) : ℂ)) r := by
    funext r; simp only [hψ]; rw [deriv_const_mul_field]
  have r2 : deriv (deriv (ψ (p 0))) (p 1) = Complex.exp (-(Complex.I * om * p 0)) *
      deriv (deriv fun r => u (T r) * (((√(r ^ 2 + a ^ 2))⁻¹ : ℝ) : ℂ)) (p 1) := by
    rw [r1, deriv_const_mul_field]
  have R := radial_of_tortoise hD hT hu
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
  generalize deriv (deriv fun r => u (T r) * ((√(r ^ 2 + a ^ 2) : ℂ))⁻¹) (p 1) = R2 at *
  generalize deriv (fun r => u (T r) * ((√(r ^ 2 + a ^ 2) : ℂ))⁻¹) (p 1) = R1 at *
  generalize deriv (deriv u) (T (p 1)) = u2 at *
  generalize u (T (p 1)) = u0 at *
  generalize deriv (deriv S) (p 2) = S2 at *
  generalize deriv S (p 2) = S1 at *
  generalize S (p 2) = S0 at *
  generalize Complex.exp (-(Complex.I * om * p 0)) = E at *
  generalize Complex.exp (Complex.I * m * p 3) = G at *
  generalize ((√(p 1 ^ 2 + a ^ 2) : ℝ) : ℂ)⁻¹ = W at *
  linear_combination (E * S0 * G) * R + (E * u0 * W * G) * hs + (E * u0 * W * S0 * G) * sc' +
    (E * u0 * W * S0 * G) * pt' +
    (4 * M * a * p 1 / (Del M a (p 1) : ℂ) * om * m * E * u0 * W * S0 * G) * Complex.I_sq

/-- **A solution of the radial equation on the line gives a solution of the wave equation of Kerr**, for any coordinate `T` with
`dT/dr = (r² + a²)/Δ` near the point: if `u″ + Q u = 0` with `Q` continuous, `Q(T(r))` is the radial coefficient `Qr M a ω m lam r` at
the point, and `S` is `C²` and satisfies the spheroidal equation there, then `□Φ = 0` at the point. -/
theorem wave_of_tortoise {M a : ℝ} {T Q : ℝ → ℝ} {p : Coord 4} (hp : p ∈ kerrDomain M a)
    (hT : ∀ᶠ s in 𝓝 (p 1), HasDerivAt T ((s ^ 2 + a ^ 2) / Del M a s) s) (om m lam : ℝ) (hQc : Continuous Q)
    (hQ : Q (T (p 1)) = Qr M a om m lam (p 1)) {u u' : ℝ → ℂ} (hu : Solves Q u u') {S : ℝ → ℂ} (hS : ContDiff ℝ 2 S)
    (hs : deriv (deriv S) (p 2) + (Real.cos (p 2) / Real.sin (p 2) : ℝ) * deriv S (p 2) -
      (((a * om * Real.sin (p 2) - m / Real.sin (p 2)) ^ 2 : ℝ) : ℂ) * S (p 2) = -(lam * S (p 2))) :
    waveOpC (kerrBL M a) (fun q => (Complex.exp (-(Complex.I * om * q 0)) *
        (u (T (q 1)) * (((√(q 1 ^ 2 + a ^ 2))⁻¹ : ℝ) : ℂ))) * (S (q 2) * Complex.exp (Complex.I * m * q 3))) p = 0 := by
  obtain ⟨hc, hdd⟩ := Solves.contDiff hQc hu
  have hk := kerr_mode_of_tortoise hp hT om m lam hc hS hs
  have e : deriv (deriv u) (T (p 1)) +
      (((om - m * a / (p 1 ^ 2 + a ^ 2)) ^ 2 - pot M a lam (p 1) : ℝ) : ℂ) * u (T (p 1)) = 0 := by
    rw [hdd, hQ]
    unfold Qr
    ring
  rw [e, mul_zero] at hk
  exact (mul_eq_zero.1 hk).resolve_left (Complex.ofReal_ne_zero.2 hp.1)

/-! ## The tree's coordinate -/

/-- For `0 ≤ a < M` the tree's coordinate has the derivative `(r² + a²)/Δ` near every point outside the horizon. -/
theorem tort_eventually {M a : ℝ} (ha : 0 ≤ a) (h : a < M) {r : ℝ} (hr : rp M a < r) :
    ∀ᶠ s in 𝓝 r, HasDerivAt (tort M a) ((s ^ 2 + a ^ 2) / Del M a s) s := by
  filter_upwards [lt_mem_nhds hr] with s hs using tort_hasDerivAt ha h hs

/-- **`Bogoliubov.kerr_mode` is the case `T = tort M a` of `kerr_mode_of_tortoise`**: the same statement, for `0 ≤ a < M` at a point of
the exterior, proved from it and `Bogoliubov.tort_hasDerivAt`. -/
theorem kerr_mode_eq_of_tortoise {M a : ℝ} (ha : 0 ≤ a) (h : a < M) {p : Coord 4} (hp : p ∈ kerrExterior M a) (om m lam : ℝ) {u S : ℝ → ℂ}
    (hu : ContDiff ℝ 2 u) (hS : ContDiff ℝ 2 S)
    (hs : deriv (deriv S) (p 2) + (Real.cos (p 2) / Real.sin (p 2) : ℝ) * deriv S (p 2) -
      (((a * om * Real.sin (p 2) - m / Real.sin (p 2)) ^ 2 : ℝ) : ℂ) * S (p 2) = -(lam * S (p 2))) :
    (Sig a (p 1) (p 2) : ℂ) * waveOpC (kerrBL M a) (fun q => (Complex.exp (-(Complex.I * om * q 0)) *
        (u (tort M a (q 1)) * (((√(q 1 ^ 2 + a ^ 2))⁻¹ : ℝ) : ℂ))) * (S (q 2) * Complex.exp (Complex.I * m * q 3))) p =
      (((p 1 ^ 2 + a ^ 2) ^ 2 / Del M a (p 1) * (√(p 1 ^ 2 + a ^ 2))⁻¹ : ℝ) : ℂ) *
        (Complex.exp (-(Complex.I * om * p 0)) * (S (p 2) * Complex.exp (Complex.I * m * p 3))) *
        (deriv (deriv u) (tort M a (p 1)) +
          (((om - m * a / (p 1 ^ 2 + a ^ 2)) ^ 2 - pot M a lam (p 1) : ℝ) : ℂ) * u (tort M a (p 1))) :=
  kerr_mode_of_tortoise (exterior_subset ha h hp) (tort_eventually ha h hp.1) om m lam hu hS hs

/-- `hole_wave` is the case `T = tort M a`, `Q = Qx M a ω m lam` of `wave_of_tortoise`. -/
example {M a : ℝ} (ha : 0 ≤ a) (h : a < M) (om m lam : ℝ) {u u' : ℝ → ℂ} (hu : Solves (Qx M a om m lam) u u') {p : Coord 4}
    (hp : p ∈ kerrExterior M a) {S : ℝ → ℂ} (hS : ContDiff ℝ 2 S)
    (hs : deriv (deriv S) (p 2) + (Real.cos (p 2) / Real.sin (p 2) : ℝ) * deriv S (p 2) -
      (((a * om * Real.sin (p 2) - m / Real.sin (p 2)) ^ 2 : ℝ) : ℂ) * S (p 2) = -(lam * S (p 2))) :
    waveOpC (kerrBL M a) (fun q => (Complex.exp (-(Complex.I * om * q 0)) *
        (u (tort M a (q 1)) * (((√(q 1 ^ 2 + a ^ 2))⁻¹ : ℝ) : ℂ))) * (S (q 2) * Complex.exp (Complex.I * m * q 3))) p = 0 :=
  wave_of_tortoise (exterior_subset ha h hp) (tort_eventually ha h hp.1) om m lam (Qx_continuous ha h om m lam)
    (Qx_tort ha h om m lam hp.1) hu hS hs

end RH.GravityLaw.Greybody
