import Vendor.Whole.Dec24.GravityLaw.KerrGeodesic.Kerr
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# The principal null rays of Kerr and the tortoise coordinate

The directions `((r² + a²)/Δ, ±1, 0, a/Δ)` are null (`kerr_principal_null`), and the curves along them, `r = ± s` at constant `θ`, are
geodesics of the Boyer–Lindquist metric at every parameter where the metric is defined (`principal_isGeodesicOn`). With the tortoise
coordinate `r*` of `RH.KerrComplexTime` they are `t = t₀ ± r*(r)`, `φ = φ₀ ± r♯(r)` (`principalRay_isGeodesicOn`), and `t ∓ r*(r)` is
constant along every curve in a principal direction (`tortoise_is_time`). In ingoing coordinates the ingoing ray is a geodesic on all of
`ℝ`, through both horizons (`ingoingRay_isGeodesic`); with `a² > M²`, where there is no horizon, the Boyer–Lindquist rays are geodesics
on all of `ℝ` too (`principal_complete`).

On the proof path: makes `r*`, the coordinate of the temperatures of the record, the time of light in the metric.
-/

set_option autoImplicit false

noncomputable section

namespace RH.GravityLaw.KerrGeodesic

open Real Matrix Filter Topology RH.QueensKerr RH.GravityLaw.Horizon

variable {M a : ℝ}

/-- The principal null direction, outgoing for `ε = 1` and ingoing for `ε = −1`. -/
def principal (M a r ε : ℝ) : Coord 4 := ![(r ^ 2 + a ^ 2) / Del M a r, ε, 0, a / Del M a r]

theorem fW_principal {r : ℝ} (hD : Del M a r ≠ 0) (θ ε : ℝ) : fW a θ (principal M a r ε) = Sig a r θ / Del M a r := by
  rw [Sig_sin]; simp only [fW, principal]; simp; field_simp

theorem fX_principal (M a r ε : ℝ) : fX a r (principal M a r ε) = 0 := by
  simp only [fX, principal]; simp; ring

/-- **The principal directions are null.** -/
theorem kerr_principal_null {r θ ε : ℝ} (hε : ε ^ 2 = 1) (hS : Sig a r θ ≠ 0) (hD : Del M a r ≠ 0) :
    kerr M a r θ ((r ^ 2 + a ^ 2) / Del M a r) ε 0 (a / Del M a r) = 0 := by
  have h := quad_kerrBL M a ![0, r, θ, 0] (principal M a r ε)
  rw [quad_BL (by simpa using hS)] at h
  simp only [principal] at h
  simp at h
  rw [← h]
  have e1 := fW_principal (M := M) (a := a) hD θ ε
  have e2 := fX_principal M a r ε
  simp only [principal] at e1 e2
  rw [fB, e1, e2, hε]
  field_simp
  ring

/-- `kerr_principal_null` with `Δ` written out and the signs `1`, `−1`. -/
theorem kerr_principal_null' {r θ : ℝ} (hS : r ^ 2 + a ^ 2 * cos θ ^ 2 ≠ 0) (hD : r ^ 2 - 2 * M * r + a ^ 2 ≠ 0) :
    kerr M a r θ ((r ^ 2 + a ^ 2) / (r ^ 2 - 2 * M * r + a ^ 2)) 1 0 (a / (r ^ 2 - 2 * M * r + a ^ 2)) = 0 ∧
      kerr M a r θ ((r ^ 2 + a ^ 2) / (r ^ 2 - 2 * M * r + a ^ 2)) (-1) 0 (a / (r ^ 2 - 2 * M * r + a ^ 2)) = 0 :=
  ⟨kerr_principal_null (by norm_num) hS hD, kerr_principal_null (by norm_num) hS hD⟩

/-- A curve along a principal direction: `r = ε s`, `θ` constant, and `t`, `φ` with the principal slopes. -/
structure IsPrincipalAt (M a ε θ₀ : ℝ) (γ : ℝ → Coord 4) (s : ℝ) : Prop where
  time : HasDerivAt (fun u => γ u 0) ((γ s 1 ^ 2 + a ^ 2) / Del M a (γ s 1)) s
  angle : HasDerivAt (fun u => γ u 3) (a / Del M a (γ s 1)) s

/-- **The curves along the principal directions are geodesics, and null**, at every parameter `s` near which the curve stays in the
domain of the coordinates and in the principal direction. -/
theorem principal_isGeodesicAt {ε θ₀ : ℝ} (hε : ε ^ 2 = 1) {γ : ℝ → Coord 4} {s : ℝ} (h1 : ∀ u, γ u 1 = ε * u)
    (h2 : ∀ u, γ u 2 = θ₀) (h : ∀ᶠ u in 𝓝 s, IsPrincipalAt M a ε θ₀ γ u) (hd : γ s ∈ kerrDomain M a) :
    IsGeodesicAt (kerrBL M a) γ s ∧ quad (kerrBL M a) (γ s) (vel γ s) = 0 := by
  obtain ⟨hS, hD, hs⟩ := hd
  have dr : ∀ u, HasDerivAt (fun u => γ u 1) ε u := fun u => by
    simp only [h1]; exact ((hasDerivAt_id u).const_mul ε).congr_deriv (by simp)
  have dθ : ∀ u, HasDerivAt (fun u => γ u 2) 0 u := fun u => by simp only [h2]; exact hasDerivAt_const _ _
  have hv : ∀ᶠ u in 𝓝 s, vel γ u = principal M a (ε * u) ε := by
    filter_upwards [h] with u hu
    funext i
    fin_cases i
    · exact hu.time.deriv.trans (by rw [h1]; rfl)
    · exact (dr u).deriv
    · exact (dθ u).deriv
    · exact hu.angle.deriv.trans (by rw [h1]; rfl)
  have hv0 := hv.self_of_nhds
  rw [h1] at hD
  rw [h1, h2] at hS
  rw [h2] at hs
  have dεs : HasDerivAt (fun u : ℝ => ε * u) ε s := ((hasDerivAt_id s).const_mul ε).congr_deriv (by simp)
  have dD : HasDerivAt (fun u => Del M a (ε * u)) ((2 * (ε * s) - 2 * M) * ε) s := (hasDerivAt_Del M a (ε * s)).comp s dεs
  have dS : HasDerivAt (fun u => Sig a (ε * u) θ₀) (2 * (ε * s) * ε) s := (hasDerivAt_Sig_r a (ε * s) θ₀).comp s dεs
  have hDe : ∀ᶠ u in 𝓝 s, Del M a (ε * u) ≠ 0 := dD.continuousAt.eventually_ne hD
  have hSe : ∀ᶠ u in 𝓝 s, Sig a (ε * u) θ₀ ≠ 0 := dS.continuousAt.eventually_ne hS
  have hdom : γ s ∈ kerrDomain M a := ⟨by rw [h1, h2]; exact hS, by rw [h1]; exact hD, by rw [h2]; exact hs⟩
  have hT : TwiceDiffAt γ s := by
    have h0 := h.self_of_nhds
    refine ⟨fun i => ?_, fun i => ?_⟩
    · fin_cases i
      · exact h0.time.differentiableAt
      · exact (dr s).differentiableAt
      · exact (dθ s).differentiableAt
      · exact h0.angle.differentiableAt
    · have e : (fun u => vel γ u i) =ᶠ[𝓝 s] fun u => principal M a (ε * u) ε i := hv.mono fun u hu => congrFun hu i
      refine DifferentiableAt.congr_of_eventuallyEq ?_ e
      fin_cases i
      · exact (((dεs.pow 2).add_const (a ^ 2)).div dD hD).differentiableAt
      · exact differentiableAt_const _
      · exact differentiableAt_const _
      · exact ((hasDerivAt_const s a).div dD hD).differentiableAt
  refine ⟨?_, ?_⟩
  · rw [isGeodesicAt_iff_momentum (regular_BL hdom) hT]
    have hm : ∀ᶠ u in 𝓝 s, mom (kerrBL M a) γ u =
        ![-1, Sig a (ε * u) θ₀ / Del M a (ε * u) * ε, 0, a * sin θ₀ ^ 2] := by
      filter_upwards [hv, hDe, hSe] with u hu hDu hSu
      rw [mom, hu, mom_BL (by rw [h1, h2]; exact hSu), h1, h2, fW_principal hDu, fX_principal]
      ext i
      fin_cases i <;> simp [principal] <;> field_simp
    have hme : ∀ l, (fun u => mom (kerrBL M a) γ u l) =ᶠ[𝓝 s]
        fun u => (![-1, Sig a (ε * u) θ₀ / Del M a (ε * u) * ε, 0, a * sin θ₀ ^ 2] : Coord 4) l :=
      fun l => hm.mono fun u hu => congrFun hu l
    have eW := fW_principal (M := M) (a := a) hD θ₀ ε
    have eX := fX_principal M a (ε * s) ε
    intro l
    refine HasDerivAt.congr_of_eventuallyEq ?_ (hme l)
    fin_cases l
    · exact (hasDerivAt_const s (-1 : ℝ)).congr_deriv (by simp only [Fin.zero_eta]; rw [force_BL_t, mul_zero])
    · refine ((dS.div dD hD).mul_const ε).congr_deriv ?_
      simp only [Fin.mk_one]
      rw [force_BL_r hdom, hv0, h1, h2, fBr, eW, eX]
      simp only [principal]
      simp
      generalize Sig a (ε * s) θ₀ = S at *
      generalize Del M a (ε * s) = Δ at *
      field_simp
      linear_combination (ε * s * Δ - ε * s * S + S * M) * hε
    · refine (hasDerivAt_const s (0 : ℝ)).congr_deriv ?_
      simp only [Fin.reduceFinMk]
      rw [force_BL_θ hdom, hv0, h1, h2, fBθ, eW, eX]
      simp only [principal]
      simp
      generalize Sig a (ε * s) θ₀ = S at *
      generalize Del M a (ε * s) = Δ at *
      field_simp
      linear_combination -(2 * a ^ 2 * sin θ₀ * cos θ₀) * hε
    · exact (hasDerivAt_const s (a * sin θ₀ ^ 2)).congr_deriv (by simp only [Fin.reduceFinMk]; rw [force_BL_φ, mul_zero])
  · rw [quad_kerrBL, hv0, h1, h2]
    exact kerr_principal_null hε hS hD

/-! ## The rays in the tortoise coordinate -/

/-- The principal ray through `(t₀, θ₀, φ₀)`: `r = ε s`, `t = t₀ + ε r*(r)`, `φ = φ₀ + ε r♯(r)`. -/
def principalRay (M a ε t₀ θ₀ φ₀ : ℝ) (s : ℝ) : Coord 4 :=
  ![t₀ + ε * rstar M a (ε * s), ε * s, θ₀, φ₀ + ε * rsharp M a (ε * s)]

theorem isPrincipalAt_ray (ha : 0 ≤ a) (h : a < M) {ε : ℝ} (hε : ε ^ 2 = 1) (t₀ θ₀ φ₀ : ℝ) {s : ℝ}
    (hD : Del M a (ε * s) ≠ 0) : IsPrincipalAt M a ε θ₀ (principalRay M a ε t₀ θ₀ φ₀) s := by
  rw [Del_eq ha h.le] at hD
  have h1 : ε * s ≠ RH.KerrComplexTime.rp M a := sub_ne_zero.1 (mul_ne_zero_iff.1 hD).2
  have h2 : ε * s ≠ RH.KerrComplexTime.rm M a := sub_ne_zero.1 (mul_ne_zero_iff.1 hD).1
  have dεs : HasDerivAt (fun u : ℝ => ε * u) ε s := ((hasDerivAt_id s).const_mul ε).congr_deriv (by simp)
  constructor
  · refine (((hasDerivAt_rstar ha h h1 h2).comp s dεs).const_mul ε |>.const_add t₀).congr_deriv ?_
    simp only [principalRay]; simp; linear_combination ((ε * s) ^ 2 + a ^ 2) / Del M a (ε * s) * hε
  · refine (((hasDerivAt_rsharp ha h h1 h2).comp s dεs).const_mul ε |>.const_add φ₀).congr_deriv ?_
    simp only [principalRay]; simp; linear_combination a / Del M a (ε * s) * hε

/-- **The principal rays are null geodesics, with the tortoise coordinate as their time**: `t = t₀ ± r*(r)`, at every parameter at which
the Boyer–Lindquist metric is defined. -/
theorem principalRay_isGeodesicOn (ha : 0 ≤ a) (h : a < M) {ε : ℝ} (hε : ε ^ 2 = 1) (t₀ θ₀ φ₀ : ℝ) :
    IsGeodesicOn (kerrBL M a) (principalRay M a ε t₀ θ₀ φ₀) {s | principalRay M a ε t₀ θ₀ φ₀ s ∈ kerrDomain M a} ∧
      ∀ s, principalRay M a ε t₀ θ₀ φ₀ s ∈ kerrDomain M a →
        quad (kerrBL M a) (principalRay M a ε t₀ θ₀ φ₀ s) (vel (principalRay M a ε t₀ θ₀ φ₀) s) = 0 := by
  have key : ∀ s, principalRay M a ε t₀ θ₀ φ₀ s ∈ kerrDomain M a →
      IsGeodesicAt (kerrBL M a) (principalRay M a ε t₀ θ₀ φ₀) s ∧
        quad (kerrBL M a) (principalRay M a ε t₀ θ₀ φ₀ s) (vel (principalRay M a ε t₀ θ₀ φ₀) s) = 0 := by
    intro s hs
    refine principal_isGeodesicAt (θ₀ := θ₀) hε (fun u => rfl) (fun u => rfl) ?_ hs
    have hD : Del M a (ε * s) ≠ 0 := hs.2.1
    have hc : ContinuousAt (fun u => Del M a (ε * u)) s := by unfold Del; fun_prop
    filter_upwards [hc.eventually_ne hD] with u hu using isPrincipalAt_ray ha h hε t₀ θ₀ φ₀ hu
  exact ⟨fun s hs => (key s hs).1, fun s hs => (key s hs).2⟩

/-- The set of parameters in the last theorem contains the whole exterior: every `s` with `ε s > r₊`, off the axis. -/
theorem principalRay_mem_domain (ha : 0 ≤ a) (h : a < M) {ε t₀ θ₀ φ₀ s : ℝ} (hs : RH.KerrComplexTime.rp M a < ε * s)
    (hθ : sin θ₀ ≠ 0) : principalRay M a ε t₀ θ₀ φ₀ s ∈ kerrDomain M a :=
  exterior_subset ha h ⟨hs, hθ⟩

/-- **The tortoise coordinate is the time of light**: along any curve in the exterior whose velocity is at each parameter a multiple of the
principal direction, `t − ε r*(r)` is constant. -/
theorem tortoise_is_time (ha : 0 ≤ a) (h : a < M) {ε : ℝ} (hε : ε ^ 2 = 1) {γ : ℝ → Coord 4} {c : ℝ → ℝ} {S : Set ℝ}
    (hS : IsOpen S) (hc : IsPreconnected S) (hr : ∀ s ∈ S, RH.KerrComplexTime.rp M a < γ s 1)
    (hγ : ∀ s ∈ S, ∀ i, HasDerivAt (fun u => γ u i) (c s * principal M a (γ s 1) ε i) s) {s s' : ℝ} (hs : s ∈ S) (hs' : s' ∈ S) :
    γ s 0 - ε * rstar M a (γ s 1) = γ s' 0 - ε * rstar M a (γ s' 1) := by
  refine const_of_hasDerivAt (f := fun u => γ u 0 - ε * rstar M a (γ u 1)) hS hc (fun u hu => ?_) hs hs'
  have h1 := hr u hu
  have h2 := rm_lt_rp ha h
  have d := (hγ u hu 0).sub (((hasDerivAt_rstar ha h h1.ne' (h2.trans h1).ne').comp u (hγ u hu 1)).const_mul ε)
  refine d.congr_deriv ?_
  simp only [principal]; simp
  linear_combination -(c u * ((γ u 1 ^ 2 + a ^ 2) / Del M a (γ u 1))) * hε

/-! ## Rays defined for all parameters -/

/-- **The ingoing principal ray is a null geodesic on all of `ℝ` in ingoing coordinates**, through both horizons: `v`, `θ`, `φ̃` constant
and `r = −s`, for every latitude off the axis and the equator, and every spin `a ≠ 0`. -/
theorem ingoingRay_isGeodesic (M : ℝ) (ha : a ≠ 0) (v₀ φ₀ : ℝ) {θ₀ : ℝ} (hs : sin θ₀ ≠ 0) (hc : cos θ₀ ≠ 0) :
    IsGeodesic (kerrIn M a) (fun s => ![v₀, -s, θ₀, φ₀]) ∧
      ∀ s, quad (kerrIn M a) ![v₀, -s, θ₀, φ₀] (vel (fun s => ![v₀, -s, θ₀, φ₀]) s) = 0 := by
  set γ : ℝ → Coord 4 := fun s => ![v₀, -s, θ₀, φ₀] with hγ
  have hd : ∀ s i, HasDerivAt (fun u => γ u i) ((![0, -1, 0, 0] : Coord 4) i) s := by
    intro s i
    fin_cases i
    · exact hasDerivAt_const s v₀
    · exact hasDerivAt_neg s
    · exact hasDerivAt_const s θ₀
    · exact hasDerivAt_const s φ₀
  have hv : ∀ s, vel γ s = ![0, -1, 0, 0] := fun s => funext fun i => (hd s i).deriv
  have hS : ∀ s, Sig a (γ s 1) (γ s 2) ≠ 0 := by
    intro s
    have : 0 < a ^ 2 * cos θ₀ ^ 2 := by positivity
    have h2 : Sig a (γ s 1) (γ s 2) = s ^ 2 + a ^ 2 * cos θ₀ ^ 2 := by simp [hγ, Sig]
    rw [h2]; positivity
  have hT : ∀ s, TwiceDiffAt γ s := fun s =>
    ⟨fun i => (hd s i).differentiableAt, fun i => by simp only [hv]; exact differentiableAt_const _⟩
  have hm : ∀ s, mom (kerrIn M a) γ s = ![-1, 0, 0, a * sin θ₀ ^ 2] := by
    intro s; rw [mom, hv]; ext i; fin_cases i <;> simp [kerrIn, mulVec, dotProduct, Fin.sum_univ_four, hγ]
  refine ⟨(isGeodesic_iff _ _).2 fun s _ => ?_, fun s => ?_⟩
  · rw [isGeodesicAt_iff_momentum (regular_In (hS s) hs) (hT s)]
    intro l
    simp only [hm]
    refine (hasDerivAt_const s _).congr_deriv ?_
    rw [hv]
    fin_cases l
    · simp only [Fin.zero_eta]; rw [force_In_t, mul_zero]
    · simp only [Fin.mk_one]; rw [force_In_r (hS s) hs]; simp [fBr, fW, fX]
    · simp only [Fin.reduceFinMk]; rw [force_In_θ (hS s) hs]; simp [fBθ, fW, fX]
    · simp only [Fin.reduceFinMk]; rw [force_In_φ, mul_zero]
  · have := quad_In (M := M) (hS s) (vel γ s)
    refine this.trans ?_
    rw [hv]; simp [fB, fW, fX]

/-- The ingoing ray is the ray `t = t₀ − r*(r)`, `φ = φ₀ − r♯(r)` of `principalRay` in ingoing coordinates: there `v = t + r*` and
`φ̃ = φ + r♯` are constant along it. -/
theorem toIngoing_principalRay (M a t₀ θ₀ φ₀ s : ℝ) :
    toIngoing M a (principalRay M a (-1) t₀ θ₀ φ₀ s) = ![t₀, -s, θ₀, φ₀] := by
  ext i; fin_cases i <;> simp [toIngoing, principalRay]

/-- **With `a² > M²`, where `Δ` has no zero, the principal curves are null geodesics on all of `ℝ`** in Boyer–Lindquist coordinates, and
they exist. -/
theorem principal_complete (h : M ^ 2 < a ^ 2) {ε θ₀ : ℝ} (hε : ε ^ 2 = 1) (hs : sin θ₀ ≠ 0) (hc : cos θ₀ ≠ 0) :
    ∃ γ : ℝ → Coord 4, IsGeodesic (kerrBL M a) γ ∧ ∀ s, γ s 1 = ε * s ∧ γ s 2 = θ₀ ∧
      vel γ s = principal M a (ε * s) ε ∧ quad (kerrBL M a) (γ s) (vel γ s) = 0 := by
  have hD : ∀ r, Del M a r ≠ 0 := fun r => by
    have : 0 < Del M a r := by unfold Del; nlinarith [sq_nonneg (r - M)]
    exact this.ne'
  have ha : a ≠ 0 := by rintro rfl; nlinarith [sq_nonneg M]
  have cD : Continuous fun u => Del M a (ε * u) := by unfold Del; fun_prop
  have c0 : Continuous fun u => ((ε * u) ^ 2 + a ^ 2) / Del M a (ε * u) := Continuous.div (by fun_prop) cD fun u => hD _
  have c3 : Continuous fun u => a / Del M a (ε * u) := continuous_const.div cD fun u => hD _
  set γ : ℝ → Coord 4 := fun s => ![∫ u in (0 : ℝ)..s, ((ε * u) ^ 2 + a ^ 2) / Del M a (ε * u), ε * s, θ₀,
    ∫ u in (0 : ℝ)..s, a / Del M a (ε * u)] with hγ
  have hP : ∀ s, IsPrincipalAt M a ε θ₀ γ s := fun s =>
    ⟨c0.integral_hasStrictDerivAt 0 s |>.hasDerivAt, c3.integral_hasStrictDerivAt 0 s |>.hasDerivAt⟩
  have hdom : ∀ s, γ s ∈ kerrDomain M a := by
    intro s
    have h2 : Sig a (γ s 1) (γ s 2) = (ε * s) ^ 2 + a ^ 2 * cos θ₀ ^ 2 := by simp [hγ, Sig]
    refine ⟨?_, hD _, hs⟩
    rw [h2]; positivity
  have key := fun s => principal_isGeodesicAt hε (γ := γ) (fun u => rfl) (fun u => rfl)
    (Filter.Eventually.of_forall hP) (hdom s)
  refine ⟨γ, (isGeodesic_iff _ _).2 fun s _ => (key s).1, fun s => ⟨rfl, rfl, ?_, (key s).2⟩⟩
  funext i
  fin_cases i
  · exact (hP s).time.deriv
  · exact (((hasDerivAt_id s).const_mul ε).congr_deriv (by simp) : HasDerivAt (fun u : ℝ => ε * u) ε s).deriv
  · exact (hasDerivAt_const s θ₀).deriv
  · exact (hP s).angle.deriv

end RH.GravityLaw.KerrGeodesic
