import Vendor.Whole.Dec24.GravityLaw.KerrGeodesic.Carter
import Vendor.Whole.Dec24.GravityLaw.KerrGeodesic.Photon

/-!
# Schwarzschild: the photon sphere, the circular orbits of matter and the radial potential

At `a = 0`. A null geodesic that stays at a radius `r₀ > 2M`, at any latitude and in any direction, has `r₀ = 3M`
(`photonSphere_of_geodesic`), and `r₀ = 3M` is the only such radius at which the radial force vanishes on every null direction tangent to
the sphere (`photonSphere_force_iff`). A circle at `r₀ > 2M` is the orbit of a massive body, with angular momentum `L`, exactly when
`r₀ > 3M` and `L² (r₀ − 3M) = M r₀²` (`circular_iff`). Along an equatorial geodesic of a massive body `ṙ² + V_L(r) = E²` with
`V_L(r) = (1 − 2M/r)(1 + L²/r²)` (`energy_equation`), and at the radius of the circular orbit
`V_L(r) − V_L(r₀) = L² (r − r₀)² (r r₀ − 4 M r − 2 M r₀)/(r³ r₀³)` (`Veff_sub`).

On the proof path: the inputs of `KerrGeodesic.Isco`.
-/

set_option autoImplicit false

noncomputable section

namespace RH.GravityLaw.KerrGeodesic

open Real Matrix Filter Topology RH.QueensKerr RH.GravityLaw.Horizon

variable {M : ℝ}

theorem Sig_zero (r θ : ℝ) : Sig 0 r θ = r ^ 2 := by simp [Sig]

theorem Del_zero (M r : ℝ) : Del M 0 r = r * (r - 2 * M) := by unfold Del; ring

theorem fW_zero (θ : ℝ) (v : Coord 4) : fW 0 θ v = v 0 := by simp [fW]

theorem fX_zero (r : ℝ) (v : Coord 4) : fX 0 r v = r ^ 2 * v 3 := by simp [fX]

/-- Outside `r = 2M` and off the axis the coordinates are regular. -/
theorem mem_domain_zero (hM : 0 < M) {p : Coord 4} (hr : 2 * M < p 1) (hs : sin (p 2) ≠ 0) : p ∈ kerrDomain M 0 := by
  have h0 : 0 < p 1 := by linarith
  refine ⟨?_, ?_, hs⟩
  · rw [Sig_zero]; positivity
  · rw [Del_zero]; exact (mul_pos h0 (by linarith)).ne'

/-- The Schwarzschild metric `−(1 − 2M/r) ṫ² + ṙ²/(1 − 2M/r) + r² (θ̇² + sin²θ φ̇²)`. -/
theorem quad_zero (hM : 0 < M) {p : Coord 4} (hr : 2 * M < p 1) (v : Coord 4) :
    quad (kerrBL M 0) p v = -(1 - 2 * M / p 1) * v 0 ^ 2 + v 1 ^ 2 / (1 - 2 * M / p 1) +
      p 1 ^ 2 * (v 2 ^ 2 + sin (p 2) ^ 2 * v 3 ^ 2) := by
  have h0 : 0 < p 1 := by linarith
  have h2 : p 1 - 2 * M ≠ 0 := by intro h; linarith
  rw [quad_BL (by rw [Sig_zero]; positivity), fB, Sig_zero, Del_zero, fW_zero, fX_zero]
  have e : 1 - 2 * M / p 1 = (p 1 - 2 * M) / p 1 := by field_simp
  rw [e]
  field_simp
  ring

/-- The radial force at `a = 0`. -/
theorem force_zero (hM : 0 < M) {p : Coord 4} (hr : 2 * M < p 1) (hs : sin (p 2) ≠ 0) (v : Coord 4) :
    coordPartial 1 (fun q => quad (kerrBL M 0) q v) p = -(2 * M / p 1 ^ 2) * v 0 ^ 2 -
      2 * M / (p 1 - 2 * M) ^ 2 * v 1 ^ 2 + 2 * p 1 * (v 2 ^ 2 + sin (p 2) ^ 2 * v 3 ^ 2) := by
  have h0 : 0 < p 1 := by linarith
  have h2 : p 1 - 2 * M ≠ 0 := by intro h; linarith
  rw [force_BL_r (mem_domain_zero hM hr hs), fBr, Sig_zero, Del_zero, fW_zero, fX_zero]
  field_simp
  ring

/-! ## The photon sphere -/

/-- On null vectors tangent to the sphere of radius `r` the radial force is `2 (r − 3M) ṫ²/r²`. -/
theorem force_null (hM : 0 < M) {p : Coord 4} (hr : 2 * M < p 1) (hs : sin (p 2) ≠ 0) {v : Coord 4} (hv : v 1 = 0)
    (hn : quad (kerrBL M 0) p v = 0) :
    coordPartial 1 (fun q => quad (kerrBL M 0) q v) p = 2 * (p 1 - 3 * M) / p 1 ^ 2 * v 0 ^ 2 := by
  have h0 : 0 < p 1 := by linarith
  rw [quad_zero hM hr, hv] at hn
  rw [force_zero hM hr hs, hv]
  have e : v 2 ^ 2 + sin (p 2) ^ 2 * v 3 ^ 2 = (1 - 2 * M / p 1) * v 0 ^ 2 / p 1 ^ 2 := by
    rw [eq_div_iff (by positivity)]; linear_combination hn
  rw [e]
  field_simp
  ring

/-- **The photon sphere from the geodesic equation**: a null geodesic that stays at the radius `r₀ > 2M` near one parameter, at any
latitude off the axis and in any direction, has `r₀ = 3M`. -/
theorem photonSphere_of_geodesic (hM : 0 < M) {γ : ℝ → Coord 4} {t r₀ : ℝ} (hr₀ : 2 * M < r₀)
    (hr : ∀ᶠ u in 𝓝 t, γ u 1 = r₀) (hs : sin (γ t 2) ≠ 0) (hT : TwiceDiffAt γ t) (hγ : IsGeodesicAt (kerrBL M 0) γ t)
    (hn : quad (kerrBL M 0) (γ t) (vel γ t) = 0) (hv : vel γ t ≠ 0) : r₀ = 3 * M := by
  have h1 : γ t 1 = r₀ := hr.self_of_nhds
  have hr1 : 2 * M < γ t 1 := by rw [h1]; exact hr₀
  have h0 : 0 < γ t 1 := by linarith
  have hp := mem_domain_zero hM hr1 hs
  have hv1 : ∀ᶠ u in 𝓝 t, vel γ u 1 = 0 := by
    filter_upwards [hr.eventually_nhds] with u hu
    have : (fun w => γ w 1) =ᶠ[𝓝 u] fun _ => r₀ := hu
    exact this.deriv_eq.trans (deriv_const u r₀)
  have hd := (isGeodesicAt_iff_momentum (regular_BL hp) hT).1 hγ 1
  have hcont : ∀ᶠ u in 𝓝 t, Sig (0 : ℝ) (γ u 1) (γ u 2) ≠ 0 := by
    filter_upwards [hr] with u hu
    rw [Sig_zero, hu]; exact pow_ne_zero 2 (by linarith : 0 < r₀).ne'
  have hm : (fun u => mom (kerrBL M 0) γ u 1) =ᶠ[𝓝 t] fun _ => 0 := by
    filter_upwards [hv1, hcont] with u hu hSu
    rw [mom, mom_BL hSu]; simp [hu]
  have h3 := (hd.congr_of_eventuallyEq hm.symm).unique (hasDerivAt_const t (0 : ℝ))
  rw [force_null hM hr1 hs hv1.self_of_nhds hn] at h3
  have hv0 : vel γ t 0 ≠ 0 := by
    intro h4
    apply hv
    rw [quad_zero hM hr1, h4, hv1.self_of_nhds] at hn
    have h5 : γ t 1 ^ 2 * (vel γ t 2 ^ 2 + sin (γ t 2) ^ 2 * vel γ t 3 ^ 2) = 0 := by linear_combination hn
    have h6 := (mul_eq_zero.1 h5).resolve_left (by positivity)
    have h7 : vel γ t 2 ^ 2 = 0 := by nlinarith [sq_nonneg (vel γ t 2), sq_nonneg (sin (γ t 2) * vel γ t 3)]
    have h8 : sin (γ t 2) ^ 2 * vel γ t 3 ^ 2 = 0 := by linarith
    have h9 : vel γ t 3 ^ 2 = 0 := (mul_eq_zero.1 h8).resolve_left (pow_ne_zero 2 hs)
    ext i; fin_cases i
    · exact h4
    · exact hv1.self_of_nhds
    · exact pow_eq_zero_iff two_ne_zero |>.1 h7
    · exact pow_eq_zero_iff two_ne_zero |>.1 h9
  have h10 : γ t 1 - 3 * M = 0 := by
    have h11 : 2 * (γ t 1 - 3 * M) / γ t 1 ^ 2 * vel γ t 0 ^ 2 = 0 := by linarith
    have h12 := (mul_eq_zero.1 h11).resolve_right (pow_ne_zero 2 hv0)
    have h13 := (div_eq_zero_iff.1 h12).resolve_right (by positivity)
    linarith
  linarith

/-- **`r = 3M` is the only radius outside `2M` where the radial force vanishes on every null direction tangent to the sphere.** -/
theorem photonSphere_force_iff (hM : 0 < M) {p : Coord 4} (hr : 2 * M < p 1) (hs : sin (p 2) ≠ 0) :
    (∀ v : Coord 4, v 1 = 0 → quad (kerrBL M 0) p v = 0 → coordPartial 1 (fun q => quad (kerrBL M 0) q v) p = 0) ↔
      p 1 = 3 * M := by
  have h0 : 0 < p 1 := by linarith
  constructor
  · intro H
    have h1 : 0 ≤ (1 - 2 * M / p 1) / p 1 ^ 2 := by
      have : 2 * M / p 1 < 1 := by rw [div_lt_one h0]; exact hr
      exact div_nonneg (by linarith) (by positivity)
    set v : Coord 4 := ![1, 0, √((1 - 2 * M / p 1) / p 1 ^ 2), 0] with hv
    have hn : quad (kerrBL M 0) p v = 0 := by
      rw [quad_zero hM hr]; simp [hv, Real.sq_sqrt h1]; field_simp; ring
    have h2 := H v rfl hn
    rw [force_null hM hr hs rfl hn] at h2
    have h3 : 2 * (p 1 - 3 * M) / p 1 ^ 2 = 0 := by simpa [hv] using h2
    have h4 := (div_eq_zero_iff.1 h3).resolve_right (by positivity)
    linarith
  · intro h v hv hn
    rw [force_null hM hr hs hv hn, h]; ring

/-! ## The circular orbits of matter -/

/-- The circle of radius `r₀` is the orbit of a body of unit mass with angular momentum `L`: for some constant velocity
`α ∂_t + β ∂_φ` it is a geodesic with `g(γ̇, γ̇) = −1`. -/
def IsCircularOrbit (M r₀ L : ℝ) : Prop :=
  ∃ α β, IsGeodesic (kerrBL M 0) (orbit 0 r₀ 0 α β) ∧ ∀ s, massSq M 0 (orbit 0 r₀ 0 α β) s = 1 ∧
    angMomZ M 0 (orbit 0 r₀ 0 α β) s = L

theorem angMomZ_orbit {r₀ α β : ℝ} (hr : r₀ ≠ 0) (s : ℝ) : angMomZ M 0 (orbit 0 r₀ 0 α β) s = r₀ ^ 2 * β := by
  rw [angMomZ_eq (by simpa [orbit, Sig_equator] using hr), vel_orbit, Sig_zero, fX_zero, fW_zero]
  simp [orbit, tphi]
  field_simp

/-- **The circular orbits of matter**: outside `r = 2M` they are at the radii `r₀ > 3M`, with `L² (r₀ − 3M) = M r₀²`. -/
theorem circular_iff (hM : 0 < M) {r₀ L : ℝ} (hr : 2 * M < r₀) :
    IsCircularOrbit M r₀ L ↔ 3 * M < r₀ ∧ L ^ 2 * (r₀ - 3 * M) = M * r₀ ^ 2 := by
  have h0 : 0 < r₀ := by linarith
  have hD : Del M 0 r₀ ≠ 0 := by rw [Del_zero]; exact (mul_pos h0 (by linarith)).ne'
  have key : IsCircularOrbit M r₀ L ↔ ∃ α β, r₀ ^ 3 * β ^ 2 = M * α ^ 2 ∧
      r₀ ^ 2 * β ^ 2 - α ^ 2 + 2 * M / r₀ * α ^ 2 = -1 ∧ r₀ ^ 2 * β = L := by
    refine exists_congr fun α => exists_congr fun β => ?_
    obtain ⟨e1, e2⟩ := ring_eq (M := M) (a := 0) h0.ne' α β
    rw [orbit_BL_iff h0.ne' hD, e1]
    simp only [massSq, quad_orbit_BL h0.ne', e2, angMomZ_orbit h0.ne', forall_const]
    have h3 : 2 / r₀ ^ 2 ≠ 0 := by positivity
    rw [mul_eq_zero, or_iff_right h3, sub_eq_zero]
    simp only [zero_mul, sub_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero]
    exact and_congr_right fun _ => and_congr_left fun _ => by constructor <;> intro h <;> linarith
  rw [key]
  constructor
  · rintro ⟨α, β, h1, h2, h3⟩
    have h4 : α ^ 2 * (r₀ - 3 * M) = r₀ := by
      field_simp at h2
      linear_combination -h2 + h1
    have h5 : 0 < α ^ 2 := by
      refine lt_of_le_of_ne (sq_nonneg _) fun h => ?_
      rw [← h] at h4; linarith
    refine ⟨?_, ?_⟩
    · by_contra hn
      push Not at hn
      nlinarith
    · rw [← h3]; linear_combination r₀ * (r₀ - 3 * M) * h1 + M * r₀ * h4
  · rintro ⟨h1, h2⟩
    have h3 : 0 < r₀ - 3 * M := by linarith
    have h3' := h3.ne'
    have h4 : √(r₀ / (r₀ - 3 * M)) ^ 2 = r₀ / (r₀ - 3 * M) := Real.sq_sqrt (by positivity)
    have h5 : L ^ 2 = M * r₀ ^ 2 / (r₀ - 3 * M) := by rw [eq_div_iff h3.ne']; exact h2
    refine ⟨√(r₀ / (r₀ - 3 * M)), L / r₀ ^ 2, ?_, ?_, by field_simp⟩
    · rw [h4, div_pow, h5]; field_simp
    · rw [h4, div_pow, h5]
      generalize hd : r₀ - 3 * M = d at *
      field_simp
      linarith

/-- Circular orbits of matter exist at every radius above `3M`. -/
theorem exists_circular (hM : 0 < M) {r₀ : ℝ} (hr : 3 * M < r₀) : ∃ L, IsCircularOrbit M r₀ L := by
  have h3 : 0 < r₀ - 3 * M := by linarith
  have h3' := h3.ne'
  refine ⟨√(M * r₀ ^ 2 / (r₀ - 3 * M)), (circular_iff hM (by linarith)).2 ⟨hr, ?_⟩⟩
  rw [Real.sq_sqrt (by positivity), div_mul_cancel₀ _ h3']

/-! ## The radial potential -/

/-- The radial potential of a body of unit mass and angular momentum `L`. -/
def Veff (M L r : ℝ) : ℝ := (1 - 2 * M / r) * (1 + L ^ 2 / r ^ 2)

/-- An equatorial geodesic of a body of unit mass outside `r = 2M`, over the open interval `S`. -/
structure EqMotion (M : ℝ) (γ : ℝ → Coord 4) (S : Set ℝ) : Prop where
  isOpen : IsOpen S
  conn : IsPreconnected S
  twice : ∀ t ∈ S, TwiceDiffAt γ t
  geod : IsGeodesicOn (kerrBL M 0) γ S
  equator : ∀ t ∈ S, γ t 2 = π / 2
  outside : ∀ t ∈ S, 2 * M < γ t 1
  unit : ∀ t ∈ S, massSq M 0 γ t = 1

namespace EqMotion

variable {γ : ℝ → Coord 4} {S : Set ℝ}

theorem mem_domain (hM : 0 < M) (h : EqMotion M γ S) {t : ℝ} (ht : t ∈ S) : γ t ∈ kerrDomain M 0 :=
  mem_domain_zero hM (h.outside t ht) (by rw [h.equator t ht]; simp)

/-- **The radial equation of an equatorial body**: `ṙ² + V_L(r) = E²`. -/
theorem energy_equation (hM : 0 < M) (h : EqMotion M γ S) {t : ℝ} (ht : t ∈ S) :
    vel γ t 1 ^ 2 + Veff M (angMomZ M 0 γ t) (γ t 1) = energy M 0 γ t ^ 2 := by
  have hp := h.mem_domain hM ht
  have hr := h.outside t ht
  have h0 : 0 < γ t 1 := by linarith
  have e1 := radial_equation hp
  have hv : vel γ t 2 = 0 := by
    have : (fun u => γ u 2) =ᶠ[𝓝 t] fun _ => π / 2 := eventually_of_mem (h.isOpen.mem_nhds ht) h.equator
    exact this.deriv_eq.trans (deriv_const t _)
  rw [carter, mom_two hp.1, hv, h.unit t ht, h.equator t ht, Sig_zero, Del_zero] at e1
  simp only [sin_pi_div_two, cos_pi_div_two] at e1
  unfold Veff
  apply mul_left_cancel₀ (show γ t 1 ^ 4 ≠ 0 by positivity)
  have e2 : γ t 1 ^ 4 * ((1 - 2 * M / γ t 1) * (1 + angMomZ M 0 γ t ^ 2 / γ t 1 ^ 2)) =
      γ t 1 * (γ t 1 - 2 * M) * (angMomZ M 0 γ t ^ 2 + γ t 1 ^ 2) := by field_simp; ring
  rw [mul_add, e2]
  linear_combination e1

end EqMotion

/-- **The potential near the radius of a circular orbit.** -/
theorem Veff_sub {L r₀ r : ℝ} (h0 : r₀ ≠ 0) (hr : r ≠ 0) (hL : L ^ 2 * (r₀ - 3 * M) = M * r₀ ^ 2) :
    Veff M L r - Veff M L r₀ = L ^ 2 * (r - r₀) ^ 2 * (r * r₀ - 4 * M * r - 2 * M * r₀) / (r ^ 3 * r₀ ^ 3) := by
  unfold Veff
  field_simp
  linear_combination -(2 * r ^ 2 * (r - r₀)) * hL

end RH.GravityLaw.KerrGeodesic
