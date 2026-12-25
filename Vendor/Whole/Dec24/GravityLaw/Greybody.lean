import Vendor.Whole.Dec24.GravityLaw.Greybody.Line
import Vendor.Whole.Dec24.GravityLaw.Greybody.Potential
import Vendor.Whole.Dec24.GravityLaw.Bogoliubov
import Vendor.Whole.Dec24.GravityLaw.KerrWave.Join
import Vendor.Whole.Dec24.GravityLaw.KerrTorus
import Vendor.Whole.Nov08.Superradiance

/-!
# The reflection and transmission coefficients of the Kerr hole

For `0 ≤ a < M`, a real frequency `ω`, a real azimuthal number `m` and a real separation constant `lam`, the radial equation of
`Bogoliubov.kerr_mode` is `u″ + Q u = 0` on the line of the tortoise coordinate, `Q = Qx M a ω m lam`, with `Q → ω²` at infinity and
`Q → (ω − mΩ₊)²` at the horizon (`Greybody.Potential`). A scattering solution (`IsHoleScattering`) is `T e^{−i(ω − mΩ₊)r*}` at the
horizon, purely ingoing, and `e^{−iωr*} + R e^{iωr*}` at infinity: `R` is the reflection coefficient and `T` the transmission
coefficient of the hole for that mode.

* `kerr_coefficient`: the radial equation satisfies the hypotheses of `Greybody.Line`.
* `hole_wave`, `hole_wave_exterior`: a solution of the radial equation on the line gives `□Φ = 0` for `kerrBL M a` at every point of the
  exterior where the angular function solves the spheroidal equation (through `Bogoliubov.kerr_mode`; the angular function is a
  hypothesis there and here).
* **`hole_flux`**: `ω (1 − |R|²) = (ω − mΩ₊) |T|²`, for every scattering solution, every `ω`, `m`, `lam`.
* For a scattering solution with `ω ≠ 0` and `ω ≠ mΩ₊`: `hole_T_ne_zero`, `T ≠ 0`. For one with `ω > 0` and `ω ≠ mΩ₊`:
  **`hole_norm_R`**, `|R| < 1 ⟺ mΩ₊ < ω` and `|R| > 1 ⟺ ω < mΩ₊`; for integer `m`, **`superradiant_iff`**, `|R| > 1` exactly when
  the mode is on the tree's band `RH.KerrSuperradiance.Superradiant Ω₊ ω m`, that is exactly when the horizon flux `ω(ω − mΩ₊)` of
  `flux_neg_iff` is negative (`gain_iff_flux_neg`). **`hole_mirror`**: a scattering solution at `ω = mΩ₊`, `ω ≠ 0`, has `|R| = 1`.
* **`hole_ingoing`**: for `ω ≠ 0`, `ω ≠ mΩ₊` the solution that is `e^{−i(ω − mΩ₊)r*}` at the horizon exists, with amplitudes `A`
  (incoming) and `B` (outgoing) at infinity and `ω (|A|² − |B|²) = ω − mΩ₊`. **`hole_gain`**: on the band `0 < ω < mΩ₊` it has
  `|A| < |B|`: more leaves than arrives. No hypothesis beyond `0 ≤ a < M`.
* **`exists_hole_scattering`**: for `ω (ω − mΩ₊) > 0` the scattering solution exists; `hole_coeff_unique`: its coefficients are
  unique. `holeR`, `holeT`: the coefficients; `greybody = 1 − |holeR|²`; `greybody_eq`, `greybody_mem`: it is
  `((ω − mΩ₊)/ω) |holeT|²`, in `(0, 1]` for `ω > mΩ₊`, `ω > 0`.
* On the band `ω (ω − mΩ₊) < 0` the normalised solution (`A ≠ 0`) and the uniqueness of `R`, `T` are proved from `NoMode`
  (`exists_hole_scattering_of_noMode`): a solution that is ingoing at the horizon and outgoing at infinity has zero amplitude. That
  hypothesis is not proved in this file on the band; it is proved in `Greybody/ModeStability.lean` (`hole_noMode_all`), which then
  states the results below with no hypothesis (`hole_coeff_all`, `holeR_gt_one`).
* `IsHoleUp`, **`hole_up`**: the solution that leaves the horizon as `e^{i(ω − mΩ₊)r*}` (the wave of `Bogoliubov.horizon_outgoing`)
  exists whenever a scattering solution with `ω ≠ 0`, `ω ≠ mΩ₊` does, and the ratio of its flux at infinity to its flux at the horizon
  is the same `1 − |R|²` (a signed ratio: negative on the band): `(ω/(ω − mΩ₊)) |T′|² = 1 − |R|²`.
* `emission M a ω m Γ = Γ/(e^{(ω − mΩ₊)/T} − 1)`, `T = κ₊/2π`: a factor `Γ` times the limit of `Bogoliubov.hawking_kerr`
  (`hawking_at_infinity`, for any real `Γ`, above the threshold; `hawking_greybody`, with `Γ = greybody`, for `ω > 0` above the
  threshold). **`emission_pos`**: with `Γ = 1 − |R|²` of a scattering solution with `ω > 0`, `ω ≠ mΩ₊`, it is positive on both sides
  of the threshold: on the band both factors are negative.
* `omp_rung`, `rung_gain_iff`: on the rung `M = D/4`, `a = √(D − 1)/2` a scattering solution with `ω > 0`, `ω ≠ m · omg D` has
  `|R| > 1` exactly for `ω < m · 2/(D√(D − 1))`.
* `omp_extremal`, `extremal_threshold`: at `a = M`, `Ω₊ = 1/(2M)` and `ω = mΩ₊ ⟺ m = 2Mω`. With `L/E = m/ω` this is the relation
  `L = 2GME/c³` of the spinning mirror in `docs/DERIVATION_CHAIN_CLEAN.md` §2.3.8. `weight_threshold`: the frequency `−is/2M` and
  azimuthal number `−2πi(T_L + T_R)s` of the hidden-symmetry weights (`KerrWave.weight_eq_mode`; complex unless `s` is imaginary)
  satisfy `mΩ₊ = ω` for every `s`.

What is not here: the values of `R` and `T`; `NoMode` on the band (it is in `Greybody/ModeStability.lean`); the angular functions; a
scattering solution at `ω = mΩ₊` or at `ω = 0`; anything about solutions for the extremal hole `a = M` (only its threshold is computed
here; the solutions are in `Greybody/Extremal.lean`); that the Wronskian is the flux of the
field on `kerrBL`; that the particles of `hawking_kerr` reach infinity with probability `greybody`; a map from the modes of the Weil form
to `(ω, m)`.

On the proof path: of the first "Next step" of `notes/Bogoliubov.md` it supplies the radial solutions with the ingoing and the outgoing
horizon behaviour and their coefficients (the normalised solution for `ω(ω − mΩ₊) > 0`, and under `NoMode` on the band), and the flux
and gain statements for `ω − mΩ₊ < 0`. Hawking's number at infinity is reached only as the product `emission`, not as a statement about
particles.
-/

set_option autoImplicit false

noncomputable section

namespace RH.GravityLaw.Greybody

open Filter Topology Set Complex
open RH.GravityLaw.Bogoliubov (tort pot kerr_mode kp_pos occupation toU packet hawking_kerr)
open RH.GravityLaw.Horizon (kerrBL Sig kerrExterior rp_pos')
open RH.KerrComplexTime (rp rm kp omp)
open RH.KerrSuperradiance (Superradiant omegaH flux_neg_iff)
open RH.HawkingRungs (omg)

local notation "∞" => ((⊤ : ℕ∞) : WithTop ℕ∞)

variable {M a om m lam : ℝ} {R T : ℂ} {u u' : ℝ → ℂ}

/-! ## The radial equation on the line -/

/-- **The radial equation of Kerr satisfies the hypotheses of the line**, with frequency `ω` at infinity and `ω − mΩ₊` at the
horizon. -/
theorem kerr_coefficient (ha : 0 ≤ a) (h : a < M) (om m lam : ℝ) :
    Coefficient (Qx M a om m lam) om (om - m * omp M a) :=
  ⟨Qx_continuous ha h om m lam, Qx_integrableOn_Iic ha h om m lam, Qx_integrableOn_Ici ha h om m lam⟩

/-- A solution of `u″ + Q u = 0` with continuous `Q` is `C²`, with `u″ = −Q u`. -/
theorem Solves.contDiff {Q : ℝ → ℝ} (hQ : Continuous Q) (hu : Solves Q u u') :
    ContDiff ℝ 2 u ∧ ∀ x, deriv (deriv u) x = -((Q x : ℂ) * u x) := by
  have du : deriv u = u' := funext fun x => (hu x).1.deriv
  have cu : Continuous u := continuous_iff_continuousAt.2 fun x => (hu x).1.continuousAt
  have du' : deriv u' = fun x => -((Q x : ℂ) * u x) := funext fun x => (hu x).2.deriv
  have c1 : ContDiff ℝ 1 u' := by
    rw [contDiff_one_iff_deriv, du']
    exact ⟨fun x => (hu x).2.differentiableAt, ((Complex.continuous_ofReal.comp hQ).mul cu).neg⟩
  refine ⟨?_, fun x => by rw [du, du']⟩
  rw [show (2 : WithTop ℕ∞) = 1 + 1 by norm_num, contDiff_succ_iff_deriv, du]
  exact ⟨fun x => (hu x).1.differentiableAt, by simp, c1⟩

/-- **A solution of the radial equation on the line gives a solution of the wave equation of Kerr**: at a point of the exterior where
`S` satisfies the spheroidal equation with the constant `lam`, `Φ = e^{−iωt} u(r*)/√(r² + a²) S(θ) e^{imφ}` has `□Φ = 0`. Nothing is
asked of `S` on the axis, and `m`, `lam` are any real numbers. -/
theorem hole_wave (ha : 0 ≤ a) (h : a < M) (om m lam : ℝ) (hu : Solves (Qx M a om m lam) u u') {p : Coord 4}
    (hp : p ∈ kerrExterior M a) {S : ℝ → ℂ} (hS : ContDiff ℝ 2 S)
    (hs : deriv (deriv S) (p 2) + (Real.cos (p 2) / Real.sin (p 2) : ℝ) * deriv S (p 2) -
      (((a * om * Real.sin (p 2) - m / Real.sin (p 2)) ^ 2 : ℝ) : ℂ) * S (p 2) = -(lam * S (p 2))) :
    waveOpC (kerrBL M a) (fun q => (Complex.exp (-(Complex.I * om * q 0)) *
        (u (tort M a (q 1)) * (((√(q 1 ^ 2 + a ^ 2))⁻¹ : ℝ) : ℂ))) * (S (q 2) * Complex.exp (Complex.I * m * q 3))) p = 0 := by
  obtain ⟨hc, hdd⟩ := Solves.contDiff (Qx_continuous ha h om m lam) hu
  have hk := kerr_mode ha h hp om m lam hc hS hs
  have hr : rp M a < p 1 := hp.1
  have e : deriv (deriv u) (tort M a (p 1)) +
      (((om - m * a / (p 1 ^ 2 + a ^ 2)) ^ 2 - pot M a lam (p 1) : ℝ) : ℂ) * u (tort M a (p 1)) = 0 := by
    rw [hdd, Qx_tort ha h om m lam hr]
    unfold Qr
    ring
  rw [e, mul_zero] at hk
  have hSig : (Sig a (p 1) (p 2) : ℂ) ≠ 0 := by
    have h0 : 0 < p 1 := (rp_pos' ha h).trans hr
    have : 0 < Sig a (p 1) (p 2) := by unfold Sig; positivity
    exact_mod_cast this.ne'
  exact (mul_eq_zero.1 hk).resolve_left hSig

/-- The same on the whole exterior, when `S` satisfies the spheroidal equation at every polar angle off the axis. -/
theorem hole_wave_exterior (ha : 0 ≤ a) (h : a < M) (om m lam : ℝ) (hu : Solves (Qx M a om m lam) u u') {S : ℝ → ℂ}
    (hS : ContDiff ℝ 2 S)
    (hs : ∀ θ : ℝ, Real.sin θ ≠ 0 → deriv (deriv S) θ + (Real.cos θ / Real.sin θ : ℝ) * deriv S θ -
      (((a * om * Real.sin θ - m / Real.sin θ) ^ 2 : ℝ) : ℂ) * S θ = -(lam * S θ)) :
    ∀ p ∈ kerrExterior M a, waveOpC (kerrBL M a) (fun q => (Complex.exp (-(Complex.I * om * q 0)) *
        (u (tort M a (q 1)) * (((√(q 1 ^ 2 + a ^ 2))⁻¹ : ℝ) : ℂ))) * (S (q 2) * Complex.exp (Complex.I * m * q 3))) p = 0 :=
  fun p hp => hole_wave ha h om m lam hu hp hS (hs (p 2) hp.2)

/-! ## The coefficients and the flux -/

/-- **A scattering solution of the hole** for the mode `(ω, m, lam)`: at the horizon `T e^{−i(ω − mΩ₊)r*}`, purely ingoing; at infinity
the unit incoming wave `e^{−iωr*}` and the reflected wave `R e^{iωr*}`. -/
def IsHoleScattering (M a om m lam : ℝ) (R T : ℂ) (u u' : ℝ → ℂ) : Prop :=
  IsScattering (Qx M a om m lam) om (om - m * omp M a) R T u u'

/-- **The flux identity of the hole**: `ω (1 − |R|²) = (ω − mΩ₊) |T|²`. -/
theorem hole_flux (hs : IsHoleScattering M a om m lam R T u u') :
    om * (1 - ‖R‖ ^ 2) = (om - m * omp M a) * ‖T‖ ^ 2 :=
  IsScattering.flux hs

/-- In the usual form `|R|² + ((ω − mΩ₊)/ω) |T|² = 1`. -/
theorem hole_norm_sq (hom : om ≠ 0) (hs : IsHoleScattering M a om m lam R T u u') :
    ‖R‖ ^ 2 + (om - m * omp M a) / om * ‖T‖ ^ 2 = 1 :=
  IsScattering.norm_sq hom hs

/-- **The hole transmits**: a scattering solution with `ω ≠ 0` and `ω ≠ mΩ₊` has `T ≠ 0`. -/
theorem hole_T_ne_zero (ha : 0 ≤ a) (h : a < M) (hom : om ≠ 0) (hq : om - m * omp M a ≠ 0)
    (hs : IsHoleScattering M a om m lam R T u u') : T ≠ 0 :=
  IsScattering.T_ne_zero (kerr_coefficient ha h om m lam) hom hq hs

/-- **Loss above the threshold, gain below it**: a scattering solution with `ω > 0` and `ω ≠ mΩ₊` has `|R| < 1 ⟺ mΩ₊ < ω` and
`|R| > 1 ⟺ ω < mΩ₊`. -/
theorem hole_norm_R (ha : 0 ≤ a) (h : a < M) (hom : 0 < om) (hq : om - m * omp M a ≠ 0)
    (hs : IsHoleScattering M a om m lam R T u u') :
    (‖R‖ < 1 ↔ m * omp M a < om) ∧ (1 < ‖R‖ ↔ om < m * omp M a) := by
  have := IsScattering.norm_R hom (hole_T_ne_zero ha h hom.ne' hq hs) hs
  exact ⟨this.1.trans sub_pos, this.2.2.trans sub_neg⟩

/-- **At the threshold `ω = mΩ₊` the reflection is total**: a scattering solution there, with `ω ≠ 0`, has `|R| = 1`. No such
solution is constructed here. -/
theorem hole_mirror (hom : om ≠ 0) (hq : om = m * omp M a) (hs : IsHoleScattering M a om m lam R T u u') : ‖R‖ = 1 :=
  IsScattering.norm_R_eq_one hom (sub_eq_zero.2 hq) hs

/-- The tree's two names of the horizon angular velocity agree. -/
theorem omegaH_eq_omp (M a : ℝ) : omegaH (rp M a) a = omp M a := rfl

/-- **Gain exactly on the superradiant band** of `RH.KerrSuperradiance`: a scattering solution with `ω > 0`, `ω ≠ mΩ₊` and integer
`m` has `|R| > 1` iff `Superradiant Ω₊ ω m`. -/
theorem superradiant_iff (ha : 0 ≤ a) (h : a < M) (hom : 0 < om) {k : ℤ} (hq : om - k * omp M a ≠ 0)
    (hs : IsHoleScattering M a om k lam R T u u') : 1 < ‖R‖ ↔ Superradiant (omp M a) om k := by
  rw [(hole_norm_R ha h hom hq hs).2]
  exact ⟨fun h1 => ⟨hom, h1⟩, fun h1 => h1.2⟩

/-- **`|R| > 1` exactly when the horizon flux `ω(ω − mΩ₊)` is negative**, for a scattering solution with `ω > 0`, `ω ≠ mΩ₊` and
integer `m`. -/
theorem gain_iff_flux_neg (ha : 0 ≤ a) (h : a < M) (hom : 0 < om) {k : ℤ} (hq : om - k * omp M a ≠ 0)
    (hs : IsHoleScattering M a om k lam R T u u') : 1 < ‖R‖ ↔ om * (om - k * omp M a) < 0 := by
  rw [superradiant_iff ha h hom hq hs, flux_neg_iff hom]

/-! ## The ingoing solution, and gain with no hypothesis -/

/-- **The solution that is purely ingoing at the horizon exists** for every mode with `ω ≠ 0`, `ω ≠ mΩ₊`: at infinity it is
`A e^{−iωr*} + B e^{iωr*}` with `ω (|A|² − |B|²) = ω − mΩ₊`. -/
theorem hole_ingoing (ha : 0 ≤ a) (h : a < M) (lam : ℝ) (hom : om ≠ 0) (hq : om - m * omp M a ≠ 0) :
    ∃ (u u' : ℝ → ℂ) (A B : ℂ), Solves (Qx M a om m lam) u u' ∧ Asymp atBot (om - m * omp M a) 1 0 u u' ∧
      Asymp atTop om A B u u' ∧ om * (‖A‖ ^ 2 - ‖B‖ ^ 2) = om - m * omp M a :=
  exists_ingoing (kerr_coefficient ha h om m lam) hom hq

/-- **Superradiance**: on the band `0 < ω < mΩ₊` the solution that is purely ingoing at the horizon has `|A| < |B|` at infinity: the
outgoing wave is larger than the incoming one. -/
theorem hole_gain (ha : 0 ≤ a) (h : a < M) (lam : ℝ) (hom : 0 < om) (hband : om < m * omp M a) :
    ∃ (u u' : ℝ → ℂ) (A B : ℂ), Solves (Qx M a om m lam) u u' ∧ Asymp atBot (om - m * omp M a) 1 0 u u' ∧
      Asymp atTop om A B u u' ∧ ‖A‖ < ‖B‖ := by
  have hq : om - m * omp M a < 0 := sub_neg.2 hband
  obtain ⟨u, u', A, B, hu, hm, hp, e⟩ := hole_ingoing ha h lam hom.ne' hq.ne
  refine ⟨u, u', A, B, hu, hm, hp, ?_⟩
  by_contra hc
  have h1 : ‖B‖ ^ 2 ≤ ‖A‖ ^ 2 := pow_le_pow_left₀ (norm_nonneg B) (not_lt.1 hc) 2
  nlinarith [mul_nonneg hom.le (sub_nonneg.2 h1)]

/-! ## Existence and uniqueness -/

/-- **The scattering solution exists above the threshold and for counter-rotating modes**: whenever `ω (ω − mΩ₊) > 0`. -/
theorem exists_hole_scattering (ha : 0 ≤ a) (h : a < M) (lam : ℝ) (hband : 0 < om * (om - m * omp M a)) :
    ∃ (R T : ℂ) (u u' : ℝ → ℂ), IsHoleScattering M a om m lam R T u u' :=
  exists_scattering (kerr_coefficient ha h om m lam) hband

/-- On the band it exists if there is no mode that is ingoing at the horizon and outgoing at infinity. -/
theorem exists_hole_scattering_of_noMode (ha : 0 ≤ a) (h : a < M) (hom : om ≠ 0) (hq : om - m * omp M a ≠ 0)
    (hN : NoMode (Qx M a om m lam) om (om - m * omp M a)) :
    ∃ (R T : ℂ) (u u' : ℝ → ℂ), IsHoleScattering M a om m lam R T u u' :=
  exists_scattering_of_noMode (kerr_coefficient ha h om m lam) hom hq hN

/-- The reflection coefficient of the hole for the mode `(ω, m, lam)`. -/
def holeR (M a om m lam : ℝ) : ℂ := reflCoeff (Qx M a om m lam) om (om - m * omp M a)

/-- The transmission coefficient of the hole for the mode `(ω, m, lam)`. -/
def holeT (M a om m lam : ℝ) : ℂ := transCoeff (Qx M a om m lam) om (om - m * omp M a)

/-- The coefficients belong to a scattering solution. -/
theorem hole_coeff (ha : 0 ≤ a) (h : a < M) (hom : om ≠ 0) (hq : om - m * omp M a ≠ 0)
    (hN : NoMode (Qx M a om m lam) om (om - m * omp M a)) :
    ∃ u u' : ℝ → ℂ, IsHoleScattering M a om m lam (holeR M a om m lam) (holeT M a om m lam) u u' :=
  exists_isScattering_coeff (exists_hole_scattering_of_noMode ha h hom hq hN)

/-- **Every scattering solution of the hole has the coefficients `holeR`, `holeT`.** -/
theorem hole_coeff_unique (hom : om ≠ 0) (hN : NoMode (Qx M a om m lam) om (om - m * omp M a))
    (hs : IsHoleScattering M a om m lam R T u u') : R = holeR M a om m lam ∧ T = holeT M a om m lam :=
  IsScattering.eq_coeff hom hN hs

/-- For `ω (ω − mΩ₊) > 0` there is no mode, by the flux. -/
theorem hole_noMode (lam : ℝ) (hband : 0 < om * (om - m * omp M a)) : NoMode (Qx M a om m lam) om (om - m * omp M a) :=
  noMode_of_pos hband

/-- The greybody factor of the mode: `1 − |holeR|²`, the incoming flux minus the reflected flux, as a ratio to the incoming flux. It is
signed: positive above the threshold, negative on the band. It has this meaning where `holeR` is the coefficient of a scattering solution
(`hole_coeff`); where no scattering solution exists `holeR = 0` and the value is `1`. -/
def greybody (M a om m lam : ℝ) : ℝ := 1 - ‖holeR M a om m lam‖ ^ 2

/-- **The greybody factor is `((ω − mΩ₊)/ω) |T|²`.** -/
theorem greybody_eq (ha : 0 ≤ a) (h : a < M) (hom : om ≠ 0) (hq : om - m * omp M a ≠ 0)
    (hN : NoMode (Qx M a om m lam) om (om - m * omp M a)) :
    greybody M a om m lam = (om - m * omp M a) / om * ‖holeT M a om m lam‖ ^ 2 := by
  obtain ⟨u, u', hs⟩ := hole_coeff ha h hom hq hN
  have e := hole_flux hs
  unfold greybody
  field_simp
  linear_combination e

/-- **Above the threshold the greybody factor is in `(0, 1]`.** -/
theorem greybody_mem (ha : 0 ≤ a) (h : a < M) (hom : 0 < om) (hq : 0 < om - m * omp M a) (lam : ℝ) :
    0 < greybody M a om m lam ∧ greybody M a om m lam ≤ 1 := by
  have hN := hole_noMode (M := M) (a := a) lam (mul_pos hom hq)
  obtain ⟨u, u', hs⟩ := hole_coeff ha h hom.ne' hq.ne' hN
  have hT := hole_T_ne_zero ha h hom.ne' hq.ne' hs
  have e := greybody_eq ha h hom.ne' hq.ne' hN
  constructor
  · rw [e]; positivity
  · unfold greybody; nlinarith [sq_nonneg ‖holeR M a om m lam‖]

/-! ## The wave that leaves the horizon -/

/-- **The solution that leaves the horizon**: at the horizon the unit wave `e^{i(ω − mΩ₊)r*}` (`Bogoliubov.horizon_outgoing`) and a
returning wave `R′ e^{−i(ω − mΩ₊)r*}`; at infinity only the transmitted wave `T′ e^{iωr*}`. -/
def IsHoleUp (M a om m lam : ℝ) (R' T' : ℂ) (u u' : ℝ → ℂ) : Prop :=
  IsUpScattering (Qx M a om m lam) om (om - m * omp M a) R' T' u u'

/-- **The wave that leaves the horizon reaches infinity with the same factor `1 − |R|²`.** For a scattering solution with `ω ≠ 0`,
`ω ≠ mΩ₊` the solution leaving the horizon exists, `(ω/(ω − mΩ₊)) |T′|² = 1 − |R|²` (a signed flux ratio, negative on the band),
`ω T′ = (ω − mΩ₊) T` and `|R′| = |R|`. -/
theorem hole_up (ha : 0 ≤ a) (h : a < M) (hom : om ≠ 0) (hq : om - m * omp M a ≠ 0)
    (hs : IsHoleScattering M a om m lam R T u u') :
    ∃ (R' T' : ℂ) (v v' : ℝ → ℂ), IsHoleUp M a om m lam R' T' v v' ∧
      om / (om - m * omp M a) * ‖T'‖ ^ 2 = 1 - ‖R‖ ^ 2 ∧ (om : ℂ) * T' = ((om - m * omp M a : ℝ) : ℂ) * T ∧ ‖R'‖ = ‖R‖ := by
  obtain ⟨v, v', hv⟩ := IsScattering.exists_up (hole_T_ne_zero ha h hom hq hs) hs
  exact ⟨_, _, v, v', hv, IsScattering.up_fraction hom hq hs hv, IsScattering.trans_up hs hv,
    IsScattering.norm_up_refl hom hq hs hv⟩

/-! ## Hawking's number at infinity -/

/-- A factor `Γ` times the occupation number `1/(e^{(ω − mΩ₊)/T} − 1)` of `Bogoliubov.hawking_kerr`, `T = κ₊/2π`. With `Γ` the
greybody factor this is Hawking's number per mode at infinity; that reading is not a theorem here. -/
def emission (M a om m Γ : ℝ) : ℝ := Γ * (1 / (Real.exp ((om - m * omp M a) / (kp M a / (2 * Real.pi))) - 1))

/-- Above the threshold, any real `Γ` times the occupation numbers of `Bogoliubov.hawking_kerr` tends to `emission M a ω m Γ`. -/
theorem hawking_at_infinity (ha : 0 ≤ a) (h : a < M) (hp : 0 < om - m * omp M a) (Γ : ℝ) {φ : ℝ → ℂ}
    (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) (h0 : φ ≠ 0) :
    Tendsto (fun δ => (Γ : ℂ) * occupation (toU (kp M a) (packet φ (om - m * omp M a) δ))) (𝓝[>] 0)
      (𝓝 ((emission M a om m Γ : ℝ) : ℂ)) := by
  have t := (hawking_kerr ha h hp hφ hc h0).const_mul (Γ : ℂ)
  have e : ((emission M a om m Γ : ℝ) : ℂ) =
      (Γ : ℂ) * ((1 / (Real.exp ((om - m * omp M a) / (kp M a / (2 * Real.pi))) - 1) : ℝ) : ℂ) := by
    unfold emission; push_cast; ring
  rw [e]; exact t

/-- **With `Γ = 1 − |R|²` of a scattering solution the product is positive on both sides of the threshold** (`ω > 0`, `ω ≠ mΩ₊`).
Above it both factors are positive; on the superradiant band `1 − |R|² < 0` and `e^{(ω − mΩ₊)/T} − 1 < 0`. -/
theorem emission_pos (ha : 0 ≤ a) (h : a < M) (hom : 0 < om) (hq : om - m * omp M a ≠ 0)
    (hs : IsHoleScattering M a om m lam R T u u') : 0 < emission M a om m (1 - ‖R‖ ^ 2) := by
  have hT : 0 < ‖T‖ ^ 2 := by have := hole_T_ne_zero ha h hom.ne' hq hs; positivity
  have e := hole_flux hs
  have hτ : 0 < kp M a / (2 * Real.pi) := div_pos (kp_pos ha h) (by positivity)
  unfold emission
  rcases lt_or_gt_of_ne hq with hneg | hpos
  · have h1 : 1 - ‖R‖ ^ 2 < 0 := by
      by_contra hc
      nlinarith [mul_nonneg hom.le (not_lt.1 hc), mul_neg_of_neg_of_pos hneg hT]
    have h2 : Real.exp ((om - m * omp M a) / (kp M a / (2 * Real.pi))) - 1 < 0 := by
      have : (om - m * omp M a) / (kp M a / (2 * Real.pi)) < 0 := div_neg_of_neg_of_pos hneg hτ
      linarith [Real.exp_lt_one_iff.2 this]
    exact mul_pos_of_neg_of_neg h1 (one_div_neg.2 h2)
  · have h1 : 0 < 1 - ‖R‖ ^ 2 := by
      by_contra hc
      nlinarith [mul_nonpos_of_nonneg_of_nonpos hom.le (not_lt.1 hc), mul_pos hpos hT]
    have h2 : 0 < Real.exp ((om - m * omp M a) / (kp M a / (2 * Real.pi))) - 1 := by
      have : 0 < (om - m * omp M a) / (kp M a / (2 * Real.pi)) := div_pos hpos hτ
      linarith [Real.one_lt_exp_iff.2 this]
    exact mul_pos h1 (one_div_pos.2 h2)

/-- **Hawking's limit with the greybody factor of the hole**, for `ω > 0` above the threshold: `greybody` times the occupation numbers
of `Bogoliubov.hawking_kerr` tends to `emission M a ω m greybody`, and that number is positive. -/
theorem hawking_greybody (ha : 0 ≤ a) (h : a < M) (hom : 0 < om) (hp : 0 < om - m * omp M a) (lam : ℝ) {φ : ℝ → ℂ}
    (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) (h0 : φ ≠ 0) :
    Tendsto (fun δ => ((greybody M a om m lam : ℝ) : ℂ) * occupation (toU (kp M a) (packet φ (om - m * omp M a) δ))) (𝓝[>] 0)
        (𝓝 ((emission M a om m (greybody M a om m lam) : ℝ) : ℂ)) ∧
      0 < emission M a om m (greybody M a om m lam) := by
  refine ⟨hawking_at_infinity ha h hp _ hφ hc h0, ?_⟩
  obtain ⟨u, u', hs⟩ := hole_coeff ha h hom.ne' hp.ne' (hole_noMode (M := M) (a := a) lam (mul_pos hom hp))
  exact emission_pos ha h hom hp.ne' hs

/-! ## The rungs, the extremal threshold and the hidden symmetry -/

/-- On the rung `M = D/4`, `a = √(D − 1)/2` the horizon angular velocity is the tree's `omg D = 2/(D√(D − 1))`. -/
theorem omp_rung {D : ℝ} (hD : 2 < D) : omp (D / 4) (√(D - 1) / 2) = omg D :=
  RH.HawkingRungs.omg_eq_kerr hD

/-- **On the rung `D`** a scattering solution with `ω > 0`, `ω ≠ m·omg D` has `|R| > 1` exactly for `ω < m · 2/(D√(D − 1))`. -/
theorem rung_gain_iff {D : ℝ} (hD : 2 < D) (hom : 0 < om) (hq : om - m * omg D ≠ 0)
    (hs : IsHoleScattering (D / 4) (√(D - 1) / 2) om m lam R T u u') : 1 < ‖R‖ ↔ om < m * omg D := by
  have ha : (0 : ℝ) ≤ √(D - 1) / 2 := by positivity
  have h := RH.GravityLaw.KerrTorus.rung_lt hD
  rw [← omp_rung hD] at hq ⊢
  exact (hole_norm_R ha h hom hq hs).2

/-- At the extremal hole `a = M` the horizon angular velocity is `1/(2M)`. -/
theorem omp_extremal {M : ℝ} (hM : 0 < M) : omp M M = 1 / (2 * M) := by
  have hD : RH.KerrComplexTime.D M M = 0 := by unfold RH.KerrComplexTime.D; simp
  have hr : rp M M = M := by unfold RH.KerrComplexTime.rp; rw [hD, add_zero]
  unfold RH.KerrComplexTime.omp
  rw [hr]
  field_simp
  ring

/-- **At `a = M` the relation `ω = mΩ₊` is `m = 2Mω`.** With `L/E = m/ω` it is the relation `L = 2GME/c³` of
`docs/DERIVATION_CHAIN_CLEAN.md` §2.3.8, there the condition that absorbing a photon keeps the hole extremal. Only this algebra is stated:
nothing here is about solutions of the radial equation at `a = M`. -/
theorem extremal_threshold {M : ℝ} (hM : 0 < M) (om m : ℝ) : om = m * omp M M ↔ m = 2 * M * om := by
  rw [omp_extremal hM]
  constructor
  · intro h; rw [h]; field_simp
  · intro h; rw [h]; field_simp

/-- **The weights of the hidden symmetry satisfy `mΩ₊ = ω`**: the frequency `−is/2M` and the azimuthal number `−2πi(T_L + T_R)s` of
`KerrWave.weight_eq_mode`, for every complex `s`. These are complex in general; the theorems above on `R` and `T` are for real `ω`, `m`. -/
theorem weight_threshold (ha : 0 < a) (h : a < M) (s : ℂ) :
    -Complex.I * (2 * Real.pi * (RH.KerrCFT.tL M a + RH.KerrCFT.tR M a)) * s * (omp M a : ℂ) = -Complex.I * s / (2 * M) := by
  have hM : 0 < M := ha.trans h
  have hp := rp_pos' ha.le h
  have hsq : rp M a ^ 2 + a ^ 2 = 2 * M * rp M a := RH.KerrComplexTime.rp_sq_add (M := M) (a := a) h.le ha.le
  have e : 2 * Real.pi * (RH.KerrCFT.tL M a + RH.KerrCFT.tR M a) * omp M a = 1 / (2 * M) := by
    unfold RH.KerrCFT.tL RH.KerrCFT.tR RH.KerrComplexTime.omp
    rw [hsq]
    field_simp
    ring
  have ec : ((2 * Real.pi * (RH.KerrCFT.tL M a + RH.KerrCFT.tR M a) * omp M a : ℝ) : ℂ) = ((1 / (2 * M) : ℝ) : ℂ) := by
    rw [e]
  push_cast at ec
  linear_combination (-Complex.I * s) * ec

end RH.GravityLaw.Greybody
