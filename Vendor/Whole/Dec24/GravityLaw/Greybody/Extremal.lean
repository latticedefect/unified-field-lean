import Vendor.Whole.Dec24.GravityLaw.Greybody.PhaseLine
import Vendor.Whole.Dec24.GravityLaw.Greybody.PhaseJost
import Vendor.Whole.Dec24.GravityLaw.Greybody.ExtremalPotential
import Vendor.Whole.Dec24.GravityLaw.Greybody.ModeGeneral
import Vendor.Whole.Dec24.GravityLaw.Greybody.HoleArea

/-!
# The extremal hole: reflection, transmission and what the hole keeps

The hole with `a = M`. `Greybody.lean` proves the flux identity and its consequences for `a < M` and had, at `a = M`, only the
threshold `m = 2Mω` as algebra (`extremal_threshold`). Here the statements are about solutions.

The horizon `r = M` is a double root of `Δ`, the tortoise coordinate is `tortE M r = r + 2M log(r − M) − 2M²/(r − M)`
(`ExtremalTortoise.lean`), and in it, for `m ≠ 0` and `ω ≠ m/(2M)`, the coefficient `QxE` of the radial equation approaches its
limit `(ω − m/(2M))²` only like `1/x` (`QxE_coulomb`, `QxE_not_integrableOn_Iic`). So the wave that goes into the horizon is not a
plane wave: it is `e^{−iΘ}` with `Θ = thetaE M om m = ω x + mM/(r − M) = (ω − m/(2M)) x + m r/(2M) + m log(r − M)` (`thetaE_eq`),
the plane-wave phase plus a logarithm. (For `m = 0` the phase is `ω x` and the wave is a plane wave.) The flux identity, the
solutions and the scattering layer with such a phase are `Phase.lean`, `PhaseJost.lean` and `PhaseLine.lean`.

For `M > 0`, real `ω`, `m`, `lam`, and with `q = ω − m/(2M) = ω − mΩ₊` (`extremal_q_eq`):

* `extremal_coefficient`: for `ω ≠ 0`, `q ≠ 0` there are solutions with any prescribed amplitudes at both ends.
* `IsExtremalScattering M om m lam R T u u′`: `u ~ T e^{−iΘ}` at the horizon and `u ~ e^{−iωx} + R e^{iωx}` at infinity.
  `extremal_flux`: `ω (1 − |R|²) = (ω − m/(2M)) |T|²`. `extremal_T_ne_zero`: `T ≠ 0` for `ω ≠ 0`, `q ≠ 0`.
  `extremal_norm_R`: for `ω > 0`, `q ≠ 0`: `|R| < 1 ⟺ m/(2M) < ω` and `|R| > 1 ⟺ ω < m/(2M)`. `extremal_superradiant_iff`: the
  second is the band `RH.KerrSuperradiance.Superradiant` at `Ω₊ = 1/(2M)`. So the extremal hole absorbs above the threshold and
  amplifies below it, like the hole with `a < M`.
* `extremal_ingoing`, `extremal_gain`: the solution that is purely ingoing at the horizon exists for `ω ≠ 0`, `q ≠ 0`, and on the band
  `0 < ω < m/(2M)` its outgoing wave at infinity is larger than its incoming one. No hypothesis on modes.
* `extremal_noMode`, `exists_extremal_scattering`: for `ω q > 0` there is no mode and the normalised solution exists.
  `exists_extremal_scattering_of_noMode`, `extremal_unique`: on the band the same under the hypothesis `NoModeP`, which is not proved
  here. `extremal_up`: the wave that leaves the horizon.
* `extremal_wave`: a solution of the radial equation is a wave on the extremal Kerr metric: `□Φ = 0` for
  `Φ = e^{−iωt} u(tortE r)/√(r² + M²) S(θ) e^{imφ}` on `kerrBL M M`, at a point with `r > M` where `S` satisfies the spheroidal
  equation.
* What the hole keeps. `gapMJ (M, J) = M² − J` is zero exactly on extremal holes (`gapMJ_hole`). The statements that follow are
  for a given scattering solution with `ω ≠ 0`, and along `absorbed`: what the hole takes of a wave of unit incident energy, which
  is a definition. `extremal_gap_change`: the derivative of `M² − J` along it is `(2M/ω²)(ω − m/(2M))² |T|²`, a square. So it is
  never negative (`extremal_gap_nonneg`), and it is positive when `ω ≠ m/(2M)` (`extremal_gap_pos`): the hole is pushed off
  extremality to the side `J < M²`, on the band as well. `gapMJ_add`, `extremal_step_nonneg`: the same for the finite step, because
  `M² − J` changes by the derivative plus `(δM)²`. `extremal_gap_zero_iff`: the derivative is zero exactly when `m = 2Mω`.
  This is the condition `L = 2GME/c³` of `docs/DERIVATION_CHAIN_CLEAN.md` §2.3.8, stated there as the condition for a quantum to be
  absorbed while the hole stays extremal; as algebra the theorem agrees with it. The document then concludes that every other
  quantum must be reflected. The theorems say otherwise: for `ω > 0`, `ω ≠ m/(2M)` a scattering solution has `|R| ≠ 1`
  (`extremal_norm_R`), so the wave is partly absorbed or amplified and the hole does not stay extremal (`extremal_gap_pos`). A
  scattering solution of the mode `m = 2Mω` itself, where there is one, is reflected totally (`extremal_mirror`).

What is not here. At the threshold `ω = m/(2M)` no solution is constructed, and `extremal_mirror`, `extremal_gap_zero_iff` take one
as a hypothesis. There the coefficient at the horizon is `(m² − lam)/x²` (`throat_euler`), whose solutions are the powers
`|x|^{1/2 ± √(1/4 + lam − m²)}`. By the independent check (`notes/Extremal.verify.md`: asymptotics and a numerical test, not Lean),
for `lam > m²` one of them decays and gives a scattering solution with `T = 0`, `|R| = 1`, to which the two theorems apply; for
`lam ≤ m²` no solution has the form `T e^{−iΘ}` and the two theorems are empty. `NoModeP` on the band `ω (ω − m/(2M)) < 0` is a
hypothesis; in the literature it is R. Teixeira da Costa, arXiv:1910.02854, Theorem 1.2 (known here by its statement only). That the
energy and angular momentum of the wave are in the ratio `ω : m` is the definition of `absorbed`. `extremal_wave` is a statement at
a point and takes the spheroidal equation for `S` there as a hypothesis; nothing is said about the angular functions.

On the proof path: this is the `a = M` end of `Greybody.lean`; `ModeStability.lean` treats the band for `a < M`.
-/

set_option autoImplicit false

noncomputable section

namespace RH.GravityLaw.Greybody

open Filter Topology Set Complex
open RH.GravityLaw.Horizon (kerrBL Sig Del kerrDomain)
open RH.KerrComplexTime (omp)
open RH.KerrSuperradiance (Superradiant)
open RH.FabricEntropy (angMom)

variable {M om m lam : ℝ} {R T : ℂ} {u u' : ℝ → ℂ}

/-! ## The radial equation of the extremal hole on the line -/

/-- The frequency of the wave at the extremal horizon, `ω − m/(2M)`, is `ω − mΩ₊` with `Ω₊ = omp M M`. -/
theorem extremal_q_eq (hM : 0 < M) (om m : ℝ) : om - m / (2 * M) = om - m * omp M M := by
  rw [omp_extremal hM]; ring

/-- **Solutions with prescribed amplitudes exist at both ends**: at the horizon against the phase `thetaE`, at infinity against plane
waves. For `M > 0`, `ω ≠ 0`, `ω ≠ m/(2M)`. -/
theorem extremal_coefficient (hM : 0 < M) (lam : ℝ) (hom : om ≠ 0) (hq : om - m / (2 * M) ≠ 0) :
    PCoefficient (QxE M om m lam) (thetaE M om m) (fun x => om * x) om (om - m / (2 * M)) where
  left := fun A B =>
    exists_jostP_atBot (QxE_continuous hM om m lam) hq (thetaE_hasDerivAt hM om m) (kE_hasDerivAt hM om m)
      (kE'_continuous hM m) (kE_tendsto_atBot hM om m) (QxE_phase_integrableOn hM om m lam 0) A B
  right := fun A B => by
    obtain ⟨v, v', hv, has⟩ :=
      exists_jost_atTop (QxE_continuous hM om m lam) hom (QxE_integrableOn_Ici hM om m lam) A B
    exact ⟨v, v', hv, asympP_linear.2 has⟩

/-- **A scattering solution of the extremal hole** for the mode `(ω, m, lam)`: at the horizon `T e^{−iΘ}` with `Θ = thetaE M om m`,
purely ingoing; at infinity the unit incoming wave `e^{−iωx}` and the reflected wave `R e^{iωx}`. -/
def IsExtremalScattering (M om m lam : ℝ) (R T : ℂ) (u u' : ℝ → ℂ) : Prop :=
  IsScatteringP (QxE M om m lam) (thetaE M om m) (fun x => om * x) om (om - m / (2 * M)) R T u u'

/-- **The flux identity of the extremal hole**: `ω (1 − |R|²) = (ω − m/(2M)) |T|²`. No hypothesis. -/
theorem extremal_flux (hs : IsExtremalScattering M om m lam R T u u') :
    om * (1 - ‖R‖ ^ 2) = (om - m / (2 * M)) * ‖T‖ ^ 2 :=
  IsScatteringP.flux hs

/-- In the usual form `|R|² + ((ω − m/(2M))/ω) |T|² = 1`, for `ω ≠ 0`. -/
theorem extremal_norm_sq (hom : om ≠ 0) (hs : IsExtremalScattering M om m lam R T u u') :
    ‖R‖ ^ 2 + (om - m / (2 * M)) / om * ‖T‖ ^ 2 = 1 :=
  IsScatteringP.norm_sq hom hs

/-- **The extremal hole transmits**: a scattering solution with `M > 0`, `ω ≠ 0`, `ω ≠ m/(2M)` has `T ≠ 0`. -/
theorem extremal_T_ne_zero (hM : 0 < M) (hom : om ≠ 0) (hq : om - m / (2 * M) ≠ 0)
    (hs : IsExtremalScattering M om m lam R T u u') : T ≠ 0 :=
  IsScatteringP.T_ne_zero (extremal_coefficient hM lam hom hq) hom hq hs

/-- **Loss above the threshold, gain below it**: a scattering solution of the extremal hole with `M > 0`, `ω > 0`, `ω ≠ m/(2M)` has
`|R| < 1 ⟺ m/(2M) < ω` and `|R| > 1 ⟺ ω < m/(2M)`. -/
theorem extremal_norm_R (hM : 0 < M) (hom : 0 < om) (hq : om - m / (2 * M) ≠ 0)
    (hs : IsExtremalScattering M om m lam R T u u') :
    (‖R‖ < 1 ↔ m / (2 * M) < om) ∧ (1 < ‖R‖ ↔ om < m / (2 * M)) := by
  have := IsScatteringP.norm_R hom (extremal_T_ne_zero hM hom.ne' hq hs) hs
  exact ⟨this.1.trans sub_pos, this.2.2.trans sub_neg⟩

/-- **Gain exactly on the superradiant band** `0 < ω < mΩ₊`, `Ω₊ = omp M M = 1/(2M)`, for integer `m`. -/
theorem extremal_superradiant_iff (hM : 0 < M) (hom : 0 < om) {k : ℤ} (hq : om - (k : ℝ) / (2 * M) ≠ 0)
    (hs : IsExtremalScattering M om k lam R T u u') : 1 < ‖R‖ ↔ Superradiant (omp M M) om k := by
  rw [(extremal_norm_R hM hom hq hs).2]
  have e : (k : ℝ) * omp M M = (k : ℝ) / (2 * M) := by rw [omp_extremal hM]; ring
  constructor
  · intro h1
    exact ⟨hom, by rw [e]; exact h1⟩
  · intro h1
    have := h1.2
    rwa [e] at this

/-- **At the threshold `ω = m/(2M)` the reflection is total**, for a scattering solution with `ω ≠ 0`. No such solution is
constructed: see `throat_euler`. -/
theorem extremal_mirror (hom : om ≠ 0) (hq : om = m / (2 * M)) (hs : IsExtremalScattering M om m lam R T u u') : ‖R‖ = 1 :=
  IsScatteringP.norm_R_eq_one hom (sub_eq_zero.2 hq) hs

/-! ## The ingoing solution, and gain with no hypothesis -/

/-- **The solution that is purely ingoing at the extremal horizon exists** for `M > 0`, `ω ≠ 0`, `ω ≠ m/(2M)`: at the horizon it is
`e^{−iΘ}`, at infinity `A e^{−iωx} + B e^{iωx}` with `ω (|A|² − |B|²) = ω − m/(2M)`. -/
theorem extremal_ingoing (hM : 0 < M) (lam : ℝ) (hom : om ≠ 0) (hq : om - m / (2 * M) ≠ 0) :
    ∃ (u u' : ℝ → ℂ) (A B : ℂ), Solves (QxE M om m lam) u u' ∧
      AsympP atBot (thetaE M om m) (om - m / (2 * M)) 1 0 u u' ∧ Asymp atTop om A B u u' ∧
      om * (‖A‖ ^ 2 - ‖B‖ ^ 2) = om - m / (2 * M) := by
  obtain ⟨u, u', A, B, hu, hm, hp, e⟩ := exists_ingoingP (extremal_coefficient hM lam hom hq) hom
  exact ⟨u, u', A, B, hu, hm, asympP_linear.1 hp, e⟩

/-- **Superradiance of the extremal hole**: on the band `0 < ω < m/(2M)` the solution that is purely ingoing at the horizon has
`|A| < |B|` at infinity. -/
theorem extremal_gain (hM : 0 < M) (lam : ℝ) (hom : 0 < om) (hband : om < m / (2 * M)) :
    ∃ (u u' : ℝ → ℂ) (A B : ℂ), Solves (QxE M om m lam) u u' ∧
      AsympP atBot (thetaE M om m) (om - m / (2 * M)) 1 0 u u' ∧ Asymp atTop om A B u u' ∧ ‖A‖ < ‖B‖ := by
  have hq : om - m / (2 * M) < 0 := sub_neg.2 hband
  obtain ⟨u, u', A, B, hu, hm, hp, e⟩ := extremal_ingoing hM lam hom.ne' hq.ne
  refine ⟨u, u', A, B, hu, hm, hp, ?_⟩
  by_contra hc
  have h1 : ‖B‖ ^ 2 ≤ ‖A‖ ^ 2 := pow_le_pow_left₀ (norm_nonneg B) (not_lt.1 hc) 2
  have h2 : 0 ≤ om * (‖A‖ ^ 2 - ‖B‖ ^ 2) := mul_nonneg hom.le (sub_nonneg.2 h1)
  linarith

/-! ## Existence and uniqueness of the coefficients -/

/-- **No mode off the band**: for `ω (ω − m/(2M)) > 0` a solution that is ingoing at the horizon and outgoing at infinity has
ingoing amplitude zero. -/
theorem extremal_noMode (M lam : ℝ) (hband : 0 < om * (om - m / (2 * M))) :
    NoModeP (QxE M om m lam) (thetaE M om m) (fun x => om * x) om (om - m / (2 * M)) :=
  noModeP_of_pos hband

/-- **Off the band the scattering solution exists**: `M > 0`, `ω (ω − m/(2M)) > 0`. -/
theorem exists_extremal_scattering (hM : 0 < M) (lam : ℝ) (hband : 0 < om * (om - m / (2 * M))) :
    ∃ (R T : ℂ) (u u' : ℝ → ℂ), IsExtremalScattering M om m lam R T u u' := by
  have hom : om ≠ 0 := fun h0 => by rw [h0, zero_mul] at hband; exact lt_irrefl _ hband
  have hq : om - m / (2 * M) ≠ 0 := fun h0 => by rw [h0, mul_zero] at hband; exact lt_irrefl _ hband
  exact exists_scatteringP (extremal_coefficient hM lam hom hq) hband

/-- On the band it exists if there is no mode (`NoModeP`, a hypothesis here). -/
theorem exists_extremal_scattering_of_noMode (hM : 0 < M) (hom : om ≠ 0) (hq : om - m / (2 * M) ≠ 0)
    (hN : NoModeP (QxE M om m lam) (thetaE M om m) (fun x => om * x) om (om - m / (2 * M))) :
    ∃ (R T : ℂ) (u u' : ℝ → ℂ), IsExtremalScattering M om m lam R T u u' :=
  exists_scatteringP_of_noMode (extremal_coefficient hM lam hom hq) hom hN

/-- The coefficients are unique when there is no mode. -/
theorem extremal_unique {R' T' : ℂ} {v v' : ℝ → ℂ} (hom : om ≠ 0)
    (hN : NoModeP (QxE M om m lam) (thetaE M om m) (fun x => om * x) om (om - m / (2 * M)))
    (h1 : IsExtremalScattering M om m lam R T u u') (h2 : IsExtremalScattering M om m lam R' T' v v') :
    R = R' ∧ T = T' :=
  IsScatteringP.unique hom hN h1 h2

/-- **The wave that leaves the extremal horizon**: for a scattering solution with `M > 0`, `ω ≠ 0`, `ω ≠ m/(2M)` there is a solution
that is `R′ e^{−iΘ} + e^{iΘ}` at the horizon and `T′ e^{iωx}` at infinity, with `(ω/(ω − m/(2M))) |T′|² = 1 − |R|²`,
`ω T′ = (ω − m/(2M)) T` and `|R′| = |R|`. -/
theorem extremal_up (hM : 0 < M) (hom : om ≠ 0) (hq : om - m / (2 * M) ≠ 0)
    (hs : IsExtremalScattering M om m lam R T u u') :
    ∃ (R' T' : ℂ) (v v' : ℝ → ℂ),
      IsUpScatteringP (QxE M om m lam) (thetaE M om m) (fun x => om * x) om (om - m / (2 * M)) R' T' v v' ∧
      om / (om - m / (2 * M)) * ‖T'‖ ^ 2 = 1 - ‖R‖ ^ 2 ∧ (om : ℂ) * T' = ((om - m / (2 * M) : ℝ) : ℂ) * T ∧
      ‖R'‖ = ‖R‖ := by
  obtain ⟨v, v', hv⟩ := IsScatteringP.exists_up (extremal_T_ne_zero hM hom hq hs) hs
  exact ⟨_, _, v, v', hv, IsScatteringP.up_fraction hom hq hs hv, IsScatteringP.trans_up hs hv,
    IsScatteringP.norm_up_refl hom hq hs hv⟩

/-! ## The solutions are waves on the extremal Kerr metric -/

/-- **A solution of the extremal radial equation gives a solution of the wave equation of the extremal Kerr metric**: at a point with
`r > M` off the axis where `S` satisfies the spheroidal equation with the constant `lam`,
`Φ = e^{−iωt} u(tortE r)/√(r² + M²) S(θ) e^{imφ}` has `□Φ = 0` for `kerrBL M M`. -/
theorem extremal_wave (hM : 0 < M) (om m lam : ℝ) (hu : Solves (QxE M om m lam) u u') {p : Coord 4} (hr : M < p 1)
    (hsin : Real.sin (p 2) ≠ 0) {S : ℝ → ℂ} (hS : ContDiff ℝ 2 S)
    (hs : deriv (deriv S) (p 2) + (Real.cos (p 2) / Real.sin (p 2) : ℝ) * deriv S (p 2) -
      (((M * om * Real.sin (p 2) - m / Real.sin (p 2)) ^ 2 : ℝ) : ℂ) * S (p 2) = -(lam * S (p 2))) :
    waveOpC (kerrBL M M) (fun q => (Complex.exp (-(Complex.I * om * q 0)) *
        (u (tortE M (q 1)) * (((√(q 1 ^ 2 + M ^ 2))⁻¹ : ℝ) : ℂ))) * (S (q 2) * Complex.exp (Complex.I * m * q 3))) p = 0 := by
  have h0 : 0 < p 1 := hM.trans hr
  have hSig : Sig M (p 1) (p 2) ≠ 0 := by
    have : 0 < Sig M (p 1) (p 2) := by unfold Sig; positivity
    exact this.ne'
  have hDel : Del M M (p 1) ≠ 0 := by
    rw [Del_extremal]; exact pow_ne_zero 2 (sub_ne_zero.2 hr.ne')
  have hp : p ∈ kerrDomain M M := ⟨hSig, hDel, hsin⟩
  have hT : ∀ᶠ s in 𝓝 (p 1), HasDerivAt (tortE M) ((s ^ 2 + M ^ 2) / Del M M s) s := by
    filter_upwards [lt_mem_nhds hr] with s hs using tortE_hasDerivAt hs
  exact wave_of_tortoise hp hT om m lam (QxE_continuous hM om m lam) (QxE_tortE hM om m lam hr) hu hS hs

/-! ## What the hole keeps -/

/-- `M² − J` as a function of `(M, J)`. -/
def gapMJ (y : ℝ × ℝ) : ℝ := y.1 ^ 2 - y.2

/-- On a hole with `0 < M`, `a ≤ M` it is nonnegative, and zero exactly at `a = M`. -/
theorem gapMJ_hole {a : ℝ} (h : a ≤ M) (hM : 0 < M) :
    0 ≤ gapMJ (M, angMom M a) ∧ (gapMJ (M, angMom M a) = 0 ↔ a = M) := by
  obtain ⟨h1, h2⟩ := RH.PenroseProcess.angMom_le_mass_sq h hM
  refine ⟨sub_nonneg.2 h1, ?_⟩
  rw [← h2]
  show M ^ 2 - angMom M a = 0 ↔ angMom M a = M ^ 2
  constructor <;> intro h3 <;> linarith

theorem fderiv_gapMJ (y v : ℝ × ℝ) : fderiv ℝ gapMJ y v = 2 * y.1 * v.1 - v.2 := by
  have hf : HasFDerivAt (fun y : ℝ × ℝ => y.1) (ContinuousLinearMap.fst ℝ ℝ ℝ) y := hasFDerivAt_fst
  have hs : HasFDerivAt (fun y : ℝ × ℝ => y.2) (ContinuousLinearMap.snd ℝ ℝ ℝ) y := hasFDerivAt_snd
  have h : HasFDerivAt gapMJ _ y := (hf.pow 2).sub hs
  rw [h.fderiv]
  simp

/-- **What a scattered wave does to the extremal hole**: along what the hole takes from a wave of unit incident energy,
`δ(M² − J) = (2M/ω²)(ω − m/(2M))² |T|²`. For `M > 0`, `ω ≠ 0` and a scattering solution. -/
theorem extremal_gap_change (hM : 0 < M) (hom : om ≠ 0) (hs : IsExtremalScattering M om m lam R T u u') :
    fderiv ℝ gapMJ (M, angMom M M) (absorbed om m R) = 2 * M / om ^ 2 * (om - m / (2 * M)) ^ 2 * ‖T‖ ^ 2 := by
  have hf := extremal_flux hs
  have hM' := hM.ne'
  have hΓ : 1 - ‖R‖ ^ 2 = (om - m / (2 * M)) * ‖T‖ ^ 2 / om := by
    rw [eq_div_iff hom]; linarith
  rw [fderiv_gapMJ]
  simp only [absorbed]
  rw [hΓ]
  field_simp

/-- **The extremal hole is not overspun by a scattered wave**: the derivative of `M² − J` along `absorbed` is `≥ 0`, for a
scattering solution with `M > 0`, `ω ≠ 0`. -/
theorem extremal_gap_nonneg (hM : 0 < M) (hom : om ≠ 0) (hs : IsExtremalScattering M om m lam R T u u') :
    0 ≤ fderiv ℝ gapMJ (M, angMom M M) (absorbed om m R) := by
  rw [extremal_gap_change hM hom hs]
  have : 0 < om ^ 2 := by positivity
  positivity

/-- **Off the threshold a scattered wave pushes it off extremality**, to the side `J < M²`: for a scattering solution with `M > 0`,
`ω ≠ 0`, `ω ≠ m/(2M)` the derivative of `M² − J` along `absorbed` is positive. -/
theorem extremal_gap_pos (hM : 0 < M) (hom : om ≠ 0) (hq : om - m / (2 * M) ≠ 0)
    (hs : IsExtremalScattering M om m lam R T u u') : 0 < fderiv ℝ gapMJ (M, angMom M M) (absorbed om m R) := by
  rw [extremal_gap_change hM hom hs]
  have hT : 0 < ‖T‖ := norm_pos_iff.2 (extremal_T_ne_zero hM hom hq hs)
  have h2 : 0 < om ^ 2 := by positivity
  have h3 : 0 < (om - m / (2 * M)) ^ 2 := by positivity
  positivity

/-- **The hole stays extremal, to first order, exactly for the mode `m = 2Mω`**: for a scattering solution with `M > 0`, `ω ≠ 0`,
the derivative of `M² − J` along `absorbed` is zero iff `m = 2Mω`. This is the condition `L = 2GME/c³` of the derivation chain. At
`m = 2Mω` no scattering solution is constructed here. -/
theorem extremal_gap_zero_iff (hM : 0 < M) (hom : om ≠ 0) (hs : IsExtremalScattering M om m lam R T u u') :
    fderiv ℝ gapMJ (M, angMom M M) (absorbed om m R) = 0 ↔ m = 2 * M * om := by
  have hM' := hM.ne'
  have e : om - m / (2 * M) = 0 ↔ m = 2 * M * om := by
    constructor
    · intro h0
      field_simp at h0
      linarith
    · intro h0
      rw [h0]; field_simp; ring
  constructor
  · intro h0
    by_contra hne
    have hq : om - m / (2 * M) ≠ 0 := fun h1 => hne (e.1 h1)
    exact (extremal_gap_pos hM hom hq hs).ne' h0
  · intro h0
    rw [extremal_gap_change hM hom hs, e.2 h0]
    ring

/-- `M² − J` after a finite change `v = (δM, δJ)` is its value plus its derivative along `v` plus `(δM)²`. -/
theorem gapMJ_add (y v : ℝ × ℝ) : gapMJ (y + v) = gapMJ y + fderiv ℝ gapMJ y v + v.1 ^ 2 := by
  rw [fderiv_gapMJ]
  simp only [gapMJ, Prod.fst_add, Prod.snd_add]
  ring

/-- **A finite step does not overspin the extremal hole either**: after the hole has taken `absorbed`, `M² − J ≥ 0`. For a scattering
solution with `M > 0`, `ω ≠ 0`. -/
theorem extremal_step_nonneg (hM : 0 < M) (hom : om ≠ 0) (hs : IsExtremalScattering M om m lam R T u u') :
    0 ≤ gapMJ ((M, angMom M M) + absorbed om m R) := by
  rw [gapMJ_add]
  have h1 := extremal_gap_nonneg hM hom hs
  have h2 : gapMJ (M, angMom M M) = 0 := (gapMJ_hole (a := M) le_rfl hM).2.2 rfl
  have h3 := sq_nonneg (absorbed om m R).1
  rw [h2]
  linarith

/-- The wave equation on the whole exterior of the extremal hole, off the axis, when `S` satisfies the spheroidal equation at every
polar angle off the axis. -/
theorem extremal_wave_exterior (hM : 0 < M) (om m lam : ℝ) (hu : Solves (QxE M om m lam) u u') {S : ℝ → ℂ}
    (hS : ContDiff ℝ 2 S)
    (hs : ∀ θ : ℝ, Real.sin θ ≠ 0 → deriv (deriv S) θ + (Real.cos θ / Real.sin θ : ℝ) * deriv S θ -
      (((M * om * Real.sin θ - m / Real.sin θ) ^ 2 : ℝ) : ℂ) * S θ = -(lam * S θ)) :
    ∀ p : Coord 4, M < p 1 → Real.sin (p 2) ≠ 0 →
      waveOpC (kerrBL M M) (fun q => (Complex.exp (-(Complex.I * om * q 0)) *
        (u (tortE M (q 1)) * (((√(q 1 ^ 2 + M ^ 2))⁻¹ : ℝ) : ℂ))) * (S (q 2) * Complex.exp (Complex.I * m * q 3))) p = 0 :=
  fun _ hr hsin => extremal_wave hM om m lam hu hr hsin hS (hs _ hsin)

end RH.GravityLaw.Greybody
