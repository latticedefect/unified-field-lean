import Vendor.Whole.Dec24.GravityLaw.Greybody.Whiting.HorizonEnd
import Vendor.Whole.Dec24.GravityLaw.Greybody.Whiting.InfinityEnd
import Vendor.Whole.Dec24.GravityLaw.Greybody.Whiting.Ends
import Vendor.Whole.Dec24.GravityLaw.Greybody.HoleArea

/-!
# Mode stability of the Kerr hole on the real axis, for the scalar wave

`Line.lean` left one named hypothesis, `NoMode`, and `Greybody.lean` could discharge it only off the superradiant band, where the
flux identity has a sign (`hole_noMode`). On the band `ω (ω − mΩ₊) < 0` the flux identity allows a solution that is ingoing at the
horizon and outgoing at infinity. This file proves there is none, for every hole with `0 ≤ a < M` and every real `ω ≠ 0`,
`ω ≠ mΩ₊`, real `m` and real `lam`. The equation is that of the scalar wave (spin 0), `Bogoliubov.kerr_mode`:

* `hole_noMode_all`: `NoMode (Qx M a om m lam) om (om − m Ω₊)`.
* `hole_mode_eq_zero`: such a solution is identically zero.
* `hole_wronskian_ne_zero`: the same in its plainest form. A solution that is ingoing at the horizon and a solution that is outgoing
  at infinity, each with unit amplitude, both exist (`hole_ingoing`, `hole_outgoing`) and their Wronskian is not zero at any point:
  they are never proportional.

The proof is Whiting's integral transformation, in the form of Andersson, Ma, Paganini and Whiting (arXiv:1607.02759), in the
folder `Whiting/`:

1. `Kernel.lean`: the kernel and the kernel identity. The transformed equation is the tree's radial equation with `K²` replaced
   by `K̃² = ω² (x² − r₋²)² + (4ωK₋/d)(x − r₋)² (x − r₊)`, whose horizon value `(2Mωd)²` is positive whatever the sign of
   `ω − mΩ₊`: the transformed problem has no band.
2. `HolomorphicODE.lean`, `HorizonEnd.lean`: a solution on the line continues to a convex domain of the complex `r`-plane that
   contains the contour `r₊ + i t` (`exists_continued`), and at the horizon end of the contour it keeps the ingoing form, with an
   amplitude `L` that vanishes only if `T` does (`horizon_limits`).
3. `InfinityEnd.lean`: if the solution is outgoing at infinity it is bounded by `C t^N e^{−ωt}` along the contour (`contour_decay`).
4. `Transform.lean`: the integral of the kernel against the mode on the contour converges, and in the tortoise coordinate it solves
   the transformed equation on the line (`transform_solves`).
5. `Ends.lean`: the transformed solution is one ingoing plane wave at the horizon, of frequency `dω/r₊ > 0`, and one outgoing wave
   at infinity, with a logarithmic phase and amplitude a nonzero constant times `L`; the flux identity with a phase
   (`flux_identityP`) then has a sign and gives `L = 0` (`contourMode_eq_zero`).

The structure `ContourMode` is the hypothesis of a proof by contradiction: every one has `L = 0` by `contourMode_eq_zero`, so the
theorems that assume one are steps of the argument, not facts about a function that exists. Each half of the structure is met by a
nonzero solution: `horizon_limits` by the ingoing one, `contour_decay` by the outgoing one.

Here: the join (`exists_contourMode`, `hole_noMode_pos`), the case `ω < 0` by conjugation (`hole_noMode_all`), and what follows for
the hole with no hypothesis left:

* `exists_hole_scattering_all`, `hole_coeff_all`, `hole_coeff_unique_all`: for every mode with `ω ≠ 0`, `ω ≠ mΩ₊` the scattering
  solution exists and its coefficients are `holeR`, `holeT`, uniquely.
* `holeT_ne_zero`, `greybody_eq_all`.
* `holeR_gt_one`: on the band `0 < ω < mΩ₊` the reflection coefficient of the hole has `|holeR| > 1`. `holeR_lt_one`: above the
  threshold `|holeR| < 1`. `greybody_neg_on_band`.
* `hole_area_increases_all`: the derivative of the area along `absorbed` (what the hole takes of a wave of unit incident energy, a
  definition in `HoleArea.lean`), with the hole's own coefficient, is positive for any such mode.

What is not here: the Teukolsky equation for spin `±1`, `±2` (electromagnetic and gravitational waves); complex frequencies
(Whiting's original theorem, `Im ω > 0`); the extremal hole `a = M`, where `d = 0` and this
transformation does not apply (`Extremal.lean` keeps `NoModeP` as a hypothesis on its band); the threshold `ω = mΩ₊`; `ω = 0`.

On the proof path: this removes the hypothesis `NoMode` from `Greybody.lean` for `a < M`.
-/

set_option autoImplicit false

noncomputable section

namespace RH.GravityLaw.Greybody

open Filter Topology Set Complex
open scoped ComplexConjugate
open RH.KerrComplexTime (omp kp)
open RH.BilliardBound (wron)
open RH.FabricEntropy (area angMom)
open RH.GravityLaw.Horizon (spin)

variable {M a om m lam : ℝ} {R T : ℂ} {u u' : ℝ → ℂ}

/-! ## The join -/

/-- **A mode on the line gives a mode on the contour.** For `0 ≤ a < M`, `ω > 0`, `ω ≠ mΩ₊`: a solution that is ingoing at the
horizon with amplitude `T` and outgoing at infinity gives a `ContourMode` whose horizon amplitude `L` vanishes only if `T` does. -/
theorem Whiting.exists_contourMode (ha : 0 ≤ a) (h : a < M) (hom : 0 < om) (hq : om - m * omp M a ≠ 0) {T B : ℂ}
    (hu : Solves (Qx M a om m lam) u u') (hm : Asymp atBot (om - m * omp M a) T 0 u u') (hp : Asymp atTop om 0 B u u') :
    ∃ (L : ℂ) (Rc Pc : ℝ → ℂ), Whiting.ContourMode M a om m lam L Rc Pc ∧ (L = 0 → T = 0) := by
  obtain ⟨Rh, Ph, hc⟩ := Whiting.exists_continued ha h om m lam hu
  obtain ⟨L, hL, h1, h2, h3⟩ := Whiting.horizon_limits ha h hq hc hm
  obtain ⟨C, N, hd⟩ := Whiting.contour_decay ha h hom hc hp
  refine ⟨L, fun t => Rh (Whiting.cpt M a t), fun t => Ph (Whiting.cpt M a t), ⟨?_, ?_, h1, h2, h3, ⟨C, N, hd⟩⟩, hL⟩
  · intro t ht; exact (hc.contour_ode ha h ht).1
  · intro t ht; exact (hc.contour_ode ha h ht).2

/-- **No mode for positive frequency**, on the band and off it: `0 ≤ a < M`, `ω > 0`, `ω ≠ mΩ₊`. -/
theorem hole_noMode_pos (ha : 0 ≤ a) (h : a < M) (hom : 0 < om) (hq : om - m * omp M a ≠ 0) (lam : ℝ) :
    NoMode (Qx M a om m lam) om (om - m * omp M a) := by
  intro u u' T B hu hm hp
  obtain ⟨L, Rc, Pc, hc, hL⟩ := Whiting.exists_contourMode ha h hom hq hu hm hp
  exact hL (Whiting.contourMode_eq_zero ha h hom hc)

/-! ## Negative frequency -/

/-- The radial coefficient does not change under `(ω, m) ↦ (−ω, −m)`. -/
theorem Qx_neg (M a om m lam : ℝ) : Qx M a (-om) (-m) lam = Qx M a om m lam := by
  funext x; unfold Qx Qr; ring

/-- A wave of frequency `−p` is a wave of frequency `p` with the two amplitudes exchanged. -/
theorem asymp_neg {l : Filter ℝ} {p : ℝ} {A B : ℂ} : Asymp l (-p) A B u u' ↔ Asymp l p B A u u' := by
  have e1 : wave (-p) A B = wave p B A := by
    funext x; simp only [wave, neg_neg]; ring
  have e2 : wave' (-p) A B = wave' p B A := by
    funext x; simp only [wave', neg_neg]; push_cast; ring
  unfold Asymp
  rw [e1, e2]

/-- **Mode stability on the real axis, for the scalar wave.** For `0 ≤ a < M`, real `ω ≠ 0` with `ω ≠ mΩ₊`, real `m` and `lam`: a
solution of the radial equation that is purely ingoing at the horizon and purely outgoing at infinity has ingoing amplitude zero. -/
theorem hole_noMode_all (ha : 0 ≤ a) (h : a < M) (hom : om ≠ 0) (hq : om - m * omp M a ≠ 0) (lam : ℝ) :
    NoMode (Qx M a om m lam) om (om - m * omp M a) := by
  rcases lt_or_gt_of_ne hom with hneg | hpos
  · intro u u' T B hu hm hp
    have hu' : Solves (Qx M a (-om) (-m) lam) (fun x => conj (u x)) (fun x => conj (u' x)) := by
      rw [Qx_neg]; exact hu.conj
    have e : -om - -m * omp M a = -(om - m * omp M a) := by ring
    have hq' : -om - -m * omp M a ≠ 0 := by rw [e]; exact neg_ne_zero.2 hq
    have hm' : Asymp atBot (-om - -m * omp M a) (conj T) 0 (fun x => conj (u x)) (fun x => conj (u' x)) := by
      rw [e, asymp_neg]
      simpa using hm.conj
    have hp' : Asymp atTop (-om) 0 (conj B) (fun x => conj (u x)) (fun x => conj (u' x)) := by
      rw [asymp_neg]
      simpa using hp.conj
    have := hole_noMode_pos ha h (neg_pos.2 hneg) hq' lam _ _ _ _ hu' hm' hp'
    simpa using this
  · exact hole_noMode_pos ha h hpos hq lam

/-- **A mode is zero**: under the same hypotheses the solution vanishes identically. -/
theorem hole_mode_eq_zero (ha : 0 ≤ a) (h : a < M) (hom : om ≠ 0) (hq : om - m * omp M a ≠ 0) {T B : ℂ}
    (hu : Solves (Qx M a om m lam) u u') (hm : Asymp atBot (om - m * omp M a) T 0 u u') (hp : Asymp atTop om 0 B u u')
    (x : ℝ) : u x = 0 ∧ u' x = 0 := by
  have hT : T = 0 := hole_noMode_all ha h hom hq lam u u' T B hu hm hp
  rw [hT] at hm
  exact eq_zero_of_asymp_atBot (Qx_continuous ha h om m lam) (Qx_integrableOn_Iic ha h om m lam) hq hu hm x

/-- **The solution that is purely outgoing at infinity exists**, with unit amplitude: `0 ≤ a < M`, `ω ≠ 0`. -/
theorem hole_outgoing (ha : 0 ≤ a) (h : a < M) (m lam : ℝ) (hom : om ≠ 0) :
    ∃ g g' : ℝ → ℂ, Solves (Qx M a om m lam) g g' ∧ Asymp atTop om 0 1 g g' :=
  exists_jost_atTop (Qx_continuous ha h om m lam) hom (Qx_integrableOn_Ici ha h om m lam) 0 1

/-- **The two distinguished solutions are never proportional.** For `0 ≤ a < M`, `ω ≠ 0`, `ω ≠ mΩ₊`: if `f` is ingoing at the horizon
with unit amplitude and `g` is outgoing at infinity with unit amplitude, their Wronskian is not zero at any point. -/
theorem hole_wronskian_ne_zero (ha : 0 ≤ a) (h : a < M) (hom : om ≠ 0) (hq : om - m * omp M a ≠ 0) {f f' g g' : ℝ → ℂ}
    (hf : Solves (Qx M a om m lam) f f') (hfm : Asymp atBot (om - m * omp M a) 1 0 f f')
    (hg : Solves (Qx M a om m lam) g g') (hgp : Asymp atTop om 0 1 g g') (x : ℝ) : wron f f' g g' x ≠ 0 := by
  obtain ⟨f₀, f₀', A, B, hf₀, hm₀, hp₀, -⟩ := hole_ingoing ha h lam hom hq
  have h0 : Asymp atBot (om - m * omp M a) 0 0 (fun y => f y - f₀ y) (fun y => f' y - f₀' y) := by
    simpa using hfm.sub hm₀
  have hz := eq_zero_of_asymp_atBot (Qx_continuous ha h om m lam) (Qx_integrableOn_Iic ha h om m lam) hq (hf.sub hf₀) h0 x
  have h1 : f x = f₀ x := sub_eq_zero.1 hz.1
  have h2 : f' x = f₀' x := sub_eq_zero.1 hz.2
  have hA : A ≠ 0 := by
    intro hA0
    rw [hA0] at hp₀
    exact one_ne_zero (hole_noMode_all ha h hom hq lam f₀ f₀' 1 B hf₀ hm₀ hp₀)
  have hW : wron f₀ f₀' g g' x = 2 * I * om * A := by
    have t := wron_tendsto hp₀ hgp
    have c := tendsto_nhds_unique (t.congr fun y => wron_const hf₀ hg y x) tendsto_const_nhds
    rw [← c]; ring
  have e : wron f f' g g' x = wron f₀ f₀' g g' x := by
    unfold wron; rw [h1, h2]
  rw [e, hW]
  simp [hom, hA]

/-! ## The hole, with no hypothesis left -/

/-- **Every mode has a scattering solution**: `0 ≤ a < M`, `ω ≠ 0`, `ω ≠ mΩ₊`. -/
theorem exists_hole_scattering_all (ha : 0 ≤ a) (h : a < M) (hom : om ≠ 0) (hq : om - m * omp M a ≠ 0) (lam : ℝ) :
    ∃ (R T : ℂ) (u u' : ℝ → ℂ), IsHoleScattering M a om m lam R T u u' :=
  exists_hole_scattering_of_noMode ha h hom hq (hole_noMode_all ha h hom hq lam)

/-- **`holeR`, `holeT` are the coefficients of a scattering solution**, for every such mode. -/
theorem hole_coeff_all (ha : 0 ≤ a) (h : a < M) (hom : om ≠ 0) (hq : om - m * omp M a ≠ 0) (lam : ℝ) :
    ∃ u u' : ℝ → ℂ, IsHoleScattering M a om m lam (holeR M a om m lam) (holeT M a om m lam) u u' :=
  hole_coeff ha h hom hq (hole_noMode_all ha h hom hq lam)

/-- **And every scattering solution has them.** -/
theorem hole_coeff_unique_all (ha : 0 ≤ a) (h : a < M) (hom : om ≠ 0) (hq : om - m * omp M a ≠ 0)
    (hs : IsHoleScattering M a om m lam R T u u') : R = holeR M a om m lam ∧ T = holeT M a om m lam :=
  hole_coeff_unique hom (hole_noMode_all ha h hom hq lam) hs

/-- The transmission coefficient of the hole is not zero, for `0 ≤ a < M`, `ω ≠ 0`, `ω ≠ mΩ₊`. -/
theorem holeT_ne_zero (ha : 0 ≤ a) (h : a < M) (hom : om ≠ 0) (hq : om - m * omp M a ≠ 0) (lam : ℝ) :
    holeT M a om m lam ≠ 0 := by
  obtain ⟨v, v', hs⟩ := hole_coeff_all ha h hom hq lam
  exact hole_T_ne_zero ha h hom hq hs

/-- The greybody factor is `((ω − mΩ₊)/ω) |holeT|²`, for every such mode. -/
theorem greybody_eq_all (ha : 0 ≤ a) (h : a < M) (hom : om ≠ 0) (hq : om - m * omp M a ≠ 0) (lam : ℝ) :
    greybody M a om m lam = (om - m * omp M a) / om * ‖holeT M a om m lam‖ ^ 2 :=
  greybody_eq ha h hom hq (hole_noMode_all ha h hom hq lam)

/-- **Superradiance of the hole**: on the band `0 < ω < mΩ₊` its reflection coefficient has modulus greater than one. -/
theorem holeR_gt_one (ha : 0 ≤ a) (h : a < M) (hom : 0 < om) (hband : om < m * omp M a) (lam : ℝ) :
    1 < ‖holeR M a om m lam‖ := by
  have hq : om - m * omp M a ≠ 0 := (sub_neg.2 hband).ne
  obtain ⟨v, v', hs⟩ := hole_coeff_all ha h hom.ne' hq lam
  exact (hole_norm_R ha h hom hq hs).2.2 hband

/-- Above the threshold, `mΩ₊ < ω` with `ω > 0`, it has modulus less than one. -/
theorem holeR_lt_one (ha : 0 ≤ a) (h : a < M) (hom : 0 < om) (habove : m * omp M a < om) (lam : ℝ) :
    ‖holeR M a om m lam‖ < 1 := by
  have hq : om - m * omp M a ≠ 0 := (sub_pos.2 habove).ne'
  obtain ⟨v, v', hs⟩ := hole_coeff_all ha h hom.ne' hq lam
  exact (hole_norm_R ha h hom hq hs).1.2 habove

/-- On the band `0 < ω < mΩ₊` the greybody factor `1 − |holeR|²` is negative. Read through `absorbed`, the hole gives energy to the
wave. -/
theorem greybody_neg_on_band (ha : 0 ≤ a) (h : a < M) (hom : 0 < om) (hband : om < m * omp M a) (lam : ℝ) :
    greybody M a om m lam < 0 := by
  have h1 := holeR_gt_one ha h hom hband lam
  unfold greybody
  nlinarith [norm_nonneg (holeR M a om m lam)]

/-- **The area of the hole increases strictly** under the scattering of any mode with `ω ≠ 0`, `ω ≠ mΩ₊`: the derivative of the area
along `absorbed`, taken with the hole's own coefficient `holeR`, is positive. -/
theorem hole_area_increases_all (ha : 0 ≤ a) (h : a < M) (hom : om ≠ 0) (hq : om - m * omp M a ≠ 0) (lam : ℝ) :
    0 < fderiv ℝ (fun y : ℝ × ℝ => area y.1 (spin y)) (M, angMom M a) (absorbed om m (holeR M a om m lam)) := by
  obtain ⟨v, v', hs⟩ := hole_coeff_all ha h hom hq lam
  exact hole_area_increases ha h hom hq hs

end RH.GravityLaw.Greybody
