import Vendor.Whole.Dec30.WaveSystem.TrackK1.KosterSlater
import Vendor.Whole.Dec30.WaveSystem.TrackK1.Simple

/-!
# Wave system, Track K1, module 7: the Lax–Phillips spectrum of an opened family is its resonances, with no `hbound`

## Hits used

* `WaveSystem/TrackJ2/Echo.lean`: **`netModel`**, **`netSpectrum`**, **`resonance_of_isEigenZ`** (a nonzero eigenvalue gives a
  root `u = 1/(t λ̄)` of `D_op` outside the circle), **`isEigenZ_of_resonance`** (a root outside the circle gives an eigenvalue
  unless its mirror point `1/(qu)` is a bound state: the hypothesis `hmirror`, J2's `hbound`), `eval_Pz`.
* Modules 5, 5b: **`bound_real`**, **`vacuum_pole`**, **`none_above_vacuum`**, **`below_none_z`**, **`above_none_z`**.

## This module

* **`only_vacuum`**: if `Pz(−1) > 0` and `Pz(1) < 0` (Koster–Slater: `KosterSlater.lean`), every zero of `Pz` in the open disc is
  the vacuum `z = 1/√q`.
* **`isEigenZ_of_resonance_nonreal`**: **with no hypothesis**, every non-real resonance outside the circle is an eigenvalue of the
  compressed wave operator (its mirror is a non-real point of the disc, and bound states are real).
* **`spectrum_resonances`**: at a cell where the edge signs hold, for `λ ≠ 0`,
  `IsEigenZ λ ↔ ∃ u, D_op(u) = 0 ∧ 1/√q < |u| ∧ λ = conj(1/(√q u))`: the shape of `surface_isEigen_iff_zeta`, with no `hbound`.

What it teaches: J2's `hbound` was the question whether some bound state other than the vacuum hides a resonance. The answer is
structural: non-real resonances are never hidden; real ones only at a cell whose band-edge signs admit a second bound state.
-/

set_option autoImplicit false

noncomputable section

namespace RH.WaveSystem.TrackK1

open Polynomial Complex
open scoped ComplexConjugate

namespace Family

variable {ι : Type*} [Fintype ι] [DecidableEq ι] (F : YangMills.HalfStepFamily ι) (hR : F.Ramanujan) (hq : 2 ≤ F.q)
  (c : ι)

include hq in
theorem tq_ne : tq F ≠ 0 := by rw [tq, ofReal_ne_zero]; exact (sqrt_pos F hq).ne'

include hq in
theorem norm_tq : ‖tq F‖ = √(F.q : ℝ) := by
  rw [tq, norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]

include hR hq in
/-- **Only the vacuum is bound** at a cell where `Pz(−1) > 0` and `Pz(1) < 0`. -/
theorem only_vacuum (hneg : 0 < (eval (-1 : ℂ) (TrackJ2.Pz (Bc F) c (tq F))).re)
    (hpos : (eval (1 : ℂ) (TrackJ2.Pz (Bc F) c (tq F))).re < 0) {z : ℂ} (hz : ‖z‖ < 1)
    (h : eval z (TrackJ2.Pz (Bc F) c (tq F)) = 0) : z = (tq F)⁻¹ := by
  have him := bound_real F hR hq c hz h
  have hzx : z = (z.re : ℂ) := Complex.ext rfl (by simp [him])
  rw [hzx] at h ⊢
  have hx1 : |z.re| < 1 := by
    have := Complex.abs_re_le_norm z
    linarith
  rw [abs_lt] at hx1
  have hs := sqrt_pos F hq
  rcases lt_or_ge z.re 0 with h0 | h0
  · exact absurd ⟨z.re, hx1.1, h0, h⟩ (below_none_z F hR hq c hneg)
  rcases lt_trichotomy z.re (1 / √(F.q : ℝ)) with h1 | h1 | h1
  · exact absurd h (none_above_vacuum F hR hq c h0 h1)
  · rw [h1, tq_inv, one_div]
  · exact absurd ⟨z.re, h1, hx1.2, h⟩ (above_none_z F hR hq c hpos)

theorem eval_mirror {u : ℂ} (ht : tq F ≠ 0) :
    RH.OpenEnd.Dop (Bc F) c (tq F ^ 2) (1 / (tq F ^ 2 * u)) = eval (1 / (tq F * u)) (TrackJ2.Pz (Bc F) c (tq F)) := by
  rw [TrackJ2.eval_Pz]
  congr 1
  field_simp

include hq in
theorem mirror_in_disc {u : ℂ} (hout : 1 / √(F.q : ℝ) < ‖u‖) : ‖1 / (tq F * u)‖ < 1 := by
  have hs := sqrt_pos F hq
  have hu : 0 < ‖u‖ := lt_trans (by positivity) hout
  rw [norm_div, norm_one, norm_mul, norm_tq F hq, div_lt_one (mul_pos hs hu)]
  rw [div_lt_iff₀ hs] at hout
  linarith

include hR hq in
/-- **Every non-real resonance is an eigenvalue**, at every cell of every Ramanujan family, with no further hypothesis. -/
theorem isEigenZ_of_resonance_nonreal {u : ℂ} (hu : RH.OpenEnd.Dop (Bc F) c (F.q : ℂ) u = 0)
    (hout : 1 / √(F.q : ℝ) < ‖u‖) (him : (1 / (tq F * u)).im ≠ 0) :
    (TrackJ2.netModel (Bc F) c (tq F)).IsEigenZ (conj (1 / (tq F * u))) := by
  have ht := tq_ne F hq
  refine TrackJ2.isEigenZ_of_resonance (Bc F) c (tq F) ht (by rwa [tq_sq]) (by rwa [norm_tq F hq]) ?_
  rw [eval_mirror F c ht]
  exact fun h0 => him (bound_real F hR hq c (mirror_in_disc F hq hout) h0)

include hR hq in
/-- **The spectrum is the resonances**, at a cell where the edge signs hold: no `hbound`. -/
theorem spectrum_resonances (hneg : 0 < (eval (-1 : ℂ) (TrackJ2.Pz (Bc F) c (tq F))).re)
    (hpos : (eval (1 : ℂ) (TrackJ2.Pz (Bc F) c (tq F))).re < 0) {lam : ℂ} (h0 : lam ≠ 0) :
    (TrackJ2.netModel (Bc F) c (tq F)).IsEigenZ lam ↔
      ∃ u : ℂ, RH.OpenEnd.Dop (Bc F) c (F.q : ℂ) u = 0 ∧ 1 / √(F.q : ℝ) < ‖u‖ ∧ lam = conj (1 / (tq F * u)) := by
  have ht := tq_ne F hq
  have hw : conj lam ≠ 0 := by rwa [Ne, map_eq_zero]
  constructor
  · intro h
    obtain ⟨hD, hout⟩ := TrackJ2.resonance_of_isEigenZ (Bc F) c (tq F) ht h h0
    rw [tq_sq] at hD
    rw [norm_tq F hq] at hout
    refine ⟨_, hD, hout, ?_⟩
    have e : 1 / (tq F * ((tq F)⁻¹ * (conj lam)⁻¹)) = conj lam := by field_simp
    rw [e, Complex.conj_conj]
  · rintro ⟨u, hu, hout, rfl⟩
    refine TrackJ2.isEigenZ_of_resonance (Bc F) c (tq F) ht (by rwa [tq_sq]) (by rwa [norm_tq F hq]) ?_
    rw [eval_mirror F c ht]
    intro h1
    have hv := only_vacuum F hR hq c hneg hpos (mirror_in_disc F hq hout) h1
    have hu1 : u = 1 := by
      have hu0 : u ≠ 0 := by rintro rfl; rw [norm_zero] at hout; exact absurd hout (not_lt.2 (by positivity))
      field_simp at hv
      linear_combination -hv
    apply vacuum_pole F hR hq c
    rw [TrackJ2.eval_Pz, tq_sq, inv_mul_cancel₀ ht, ← hu1, hu]

end Family

end RH.WaveSystem.TrackK1
