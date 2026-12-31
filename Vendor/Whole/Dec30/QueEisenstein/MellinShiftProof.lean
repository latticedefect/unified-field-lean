import Vendor.Whole.Dec30.QueEisenstein.ContourPieces
import Vendor.Whole.Dec30.WaveSystem.TrackG1.ContourGen

/-!
# `MellinShift`: the unfolded Eisenstein test moved to the critical line

**`mellinShift_of_zeta : ZetaInvBound → MellinShift`.** For every Hecke wave `ψ` and smooth profile `h`: the line integrand
`M h(−½ − it) R(½ + it)/Λ(1 + 2it)` is integrable, and
`∫₀^∞ y⁻² h(y) F(y) dy = ‖ψ‖² (area)⁻¹ ∫₀^∞ y⁻² h(y) dy + (1/π) ∫ M h(−½ − it) R(½ + it)/Λ(1 + 2it) dt`.
The steps: Mellin inversion of `h` on `Re w = 2` and Fubini (`unfolded_eq_line`), the unfolding at complex `w`
(`Ic_eq_rsR`), and the tree's contour lemma `RH.WaveSystem.TrackG1.contour_gen` from `Re w = 2` to `Re w = ½`, past the one
pole at `w = 1` whose residue is the mean (`residue_main_term`, through `Fc_sub_pole`). `ZetaInvBound` is discharged from the
proved Riemann hypothesis in `MellinShiftRH.lean`.

**Hits used by name.** `MellinShift`, `lineIntegrand`, `unfolded`, `profMean` (`AfterSymSq.lean`);
`RH.WaveSystem.TrackG1.contour_gen`, `tendsto_horizontal` (`TrackG1/ContourGen.lean`); `RH.WaveSystem.TrackD2.integrable_hhat_line`;
`Fc`, `Fc_of_ne`, `differentiableAt_Fc`, `resA`, `Fc_sub_pole`, `norm_Fc_le` (`ContourPieces.lean`); `Zf`, `ZetaInvBound`
(`SymSqStrip.lean`); `Ic_eq_rsR`, `norm_rsR_div_le` (`ComplexUnfold.lean`); `unfolded_eq_line` (`LineFubini.lean`);
`profOf`, `mellin_eq_hhat`, `hhat_one_eq` (`MellinProfile.lean`).

**New.** `continuous_Fc_line`, `integrable_Fc_two`, `integrable_Fc_half`, **`mellinShift_of_zeta`**.

**What it teaches.** In number theory: the Eisenstein test of a wave is exactly its Rankin–Selberg residue (the mean, weight
`‖ψ‖²/area`) plus the symmetric square integrated along the critical line against the profile's Mellin transform; nothing
else is crossed, because `Λ(2w)` has no zero on `Re w ≥ ½` and its pole at `w = ½` kills the integrand there. In physics:
the coarse-grained density of a stationary state of the billiard, read in the height of the cusp, is the uniform (Liouville)
density plus an interference term carried by the continuous spectrum `¼ + t²` of the scattering channel.
-/

set_option autoImplicit false

noncomputable section

namespace RH.QueEisenstein

open MeasureTheory Set Filter Complex Asymptotics RH.BilliardBound RH.GravityLaw.LimitsAreAreaProof RH.WaveSystem
open scoped ENNReal Topology Real

variable {ψ : ℂ → ℂ} {s : ℂ} {lam : ℕ → ℂ}

theorem continuous_Fc_line (hw : HeckeWave ψ s lam) (P : Profile) {x : ℝ} (hx : 1 / 2 ≤ x) (hx1 : x ≠ 1) :
    Continuous fun y : ℝ => Fc hw P ((x : ℂ) + y * I) := by
  refine continuous_iff_continuousAt.2 fun y => ?_
  have hne : (x : ℂ) + y * I ≠ 1 := fun h => hx1 (by have := congrArg Complex.re h; simpa using this)
  have hf : Continuous fun y : ℝ => (x : ℂ) + y * I := by fun_prop
  exact (differentiableAt_Fc hw P (by simpa using hx) hne).continuousAt.comp (f := fun y : ℝ => (x : ℂ) + y * I)
    hf.continuousAt

theorem integrable_Fc_two (hw : HeckeWave ψ s lam) (P : Profile) :
    Integrable fun y : ℝ => Fc hw P (((2 : ℝ) : ℂ) + y * I) := by
  set I₂ : ℝ := ∫ y in Ioi (0 : ℝ), y ^ ((2 : ℝ) - 2) * Fr ψ y
  refine ((TrackD2.integrable_hhat_line P 2).norm.mul_const I₂).mono'
    (continuous_Fc_line hw P (by norm_num) (by norm_num)).aestronglyMeasurable (ae_of_all _ fun y => ?_)
  have hne : ((2 : ℝ) : ℂ) + y * I ≠ 1 / 2 := fun h => by
    have := congrArg Complex.re h; simp at this; norm_num at this
  have hr := norm_rsR_div_le hw (w := ((2 : ℝ) : ℂ) + y * I) (by simp)
  have hre : (((2 : ℝ) : ℂ) + y * I).re = 2 := by simp
  rw [hre] at hr
  rw [Fc_of_ne hw P hne, norm_mul, norm_mul, Complex.norm_ofNat, Zf]
  have h0 : 0 ≤ ‖hhat P (((2 : ℝ) : ℂ) + y * I)‖ := norm_nonneg _
  change _ ≤ I₂ / 2 at hr
  exact mul_le_mul_of_nonneg_left (by linarith) h0

theorem integrable_Fc_half (hw : HeckeWave ψ s lam) (P : Profile) (hζ : ZetaInvBound) :
    Integrable fun y : ℝ => Fc hw P (((1 / 2 : ℝ) : ℂ) + y * I) := by
  obtain ⟨K, hK, hb⟩ := norm_Fc_le hw P hζ
  have hc := continuous_Fc_line hw P (x := 1 / 2) le_rfl (by norm_num)
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := (-1 : ℝ)) (b := 1)).exists_bound_of_continuousOn hc.continuousOn
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0 (by norm_num))
  refine ((integrable_inv_one_add_sq.const_mul (K + 2 * M))).mono' hc.aestronglyMeasurable (ae_of_all _ fun y => ?_)
  have hy2 : 0 < 1 + y ^ 2 := by positivity
  rw [← div_eq_mul_inv]
  by_cases hy : 1 ≤ |y|
  · exact (hb (1 / 2) ⟨le_rfl, by norm_num⟩ y hy).trans (div_le_div_of_nonneg_right (by linarith) hy2.le)
  · push Not at hy
    have hmem : y ∈ Icc (-1 : ℝ) 1 := ⟨by linarith [neg_abs_le y], by linarith [le_abs_self y]⟩
    have h1 := hM y hmem
    have hy1 : y ^ 2 ≤ 1 := by nlinarith [sq_abs y, abs_nonneg y]
    rw [le_div_iff₀ hy2]
    nlinarith

/-- **`MellinShift`, given a polynomial bound for `1/ζ` on `1 ≤ Re s ≤ 2`.** -/
theorem mellinShift_of_zeta (hζ : ZetaInvBound) : MellinShift := by
  intro ψ s lam hw h hs
  set P := profOf h hs with hP
  obtain ⟨K, hK, hb⟩ := norm_Fc_le hw P hζ
  have hH := TrackG1.tendsto_horizontal (Fc hw P) (σ := 2) (by norm_num) (T₀ := 1) (K := K)
    (fun x hx y hy => hb x hx y hy)
  have hcont := TrackG1.contour_gen (Fc hw P) (resA ψ P) (σ := 2) (by norm_num)
    (fun s hs h1 => differentiableAt_Fc hw P hs h1) (Fc_sub_pole hw P) (integrable_Fc_two hw P)
    (integrable_Fc_half hw P hζ) hH
  have hl2 : ∀ y : ℝ, hhat P (((2 : ℝ) : ℂ) + y * I) * Ic ψ (((2 : ℝ) : ℂ) + y * I) =
      Fc hw P (((2 : ℝ) : ℂ) + y * I) := by
    intro y
    have hne : ((2 : ℝ) : ℂ) + y * I ≠ 1 / 2 := fun h => by
      have := congrArg Complex.re h; simp at this; norm_num at this
    rw [Fc_of_ne hw P hne, Ic_eq_rsR hw (by simp), Zf]; ring
  have hlh : ∀ y : ℝ, y ≠ 0 → Fc hw P (((1 / 2 : ℝ) : ℂ) + y * I) = 2 * lineIntegrand hw h y := by
    intro y hy
    have hne : ((1 / 2 : ℝ) : ℂ) + y * I ≠ 1 / 2 := fun h => hy (by
      have := congrArg Complex.im h; simpa using this)
    rw [Fc_of_ne hw P hne, lineIntegrand, mellin_eq_hhat hs, Zf, ← hP,
      show (1 : ℂ) + 2 * y * I = 2 * (((1 / 2 : ℝ) : ℂ) + y * I) by push_cast; ring]
    push_cast; ring
  have hae : (fun y : ℝ => Fc hw P (((1 / 2 : ℝ) : ℂ) + y * I)) =ᵐ[volume] fun y => 2 * lineIntegrand hw h y := by
    filter_upwards [compl_mem_ae_iff.2 (measure_singleton (0 : ℝ))] with y hy
    exact hlh y hy
  have hIL : Integrable (lineIntegrand hw h) := by
    refine (((integrable_Fc_half hw P hζ).congr hae).const_mul (1 / 2 : ℂ)).congr (ae_of_all _ fun y => ?_)
    simp only; ring
  refine ⟨hIL, ?_⟩
  rw [unfolded_eq_line hw hs (σ := 2) (by norm_num), ← hP, integral_congr_ae (ae_of_all _ hl2), hcont,
    integral_congr_ae hae, integral_const_mul, resA, hP, hhat_one_eq hs]
  push_cast
  field_simp

end RH.QueEisenstein
