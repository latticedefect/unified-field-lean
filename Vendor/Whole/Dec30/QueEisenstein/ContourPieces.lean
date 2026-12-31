import Vendor.Whole.Dec30.QueEisenstein.SymSqStrip
import Vendor.Whole.Dec30.QueEisenstein.LineFubini

/-!
# The integrand of the line shift: `F(w) = ĥ(w) · 2R(w)/Λ(2w)`

`Fc` is `ĥ(w)·2Z(w)` with the value `0` at `w = ½` (the limit, `Λ` having its pole at `2w = 1`). This module checks the
hypotheses of the tree's contour lemma `RH.WaveSystem.TrackG1.contour_gen` (`TrackG1/ContourGen.lean`):
* `differentiableAt_Fc`: holomorphic on `Re w ≥ ½` off `w = 1` (at `½` by the removable singularity);
* `Fc_sub_pole`: `F − A/(w − 1) = O(1)` at `1`, `A = ĥ(1) · rsM/area` (`residue_main_term`);
* `norm_Fc_le`: `‖F(x + iy)‖ ≤ K/(1 + y²)` on `½ ≤ x ≤ 2`, `|y| ≥ 1` (`norm_hhat_le_cube` and `Zf_poly`).

**Hits used by name.** `residue_main_term` (`AfterSymSq.lean`); `Zf`, `Zf_poly`, `differentiableAt_Zf`, `tendsto_Zf_half`
(`SymSqStrip.lean`); `norm_hhat_le_cube` (`MellinProfile.lean`); `RH.WaveSystem.TrackD2.differentiable_hhat`; the patterns of
`phiT_differentiableAt_half`, `psiOne_differentiableAt`, `phi_mul_sub_pole` (`TrackD2/PhiStrip.lean`). Mathlib:
`Complex.differentiableOn_compl_singleton_and_continuousAt_iff`, `continuousAt_update_same`, `DifferentiableAt.isBigO_sub`.

**New.** `Fc`, `Fc_of_ne`, `differentiableAt_Fc`, `resA`, `Fc_sub_pole`, `norm_Fc_le`.
-/

set_option autoImplicit false

noncomputable section

namespace RH.QueEisenstein

open MeasureTheory Set Filter Complex Asymptotics RH.BilliardBound RH.GravityLaw.LimitsAreAreaProof RH.WaveSystem
open scoped ENNReal Topology Real

variable {ψ : ℂ → ℂ} {s : ℂ} {lam : ℕ → ℂ}

/-- `F(w) = ĥ(w) · 2Z(w)`, with `F(½) = 0`. -/
def Fc (hw : HeckeWave ψ s lam) (P : Profile) : ℂ → ℂ :=
  Function.update (fun w => hhat P w * (2 * Zf hw w)) (1 / 2) 0

theorem Fc_of_ne (hw : HeckeWave ψ s lam) (P : Profile) {w : ℂ} (h : w ≠ 1 / 2) :
    Fc hw P w = hhat P w * (2 * Zf hw w) := Function.update_of_ne h _ _

theorem Fc_eventuallyEq (hw : HeckeWave ψ s lam) (P : Profile) {w : ℂ} (h : w ≠ 1 / 2) :
    Fc hw P =ᶠ[𝓝 w] fun w => hhat P w * (2 * Zf hw w) := by
  filter_upwards [isOpen_compl_singleton.mem_nhds h] with z hz
  exact Fc_of_ne hw P hz

theorem differentiableAt_F (hw : HeckeWave ψ s lam) (P : Profile) {w : ℂ} (hw1 : 1 / 2 ≤ w.re) (h1 : w ≠ 1)
    (hh : w ≠ 1 / 2) : DifferentiableAt ℂ (fun w => hhat P w * (2 * Zf hw w)) w :=
  (TrackD2.differentiable_hhat P w).mul ((differentiableAt_Zf hw hw1 h1 hh).const_mul 2)

/-- **`F` is holomorphic on `Re w ≥ ½` off `1`.** -/
theorem differentiableAt_Fc (hw : HeckeWave ψ s lam) (P : Profile) {w : ℂ} (hw1 : 1 / 2 ≤ w.re) (h1 : w ≠ 1) :
    DifferentiableAt ℂ (Fc hw P) w := by
  by_cases hh : w = 1 / 2
  · subst hh
    -- near `½`, off `½`: `Λ(2z) ≠ 0` and `z ≠ 0, 1`
    have hev : ∀ᶠ z in 𝓝[≠] (1 / 2 : ℂ), DifferentiableAt ℂ (fun w => hhat P w * (2 * Zf hw w)) z := by
      have hnear : ∀ᶠ z in 𝓝 (1 / 2 : ℂ), z ≠ 0 ∧ z ≠ 1 :=
        (continuousAt_id.eventually_ne (by norm_num)).and (continuousAt_id.eventually_ne (by norm_num))
      filter_upwards [TrackD2.completedZeta_two_mul_ne_near_half, self_mem_nhdsWithin, nhdsWithin_le_nhds hnear]
        with z hz hz' hz01
      have hzh : z ≠ 1 / 2 := hz'
      have h2z0 : 2 * z ≠ 0 := mul_ne_zero two_ne_zero hz01.1
      have h2z1 : 2 * z ≠ 1 := fun h => hzh (by linear_combination h / 2)
      exact (TrackD2.differentiable_hhat P z).mul (((hw.differentiableAt_rsR hz01.1 hz01.2).div
        ((differentiableAt_completedZeta h2z0 h2z1).comp z (differentiableAt_id.const_mul 2)) hz).const_mul 2)
    set U : Set ℂ := {z | z ∈ ({1 / 2} : Set ℂ)ᶜ → DifferentiableAt ℂ (fun w => hhat P w * (2 * Zf hw w)) z}
    have hU : U ∈ 𝓝 (1 / 2 : ℂ) := eventually_nhdsWithin_iff.mp hev
    have hd : DifferentiableOn ℂ (Fc hw P) (U \ {1 / 2}) := by
      rintro z ⟨hzU, hz⟩
      exact ((hzU hz).congr_of_eventuallyEq (Fc_eventuallyEq hw P hz)).differentiableWithinAt
    have hc : ContinuousAt (Fc hw P) (1 / 2) := by
      unfold Fc
      rw [continuousAt_update_same]
      have hh' : Tendsto (hhat P) (𝓝[≠] (1 / 2)) (𝓝 (hhat P (1 / 2))) :=
        ((TrackD2.differentiable_hhat P).continuous.tendsto _).mono_left nhdsWithin_le_nhds
      have := hh'.mul ((tendsto_Zf_half hw).const_mul 2)
      simpa using this
    exact ((Complex.differentiableOn_compl_singleton_and_continuousAt_iff hU).mp ⟨hd, hc⟩).differentiableAt hU
  · exact (differentiableAt_F hw P hw1 h1 hh).congr_of_eventuallyEq (Fc_eventuallyEq hw P hh)

/-- The residue of `F` at `1`: `ĥ(1) · rsM/area`. -/
def resA (ψ : ℂ → ℂ) (P : Profile) : ℂ := hhat P 1 * ((rsM ψ * ((volume : Measure UpperHalfPlane).real tile)⁻¹ : ℝ) : ℂ)

/-- **The simple pole at `1`**: `F − A/(w − 1) = O(1)`. -/
theorem Fc_sub_pole (hw : HeckeWave ψ s lam) (P : Profile) :
    (Fc hw P - fun w => resA ψ P / (w - 1)) =O[𝓝[≠] (1 : ℂ)] (1 : ℂ → ℂ) := by
  set g : ℂ → ℂ := Function.update (fun w => (w - 1) * Fc hw P w) 1 (resA ψ P) with hg
  set U : Set ℂ := {w | 1 / 2 < w.re} with hUdef
  have hU : U ∈ 𝓝 (1 : ℂ) := (isOpen_lt continuous_const Complex.continuous_re).mem_nhds (by simp; norm_num)
  have hd : DifferentiableOn ℂ g (U \ {1}) := by
    rintro z ⟨hzU, hz⟩
    have hz' : z ≠ 1 := hz
    have h := (differentiableAt_id.sub_const 1).mul (differentiableAt_Fc hw P (le_of_lt hzU) hz')
    refine (h.congr_of_eventuallyEq ?_).differentiableWithinAt
    filter_upwards [isOpen_compl_singleton.mem_nhds hz'] with w hw'
    exact Function.update_of_ne hw' _ _
  have hc : ContinuousAt g 1 := by
    rw [hg, continuousAt_update_same, resA]
    have hr := residue_main_term hw
    have hh' : Tendsto (hhat P) (𝓝[≠] 1) (𝓝 (hhat P 1)) :=
      ((TrackD2.differentiable_hhat P).continuous.tendsto _).mono_left nhdsWithin_le_nhds
    refine (hh'.mul hr).congr' ?_
    have h1 : (1 : ℂ) ≠ 1 / 2 := by norm_num
    filter_upwards [nhdsWithin_le_nhds (Fc_eventuallyEq hw P h1)] with w hw'
    rw [hw', Zf]; ring
  have hgd : DifferentiableAt ℂ g 1 :=
    ((Complex.differentiableOn_compl_singleton_and_continuousAt_iff hU).mp ⟨hd, hc⟩).differentiableAt hU
  have hg1 : g 1 = resA ψ P := by simp [hg]
  obtain ⟨c, hcb⟩ := hgd.isBigO_sub.bound
  refine IsBigO.of_bound c ?_
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds hcb] with w hw' hcw
  have hw1 : w ≠ 1 := hw'
  have hs1 : w - 1 ≠ 0 := sub_ne_zero.mpr hw1
  have e : (Fc hw P - fun w => resA ψ P / (w - 1)) w = (g w - g 1) / (w - 1) := by
    rw [hg1]
    simp only [Pi.sub_apply, hg, Function.update_of_ne hw1]
    field_simp
  rw [e, norm_div, Pi.one_apply, norm_one, mul_one, div_le_iff₀ (norm_pos_iff.mpr hs1)]
  exact hcw

/-- **`‖F(x + iy)‖ ≤ K/(1 + y²)`** on `½ ≤ x ≤ 2`, `|y| ≥ 1`. -/
theorem norm_Fc_le (hw : HeckeWave ψ s lam) (P : Profile) (hζ : ZetaInvBound) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ x ∈ Icc (1 / 2 : ℝ) 2, ∀ y : ℝ, 1 ≤ |y| → ‖Fc hw P (x + (y : ℂ) * I)‖ ≤ K / (1 + y ^ 2) := by
  obtain ⟨Ch, hCh, hh⟩ := norm_hhat_le_cube P (1 / 2) 2
  obtain ⟨K, hK, hZ⟩ := Zf_poly hw hζ
  refine ⟨Ch * (2 * K) * 4, by positivity, fun x hx y hy => ?_⟩
  have hne : (x : ℂ) + (y : ℂ) * I ≠ 1 / 2 := fun h => by
    have := congrArg Complex.im h; simp at this; rw [this] at hy; norm_num at hy
  rw [Fc_of_ne hw P hne, norm_mul, norm_mul, Complex.norm_ofNat]
  have h1 := hh x hx y
  have hx1 := hx.1
  have hx2 := hx.2
  have h2 := hZ ((x : ℂ) + (y : ℂ) * I) (by simp; linarith) (by simp; linarith) (by simpa using hy)
  simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re, Complex.I_re, Complex.I_im,
    mul_zero, mul_one, zero_add, add_zero] at h2
  have hy2 : 0 < 1 + y ^ 2 := by positivity
  have hpoly : (1 + |y|) ^ 4 ≤ 4 * (1 + y ^ 2) ^ 2 := by
    have : (1 + |y|) ^ 2 ≤ 2 * (1 + y ^ 2) := by nlinarith [sq_abs y, abs_nonneg y, sq_nonneg (|y| - 1)]
    nlinarith [sq_nonneg ((1 + |y|) ^ 2), pow_le_pow_left₀ (by positivity) this 2]
  calc ‖hhat P (x + y * I)‖ * (2 * ‖Zf hw (x + y * I)‖)
      ≤ Ch / (1 + y ^ 2) ^ 3 * (2 * (K * (1 + |y|) ^ 4)) := by gcongr
    _ ≤ Ch / (1 + y ^ 2) ^ 3 * (2 * (K * (4 * (1 + y ^ 2) ^ 2))) := by gcongr
    _ = Ch * (2 * K) * 4 / (1 + y ^ 2) := by field_simp

end RH.QueEisenstein
