import Vendor.Whole.Dec30.QueEisenstein.RankinGrowth
import Vendor.Whole.Dec30.WaveSystem.TrackD2.PhiStrip

/-!
# The symmetric square divided by `Λ(2w)` on the strip `½ ≤ Re w ≤ 2`

`Z(w) = R(w)/Λ(2w)` (`Zf`), the continued Rankin–Selberg function over the completed zeta function at `2w`, which is
`ζ(w) L(w, Sym² ψ)/ζ(2w)` times archimedean factors. From `‖W‖ ≤ C(1 + ‖u‖)^5` (`rsW_poly`) and `Z = W/(u(u − 1)ζ(2u))`
(`rsW_eq_right`): `‖Z(w)‖ ≤ K (1 + |Im w|)^4` for `|Im w| ≥ 1`, given a polynomial bound for `1/ζ` on `1 ≤ Re s ≤ 2`
(`ZetaInvBound`, which `RH.PrimeErrors.inv_zeta_bound` supplies from the proved Riemann hypothesis, `MellinShiftRH.lean`).
Near `w = ½`: `Λ(2w)` has a pole, so `Z(w) → 0` (`tendsto_Zf_half`).

**Hits used by name.** `rsW_poly`, `rsW_eq_right` (`RankinGrowth.lean`, `RankinEdges.lean`); `completedZeta_two_mul_ne`
(`ComplexUnfold.lean`); the pattern of `RH.WaveSystem.TrackD2.completedZeta_two_mul_ne_near_half` (`TrackD2/PhiStrip.lean`);
`P2MW…Zeta23.RvM.norm_riemannZeta_ge_of_two_le_re`, `one_third_lt_two_sub_pi_sq_div_six`; `HeckeWave.differentiableAt_rsR`.
Mathlib: `completedRiemannZeta_residue_one`, `differentiableAt_completedZeta`.

**New.** `Zf`, `ZetaInvBound`, **`Zf_poly`**, `differentiableAt_Zf`, `tendsto_two_mul_half`, **`tendsto_Zf_half`**.
-/

set_option autoImplicit false

noncomputable section

namespace RH.QueEisenstein

open MeasureTheory Set Filter Complex RH.BilliardBound RH.GravityLaw.LimitsAreAreaProof
open scoped ENNReal Topology Real

variable {ψ : ℂ → ℂ} {s : ℂ} {lam : ℕ → ℂ}

/-- `Z(w) = R(w)/Λ(2w)`. -/
def Zf (hw : HeckeWave ψ s lam) (w : ℂ) : ℂ := hw.rsR w / completedRiemannZeta (2 * w)

/-- The `1/ζ` bound on `1 ≤ Re s ≤ 2`, in the shape of `RH.PrimeErrors.inv_zeta_bound` at `δ = ½`, `ε = 1`. -/
def ZetaInvBound : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ s : ℂ, 1 / 2 + 1 / 2 ≤ s.re → s.re ≤ 2 → s ≠ 1 →
    ‖(riemannZeta s)⁻¹‖ ≤ C * (1 + |s.im|) ^ (1 : ℝ)

/-- **`‖Z(w)‖ ≤ K (1 + |Im w|)^4`** on `½ ≤ Re w ≤ 2`, `|Im w| ≥ 1`. -/
theorem Zf_poly (hw : HeckeWave ψ s lam) (hζ : ZetaInvBound) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ u : ℂ, 1 / 2 ≤ u.re → u.re ≤ 2 → 1 ≤ |u.im| → ‖Zf hw u‖ ≤ K * (1 + |u.im|) ^ 4 := by
  obtain ⟨Cw, hCw⟩ := rsW_poly hw
  obtain ⟨Cz, hCz0, hCz⟩ := hζ
  set C₁ : ℝ := max Cw 0 with hC₁
  refine ⟨C₁ * 3 ^ 5 * (2 * Cz + 3) * 4, by positivity, fun u hu1 hu2 ht => ?_⟩
  set t : ℝ := |u.im| with htdef
  have ht0 : 0 ≤ t := abs_nonneg _
  have hu1' : u ≠ 1 := fun h => by rw [htdef, h] at ht; norm_num at ht
  have hn1 : t ≤ ‖u‖ := Complex.abs_im_le_norm u
  have hn2 : t ≤ ‖u - 1‖ := by
    have := Complex.abs_im_le_norm (u - 1); simpa [htdef] using this
  have hnu : ‖u‖ ≤ 2 + t := by
    refine (Complex.norm_le_abs_re_add_abs_im u).trans ?_
    rw [abs_of_nonneg (by linarith)]; linarith
  have hζu : ‖(riemannZeta (2 * u))⁻¹‖ ≤ (2 * Cz + 3) * (1 + t) := by
    by_cases hre : (2 * u).re ≤ 2
    · have h2u : (2 * u).re = 2 * u.re := by simp
      have hne : 2 * u ≠ 1 := fun h => by
        have := congrArg Complex.im h; simp at this; rw [htdef, this] at ht; norm_num at ht
      have h := hCz (2 * u) (by rw [h2u]; linarith) hre hne
      rw [Real.rpow_one] at h
      have him : |(2 * u).im| = 2 * t := by simp [htdef, abs_mul]
      rw [him] at h
      refine h.trans ?_
      nlinarith
    · push Not at hre
      have hz := P2MW.S_Zeta23_WeilEF_zeta_logDeriv_partial_fraction.Zeta23.RvM.norm_riemannZeta_ge_of_two_le_re
        hre.le
      have h3 := P2MW.S_Zeta23_WeilEF_zeta_logDeriv_partial_fraction.Zeta23.RvM.one_third_lt_two_sub_pi_sq_div_six
      have hpos : 0 < ‖riemannZeta (2 * u)‖ := by linarith
      rw [norm_inv]
      calc ‖riemannZeta (2 * u)‖⁻¹ ≤ 3 := by
            rw [inv_le_comm₀ hpos (by norm_num)]; linarith
        _ ≤ (2 * Cz + 3) * (1 + t) := by nlinarith
  have hW := rsW_eq_right hw hu1 hu1'
  have hkey : ‖Zf hw u‖ * (‖u‖ * ‖u - 1‖) = ‖rsW hw u‖ * ‖(riemannZeta (2 * u))⁻¹‖ := by
    have hζ0 : riemannZeta (2 * u) ≠ 0 := riemannZeta_ne_zero_of_one_le_re (by simp; linarith)
    rw [hW, Zf, norm_mul, norm_mul, norm_mul, norm_inv]
    field_simp [norm_pos_iff.2 hζ0]
  have hWb : ‖rsW hw u‖ ≤ C₁ * (3 * (1 + t)) ^ 5 :=
    ((hCw u (by linarith) hu2).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (by linarith) 5) (le_max_right _ _))
  have hden : t ^ 2 ≤ ‖u‖ * ‖u - 1‖ := by nlinarith
  have ht2 : 0 < t ^ 2 := by positivity
  have hsq : (1 + t) ^ 2 ≤ 4 * t ^ 2 := by nlinarith
  have hZ : ‖Zf hw u‖ * t ^ 2 ≤ C₁ * (3 * (1 + t)) ^ 5 * ((2 * Cz + 3) * (1 + t)) :=
    calc ‖Zf hw u‖ * t ^ 2 ≤ ‖Zf hw u‖ * (‖u‖ * ‖u - 1‖) := mul_le_mul_of_nonneg_left hden (norm_nonneg _)
      _ = _ := hkey
      _ ≤ _ := mul_le_mul hWb hζu (norm_nonneg _) (by positivity)
  rw [← le_div_iff₀ ht2] at hZ
  refine hZ.trans ?_
  rw [div_le_iff₀ ht2]
  have e : C₁ * (3 * (1 + t)) ^ 5 * ((2 * Cz + 3) * (1 + t)) =
      C₁ * 3 ^ 5 * (2 * Cz + 3) * (1 + t) ^ 4 * (1 + t) ^ 2 := by ring
  rw [e]
  have hA : 0 ≤ C₁ * 3 ^ 5 * (2 * Cz + 3) * (1 + t) ^ 4 := by positivity
  calc C₁ * 3 ^ 5 * (2 * Cz + 3) * (1 + t) ^ 4 * (1 + t) ^ 2
      ≤ C₁ * 3 ^ 5 * (2 * Cz + 3) * (1 + t) ^ 4 * (4 * t ^ 2) := mul_le_mul_of_nonneg_left hsq hA
    _ = C₁ * 3 ^ 5 * (2 * Cz + 3) * 4 * (1 + t) ^ 4 * t ^ 2 := by ring

theorem differentiableAt_Zf (hw : HeckeWave ψ s lam) {w : ℂ} (hw1 : 1 / 2 ≤ w.re) (h1 : w ≠ 1) (hh : w ≠ 1 / 2) :
    DifferentiableAt ℂ (Zf hw) w := by
  have hw0 : w ≠ 0 := fun h => by rw [h, Complex.zero_re] at hw1; linarith
  have h2w0 : 2 * w ≠ 0 := mul_ne_zero two_ne_zero hw0
  have h2w1 : 2 * w ≠ 1 := fun h => hh (by linear_combination h / 2)
  exact (hw.differentiableAt_rsR hw0 h1).div ((differentiableAt_completedZeta h2w0 h2w1).comp w
    (differentiableAt_id.const_mul 2)) (completedZeta_two_mul_ne hw1)

theorem tendsto_two_mul_half : Tendsto (fun z : ℂ => 2 * z) (𝓝[≠] (1 / 2)) (𝓝[≠] 1) := by
  refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
  · have h := (continuous_const_mul (2 : ℂ)).tendsto (1 / 2)
    rw [show (2 : ℂ) * (1 / 2) = 1 by norm_num] at h
    exact h.mono_left nhdsWithin_le_nhds
  · filter_upwards [self_mem_nhdsWithin] with z hz
    simp only [Set.mem_compl_iff, Set.mem_singleton_iff] at hz ⊢
    intro h; apply hz; linear_combination h / 2

/-- **`Z(w) → 0` at `w = ½`**: `Λ(2w)` has its pole there. -/
theorem tendsto_Zf_half (hw : HeckeWave ψ s lam) : Tendsto (Zf hw) (𝓝[≠] (1 / 2)) (𝓝 0) := by
  have hR : Tendsto hw.rsR (𝓝[≠] (1 / 2)) (𝓝 (hw.rsR (1 / 2))) :=
    ((hw.differentiableAt_rsR (by norm_num) (by norm_num)).continuousAt.tendsto).mono_left nhdsWithin_le_nhds
  have h1 : Tendsto (fun w : ℂ => (2 * w - 1) * completedRiemannZeta (2 * w)) (𝓝[≠] (1 / 2)) (𝓝 1) :=
    completedRiemannZeta_residue_one.comp tendsto_two_mul_half
  have h2 : Tendsto (fun w : ℂ => 2 * w - 1) (𝓝[≠] (1 / 2)) (𝓝 0) := by
    have hc : Continuous fun w : ℂ => 2 * w - 1 := by fun_prop
    have := hc.tendsto (1 / 2 : ℂ)
    rw [show (2 : ℂ) * (1 / 2) - 1 = 0 by norm_num] at this
    exact this.mono_left nhdsWithin_le_nhds
  have h3 : Tendsto (fun w : ℂ => hw.rsR w * ((2 * w - 1) / ((2 * w - 1) * completedRiemannZeta (2 * w))))
      (𝓝[≠] (1 / 2)) (𝓝 (hw.rsR (1 / 2) * (0 / 1))) := hR.mul (h2.div h1 one_ne_zero)
  rw [zero_div, mul_zero] at h3
  refine h3.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with w hw'
  have hw2 : 2 * w - 1 ≠ 0 := fun h => hw' (by rw [Set.mem_singleton_iff]; linear_combination h / 2)
  by_cases hΛ : completedRiemannZeta (2 * w) = 0
  · simp [Zf, hΛ]
  · simp only [Zf]; field_simp

end RH.QueEisenstein
