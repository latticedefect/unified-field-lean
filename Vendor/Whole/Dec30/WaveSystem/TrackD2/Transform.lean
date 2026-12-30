import Vendor.Whole.Dec30.WaveSystem.Profile
import Vendor.P2M.Theorems.Thm_Zeta23_WeilEF_differentiable_paperFT
import Vendor.P2M.Theorems.Thm_Zeta23_paperFT_deriv
import Vendor.P2M.Theorems.Thm_Zeta23_norm_paperFT_le
import Vendor.P2M.Theorems.Thm_Zeta23_norm_paperFT_mul_sq_le
import Vendor.P2M.Theorems.Thm_Zeta23_EF_paper_inversion

/-!
# Layer 2c, Track D2, stage 0: the transform of a profile

Layer 2c of the wave system (`dag/plans/2026-12-30_wave_system.md`, section "2c: the Eisenstein transform"). The transform
`hhat P s = ∫ k(u) e^{−su} du` of a profile (`WaveSystem/Profile.lean`) is the tree's paper transform at `I s`:
`hhat P s = paperFT k (I s)`, since `e^{i (i s) u} = e^{−su}` (`hhat_eq_paperFT`). Everything here is read off the paper
transform's lemmas.

## Tree hits (found-table), and how each is used

| File | Name | Statement | Used for |
|---|---|---|---|
| `Vendor/P2M/Definitions/Def_Zeta23_Defs.lean:45` | `Zeta23.paperFT` | `paperFT f z = ∫ f u e^{i z u} du` | `hhat P s = paperFT k (I s)` |
| `Vendor/P2M/Theorems/Thm_Zeta23_WeilEF_differentiable_paperFT.lean` | `Zeta23.WeilEF.differentiable_paperFT` | `k` continuous, compact support ⟹ `paperFT k` entire | `differentiable_hhat` |
| `Vendor/P2M/Theorems/Thm_Zeta23_paperFT_deriv.lean` | `Zeta23.paperFT_deriv` | `paperFT k′ z = −(I z) paperFT k z` (`C¹`, compact support) | `hhat_deriv`, `hhat_lap` |
| `Vendor/P2M/Theorems/Thm_Zeta23_norm_paperFT_le.lean` | `Zeta23.norm_paperFT_le` | `‖paperFT f z‖ ≤ e^{|Im z| Λ} ∫‖f‖` | `norm_hhat_le` (bounded part) |
| `Vendor/P2M/Theorems/Thm_Zeta23_norm_paperFT_mul_sq_le.lean` | `Zeta23.norm_paperFT_mul_sq_le` | `‖paperFT f z‖ ‖z‖² ≤ e^{|Im z| Λ} ∫‖f″‖` | `norm_hhat_le` (the `t⁻²` part) |
| `Vendor/P2M/Theorems/Thm_Zeta23_EF_paper_inversion.lean` | `Zeta23.EF.paper_inversion` | `k u = (1/2π) ∫ paperFT k r e^{−iru} dr` (`k`, `𝓕 k` integrable) | `hhat_inversion`, applied to `k(u)e^{−σu}` |
| `Vendor/Whole/Dec24/FieldWeilLevels/WindowA.lean:1877` | `mellinWindow_decay_uniform` | the same `C/(1 + τ²)` decay for windows, by parts twice | read; the paper-transform route above is shorter |
| `Ports/OpenaiErh/OAI/NumberTheory/ExtendedRiemannHypothesis/HolomorphicIntegral.lean` | `differentiableAt_integral` | holomorphy under the integral sign | read; `differentiable_paperFT` already covers it |
| Mathlib `Mathlib/Analysis/Distribution/SchwartzSpace/Basic.lean` | `HasCompactSupport.toSchwartzMap` | smooth, compact support ⟹ Schwartz | `integrable_fourier_tilt` (`𝓕` of a Schwartz map is integrable) |
| `Vendor/Nov02/LevyEnergy.lean:78` | `parseval_translate` | Schwartz Plancherel applied to a compactly supported window | the template for `TrackD2/Parseval.lean` |
| `Vendor/P2M/Theorems/Thm_Zeta23_Analytic_residueTheorem_finset.lean` | `Zeta23.Analytic.residueTheorem_finset` | residue theorem on rectangles, simple poles | `TrackD2/Contour.lean` |
| `Vendor/P2M/Theorems/Thm_Zeta23_WeilEF_vertical_line_shift.lean` | `Zeta23.WeilEF.vertical_line_shift` | Cauchy on rectangles, horizontal sides to `0` | its limit argument is the model for `TrackD2/Contour.lean` |
| `Vendor/Nov01/Scattering.lean:98–203` | `phi_one_sub_vendored`, `phi_conj_vendored`, `norm_phi_critical_vendored`, `tendsto_phi_half_vendored`, `phi_differentiableAt_of_half_lt_re_vendored` | `φ(1−s) = φ(s)⁻¹`, `φ(s̄) = conj φ(s)`, `|φ(½+it)| = 1`, `φ → −1` at `½`, holomorphy on `Re s > ½`, `s ≠ 1` | `TrackD2/PhiStrip.lean`, `TrackD2/LineForm.lean` |
| `Vendor/Nov07/EisensteinRung.lean:81` | `RH.EisensteinRung.phi_differentiableAt_line_vendored` | `φ` holomorphic at `½ + ir`, `r ≠ 0` | `TrackD2/PhiStrip.lean` |
| `Vendor/FLT/Definitions/Def_AutomorphicForm_EisensteinScattering.lean:114` | `eisensteinScattering_residue_one` | `(s − 1) φ(s) → 3/π` | the residue in `TrackD2/PhiStrip.lean` |
| `Vendor/Whole/Dec30/WaveSystem/PhiBound.lean` | `norm_phi_le`, `norm_phi_le_two_mul` | `‖φ(s)‖ ≤ 2σ₀` on `½ < Re s ≤ σ₀`, `|Im s| ≥ 1` | the horizontal edges in `TrackD2/Contour.lean` |

## Here (stage 0, the names Track D1 imports)
* **`differentiable_hhat`**: `hhat P` is entire.
* **`hhat_lap`**: `hhat P.lap s = s(1 − s) hhat P s` (from `hhat_deriv`: `∫ k′ e^{−su} = s ∫ k e^{−su}`).
* **`norm_hhat_le`**: `‖hhat P (σ + it)‖ ≤ C/(1 + t²)` uniformly for `σ ∈ [a, b]`.
* **`hhat_inversion`**: `k(u) = (1/2π) ∫ hhat P (σ + it) e^{(σ + it)u} dt` on every vertical line.
* Helpers: `hhat_eq_paperFT`, `exists_abs_le` (a support radius), `integrable_hhat_line` (the transform is integrable on
  every vertical line).

## What is not here
Plancherel on the line `½` (`TrackD2/Parseval.lean`), `φ` on the strip (`TrackD2/PhiStrip.lean`), the contour
(`TrackD2/Contour.lean`) and `ipLine_eq` (`TrackD2/LineForm.lean`).
-/

set_option autoImplicit false

noncomputable section

namespace RH.WaveSystem.TrackD2

open Complex MeasureTheory
open scoped ComplexConjugate Real FourierTransform

/-- **The transform is the paper transform at `I s`**: `e^{i (i s) u} = e^{−su}`. -/
theorem hhat_eq_paperFT (P : Profile) (s : ℂ) : hhat P s = Zeta23.paperFT P.k (I * s) := by
  unfold hhat Zeta23.paperFT
  congr 1
  ext u
  congr 2
  linear_combination (-(s * (u : ℂ))) * I_sq

/-- A support radius: `k u ≠ 0 → |u| ≤ Λ`. -/
theorem exists_abs_le (P : Profile) : ∃ Λ : ℝ, 0 ≤ Λ ∧ ∀ u, P.k u ≠ 0 → |u| ≤ Λ := by
  obtain ⟨R, hR⟩ := P.compact.isCompact.isBounded.subset_closedBall 0
  refine ⟨max R 0, le_max_right _ _, fun u hu => ?_⟩
  have h := hR (subset_tsupport _ hu)
  rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs] at h
  exact h.trans (le_max_left _ _)

theorem contDiff_k (P : Profile) {n : WithTop ℕ∞} (hn : n ≤ ((⊤ : ℕ∞) : WithTop ℕ∞)) : ContDiff ℝ n P.k :=
  P.smooth.of_le hn

theorem continuous_k (P : Profile) : Continuous P.k := P.smooth.continuous

theorem integrable_k (P : Profile) : Integrable P.k :=
  (continuous_k P).integrable_of_hasCompactSupport P.compact

/-- **The transform is entire.** -/
theorem differentiable_hhat (P : Profile) : Differentiable ℂ (hhat P) := by
  have h := Zeta23.WeilEF.differentiable_paperFT (continuous_k P) P.compact
  have e : hhat P = fun s => Zeta23.paperFT P.k (I * s) := funext (hhat_eq_paperFT P)
  rw [e]
  exact h.comp (differentiable_id.const_mul I)

/-- **One derivative is one factor of `s`**: `∫ f′(u) e^{−su} du = s ∫ f(u) e^{−su} du` for `f ∈ C¹_c`. -/
theorem hhat_deriv {f : ℝ → ℂ} (hf : ContDiff ℝ 1 f) (hc : HasCompactSupport f) (s : ℂ) :
    ∫ u : ℝ, deriv f u * cexp (-(s * u)) = s * ∫ u : ℝ, f u * cexp (-(s * u)) := by
  have e : ∀ g : ℝ → ℂ, ∫ u : ℝ, g u * cexp (-(s * u)) = Zeta23.paperFT g (I * s) := by
    intro g
    unfold Zeta23.paperFT
    congr 1
    ext u
    congr 2
    linear_combination (-(s * (u : ℂ))) * I_sq
  rw [e, e, Zeta23.paperFT_deriv hf hc]
  congr 1
  linear_combination (-s) * I_sq

/-- **The Laplacian on profiles is multiplication by `s(1 − s)`** on transforms. -/
theorem hhat_lap (P : Profile) (s : ℂ) : hhat P.lap s = s * (1 - s) * hhat P s := by
  obtain ⟨hd, h1⟩ := contDiff_infty_iff_deriv.mp P.smooth
  obtain ⟨-, h2⟩ := contDiff_infty_iff_deriv.mp h1
  have hc1 : HasCompactSupport (deriv P.k) := P.compact.deriv
  have hc2 : HasCompactSupport (deriv (deriv P.k)) := hc1.deriv
  have hce : Continuous fun u : ℝ => cexp (-(s * u)) := by fun_prop
  have i1 : Integrable fun u : ℝ => deriv P.k u * cexp (-(s * u)) :=
    (h1.continuous.mul hce).integrable_of_hasCompactSupport (hc1.mul_right)
  have i2 : Integrable fun u : ℝ => deriv (deriv P.k) u * cexp (-(s * u)) :=
    (h2.continuous.mul hce).integrable_of_hasCompactSupport (hc2.mul_right)
  have one_le : (1 : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) := WithTop.coe_le_coe.mpr le_top
  have d1 := hhat_deriv (P.smooth.of_le one_le) P.compact s
  have d2 := hhat_deriv (h1.of_le one_le) hc1 s
  have e : hhat P.lap s = (∫ u : ℝ, deriv P.k u * cexp (-(s * u))) -
      ∫ u : ℝ, deriv (deriv P.k) u * cexp (-(s * u)) := by
    rw [← integral_sub i1 i2]
    unfold hhat Profile.lap
    congr 1
    ext u
    simp only [Pi.sub_apply]
    ring
  rw [e, d2, d1]
  unfold hhat
  ring

/-- **Decay on vertical lines, uniform in a strip**: `‖hhat P (σ + it)‖ ≤ C/(1 + t²)` for `σ ∈ [a, b]`. -/
theorem norm_hhat_le (P : Profile) (a b : ℝ) :
    ∃ C, 0 ≤ C ∧ ∀ σ ∈ Set.Icc a b, ∀ t : ℝ, ‖hhat P ((σ : ℂ) + t * I)‖ ≤ C / (1 + t ^ 2) := by
  obtain ⟨Λ, hΛ0, hΛ⟩ := exists_abs_le P
  have two_le : (2 : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) := WithTop.coe_le_coe.mpr le_top
  set M : ℝ := |a| + |b|
  set C : ℝ := Real.exp (M * Λ) * ((∫ u, ‖P.k u‖) + ∫ u, ‖deriv (deriv P.k) u‖) with hC
  have hI0 : 0 ≤ ∫ u, ‖P.k u‖ := integral_nonneg fun _ => norm_nonneg _
  have hI2 : 0 ≤ ∫ u, ‖deriv (deriv P.k) u‖ := integral_nonneg fun _ => norm_nonneg _
  refine ⟨C, by positivity, fun σ hσ t => ?_⟩
  rw [hhat_eq_paperFT]
  set z : ℂ := I * ((σ : ℂ) + t * I) with hz
  have hzim : z.im = σ := by simp [hz]
  have hzre : z.re = -t := by simp [hz]
  have hzn : t ^ 2 ≤ ‖z‖ ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, hzre, hzim]
    nlinarith [sq_nonneg σ]
  have hσM : |σ| ≤ M := by
    rcases hσ with ⟨h1, h2⟩
    simp only [M]
    rcases abs_cases σ with ⟨h, -⟩ | ⟨h, -⟩ <;> rw [h] <;>
      cases abs_cases a <;> cases abs_cases b <;> linarith
  have hexp : Real.exp (|z.im| * Λ) ≤ Real.exp (M * Λ) := by
    rw [hzim]
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hσM hΛ0)
  have h1 := Zeta23.norm_paperFT_le (integrable_k P) hΛ z
  have h2 := Zeta23.norm_paperFT_mul_sq_le (contDiff_k P two_le) hΛ z
  rw [le_div_iff₀ (by positivity)]
  have hn := norm_nonneg (Zeta23.paperFT P.k z)
  calc ‖Zeta23.paperFT P.k z‖ * (1 + t ^ 2)
      = ‖Zeta23.paperFT P.k z‖ + ‖Zeta23.paperFT P.k z‖ * t ^ 2 := by ring
    _ ≤ ‖Zeta23.paperFT P.k z‖ + ‖Zeta23.paperFT P.k z‖ * ‖z‖ ^ 2 := by gcongr
    _ ≤ Real.exp (|z.im| * Λ) * (∫ u, ‖P.k u‖) + Real.exp (|z.im| * Λ) * ∫ u, ‖deriv (deriv P.k) u‖ :=
        add_le_add h1 h2
    _ = Real.exp (|z.im| * Λ) * ((∫ u, ‖P.k u‖) + ∫ u, ‖deriv (deriv P.k) u‖) := by ring
    _ ≤ C := by rw [hC]; gcongr

/-- **The transform is integrable on every vertical line.** -/
theorem integrable_hhat_line (P : Profile) (σ : ℝ) : Integrable fun t : ℝ => hhat P ((σ : ℂ) + t * I) := by
  obtain ⟨C, hC0, hC⟩ := norm_hhat_le P σ σ
  have hc : Continuous fun t : ℝ => hhat P ((σ : ℂ) + t * I) :=
    (differentiable_hhat P).continuous.comp (by fun_prop)
  refine ((integrable_inv_one_add_sq.const_mul C).mono' hc.aestronglyMeasurable
    (Filter.Eventually.of_forall fun t => ?_))
  rw [← div_eq_mul_inv]
  exact hC σ ⟨le_rfl, le_rfl⟩ t

/-- The tilted profile `u ↦ k(u) e^{−σu}`: smooth with compact support. -/
def tilt (P : Profile) (σ : ℝ) : ℝ → ℂ := fun u => P.k u * cexp (-((σ : ℂ) * u))

theorem tilt_smooth (P : Profile) (σ : ℝ) : ContDiff ℝ (⊤ : ℕ∞) (tilt P σ) := by
  unfold tilt
  exact P.smooth.mul ((contDiff_const.mul Complex.ofRealCLM.contDiff).neg.cexp)

theorem tilt_compact (P : Profile) (σ : ℝ) : HasCompactSupport (tilt P σ) := P.compact.mul_right

/-- **`𝓕` of the tilted profile is integrable** (it is the Fourier transform of a Schwartz map). -/
theorem integrable_fourier_tilt (P : Profile) (σ : ℝ) : Integrable (𝓕 (tilt P σ)) := by
  have h := (𝓕 ((tilt_compact P σ).toSchwartzMap (tilt_smooth P σ))).integrable (μ := volume)
  rwa [SchwartzMap.fourier_coe] at h

/-- The paper transform of the tilted profile is the transform on the line `σ`. -/
theorem paperFT_tilt (P : Profile) (σ r : ℝ) :
    Zeta23.paperFT (tilt P σ) r = hhat P ((σ : ℂ) + ((-r : ℝ) : ℂ) * I) := by
  unfold Zeta23.paperFT tilt hhat
  congr 1
  ext u
  rw [mul_assoc, ← Complex.exp_add]
  congr 2
  push_cast
  ring

/-- **Inversion on every vertical line**: `k(u) = (1/2π) ∫ hhat P (σ + it) e^{(σ + it)u} dt`. -/
theorem hhat_inversion (P : Profile) (σ u : ℝ) :
    P.k u = (1 / (2 * π) : ℂ) * ∫ t : ℝ, hhat P ((σ : ℂ) + t * I) * cexp (((σ : ℂ) + t * I) * u) := by
  have hinv := Zeta23.EF.paper_inversion (tilt_smooth P σ).continuous
    ((tilt_smooth P σ).continuous.integrable_of_hasCompactSupport (tilt_compact P σ))
    (integrable_fourier_tilt P σ) u
  simp_rw [paperFT_tilt] at hinv
  have hneg : ∫ r : ℝ, hhat P ((σ : ℂ) + ((-r : ℝ) : ℂ) * I) * cexp (-I * r * u) =
      ∫ t : ℝ, hhat P ((σ : ℂ) + t * I) * cexp (I * t * u) := by
    rw [← integral_neg_eq_self (fun t : ℝ => hhat P ((σ : ℂ) + t * I) * cexp (I * t * u))]
    congr 1
    ext r
    congr 2
    push_cast
    ring
  rw [hneg] at hinv
  have hk : P.k u = cexp ((σ : ℂ) * u) * tilt P σ u := by
    unfold tilt
    rw [mul_left_comm, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero, mul_one]
  rw [hk, hinv, mul_left_comm, ← integral_const_mul]
  congr 2
  ext t
  rw [mul_left_comm, ← Complex.exp_add]
  congr 2
  ring

end RH.WaveSystem.TrackD2
