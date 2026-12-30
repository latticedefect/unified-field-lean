import Vendor.Whole.Dec30.WaveSystem.TrackA.RemainderContinuity

/-!
# Track A, 6 (targets 1b and 1c): the constant term of `E*(z, s)` at every `s`

**Tree hits used by name.** `RH.Paths.Scattering.eisStar`, `eisStar_eq` (`E* = Λ(2s) E` on `Re s > 1`)
(`EisensteinTheta.lean`); `eisensteinE_constantTerm_vendored` (`∫₀¹ E(x + iy, s) dx = y^s + φ(s) y^{1−s}` on `Re s > 1`),
`phi`, `Λ_ne_zero_of_one_le_re` (`Vendor/Nov01/Scattering.lean`); `eisStar_split'`, `ctPair`, `rPair`, `rPair_Λ`,
`mellinConvergent_rTheta` (`TrackA/ThetaPairs.lean`); `integral_rTheta` (`TrackA/RemainderModes.lean`); `norm_rTheta_le`
(`TrackA/RemainderDomination.lean`); `continuousOn_rTheta_pt` (`TrackA/RemainderContinuity.lean`). Mathlib:
`integral_integral_swap`, `Integrable.comp_snd`, `Integrable.integral_prod_left`, `Measure.prod_restrict`,
`WeakFEPair.differentiableAt_Λ`, `AnalyticOnNhd.eqOn_of_preconnected_of_eventuallyEq`,
`Set.Countable.isConnected_compl_of_one_lt_rank`, `differentiableAt_completedZeta`.

`pt hy x` is the point `⟨x + y I, _⟩` of `ℍ` (`coe_pt` is `rfl`).

**Here.**
* `integral_rPair_Λ`: `∫₀¹ Λ_r(x + iy, s) dx = 0` for every `s` (Fubini on `[0, 1] × (0, ∞)`, dominated by the remainder at
  `x = 0`, which is the Mellin integrand of a strong pair; the inner integral is `integral_rTheta`).
* **`integral_eisStar`**: `∫₀¹ E*(x + iy, s) dx = Λ_ct(y, s)/2` for **every** `s`.
* **`differentiableAt_integral_eisStar`**, **`differentiableOn_integral_eisStar`** (1b): `s ↦ ∫₀¹ E*(x + iy, s) dx` is
  holomorphic on `ℂ \ {0, 1}`, **including `s = ½`**.
* **`ctPair_Λ_eq`**, **`integral_eisStar_eq`** (1c): for `s ∉ {0, ½, 1}`,
  `∫₀¹ E*(x + iy, s) dx = Λ(2s) y^s + Λ(2s − 1) y^{1−s}`: on `Re s > 1` by the tree's constant term and `Λ(2s) φ(s) = Λ(2s − 1)`,
  everywhere else by the identity theorem on the connected open set `ℂ \ {0, ½, 1}`; **`integral_eisStar_div_eq`**: where
  `Λ(2s) ≠ 0`, `∫₀¹ E(x + iy, s) dx = y^s + φ(s) y^{1−s}` for `E = E*/Λ(2s)` (the main session's `eisCont`).

**What it teaches.** At the cusp the Eisenstein series is an incoming wave `Λ(2s) y^s` and an outgoing wave `Λ(2s − 1) y^{1−s}`
at every `s`, the reflection coefficient being `φ = Λ(2s − 1)/Λ(2s)`. Each wave has a pole at `s = ½` (`Λ(2s)` from `2s = 1`,
`Λ(2s − 1)` from `2s − 1 = 0`); their sum is the transform of one theta pair, holomorphic at `½`: the two poles cancel.

**What is not here.** The joint continuity in `(x, s)` (`JointContinuity`), the cusp bound (`CuspDecay`).
-/

set_option autoImplicit false

noncomputable section

namespace RH.WaveSystem.TrackA

open Complex Real Filter Topology MeasureTheory Set RH.Paths.Scattering
open UpperHalfPlane hiding I

theorem norm_rTheta_le' (z : ℍ) {y : ℝ} (hy : 0 < y) (hz : z.im = y) {t : ℝ} (ht : 0 < t) :
    ‖rTheta z t‖ ≤ ‖rTheta (pt hy 0) t‖ := by
  subst hz
  exact norm_rTheta_le z ht

theorem prod_restrict_Ioc_Ioi :
    (volume.restrict (Ioc (0 : ℝ) 1)).prod (volume.restrict (Ioi (0 : ℝ))) =
      volume.restrict (Ioc (0 : ℝ) 1 ×ˢ Ioi 0) := by
  rw [Measure.prod_restrict, ← Measure.volume_eq_prod]

/-- The Mellin integrand of the remainder at `x + iy`, as a function of `(x, t)`, is integrable on `[0, 1] × (0, ∞)`. -/
theorem integrable_rMellin {y : ℝ} (hy : 0 < y) (s : ℂ) :
    Integrable (Function.uncurry fun (x t : ℝ) => (t : ℂ) ^ (s - 1) • rTheta (pt hy x) t)
      ((volume.restrict (Ioc (0 : ℝ) 1)).prod (volume.restrict (Ioi (0 : ℝ)))) := by
  have hG : Integrable (fun q : ℝ × ℝ => ‖((q.2 : ℝ) : ℂ) ^ (s - 1) • rTheta (pt hy 0) q.2‖)
      ((volume.restrict (Ioc (0 : ℝ) 1)).prod (volume.restrict (Ioi (0 : ℝ)))) :=
    (mellinConvergent_rTheta (pt hy 0) s).norm.comp_snd _
  have hS : MeasurableSet (Ioc (0 : ℝ) 1 ×ˢ Ioi (0 : ℝ)) := measurableSet_Ioc.prod measurableSet_Ioi
  have hcont : ContinuousOn (Function.uncurry fun (x t : ℝ) => (t : ℂ) ^ (s - 1) • rTheta (pt hy x) t)
      (Ioc (0 : ℝ) 1 ×ˢ Ioi 0) := by
    have h1 : ContinuousOn (fun q : ℝ × ℝ => ((q.2 : ℝ) : ℂ) ^ (s - 1)) (Ioc (0 : ℝ) 1 ×ˢ Ioi 0) :=
      (Complex.continuous_ofReal.comp continuous_snd).continuousOn.cpow_const fun q hq =>
        Complex.ofReal_mem_slitPlane.2 hq.2
    exact h1.smul ((continuousOn_rTheta_pt hy).mono fun q hq => ⟨trivial, hq.2⟩)
  refine hG.mono' ?_ ?_
  · rw [prod_restrict_Ioc_Ioi]
    exact hcont.aestronglyMeasurable hS
  · rw [prod_restrict_Ioc_Ioi]
    refine (ae_restrict_iff' hS).2 (Filter.Eventually.of_forall fun q hq => ?_)
    obtain ⟨a, b⟩ := q
    simp only [Function.uncurry_apply_pair, norm_smul]
    exact mul_le_mul_of_nonneg_left (norm_rTheta_le' (pt hy a) hy (pt_im hy a) hq.2) (norm_nonneg _)

/-- **The remainder transform averages to zero**: `∫₀¹ Λ_r(x + iy, s) dx = 0`. -/
theorem integral_rPair_Λ {y : ℝ} (hy : 0 < y) (s : ℂ) : ∫ x in (0 : ℝ)..1, (rPair (pt hy x)).Λ s = 0 := by
  have hswap := integral_integral_swap (integrable_rMellin hy s)
  rw [intervalIntegral.integral_of_le zero_le_one]
  simp_rw [rPair_Λ]
  unfold mellin
  rw [hswap]
  refine (setIntegral_congr_fun measurableSet_Ioi fun t (ht : 0 < t) => ?_).trans (integral_zero _ _)
  rw [integral_smul, ← intervalIntegral.integral_of_le zero_le_one, integral_rTheta hy ht, smul_zero]

theorem intervalIntegrable_rPair_Λ {y : ℝ} (hy : 0 < y) (s : ℂ) :
    IntervalIntegrable (fun x => (rPair (pt hy x)).Λ s) volume 0 1 := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
  have h := (integrable_rMellin hy s).integral_prod_left
  simp only [Function.uncurry_apply_pair] at h
  refine h.congr (Filter.Eventually.of_forall fun x => ?_)
  simp only
  rw [rPair_Λ]
  rfl

/-- **The constant term of `E*` at every `s`**: `∫₀¹ E*(x + iy, s) dx = Λ_ct(y, s)/2`. -/
theorem integral_eisStar {y : ℝ} (hy : 0 < y) (s : ℂ) :
    ∫ x in (0 : ℝ)..1, eisStar (pt hy x) s = (ctPair hy).Λ s / 2 := by
  simp_rw [eisStar_split' hy (pt hy _) (pt_im hy _) s]
  rw [intervalIntegral.integral_add intervalIntegrable_const ((intervalIntegrable_rPair_Λ hy s).div_const 2)]
  simp [intervalIntegral.integral_div, integral_rPair_Λ hy s]

/-- **1b: the constant term is holomorphic off `s = 0, 1`**, `s = ½` included. -/
theorem differentiableAt_integral_eisStar {y : ℝ} (hy : 0 < y) {s : ℂ} (h0 : s ≠ 0) (h1 : s ≠ 1) :
    DifferentiableAt ℂ (fun s => ∫ x in (0 : ℝ)..1, eisStar (pt hy x) s) s := by
  have e : (fun s => ∫ x in (0 : ℝ)..1, eisStar (pt hy x) s) = fun s => (ctPair hy).Λ s / 2 :=
    funext (integral_eisStar hy)
  rw [e]
  exact ((ctPair hy).differentiableAt_Λ (Or.inl h0) (Or.inl (by simpa [ctPair] using h1))).div_const 2

/-- **1b, as stated**: `s ↦ ∫₀¹ E*(x + iy, s) dx` is holomorphic on `ℂ \ {0, 1}`. -/
theorem differentiableOn_integral_eisStar {y : ℝ} (hy : 0 < y) :
    DifferentiableOn ℂ (fun s => ∫ x in (0 : ℝ)..1, eisStar (pt hy x) s) (({0, 1} : Set ℂ)ᶜ) := fun s hs =>
  (differentiableAt_integral_eisStar hy (fun h => hs (by simp [h])) (fun h => hs (by simp [h]))).differentiableWithinAt

/-- `ℂ \ {0, ½, 1}` is open and connected. -/
theorem isOpen_punctured : IsOpen (({0, 1 / 2, 1} : Set ℂ)ᶜ) :=
  (Set.toFinite _).isClosed.isOpen_compl

theorem isPreconnected_punctured : IsPreconnected (({0, 1 / 2, 1} : Set ℂ)ᶜ) :=
  ((Set.toFinite _).countable.isConnected_compl_of_one_lt_rank
    (by rw [Complex.rank_real_complex]; norm_num)).isPreconnected

/-- The incoming and outgoing waves at the cusp. -/
def ctWaves (y : ℝ) (s : ℂ) : ℂ :=
  completedRiemannZeta (2 * s) * (y : ℂ) ^ s + completedRiemannZeta (2 * s - 1) * (y : ℂ) ^ (1 - s)

theorem differentiableAt_ctWaves {y : ℝ} (hy : 0 < y) {s : ℂ} (h0 : s ≠ 0) (h12 : s ≠ 1 / 2) (h1 : s ≠ 1) :
    DifferentiableAt ℂ (ctWaves y) s := by
  have hy0 : (y : ℂ) ≠ 0 := by exact_mod_cast hy.ne'
  have ha : DifferentiableAt ℂ (fun s : ℂ => completedRiemannZeta (2 * s)) s := by
    refine (differentiableAt_completedZeta ?_ ?_).comp s (by fun_prop)
    · exact mul_ne_zero two_ne_zero h0
    · intro h; apply h12; linear_combination h / 2
  have hb : DifferentiableAt ℂ (fun s : ℂ => completedRiemannZeta (2 * s - 1)) s := by
    refine (differentiableAt_completedZeta ?_ ?_).comp s (by fun_prop)
    · intro h; apply h12; linear_combination h / 2
    · intro h; apply h1; linear_combination h / 2
  have hc : DifferentiableAt ℂ (fun s : ℂ => (y : ℂ) ^ s) s := differentiableAt_id.const_cpow (Or.inl hy0)
  have hd : DifferentiableAt ℂ (fun s : ℂ => (y : ℂ) ^ (1 - s)) s :=
    (differentiableAt_const _ |>.sub differentiableAt_id).const_cpow (Or.inl hy0)
  exact (ha.mul hc).add (hb.mul hd)

/-- On `Re s > 1` the constant term is the tree's: `Λ(2s)(y^s + φ(s) y^{1−s}) = Λ(2s) y^s + Λ(2s − 1) y^{1−s}`. -/
theorem ctPair_Λ_eq_of_one_lt {y : ℝ} (hy : 0 < y) {s : ℂ} (hs : 1 < s.re) :
    (ctPair hy).Λ s / 2 = ctWaves y s := by
  rw [← integral_eisStar hy s]
  have e : ∀ x : ℝ, eisStar (pt hy x) s = completedRiemannZeta (2 * s) * eisensteinE s ((x : ℂ) + (y : ℂ) * I) :=
    fun x => eisStar_eq (pt hy x) hs
  simp_rw [e]
  rw [intervalIntegral.integral_const_mul, eisensteinE_constantTerm_vendored hs hy]
  have hΛ : completedRiemannZeta (2 * s) ≠ 0 := Λ_ne_zero_of_one_le_re (by simp [Complex.mul_re]; linarith)
  unfold ctWaves phi
  field_simp

/-- **The constant-term transform is the two waves** off `s = 0, ½, 1`. -/
theorem ctPair_Λ_eq {y : ℝ} (hy : 0 < y) {s : ℂ} (h0 : s ≠ 0) (h12 : s ≠ 1 / 2) (h1 : s ≠ 1) :
    (ctPair hy).Λ s / 2 = ctWaves y s := by
  have hmem : ∀ w : ℂ, w ∈ (({0, 1 / 2, 1} : Set ℂ)ᶜ) ↔ w ≠ 0 ∧ w ≠ 1 / 2 ∧ w ≠ 1 := by
    intro w; simp
  have hf : AnalyticOnNhd ℂ (fun s => (ctPair hy).Λ s / 2) (({0, 1 / 2, 1} : Set ℂ)ᶜ) := by
    refine DifferentiableOn.analyticOnNhd (fun w hw => ?_) isOpen_punctured
    obtain ⟨hw0, -, hw1⟩ := (hmem w).1 hw
    exact (((ctPair hy).differentiableAt_Λ (Or.inl hw0) (Or.inl (by simpa [ctPair] using hw1))).div_const 2
      ).differentiableWithinAt
  have hg : AnalyticOnNhd ℂ (ctWaves y) (({0, 1 / 2, 1} : Set ℂ)ᶜ) := by
    refine DifferentiableOn.analyticOnNhd (fun w hw => ?_) isOpen_punctured
    obtain ⟨hw0, hw12, hw1⟩ := (hmem w).1 hw
    exact (differentiableAt_ctWaves hy hw0 hw12 hw1).differentiableWithinAt
  have h2 : (2 : ℂ) ∈ (({0, 1 / 2, 1} : Set ℂ)ᶜ) := by
    rw [hmem]; norm_num
  have hev : (fun s => (ctPair hy).Λ s / 2) =ᶠ[𝓝 (2 : ℂ)] ctWaves y := by
    have hopen : IsOpen {w : ℂ | 1 < w.re} := isOpen_lt continuous_const Complex.continuous_re
    filter_upwards [hopen.mem_nhds (show 1 < (2 : ℂ).re by norm_num)] with w hw
    exact ctPair_Λ_eq_of_one_lt hy hw
  exact hf.eqOn_of_preconnected_of_eventuallyEq hg isPreconnected_punctured h2 hev ((hmem s).2 ⟨h0, h12, h1⟩)

/-- **1c: the constant term of `E*(z, s)` at every `s ∉ {0, ½, 1}`**:
`∫₀¹ E*(x + iy, s) dx = Λ(2s) y^s + Λ(2s − 1) y^{1−s}`. -/
theorem integral_eisStar_eq {y : ℝ} (hy : 0 < y) {s : ℂ} (h0 : s ≠ 0) (h12 : s ≠ 1 / 2) (h1 : s ≠ 1) :
    ∫ x in (0 : ℝ)..1, eisStar (pt hy x) s =
      completedRiemannZeta (2 * s) * (y : ℂ) ^ s + completedRiemannZeta (2 * s - 1) * (y : ℂ) ^ (1 - s) := by
  rw [integral_eisStar hy s, ctPair_Λ_eq hy h0 h12 h1]
  rfl

/-- **1c for `E = E*/Λ(2s)`**: where `Λ(2s) ≠ 0` (off `s = 0, ½, 1`),
`∫₀¹ E(x + iy, s) dx = y^s + φ(s) y^{1−s}`: the incoming wave and its reflection, `φ` the reflection coefficient. -/
theorem integral_eisStar_div_eq {y : ℝ} (hy : 0 < y) {s : ℂ} (h0 : s ≠ 0) (h12 : s ≠ 1 / 2) (h1 : s ≠ 1)
    (hΛ : completedRiemannZeta (2 * s) ≠ 0) :
    ∫ x in (0 : ℝ)..1, eisStar (pt hy x) s / completedRiemannZeta (2 * s) =
      (y : ℂ) ^ s + phi s * (y : ℂ) ^ (1 - s) := by
  rw [intervalIntegral.integral_div, integral_eisStar_eq hy h0 h12 h1]
  unfold phi
  field_simp

end RH.WaveSystem.TrackA
