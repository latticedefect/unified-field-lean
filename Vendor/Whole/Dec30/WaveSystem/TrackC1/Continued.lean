import Vendor.Whole.Dec30.WaveSystem.TrackC1.LaplaceEigen
import Vendor.Whole.Dec30.WaveSystem.EisensteinLine
import OAI.NumberTheory.ExtendedRiemannHypothesis.HolomorphicIntegral

/-!
# The continued Eisenstein series is an eigenfunction of the Laplacian, from joint continuity

Track C1 of the wave system, target 3. Everything that does not depend on the regularity of `E*(z, s)` in `z`, and the
reduction of target 3 to that regularity.

**Tree hits used by name** (beyond `SelbergEigen.lean`, `LaplaceEigen.lean`):

| file | name | statement |
|---|---|---|
| `Vendor/Whole/Dec22/HartnollAdelic/EisensteinTheta.lean` | `RH.Paths.Scattering.eisStar`, `eisStar_eq`, `differentiableAt_eisStar` | `E* = Λ_z/2`; `= Λ(2s) E` on `Re s > 1`; holomorphic in `s` off `0, 1` |
| `Vendor/Whole/Dec30/WaveSystem/EisensteinLine.lean` | `RH.WaveSystem.eisCont`, `eisCont_eq` | `E(z, s) = E*(z, s)/Λ(2s)`; the lattice sum on `Re s > 1` |
| `Vendor/Whole/Dec24/GravityLaw/ManyPoints/Moebius.lean` | `lap1` | `lap1 φ z = hypLap (φ ∘ ofComplex) z`, the Laplacian of a function on `ℍ` |
| `Ports/OpenaiErh/OAI/NumberTheory/ExtendedRiemannHypothesis/HolomorphicIntegral.lean` | `differentiableAt_integral` | dominated holomorphy under the integral sign |
| `Vendor/Whole/Dec30/WaveSystem/TrackA/ConstantTerm.lean` | `isPreconnected_punctured` | `ℂ \ {0, ½, 1}` is preconnected (same proof as `isPreconnected_compl_zero_one` here, for `ℂ \ {0, 1}`) |
| `Vendor/Whole/Dec30/WaveSystem/TrackA/ThetaPairs.lean` | `eisStar_split` | `E*(z, s) = Λ_ct(y, s)/2 + Λ_r(z, s)/2`, `Λ_r = mellin (rTheta z)` entire |
| `Vendor/Whole/Dec30/WaveSystem/TrackA/RemainderContinuity.lean` | `continuousOn_rTheta₂` | `(z, t) ↦ rTheta z t` continuous on `ℍ × (0, ∞)` |
| `Vendor/Nov01/Scattering.lean` | `archimedean_floor_vendored` | `casimir (½ + iτ) = τ² + ¼` |

**Here, unconditional.**
* `differentiableOn_opk`: a point-pair operator applied to a function jointly continuous on `ℍ × U` and holomorphic in `s` is
  holomorphic in `s` on `U`.
* `differentiable_hsel`: the Selberg transform `s ↦ hsel k s` is entire.
* `isPreconnected_compl_zero_one`.

**Here, the reduction.** With `hJ` the joint continuity of `(z, s) ↦ E*(z, s)` on `ℍ × U` (`U` open, connected, avoiding `0, 1`,
reaching `Re s > 1`):
* `opk_eisStar_of`: `opk k E*(·, s) = hsel k s · E*(·, s)` for every `s ∈ U` (identity theorem from `opk_eisensteinE`);
* `lap1_eisStar_of`, `lap1_eisCont_of`: `ΔE*(·, s) = s(1 − s) E*(·, s)` and `ΔE(·, s) = s(1 − s) E(·, s)` for every `s ∈ U`;
* `lap1_eisCont_of_cont`: the same for every `s ≠ 0, 1` from `hJ` on `ℍ × (ℂ \ {0, 1})`; `lap1_eisCont_line_of`: on the critical line,
  `ΔE(·, ½ + it) = (¼ + t²) E(·, ½ + it)`, `t ≠ 0`, from `hJ` on `ℍ × (ℂ \ {0, ½, 1})`.

**What it teaches.** Once `E*` is continuous in the point, holomorphy in `s` carries every identity of the half plane that is linear
and local in the point from `Re s > 1` to all `s`: the point-pair operators act on `E(·, s)` by `hsel k s` everywhere, so the
continued series is a Laplace eigenfunction with the eigenvalue of `y^s` at every `s`, and on the critical line it is a wave of the
continuous spectrum `¼ + t²`.

**What is not here.** `hJ` itself, the joint continuity of `eisStar` in `(z, s)`: Track A's `continuousOn_eisStar₂` gives it on
`ℍ × (ℂ \ {0, ½, 1})`, and `EveryS.lean` applies the reduction with it. On `ℍ × (ℂ \ {0, 1})` (so at `s = ½`) it is not proved.
-/

set_option autoImplicit false

noncomputable section

namespace RH.WaveSystem.TrackC1

open scoped Topology Real MatrixGroups
open UpperHalfPlane MeasureTheory Set Filter RH.GravityLaw.ClassicalLimit
open RH.BilliardBound (uu uu_nonneg upper)
open RH.GravityLaw.WaveBasis (Prof)
open RH.GravityLaw.ManyPoints (lap1)
open RH.Paths.Scattering (hypLap eisensteinE eisStar eisStar_eq differentiableAt_eisStar)
open RH.Thesis.GraphCasimir (casimir)
open RH.WaveSystem (eisCont)

/-! ## 1. Holomorphy of point-pair integrals in a parameter -/

/-- **A point-pair integral of a family holomorphic in `s` is holomorphic in `s`.** -/
theorem differentiableOn_opk {k : ℝ → ℝ} {R : ℝ} (hk : Prf k R) {F : ℍ → ℂ → ℂ} {U : Set ℂ} (hU : IsOpen U)
    (hc : ContinuousOn (fun q : ℍ × ℂ => F q.1 q.2) (univ ×ˢ U)) (hd : ∀ w, DifferentiableOn ℂ (F w) U) (z : ℍ) :
    DifferentiableOn ℂ (fun s => opk k (fun w => F w s) z) U := by
  intro x hx
  obtain ⟨r, hr, hrU⟩ := Metric.nhds_basis_closedBall.mem_iff.1 (hU.mem_nhds hx)
  set K : Set ℍ := Metric.closedBall z (rad R) with hKdef
  have hKc : IsCompact K := isCompact_closedBall z (rad R)
  have hKm : MeasurableSet K := Metric.isClosed_closedBall.measurableSet
  obtain ⟨C, hC⟩ := (hKc.prod (isCompact_closedBall x r)).exists_bound_of_continuousOn
    (hc.mono (prod_mono (subset_univ _) hrU))
  obtain ⟨M, hM0, hM⟩ := hk.bounded
  have hcw : ∀ s ∈ Metric.ball x r, Continuous fun w : ℍ => F w s := fun s hs =>
    hc.comp_continuous (continuous_id.prodMk continuous_const)
      (fun _ => ⟨mem_univ _, hrU (Metric.ball_subset_closedBall hs)⟩)
  have h := OAI.NumberTheory.ExtendedRiemannHypothesis.HolomorphicIntegral.differentiableAt_integral
    (Metric.ball_mem_nhds x hr) (f := fun s (w : ℍ) => F w s * (k (uu z w) : ℂ)) (μ := volume)
    (fun s hs => ((hcw s hs).mul (hk.continuous_right z)).aestronglyMeasurable)
    (b := K.indicator fun _ => C * M) ((integrable_indicator_iff hKm).2 (integrableOn_const hKc.measure_lt_top.ne))
    (ae_of_all _ fun w s hs => ⟨((hd w).differentiableAt (hU.mem_nhds (hrU (Metric.ball_subset_closedBall hs)))).mul_const _,
      by
        by_cases hw : w ∈ K
        · rw [indicator_of_mem hw, norm_mul, Complex.norm_real, Real.norm_eq_abs]
          exact mul_le_mul (hC (w, s) ⟨hw, Metric.ball_subset_closedBall hs⟩) (hM _ (uu_nonneg z w)) (abs_nonneg _)
            ((norm_nonneg _).trans (hC (w, s) ⟨hw, Metric.ball_subset_closedBall hs⟩))
        · have h0 : k (uu z w) = 0 := hk.zero_of_dist (by rwa [hKdef, Metric.mem_closedBall, not_le, dist_comm] at hw)
          rw [indicator_of_notMem hw, h0]
          simp⟩)
  exact h.differentiableWithinAt

/-- **The Selberg transform is entire.** -/
theorem differentiable_hsel {k : ℝ → ℝ} {R : ℝ} (hk : Prf k R) : Differentiable ℂ (hsel k) := by
  have hc : ContinuousOn (fun q : ℍ × ℂ => ((q.1.im : ℝ) : ℂ) ^ q.2) (univ ×ˢ univ) := by
    refine Continuous.continuousOn (continuous_iff_continuousAt.2 fun q => ?_)
    refine ContinuousAt.cpow ?_ continuous_snd.continuousAt ?_
    · exact (Complex.continuous_ofReal.comp (continuous_im.comp continuous_fst)).continuousAt
    · exact Complex.ofReal_mem_slitPlane.2 q.1.im_pos
  have hd : ∀ w : ℍ, DifferentiableOn ℂ (fun s : ℂ => ((w.im : ℝ) : ℂ) ^ s) univ := fun w s _ =>
    (differentiableAt_id.const_cpow (Or.inl (by exact_mod_cast w.im_pos.ne'))).differentiableWithinAt
  have h := differentiableOn_opk hk (F := fun w s => ((w.im : ℝ) : ℂ) ^ s) isOpen_univ hc hd UpperHalfPlane.I
  have e : hsel k = fun s => opk k (fun w : ℍ => ((w.im : ℝ) : ℂ) ^ s) UpperHalfPlane.I :=
    funext fun s => (opk_I_cpow hk s).symm
  rw [e]
  exact fun s => (h s (mem_univ s)).differentiableAt (isOpen_univ.mem_nhds (mem_univ s))

theorem isPreconnected_compl_zero_one : IsPreconnected (({0, 1} : Set ℂ)ᶜ) :=
  ((Set.toFinite _).countable.isConnected_compl_of_one_lt_rank
    (by rw [Complex.rank_real_complex]; norm_num)).isPreconnected

/-! ## 2. The reduction: from joint continuity of `E*` to every `s` -/

theorem continuous_eisStar_of {U : Set ℂ} (hJ : ContinuousOn (fun q : ℍ × ℂ => eisStar q.1 q.2) (univ ×ˢ U)) {s : ℂ}
    (hs : s ∈ U) : Continuous fun w : ℍ => eisStar w s := by
  have hg : Continuous fun w : ℍ => ((w, s) : ℍ × ℂ) := continuous_id.prodMk continuous_const
  have h := hJ.comp_continuous hg (fun _ => ⟨mem_univ _, hs⟩)
  exact h

section Reduction

variable {U : Set ℂ} (hUo : IsOpen U) (hUc : IsPreconnected U) (hU01 : ∀ s ∈ U, s ≠ 0 ∧ s ≠ 1) {s₀ : ℂ} (hs₀ : s₀ ∈ U)
  (hs₀1 : 1 < s₀.re) (hJ : ContinuousOn (fun q : ℍ × ℂ => eisStar q.1 q.2) (univ ×ˢ U))
include hUo hUc hU01 hs₀ hs₀1 hJ

/-- **The point-pair eigen-equation of `E*(·, s)` at every `s ∈ U`**, by the identity theorem from `Re s > 1`. -/
theorem opk_eisStar_of {k : ℝ → ℝ} {R : ℝ} (hk : Prf k R) {s : ℂ} (hs : s ∈ U) (z : ℍ) :
    opk k (fun w => eisStar w s) z = hsel k s * eisStar z s := by
  have hd : ∀ w : ℍ, DifferentiableOn ℂ (eisStar w) U := fun w x hx =>
    (differentiableAt_eisStar w (hU01 x hx).1 (hU01 x hx).2).differentiableWithinAt
  have hf : AnalyticOnNhd ℂ (fun s => opk k (fun w => eisStar w s) z) U :=
    (differentiableOn_opk hk hUo hJ hd z).analyticOnNhd hUo
  have hg : AnalyticOnNhd ℂ (fun s => hsel k s * eisStar z s) U :=
    (((differentiable_hsel hk).differentiableOn).mul (hd z)).analyticOnNhd hUo
  have hev : (fun s => opk k (fun w => eisStar w s) z) =ᶠ[𝓝 s₀] fun s => hsel k s * eisStar z s := by
    have hopen : IsOpen {w : ℂ | 1 < w.re} := isOpen_lt continuous_const Complex.continuous_re
    filter_upwards [hopen.mem_nhds hs₀1] with w hw
    have e : (fun v : ℍ => eisStar v w) = fun v : ℍ => completedRiemannZeta (2 * w) * eisensteinE w v :=
      funext fun v => eisStar_eq v hw
    simp only [e]
    rw [opk_const_mul, opk_eisensteinE hk hw, eisStar_eq z hw]
    ring
  exact hf.eqOn_of_preconnected_of_eventuallyEq hg hUc hs₀ hev hs

/-- **`ΔE*(·, s) = s(1 − s) E*(·, s)` at every `s ∈ U`**, and `E*(·, s)` is smooth. -/
theorem lap1_eisStar_of {s : ℂ} (hs : s ∈ U) (z : ℍ) : lap1 (fun w => eisStar w s) z = casimir s * eisStar z s := by
  have e : (fun w : ℍ => eisStar (ofComplex (w : ℂ)) s) = fun w : ℍ => eisStar w s := funext fun w => by rw [ofComplex_apply]
  have h := hypLap_of_opk (F := fun w : ℂ => eisStar (ofComplex w) s) (s := s)
    (by rw [e]; exact continuous_eisStar_of hJ hs)
    (fun k z => by rw [e, ofComplex_apply]; exact opk_eisStar_of hUo hUc hU01 hs₀ hs₀1 hJ (prf_of_prof k) hs z) z
  rw [ofComplex_apply] at h
  exact h

theorem contDiffOn_eisStar_of {s : ℂ} (hs : s ∈ U) (n : ℕ) :
    ContDiffOn ℝ n (fun w : ℂ => eisStar (ofComplex w) s) upper := by
  have e : (fun w : ℍ => eisStar (ofComplex (w : ℂ)) s) = fun w : ℍ => eisStar w s := funext fun w => by rw [ofComplex_apply]
  exact contDiffOn_of_opk (F := fun w : ℂ => eisStar (ofComplex w) s) (s := s)
    (by rw [e]; exact continuous_eisStar_of hJ hs)
    (fun k z => by rw [e, ofComplex_apply]; exact opk_eisStar_of hUo hUc hU01 hs₀ hs₀1 hJ (prf_of_prof k) hs z) n

/-- **`ΔE(·, s) = s(1 − s) E(·, s)` for the continued series at every `s ∈ U`.** -/
theorem lap1_eisCont_of {s : ℂ} (hs : s ∈ U) (z : ℍ) : lap1 (fun w => eisCont w s) z = casimir s * eisCont z s := by
  have h := lap1_eisStar_of hUo hUc hU01 hs₀ hs₀1 hJ hs z
  have e : (fun w : ℂ => eisCont (ofComplex w) s) =
      fun w : ℂ => (completedRiemannZeta (2 * s))⁻¹ * eisStar (ofComplex w) s :=
    funext fun w => by rw [eisCont, div_eq_inv_mul]
  unfold lap1 at h ⊢
  rw [e, RH.GravityLaw.WaveBasis.hypLap_smul, h, eisCont, div_eq_inv_mul]
  ring

end Reduction

/-- **Target 3 for every `s ≠ 0, 1`**, from the joint continuity of `E*` on `ℍ × (ℂ \ {0, 1})`. -/
theorem lap1_eisCont_of_cont (hJ : ContinuousOn (fun q : ℍ × ℂ => eisStar q.1 q.2) (univ ×ˢ ({0, 1} : Set ℂ)ᶜ)) {s : ℂ}
    (h0 : s ≠ 0) (h1 : s ≠ 1) (z : ℍ) : lap1 (fun w => eisCont w s) z = s * (1 - s) * eisCont z s :=
  lap1_eisCont_of ((Set.toFinite _).isClosed.isOpen_compl) isPreconnected_compl_zero_one
    (fun w hw => by simpa [not_or] using hw) (s₀ := 2) (by norm_num) (by norm_num) hJ (by simp [h0, h1]) z

/-- **On the critical line the continued series is a wave of the continuous spectrum**: `ΔE(·, ½ + it) = (¼ + t²) E(·, ½ + it)`
for `t ≠ 0`, from the joint continuity of `E*` on `ℍ × (ℂ \ {0, ½, 1})`. -/
theorem lap1_eisCont_line_of (hJ : ContinuousOn (fun q : ℍ × ℂ => eisStar q.1 q.2) (univ ×ˢ ({0, 1 / 2, 1} : Set ℂ)ᶜ))
    {t : ℝ} (ht : t ≠ 0) (z : ℍ) :
    lap1 (fun w => eisCont w (1 / 2 + t * Complex.I)) z = ((t ^ 2 + 1 / 4 : ℝ) : ℂ) * eisCont z (1 / 2 + t * Complex.I) := by
  have hpc : IsPreconnected (({0, 1 / 2, 1} : Set ℂ)ᶜ) :=
    ((Set.toFinite _).countable.isConnected_compl_of_one_lt_rank
      (by rw [Complex.rank_real_complex]; norm_num)).isPreconnected
  have him : (1 / 2 + t * Complex.I : ℂ).im ≠ 0 := by simpa using ht
  have hmem : (1 / 2 + t * Complex.I : ℂ) ∈ (({0, 1 / 2, 1} : Set ℂ)ᶜ) := by
    simp only [mem_compl_iff, mem_insert_iff, mem_singleton_iff, not_or]
    refine ⟨fun h => him (by rw [h]; simp), fun h => him (by rw [h]; simp), fun h => him (by rw [h]; simp)⟩
  rw [lap1_eisCont_of ((Set.toFinite _).isClosed.isOpen_compl) hpc
    (fun w hw => by simp only [mem_compl_iff, mem_insert_iff, mem_singleton_iff, not_or] at hw; exact ⟨hw.1, hw.2.2⟩)
    (s₀ := 2) (by norm_num) (by norm_num) hJ hmem z, ← RH.Paths.Scattering.archimedean_floor_vendored]

end RH.WaveSystem.TrackC1
