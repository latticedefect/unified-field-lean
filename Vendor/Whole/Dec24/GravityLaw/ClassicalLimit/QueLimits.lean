import Vendor.Whole.Dec24.GravityLaw.ClassicalLimit.QueMean
import Mathlib.MeasureTheory.Measure.Prokhorov
import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric

/-!
# Quantum unique ergodicity from the two theorems of the literature

`waveP hb j` is the probability measure `|ψ_j|² dA` on the table.

* `LimitsAreArea` (Lindenstrauss, Annals 163, 2006): a probability measure that is the weak limit of `waveP hb (φ n)`,
  `φ n → ∞`, is a multiple of the area of the table.
* `NoEscape` (Soundararajan, Annals 172, 2010): the mass of `|ψ_j|²` above the height `Y` is small uniformly in `j`.
* `que_of_limits_noEscape`: **the two give quantum unique ergodicity**: `∫_tile f |ψ_j|² → (1/area) ∫_tile f` for every
  continuous `f` of compact support. Prokhorov's theorem (from `NoEscape`) gives limits along subsequences, `LimitsAreArea`
  identifies each, and every subsequence has a further subsequence with the same limit.

On the proof path: quantum unique ergodicity is the statement that the waves of the table go over, in the classical limit, to the
uniform distribution of the ergodic billiard.
-/

set_option autoImplicit false

noncomputable section

namespace RH.GravityLaw.ClassicalLimit

open scoped Topology Real ENNReal NNReal
open UpperHalfPlane MeasureTheory BoundedContinuousFunction Set Filter RH.BilliardBound RH.GravityLaw.WaveBasis

variable {b : HilbertBasis ℕ ℂ H} {ψ : ℕ → ℂ → ℂ} {s : ℕ → ℂ} {lam : ℕ → ℕ → ℂ}

theorem integrableOn_sq (hb : IsWaveBasis b ψ s lam) (j : ℕ) : IntegrableOn (fun z : ℍ => ‖ψ j z‖ ^ 2) tile := by
  have h := (norm_wave hb j).1.re
  exact h.congr (ae_of_all _ fun z => by simp [sq])

theorem integral_sq (hb : IsWaveBasis b ψ s lam) (j : ℕ) : ∫ z in tile, ‖ψ j z‖ ^ 2 = 1 := by
  have h := (norm_wave hb j).2
  rw [integral_complex_ofReal] at h
  exact_mod_cast h

/-- The measure `|ψ_j|² dA` on the table. -/
def waveMeas (ψ : ℕ → ℂ → ℂ) (j : ℕ) : Measure ℍ :=
  (volume.restrict tile).withDensity fun z => ENNReal.ofReal (‖ψ j z‖ ^ 2)

theorem waveMeas_apply (hb : IsWaveBasis b ψ s lam) (j : ℕ) {A : Set ℍ} (hA : MeasurableSet A) :
    waveMeas ψ j A = ENNReal.ofReal (∫ z in tile ∩ A, ‖ψ j z‖ ^ 2) := by
  rw [waveMeas, withDensity_apply _ hA, Measure.restrict_restrict hA, inter_comm,
    ofReal_integral_eq_lintegral_ofReal ((integrableOn_sq hb j).mono_set inter_subset_left) (ae_of_all _ fun z => by positivity)]

theorem isProb_waveMeas (hb : IsWaveBasis b ψ s lam) (j : ℕ) : IsProbabilityMeasure (waveMeas ψ j) := by
  refine ⟨?_⟩
  rw [waveMeas_apply hb j MeasurableSet.univ, inter_univ, integral_sq hb j, ENNReal.ofReal_one]

/-- **The probability measure `|ψ_j|² dA`.** -/
def waveP (hb : IsWaveBasis b ψ s lam) (j : ℕ) : ProbabilityMeasure ℍ := ⟨waveMeas ψ j, isProb_waveMeas hb j⟩

theorem integral_waveP (hb : IsWaveBasis b ψ s lam) (j : ℕ) (f : ℍ → ℝ) :
    ∫ z, f z ∂(waveP hb j : Measure ℍ) = ∫ z in tile, f z * ‖ψ j z‖ ^ 2 := by
  show ∫ z, f z ∂(waveMeas ψ j) = _
  rw [waveMeas, integral_withDensity_eq_integral_toReal_smul₀ (integrableOn_sq hb j).aemeasurable.ennreal_ofReal
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  refine integral_congr_ae (ae_of_all _ fun z => ?_)
  simp only [smul_eq_mul]
  rw [ENNReal.toReal_ofReal (by positivity), mul_comm]

/-- **Lindenstrauss's theorem** (Annals 163, 2006), the statement: every probability measure that is a weak limit of the measures
`|ψ_j|² dA` along indices tending to infinity is a multiple of the area of the table. -/
def LimitsAreArea : Prop :=
  ∀ (b : HilbertBasis ℕ ℂ H) (ψ : ℕ → ℂ → ℂ) (s : ℕ → ℂ) (lam : ℕ → ℕ → ℂ) (hb : IsWaveBasis b ψ s lam)
    (φ : ℕ → ℕ), Tendsto φ atTop atTop → ∀ ν : ProbabilityMeasure ℍ, Tendsto (fun n => waveP hb (φ n)) atTop (𝓝 ν) →
      ∃ c : ℝ≥0∞, (ν : Measure ℍ) = c • volume.restrict tile

/-- **Soundararajan's theorem** (Annals 172, 2010), the statement: no mass escapes into the cusp, uniformly in `j`. -/
def NoEscape : Prop :=
  ∀ (b : HilbertBasis ℕ ℂ H) (ψ : ℕ → ℂ → ℂ) (s : ℕ → ℂ) (lam : ℕ → ℕ → ℂ), IsWaveBasis b ψ s lam →
    ∀ ε : ℝ, 0 < ε → ∃ Y : ℝ, ∀ j, ∫ z in tile ∩ {z | Y < z.im}, ‖ψ j z‖ ^ 2 ≤ ε

/-- The table below the height `Y`, with its walls. -/
def lowTile (Y : ℝ) : Set ℍ :=
  {z | 0 ≤ z.re ∧ z.re ≤ 1 / 2 ∧ 1 ≤ Complex.normSq z ∧ z.im ≤ Y}

theorem isCompact_lowTile (Y : ℝ) : IsCompact (lowTile Y) := by
  set K : Set ℂ := {w | 0 ≤ w.re ∧ w.re ≤ 1 / 2 ∧ 1 ≤ Complex.normSq w ∧ 0 ≤ w.im ∧ w.im ≤ Y} with hK
  have hKc : IsCompact K := by
    refine Metric.isCompact_of_isClosed_isBounded ?_ ?_
    · refine (isClosed_le continuous_const Complex.continuous_re).inter ((isClosed_le Complex.continuous_re continuous_const).inter
        ((isClosed_le continuous_const Complex.continuous_normSq).inter ((isClosed_le continuous_const Complex.continuous_im).inter
          (isClosed_le Complex.continuous_im continuous_const))))
    · refine (Metric.isBounded_closedBall (x := (0 : ℂ)) (r := 1 / 2 + |Y|)).subset fun w hw => ?_
      rw [Metric.mem_closedBall, dist_zero_right]
      refine (Complex.norm_le_abs_re_add_abs_im w).trans ?_
      rw [abs_of_nonneg hw.1, abs_of_nonneg hw.2.2.2.1]
      linarith [hw.2.1, hw.2.2.2.2, le_abs_self Y]
  have hpos : ∀ w ∈ K, 0 < w.im := fun w hw => by
    have h1 := hw.2.2.1
    rw [Complex.normSq_apply] at h1
    have h2 : w.re * w.re ≤ 1 / 4 := by nlinarith [hw.1, hw.2.1]
    have h3 : 0 ≤ w.im := hw.2.2.2.1
    nlinarith
  have e : lowTile Y = ((↑) : ℍ → ℂ) ⁻¹' K := by
    ext z
    simp only [lowTile, hK, mem_ofPred_eq, mem_preimage]
    constructor
    · rintro ⟨a, b, c, d⟩; exact ⟨a, b, c, z.im_pos.le, d⟩
    · rintro ⟨a, b, c, -, d⟩; exact ⟨a, b, c, d⟩
  rw [e, isEmbedding_coe.isCompact_iff, image_preimage_eq_inter_range]
  convert hKc using 1
  refine inter_eq_left.2 fun w hw => ?_
  exact ⟨⟨w, hpos w hw⟩, rfl⟩

theorem tile_diff_lowTile (Y : ℝ) : tile ∩ (lowTile Y)ᶜ ⊆ tile ∩ {z | Y < z.im} := fun z hz => by
  refine ⟨hz.1, ?_⟩
  by_contra h
  exact hz.2 ⟨hz.1.1.le, hz.1.2.1.le, hz.1.2.2.le, not_lt.1 h⟩

theorem measurableSet_lowTile (Y : ℝ) : MeasurableSet (lowTile Y) := (isCompact_lowTile Y).isClosed.measurableSet

/-- `NoEscape` makes the measures tight. -/
theorem isTight_waveP (hS : NoEscape) (hb : IsWaveBasis b ψ s lam) :
    IsTightMeasureSet {((μ : ProbabilityMeasure ℍ) : Measure ℍ) | μ ∈ range (waveP hb)} := by
  rw [isTightMeasureSet_iff_exists_isCompact_measure_compl_le]
  intro ε hε
  rcases eq_or_ne ε ⊤ with rfl | hε'
  · exact ⟨∅, isCompact_empty, fun _ _ => le_top⟩
  obtain ⟨Y, hY⟩ := hS b ψ s lam hb ε.toReal (ENNReal.toReal_pos hε.ne' hε')
  refine ⟨lowTile Y, isCompact_lowTile Y, ?_⟩
  rintro _ ⟨_, ⟨j, rfl⟩, rfl⟩
  show waveMeas ψ j (lowTile Y)ᶜ ≤ ε
  rw [waveMeas_apply hb j (measurableSet_lowTile Y).compl]
  have h1 : ∫ z in tile ∩ (lowTile Y)ᶜ, ‖ψ j z‖ ^ 2 ≤ ∫ z in tile ∩ {z | Y < z.im}, ‖ψ j z‖ ^ 2 :=
    setIntegral_mono_set ((integrableOn_sq hb j).mono_set inter_subset_left) (ae_of_all _ fun z => by positivity)
      (Eventually.of_forall (tile_diff_lowTile Y))
  calc ENNReal.ofReal (∫ z in tile ∩ (lowTile Y)ᶜ, ‖ψ j z‖ ^ 2) ≤ ENNReal.ofReal ε.toReal :=
        ENNReal.ofReal_le_ofReal (h1.trans (hY j))
    _ = ε := ENNReal.ofReal_toReal hε'

/-- **Quantum unique ergodicity from Lindenstrauss's and Soundararajan's theorems.** -/
theorem que_of_limits_noEscape (hL : LimitsAreArea) (hS : NoEscape) (hb : IsWaveBasis b ψ s lam) {f : ℍ → ℝ}
    (hf : Continuous f) (hfc : HasCompactSupport f) :
    Tendsto (fun j => ∫ z in tile, f z * ‖ψ j z‖ ^ 2) atTop (𝓝 ((volume.real tile)⁻¹ * ∫ z in tile, f z)) := by
  obtain ⟨M, hM⟩ := hfc.exists_bound_of_continuous hf
  set F : ℍ →ᵇ ℝ := BoundedContinuousFunction.mkOfBound ⟨f, hf⟩ (2 * M) fun x y => by
    have h1 := hM x
    have h2 := hM y
    show dist (f x) (f y) ≤ 2 * M
    rw [Real.dist_eq]
    have := abs_sub (f x) (f y)
    rw [Real.norm_eq_abs] at h1 h2
    linarith with hF
  have hcomp := isCompact_closure_of_isTightMeasureSet (isTight_waveP hS hb)
  refine tendsto_of_subseq_tendsto fun ns hns => ?_
  obtain ⟨ν, -, φ, hφ, hν⟩ := hcomp.tendsto_subseq (x := fun n => waveP hb (ns n)) fun n => subset_closure ⟨ns n, rfl⟩
  have hφ' : Tendsto (fun n => ns (φ n)) atTop atTop := hns.comp hφ.tendsto_atTop
  obtain ⟨c, hc⟩ := hL b ψ s lam hb _ hφ' ν hν
  -- the constant
  have h1 : c * volume tile = 1 := by
    have h2 := measure_univ (μ := (ν : Measure ℍ))
    rw [hc, Measure.smul_apply, Measure.restrict_apply_univ, smul_eq_mul] at h2
    exact h2
  have hc' : c = (volume tile)⁻¹ := ENNReal.eq_inv_of_mul_eq_one_left h1
  have h3 : ∫ z, F z ∂(ν : Measure ℍ) = (volume.real tile)⁻¹ * ∫ z in tile, f z := by
    rw [hc, integral_smul_measure, hc', ENNReal.toReal_inv, smul_eq_mul]
    rfl
  refine ⟨φ, ?_⟩
  have h4 := (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.1 hν) F
  rw [h3] at h4
  refine h4.congr fun n => ?_
  simp only [Function.comp]
  rw [integral_waveP hb]
  rfl

end RH.GravityLaw.ClassicalLimit
