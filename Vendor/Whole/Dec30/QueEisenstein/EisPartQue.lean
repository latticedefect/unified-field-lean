import Vendor.Whole.Dec30.QueEisenstein.IncEisTest

/-!
# The Eisenstein part from quantum unique ergodicity, and so from Lindenstrauss's theorem

**Hits used by name.**
* `eisC`, `continuous_eisC`, `eisC_nonneg`, `incEis_eq_ofReal_eisC` (`IncEisTest.lean`).
* `RH.WaveSystem.TrackD1.incEis_eq_zero` (`Vendor/Whole/Dec30/WaveSystem/TrackD1/Pseis.lean`): `incEis h = 0` above
  `max B a⁻¹`; `RH.BilliardBound.generic`, `ae_generic`, `tile`, `measurableSet_tile`.
* `TestProfile.bounds` (`Vendor/Whole/Dec25/LimitsAreArea/AfterEisenstein.lean`); `EisensteinPartR`, `mean`
  (`Weyl.lean`); `eisensteinPart_iff_R`, `eisensteinPartR_iff_coeff`, `EisensteinPart`, `EisensteinCoeff`.
* `RH.GravityLaw.ClassicalLimit.QuantumUniqueErgodicity` (`Vendor/Whole/Dec24/GravityLaw/ClassicalLimit.lean`).
* `VagueLimitsAreArea`, `limitsAreArea_of_vague` (`VagueLimits.lean`): **Lindenstrauss's theorem** (E. Lindenstrauss,
  *Invariant measures and arithmetic quantum unique ergodicity*, Ann. of Math. 163 (2006) 165–219), the tree's named outside
  proof; `limitsAreArea_iff_que` (`AfterNoEscape.lean`), which uses `noEscape`, **Soundararajan's theorem** (Ann. of Math. 172
  (2010) 1529–1538), proved in the tree (`Vendor/Whole/Dec25/NoEscape/Join.lean`).
* the pattern of `isCompact_lowTile` (`Vendor/Whole/Dec24/GravityLaw/ClassicalLimit/QueLimits.lean`): compact boxes in `ℍ`.

**New.**
* `isCompact_box`: `{p ≤ Re z ≤ q, c ≤ Im z ≤ d}` is compact in `ℍ` for `c > 0`.
* **`exists_test`**: for every test profile `h` a continuous `f : ℍ → ℝ` of compact support equal to `incEis h` at every generic
  point of the table: `eisC h` times a cutoff that is `1` on the table below `max(B, a⁻¹, 1)`.
* **`eisensteinPartR_of_que`**: `QuantumUniqueErgodicity → EisensteinPartR`.
* **`eisensteinPartR_of_lindenstrauss`**, `eisensteinPart_of_lindenstrauss`, `eisensteinCoeff_of_lindenstrauss`: from
  `VagueLimitsAreArea`, the Eisenstein part in each of its three forms.

**What it teaches.** In physics: the high-energy states of the billiard spread evenly over every incomplete Eisenstein
series, i.e. over every profile in the height of the cusp, because they spread evenly over everything (the classical limit
is the Liouville measure). In number theory: by `EisensteinCoeff` the Fourier coefficients `a_n^{(j)}(y)` of the waves satisfy
`∫ y⁻² h(y) Σ_n |a_n^{(j)}(y)|² dy → (3/π) ∫ y⁻² h(y) dy` for every profile, a statement on the Rankin–Selberg integrals of
the waves that the ergodic theorem delivers without any bound on an `L`-function.

**What is not here.** The analytic route (`MellinShift`, and its consequence for the symmetric square, `QueSymSq.lean`).
-/

set_option autoImplicit false

noncomputable section

namespace RH.QueEisenstein

open MeasureTheory Set Filter UpperHalfPlane RH.BilliardBound RH.GravityLaw.WaveBasis RH.GravityLaw.ClassicalLimit
  RH.GravityLaw.LimitsAreAreaProof
open scoped ENNReal Topology

/-- A closed box `p ≤ Re z ≤ q`, `c ≤ Im z ≤ d` with `c > 0` is compact in `ℍ`. -/
theorem isCompact_box {p q c d : ℝ} (hc : 0 < c) :
    IsCompact {z : ℍ | z.re ∈ Icc p q ∧ z.im ∈ Icc c d} := by
  set K : Set ℂ := Icc p q ×ℂ Icc c d with hK
  have hKc : IsCompact K := isCompact_Icc.reProdIm isCompact_Icc
  have e : {z : ℍ | z.re ∈ Icc p q ∧ z.im ∈ Icc c d} = ((↑) : ℍ → ℂ) ⁻¹' K := by
    ext z
    simp [hK, Complex.mem_reProdIm]
  rw [e, isEmbedding_coe.isCompact_iff, image_preimage_eq_inter_range]
  convert hKc using 1
  refine inter_eq_left.2 fun w hw => ?_
  rw [hK, Complex.mem_reProdIm] at hw
  exact ⟨⟨w, lt_of_lt_of_le hc hw.2.1⟩, rfl⟩

theorem half_lt_im_of_tile {z : ℍ} (hz : z ∈ tile) : 1 / 2 < z.im := by
  have h1 := hz.2.2
  rw [Complex.normSq_apply, UpperHalfPlane.coe_re, UpperHalfPlane.coe_im] at h1
  nlinarith [z.im_pos, hz.1, hz.2.1]

/-- **The incomplete Eisenstein series as a test function of compact support.** -/
theorem exists_test {h : ℝ → ℝ} (hh : TestProfile h) :
    ∃ f : ℍ → ℝ, Continuous f ∧ HasCompactSupport f ∧
      ∀ z ∈ tile, z ∈ generic → f z = (incEis (fun y => ENNReal.ofReal (h y)) z).toReal := by
  obtain ⟨a, M, B, ha, -, -, hlow, hhigh⟩ := hh.bounds
  set Y₀ : ℝ := max (max B a⁻¹) 1 with hY₀
  have hY1 : 1 ≤ Y₀ := le_max_right _ _
  let ρr : ContDiffBump (1 / 4 : ℝ) := ⟨1 / 4, 1 / 2, by norm_num, by norm_num⟩
  let ρi : ContDiffBump ((1 / 2 + Y₀) / 2 : ℝ) :=
    ⟨(Y₀ - 1 / 2) / 2, (Y₀ - 1 / 2) / 2 + 1 / 4, by linarith, by linarith⟩
  have hri : ρr.rIn = 1 / 4 := rfl
  have hro : ρr.rOut = 1 / 2 := rfl
  have hii : ρi.rIn = (Y₀ - 1 / 2) / 2 := rfl
  have hio : ρi.rOut = (Y₀ - 1 / 2) / 2 + 1 / 4 := rfl
  refine ⟨fun z => eisC h z * (ρr z.re * ρi z.im), ?_, ?_, ?_⟩
  · exact (continuous_eisC hh).mul
      ((ρr.continuous.comp UpperHalfPlane.continuous_re).mul (ρi.continuous.comp UpperHalfPlane.continuous_im))
  · refine HasCompactSupport.intro (isCompact_box (p := -1 / 4) (q := 3 / 4) (c := 1 / 4) (d := Y₀ + 1 / 4)
      (by norm_num)) fun z hz => ?_
    have h0 : ρr z.re = 0 ∨ ρi z.im = 0 := by
      by_cases hre : z.re ∈ Icc (-1 / 4 : ℝ) (3 / 4)
      · right
        have him : z.im ∉ Icc (1 / 4 : ℝ) (Y₀ + 1 / 4) := fun him => hz ⟨hre, him⟩
        rw [← Function.notMem_support, ρi.support_eq, Metric.mem_ball, Real.dist_eq, abs_lt, hio]
        intro hb
        exact him ⟨by linarith [hb.1], by linarith [hb.2]⟩
      · left
        rw [← Function.notMem_support, ρr.support_eq, Metric.mem_ball, Real.dist_eq, abs_lt, hro]
        intro hb
        exact hre ⟨by linarith [hb.1], by linarith [hb.2]⟩
    rcases h0 with h0 | h0 <;> simp [h0]
  · intro z hzt hzg
    have key := incEis_eq_ofReal_eisC hh hzg
    have him := half_lt_im_of_tile hzt
    by_cases hy : z.im ≤ Y₀
    · have h1 : ρr z.re = 1 := ρr.one_of_mem_closedBall (by
        rw [Metric.mem_closedBall, Real.dist_eq, abs_le, hri]
        constructor <;> linarith [hzt.1, hzt.2.1])
      have h2 : ρi z.im = 1 := ρi.one_of_mem_closedBall (by
        rw [Metric.mem_closedBall, Real.dist_eq, abs_le, hii]
        constructor <;> linarith)
      simp only [h1, h2, mul_one]
      rw [key, ENNReal.toReal_ofReal (eisC_nonneg hh z)]
    · push Not at hy
      have hz0 : incEis (fun y => ENNReal.ofReal (h y)) z = 0 :=
        RH.WaveSystem.TrackD1.incEis_eq_zero ha (fun y _ hy => by simp [hlow y hy])
          (fun y hy => by simp [hhigh y hy]) (lt_of_le_of_lt (le_max_left _ _) hy)
      have he : eisC h z = 0 :=
        le_antisymm (ENNReal.ofReal_eq_zero.1 (key.symm.trans hz0)) (eisC_nonneg hh z)
      simp [hz0, he]

/-- **Quantum unique ergodicity gives the Eisenstein part.** -/
theorem eisensteinPartR_of_que (hQ : QuantumUniqueErgodicity) : EisensteinPartR := by
  intro b ψ s lam hb h hh
  obtain ⟨f, hfc, hfs, hfeq⟩ := exists_test hh
  set E : ℍ → ℝ := fun z => (incEis (fun y => ENNReal.ofReal (h y)) z).toReal with hE
  have hae : ∀ᵐ z ∂(volume.restrict tile), f z = E z := by
    filter_upwards [ae_restrict_mem measurableSet_tile, ae_restrict_of_ae ae_generic] with z hz hg
    exact hfeq z hz hg
  have h1 := hQ b ψ s lam hb f hfc hfs
  have e1 : ∀ j, ∫ z in tile, f z * ‖ψ j z‖ ^ 2 = ∫ z in tile, E z * ‖ψ j z‖ ^ 2 := fun j =>
    integral_congr_ae (hae.mono fun z hz => by simp only [hz])
  have e2 : ∫ z in tile, f z = ∫ z in tile, E z := integral_congr_ae hae
  simp only [e1, e2] at h1
  exact h1

/-- **The Eisenstein part from Lindenstrauss's theorem** (with Soundararajan's no escape of mass, proved in the tree). -/
theorem eisensteinPartR_of_lindenstrauss (hV : VagueLimitsAreArea) : EisensteinPartR :=
  eisensteinPartR_of_que (limitsAreArea_iff_que.1 (limitsAreArea_of_vague hV))

theorem eisensteinPart_of_lindenstrauss (hV : VagueLimitsAreArea) : EisensteinPart :=
  eisensteinPart_iff_R.2 (eisensteinPartR_of_lindenstrauss hV)

/-- **The Rankin–Selberg integrals of the waves equidistribute**, from Lindenstrauss's theorem. -/
theorem eisensteinCoeff_of_lindenstrauss (hV : VagueLimitsAreArea) : EisensteinCoeff :=
  eisensteinPartR_iff_coeff.1 (eisensteinPartR_of_lindenstrauss hV)

end RH.QueEisenstein
