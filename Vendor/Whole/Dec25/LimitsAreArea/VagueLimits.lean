import Vendor.Whole.Dec24.GravityLaw.ClassicalLimit
import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.Real
import Mathlib.MeasureTheory.Measure.Portmanteau

/-!
# `LimitsAreArea`: the statement against test functions, and Lindenstrauss's own (vague) form

`ClassicalLimit.LimitsAreArea` (`Vendor/Whole/Dec24/GravityLaw/ClassicalLimit/QueLimits.lean:68`) is one of the seven open
inputs of Root I. This file restates it and joins it to the statements around it.

Used by name:
* `RH.GravityLaw.ClassicalLimit.waveP`, `integral_waveP`, `LimitsAreArea`, `NoEscape`, `QuantumUniqueErgodicity`
  (`Vendor/Whole/Dec24/GravityLaw/ClassicalLimit/QueLimits.lean`, `ClassicalLimit.lean`);
* `RH.GravityLaw.WeylLaw.area_tile` (`Vendor/Whole/Dec24/GravityLaw/WeylLaw/Area.lean`);
* Mathlib: `Measure.ext_of_integral_eq_on_compactlySupported` (Riesz–Markov–Kakutani uniqueness),
  `ProbabilityMeasure.tendsto_iff_forall_integral_tendsto`, `ProbabilityMeasure.limsup_measure_closed_le_of_tendsto`
  (portmanteau).

New:
* `limitsAreArea_iff_test`: `LimitsAreArea` is the statement `LimitsOnTest`: every weak limit `ν` integrates every continuous
  `f` of compact support to the mean `(area)⁻¹ ∫_tile f`.
* `limit_compl_closure`: a weak limit gives no mass outside the closed table.
* `VagueLimitsAreArea`: Lindenstrauss's theorem as the Annals paper states it, for **vague** limits (against `C_c`): every
  finite measure `μ` with `∫_tile f |ψ_{φ n}|² → ∫ f dμ` for all `f ∈ C_c(ℍ)` is `c · area`. Mass may escape to the cusp, so
  `c` is not fixed. `limitsAreArea_of_vague`: it gives the tree's `LimitsAreArea`.
* `vague_of_que`, `limitsAreArea_of_que`: quantum unique ergodicity gives both. So, with
  `que_of_lindenstrauss_soundararajan`, `QUE ⇔ LimitsAreArea ∧ NoEscape` up to the one implication `QUE → NoEscape` not
  written here, and `VagueLimitsAreArea ∧ NoEscape → QUE`.

Triviality: `VagueLimitsAreArea` and `LimitsAreArea` are different statements (vague convergence of a finite measure
against weak convergence of probability measures); neither is the conclusion of the other by construction. `LimitsOnTest`
is the same statement as `LimitsAreArea` and is proved equivalent to it (`limitsAreArea_iff_test`), which is its purpose.
-/

set_option autoImplicit false

noncomputable section

namespace RH.GravityLaw.LimitsAreAreaProof

open scoped Topology ENNReal NNReal CompactlySupported BoundedContinuousFunction
open UpperHalfPlane MeasureTheory Set Filter RH.BilliardBound RH.GravityLaw.WaveBasis RH.GravityLaw.ClassicalLimit

variable {b : HilbertBasis ℕ ℂ H} {ψ : ℕ → ℂ → ℂ} {s : ℕ → ℂ} {lam : ℕ → ℕ → ℂ}

/-- A continuous function of compact support as a bounded continuous function. -/
theorem exists_bcf {f : ℍ → ℝ} (hf : Continuous f) (hfc : HasCompactSupport f) : ∃ F : ℍ →ᵇ ℝ, ⇑F = f := by
  obtain ⟨M, hM⟩ := hfc.exists_bound_of_continuous hf
  exact ⟨BoundedContinuousFunction.ofNormedAddCommGroup f hf M hM, rfl⟩

/-- Weak convergence of the wave measures, against one bounded continuous function. -/
theorem tendsto_integral_of_tendsto (hb : IsWaveBasis b ψ s lam) {φ : ℕ → ℕ} {ν : ProbabilityMeasure ℍ}
    (hν : Tendsto (fun n => waveP hb (φ n)) atTop (𝓝 ν)) (F : ℍ →ᵇ ℝ) :
    Tendsto (fun n => ∫ z in tile, F z * ‖ψ (φ n) z‖ ^ 2) atTop (𝓝 (∫ z, F z ∂(ν : Measure ℍ))) := by
  have h := (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.1 hν) F
  refine h.congr fun n => ?_
  show ∫ z, F z ∂(waveP hb (φ n) : Measure ℍ) = _
  rw [integral_waveP hb]

/-- `|ψ_j|² dA` gives no mass outside the closed table. -/
theorem waveMeas_compl_closure (j : ℕ) : waveMeas ψ j (closure tile)ᶜ = 0 := by
  have hm : MeasurableSet (closure tile)ᶜ := isClosed_closure.isOpen_compl.measurableSet
  rw [waveMeas, withDensity_apply _ hm, Measure.restrict_restrict hm]
  have : (closure tile)ᶜ ∩ tile = ∅ := by
    rw [inter_comm]
    exact (disjoint_compl_right_iff_subset.2 subset_closure).inter_eq
  rw [this, Measure.restrict_empty, lintegral_zero_measure]

/-- **A weak limit lives on the closed table.** -/
theorem limit_compl_closure (hb : IsWaveBasis b ψ s lam) {φ : ℕ → ℕ} {ν : ProbabilityMeasure ℍ}
    (hν : Tendsto (fun n => waveP hb (φ n)) atTop (𝓝 ν)) : (ν : Measure ℍ) (closure tile)ᶜ = 0 := by
  have hm : MeasurableSet (closure tile) := isClosed_closure.measurableSet
  have h1 : ∀ n, ((waveP hb (φ n) : ProbabilityMeasure ℍ) : Measure ℍ) (closure tile) = 1 := fun n => by
    rw [← prob_compl_eq_zero_iff hm]
    exact waveMeas_compl_closure (φ n)
  have h2 := ProbabilityMeasure.limsup_measure_closed_le_of_tendsto hν (isClosed_closure (s := tile))
  simp only [h1, limsup_const] at h2
  rw [prob_compl_eq_zero_iff hm]
  exact le_antisymm prob_le_one h2

theorem volume_tile_ne_zero : (volume : Measure ℍ) tile ≠ 0 := by
  rw [WeylLaw.area_tile, ENNReal.ofReal_ne_zero_iff]
  positivity

theorem inv_volume_tile_ne_top : ((volume : Measure ℍ) tile)⁻¹ ≠ ⊤ :=
  ENNReal.inv_ne_top.2 volume_tile_ne_zero

/-- The normalised area of the table. -/
def areaP : Measure ℍ := ((volume : Measure ℍ) tile)⁻¹ • (volume : Measure ℍ).restrict tile

instance : (areaP : Measure ℍ).Regular := Measure.Regular.smul inv_volume_tile_ne_top

theorem integral_areaP (f : ℍ → ℝ) : ∫ z, f z ∂areaP = ((volume : Measure ℍ).real tile)⁻¹ * ∫ z in tile, f z := by
  rw [areaP, integral_smul_measure, ENNReal.toReal_inv, smul_eq_mul]
  rfl

/-- **`LimitsAreArea` against test functions**: every weak limit `ν` of the wave measures has
`∫ f dν = (area)⁻¹ ∫_tile f` for every continuous `f` of compact support. -/
def LimitsOnTest : Prop :=
  ∀ (b : HilbertBasis ℕ ℂ H) (ψ : ℕ → ℂ → ℂ) (s : ℕ → ℂ) (lam : ℕ → ℕ → ℂ) (hb : IsWaveBasis b ψ s lam)
    (φ : ℕ → ℕ), Tendsto φ atTop atTop → ∀ ν : ProbabilityMeasure ℍ, Tendsto (fun n => waveP hb (φ n)) atTop (𝓝 ν) →
      ∀ f : ℍ → ℝ, Continuous f → HasCompactSupport f →
        ∫ z, f z ∂(ν : Measure ℍ) = ((volume : Measure ℍ).real tile)⁻¹ * ∫ z in tile, f z

/-- In `LimitsAreArea` the constant is forced: a probability measure `c · area` has `c = (area)⁻¹`. -/
theorem eq_areaP {ν : ProbabilityMeasure ℍ} {c : ℝ≥0∞} (hc : (ν : Measure ℍ) = c • volume.restrict tile) :
    (ν : Measure ℍ) = areaP := by
  have h1 : c * volume tile = 1 := by
    have h2 := measure_univ (μ := (ν : Measure ℍ))
    rw [hc, Measure.smul_apply, Measure.restrict_apply_univ, smul_eq_mul] at h2
    exact h2
  rw [hc, areaP, ENNReal.eq_inv_of_mul_eq_one_left h1]

/-- **`LimitsAreArea` is `LimitsOnTest`**: one direction is the value of the constant, the other the uniqueness of a Radon
measure given its integrals on `C_c(ℍ)` (Riesz–Markov–Kakutani). -/
theorem limitsAreArea_iff_test : LimitsAreArea ↔ LimitsOnTest := by
  constructor
  · intro hL b ψ s lam hb φ hφ ν hν f _ _
    obtain ⟨c, hc⟩ := hL b ψ s lam hb φ hφ ν hν
    rw [eq_areaP hc, integral_areaP]
  · intro hT b ψ s lam hb φ hφ ν hν
    refine ⟨((volume : Measure ℍ) tile)⁻¹, ?_⟩
    show (ν : Measure ℍ) = areaP
    refine Measure.ext_of_integral_eq_on_compactlySupported fun f => ?_
    rw [hT b ψ s lam hb φ hφ ν hν f (map_continuous f) f.hasCompactSupport, integral_areaP]

/-- **Lindenstrauss's theorem as stated in the Annals** (Ann. of Math. 163 (2006), Theorem 1.4 for `SL₂(ℤ)`), on the
tree's table: a finite measure `μ` that is the vague limit of `|ψ_{φ n}|² dA`, `φ n → ∞` (convergence against every
continuous function of compact support), is a constant multiple of the area of the table. -/
def VagueLimitsAreArea : Prop :=
  ∀ (b : HilbertBasis ℕ ℂ H) (ψ : ℕ → ℂ → ℂ) (s : ℕ → ℂ) (lam : ℕ → ℕ → ℂ), IsWaveBasis b ψ s lam →
    ∀ φ : ℕ → ℕ, Tendsto φ atTop atTop → ∀ μ : Measure ℍ, IsFiniteMeasure μ →
      (∀ f : C_c(ℍ, ℝ), Tendsto (fun n => ∫ z in tile, f z * ‖ψ (φ n) z‖ ^ 2) atTop (𝓝 (∫ z, f z ∂μ))) →
        ∃ c : ℝ≥0∞, μ = c • volume.restrict tile

/-- **Lindenstrauss's vague form gives the tree's `LimitsAreArea`**: a weak limit of probability measures is a vague limit. -/
theorem limitsAreArea_of_vague (hV : VagueLimitsAreArea) : LimitsAreArea := by
  intro b ψ s lam hb φ hφ ν hν
  refine hV b ψ s lam hb φ hφ ν inferInstance fun f => ?_
  obtain ⟨F, hF⟩ := exists_bcf (map_continuous f) f.hasCompactSupport
  have h := tendsto_integral_of_tendsto hb hν F
  rwa [hF] at h

/-- **Quantum unique ergodicity gives Lindenstrauss's vague form.** -/
theorem vague_of_que (hQ : QuantumUniqueErgodicity) : VagueLimitsAreArea := by
  intro b ψ s lam hb φ hφ μ hμ hlim
  refine ⟨((volume : Measure ℍ) tile)⁻¹, ?_⟩
  show μ = areaP
  refine Measure.ext_of_integral_eq_on_compactlySupported fun f => ?_
  have h2 := (hQ b ψ s lam hb f (map_continuous f) f.hasCompactSupport).comp hφ
  rw [integral_areaP]
  exact tendsto_nhds_unique (hlim f) h2

/-- **Quantum unique ergodicity gives `LimitsAreArea`.** -/
theorem limitsAreArea_of_que (hQ : QuantumUniqueErgodicity) : LimitsAreArea :=
  limitsAreArea_of_vague (vague_of_que hQ)

/-- **Lindenstrauss's vague form and Soundararajan's no-escape give quantum unique ergodicity**
(`que_of_lindenstrauss_soundararajan`). -/
theorem que_of_vague_noEscape (hV : VagueLimitsAreArea) (hS : NoEscape) : QuantumUniqueErgodicity :=
  que_of_lindenstrauss_soundararajan (limitsAreArea_of_vague hV) hS

end RH.GravityLaw.LimitsAreAreaProof

#print axioms RH.GravityLaw.LimitsAreAreaProof.limitsAreArea_iff_test
#print axioms RH.GravityLaw.LimitsAreAreaProof.limitsAreArea_of_vague
#print axioms RH.GravityLaw.LimitsAreAreaProof.vague_of_que
#print axioms RH.GravityLaw.LimitsAreAreaProof.limitsAreArea_of_que
#print axioms RH.GravityLaw.LimitsAreAreaProof.que_of_vague_noEscape
#print axioms RH.GravityLaw.LimitsAreAreaProof.limit_compl_closure
#print axioms RH.GravityLaw.LimitsAreAreaProof.tendsto_integral_of_tendsto
#print axioms RH.GravityLaw.LimitsAreAreaProof.eq_areaP
#print axioms RH.GravityLaw.ClassicalLimit.que_of_lindenstrauss_soundararajan
#print axioms RH.GravityLaw.ClassicalLimit.integral_waveP
#print axioms RH.GravityLaw.WeylLaw.area_tile
