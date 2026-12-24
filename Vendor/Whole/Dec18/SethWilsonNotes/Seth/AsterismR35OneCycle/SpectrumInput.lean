import Vendor.Whole.Dec18.SethWilsonNotes.Seth.AsterismR35OneCycle.GraphSpectrum
import Vendor.Whole.Dec18.SethWilsonNotes.Seth.AsterismR35OneCycle.MainOff

set_option autoImplicit false

open MeasureTheory

namespace R35

noncomputable section

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Analytic inputs with the vacuum and spin-zero parts already removed.
The tail estimate is in terms of the spin masses, before any use of
graph readings or signed subtraction. -/
structure PositiveModes (μ : Measure Ω) (p s : ℝ) (m : ℕ → ℝ) (f : Ω → ℝ) where
  half : Ω → ℝ
  one : Ω → ℝ
  tail : Ω → ℝ
  half_moments : EvenMoments μ half (m 1) (2 * m 1 ^ 2)
  one_moments : EvenMoments μ one (m 2) (11 / 3 * m 2 ^ 2)
  tail_nonneg : ∀ᵐ ω ∂μ, 0 ≤ tail ω
  tail_integrable : Integrable (fun ω => tail ω ^ p) μ
  hypercontractive : moment μ p tail ^ 2 ≤
    ∑' k : ℕ, grossWeight s (k + 3) * m (k + 3)
  nonneg : ∀ᵐ ω ∂μ, 0 ≤ f ω
  meas : AEStronglyMeasurable f μ
  dom : ∀ᵐ ω ∂μ, f ω ≤ half ω + one ω + tail ω

variable {μ : Measure Ω} {p s : ℝ} {g : GraphReadings} {a r : Ω → ℝ}

private def PositiveModes.toInput {m : ℕ → ℝ} {v : ℝ} (h : PositiveModes μ p s m a)
    (hn : ∀ k, 0 ≤ m k)
    (hs : HasSum (fun k : ℕ => grossWeight s (k + 3) * m (k + 3))
      (v - Real.exp (3 / 2 * s) * m 1 - Real.exp (4 * s) * m 2)) :
    OneCycleInput μ p s 0 (m 1) (m 2) v a where
  v0_nonneg := le_rfl
  v12_nonneg := hn 1
  v2_nonneg := hn 2
  low := h.half
  spin := h.one
  tail := h.tail
  low_moments := by simpa using h.half_moments
  spin_moments := h.one_moments
  tail_data := {
    mass := fun k => m (k + 3)
    mass_nonneg := fun k => hn (k + 3)
    energy := v - Real.exp (3 / 2 * s) * m 1 - Real.exp (4 * s) * m 2
    series := hs
    gross := h.hypercontractive.trans_eq hs.tsum_eq
    budget := by linarith
    nonneg := h.tail_nonneg
    integrable := h.tail_integrable }
  nonneg := h.nonneg
  meas := h.meas
  dom := h.dom

/-- Construct the full first-corner input from the joint spectrum. -/
def GraphSpectrum.cornerInput (h : GraphSpectrum g s)
    (x : PositiveModes μ p s (fun k => (h.mass k).a) a) :
    OneCycleInput μ p s g.q0.a g.q12.a g.q2.a g.qg.a a := by
  have hs := h.corner_series
  rw [h.q0_eq, h.zero_corner, sub_zero, h.q12_eq, h.q2_eq] at hs
  rw [h.q0_eq, h.zero_corner, h.q12_eq, h.q2_eq]
  exact x.toInput (fun k => (h.nonneg k).1) hs

/-- Off-corner spin-zero entries have been allocated to the main block.
The derived tail budget uses that same mass once and only once. -/
def GraphSpectrum.offInput (h : GraphSpectrum g s)
    (x : PositiveModes μ p s (fun k => (h.mass k).off) r) :
    OneCycleInput μ p s 0 g.q12.off g.q2.off (g.qg.off - g.q0.off) r := by
  have hs := h.off_series
  rw [h.q12_eq, h.q2_eq] at hs
  rw [h.q12_eq, h.q2_eq]
  exact x.toInput (fun k => (h.nonneg k).off) hs

variable [IsProbabilityMeasure μ] {𝕜 E F U V : Type*} [NontriviallyNormedField 𝕜]
  [NormedAddCommGroup E] [NormedAddCommGroup F] [NormedAddCommGroup U] [NormedAddCommGroup V]
  [NormedSpace 𝕜 E] [NormedSpace 𝕜 F] [NormedSpace 𝕜 U] [NormedSpace 𝕜 V]

/-- Joint raw graph data, two positive-spin decompositions and the actual
pointwise operator splitting suffice. Neither signed budget is a premise. -/
theorem GraphSpectrum.operator_le (h : GraphSpectrum g (sGross p))
    {T : Ω → WithLp 2 (E × F) →L[𝕜] WithLp 2 (U × V)} (hp : p = 3 ∨ p = 4)
    (ha : PositiveModes μ p (sGross p) (fun k => (h.mass k).a) a)
    (hr : PositiveModes μ p (sGross p) (fun k => (h.mass k).off) r)
    (hm : AEStronglyMeasurable (fun ω => ‖T ω‖) μ)
    (hs : ∀ᵐ ω ∂μ, OperatorSplit (T ω) (a ω) (Real.sqrt (h.mass 0).b)
      (Real.sqrt (h.mass 0).c) (Real.sqrt (h.mass 0).d) (r ω)) :
    Integrable (fun ω => ‖T ω‖ ^ p) μ ∧
      moment μ p (fun ω => ‖T ω‖) ≤ g.mainLp p + g.remOff p := by
  apply operator_mainOff_le hp (h.cornerInput ha) (h.offInput hr) hm
  rw [h.q0_eq]
  exact hs

end

end R35
