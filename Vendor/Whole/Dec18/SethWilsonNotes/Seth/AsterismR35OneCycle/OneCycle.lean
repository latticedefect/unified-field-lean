import Vendor.Whole.Dec18.SethWilsonNotes.Seth.AsterismR35OneCycle.Moment

set_option autoImplicit false

open MeasureTheory

namespace R35

noncomputable section

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Experiment 46B's time parameter. -/
def sGross (p : ℝ) : ℝ := 2 / 3 * Real.log (p - 1)

/-- Weight for twice-spin k in the squared energy. -/
def grossWeight (s : ℝ) (k : ℕ) : ℝ := Real.exp (s * k * (k + 2) / 2)

theorem grossWeight_one (s : ℝ) : grossWeight s 1 = Real.exp (3 / 2 * s) := by
  unfold grossWeight
  congr 1
  push_cast
  ring

theorem grossWeight_two (s : ℝ) : grossWeight s 2 = Real.exp (4 * s) := by
  unfold grossWeight
  congr 1
  push_cast
  ring

/-- A tail estimate and a separate energy budget. The series starts at spin 3/2.
The common budget must cover the displayed low modes and the entire tail together. -/
structure GrossTail (μ : Measure Ω) (p s v0 v12 v2 vg : ℝ) (tail : Ω → ℝ) where
  mass : ℕ → ℝ
  mass_nonneg : ∀ k, 0 ≤ mass k
  energy : ℝ
  series : HasSum (fun k : ℕ => grossWeight s (k + 3) * mass k) energy
  gross : moment μ p tail ^ 2 ≤ energy
  budget : v0 + Real.exp (3 / 2 * s) * v12 + Real.exp (4 * s) * v2 + energy ≤ vg
  nonneg : ∀ᵐ ω ∂μ, 0 ≤ tail ω
  integrable : Integrable (fun ω => tail ω ^ p) μ

/-- Inputs on one probability space, including the pointwise decomposition.
The two fourth moments and the tail inequality need independent justification. -/
structure OneCycleInput (μ : Measure Ω) (p s v0 v12 v2 vg : ℝ) (a : Ω → ℝ) where
  v0_nonneg : 0 ≤ v0
  v12_nonneg : 0 ≤ v12
  v2_nonneg : 0 ≤ v2
  low : Ω → ℝ
  spin : Ω → ℝ
  tail : Ω → ℝ
  low_moments : EvenMoments μ low (v0 + v12) (v0 ^ 2 + 6 * v0 * v12 + 2 * v12 ^ 2)
  spin_moments : EvenMoments μ spin v2 (11 / 3 * v2 ^ 2)
  tail_data : GrossTail μ p s v0 v12 v2 vg tail
  nonneg : ∀ᵐ ω ∂μ, 0 ≤ a ω
  meas : AEStronglyMeasurable a μ
  dom : ∀ᵐ ω ∂μ, a ω ≤ low ω + spin ω + tail ω

/-- The real formula in exp46b, lines 1137–1145. Only p = 3, 4 are used. -/
def lp1c (p s v0 v12 v2 vg : ℝ) : ℝ :=
  let e15 := Real.exp (3 / 2 * s)
  let e40 := Real.exp (4 * s)
  let c1_f := (11 / 3 : ℝ) ^ (if p = 4 then (1 : ℝ) / 4 else 1 / 6)
  let rem_sq := max 0 (vg - v0 - e15 * v12 - e40 * v2)
  let l2_m := Real.sqrt (v0 + v12)
  let l4_m := (v0 ^ 2 + 6 * v0 * v12 + 2 * v12 ^ 2) ^ ((1 : ℝ) / 4)
  let lp_m := if p = 4 then l4_m else l2_m ^ ((1 : ℝ) / 3) * l4_m ^ ((2 : ℝ) / 3)
  lp_m + c1_f * Real.sqrt v2 + Real.sqrt rem_sq

variable {μ : Measure Ω} {p s v0 v12 v2 vg : ℝ} {a : Ω → ℝ}

/-- The clamp does not justify subtracting unrelated upper bounds. The joint budget
already bounds the residual before clamping. -/
theorem GrossTail.bound (t : GrossTail μ p s v0 v12 v2 vg a) :
    moment μ p a ≤ Real.sqrt
      (max 0 (vg - v0 - Real.exp (3 / 2 * s) * v12 - Real.exp (4 * s) * v2)) := by
  apply le_of_sq_le_sq _ (Real.sqrt_nonneg _)
  rw [Real.sq_sqrt (le_max_left _ _)]
  exact t.gross.trans ((show t.energy ≤ _ from by linarith only [t.budget]).trans
    (le_max_right _ _))

private theorem fourth_factor (v : ℝ) (hv : 0 ≤ v) :
    (11 / 3 * v ^ 2) ^ ((1 : ℝ) / 4) =
      (11 / 3 : ℝ) ^ ((1 : ℝ) / 4) * Real.sqrt v := by
  rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 11 / 3) (sq_nonneg _),
    ← Real.rpow_natCast_mul hv, Real.sqrt_eq_rpow]
  norm_num

private theorem cubic_factor (v : ℝ) (hv : 0 ≤ v) :
    (Real.sqrt v) ^ ((1 : ℝ) / 3) * ((11 / 3 * v ^ 2) ^ ((1 : ℝ) / 4)) ^ ((2 : ℝ) / 3) =
      (11 / 3 : ℝ) ^ ((1 : ℝ) / 6) * Real.sqrt v := by
  have hc : (0 : ℝ) ≤ 11 / 3 := by norm_num
  have hs := Real.sqrt_nonneg v
  rw [fourth_factor v hv, Real.mul_rpow (Real.rpow_nonneg hc _) hs,
    ← Real.rpow_mul hc, mul_left_comm, ← Real.rpow_add_of_nonneg hs (by norm_num) (by norm_num)]
  norm_num

/-- The complete one-cycle inequality under its separate source hypotheses. In particular
v0 may be zero and vg may already have had the spin-zero mass removed. -/
theorem oneCycle_le [IsProbabilityMeasure μ] (h : OneCycleInput μ p s v0 v12 v2 vg a)
    (hp : p = 3 ∨ p = 4) :
    Integrable (fun ω => a ω ^ p) μ ∧ moment μ p a ≤ lp1c p s v0 v12 v2 vg := by
  have hp1 : 1 ≤ p := by rcases hp with rfl | rfl <;> norm_num
  obtain ⟨il, hl⟩ := h.low_moments.bound hp
  obtain ⟨is, hs⟩ := h.spin_moments.bound hp
  have hspin : moment μ p h.spin ≤
      (11 / 3 : ℝ) ^ (if p = 4 then (1 : ℝ) / 4 else 1 / 6) * Real.sqrt v2 := by
    apply hs.trans
    split
    · exact (fourth_factor _ h.v2_nonneg).le
    · exact (cubic_factor _ h.v2_nonneg).le
  have hn : ∀ᵐ ω ∂μ, 0 ≤ h.low ω + h.spin ω := by
    filter_upwards [h.low_moments.nonneg, h.spin_moments.nonneg] with ω h₁ h₂
    exact add_nonneg h₁ h₂
  obtain ⟨ils, hls⟩ := moment_add_le hp1 h.low_moments.nonneg h.spin_moments.nonneg il is
  obtain ⟨iall, hall⟩ := moment_add_le hp1 hn h.tail_data.nonneg ils h.tail_data.integrable
  obtain ⟨ia, ha⟩ := moment_mono (zero_lt_one.trans_le hp1) h.nonneg h.meas h.dom iall
  exact ⟨ia, (ha.trans hall).trans
    (add_le_add (hls.trans (add_le_add hl hspin)) h.tail_data.bound)⟩

end

end R35
