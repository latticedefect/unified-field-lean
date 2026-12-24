import Vendor.Whole.Dec18.SethWilsonNotes.Seth.R35WilsonWard.WardGram
import Vendor.Whole.Dec18.SethWilsonNotes.Seth.R35WilsonWard.WardFit
import Vendor.Whole.Dec18.SethWilsonNotes.Seth.R35WilsonMixedLoss.ContrastDeficit

-- PORT: the project builds every module with maxSynthPendingDepth = 3 (leanOptions of its lakefile.toml)
set_option maxSynthPendingDepth 3
set_option autoImplicit false
set_option maxHeartbeats 220000

open StatementsV3 R35.Spokes
open scoped RealInnerProductSpace

noncomputable section
namespace R35.Ward

variable {L n : ℕ} [NeZero L] (β : ℝ)
local notation "Ω" => LatticeConfig 2 L
local notation "E" => wilsonExpectation 2 L

variable (g : Fin n → LatticeConfig 2 L) (u : Fin n → C(LatticeConfig 2 L, ℝ))

/-- The target can be arbitrary provided it is unchanged by every turn.
No centering or nonzero variance condition is needed for this bound. -/
theorem current_witness {F J : Ω → ℝ} (hf : Continuous F) (hj : Continuous J)
    (hJ : ∀ i U, J (g i * U) = J U) :
    E β (fun U => F U * J U) ^ 2 + gain β g u F * E β (fun U => J U ^ 2) ≤
      E β (fun U => F U ^ 2) * E β (fun U => J U ^ 2) := by
  let f : C(Ω, ℝ) := ⟨F,hf⟩
  let j : C(Ω, ℝ) := ⟨J,hj⟩
  let k : C(Ω, ℝ) := ⟨current β g u, current_cont β g u⟩
  have hz : ⟪physical 0 β j, physical 0 β k⟫ = 0 := by
    rw [physical_entry]
    exact current_zero β g u hj hJ
  have hw := orthogonal_witness (physical 0 β f) (physical 0 β j) (physical 0 β k) hz
  simp only [physical_entry, f, j, k, ContinuousMap.coe_mk] at hw
  rw [current_entry β g u hf, current_square] at hw
  simpa only [gain, sq] using hw

/-- A test expressed only through the source and the chosen currents. -/
theorem current_bound {F J : Ω → ℝ} (hf : Continuous F) (hj : Continuous J)
    (hJ : ∀ i U, J (g i * U) = J U) {c : ℝ} (hc : 0 ≤ c)
    (h : (1 - c ^ 2) * E β (fun U => F U ^ 2) ≤ gain β g u F) :
    |E β (fun U => F U * J U)| ≤ c * Real.sqrt (E β (fun U => F U ^ 2)) *
      Real.sqrt (E β (fun U => J U ^ 2)) := by
  have hx := Cut.source_square_nonneg β F
  have hy := Cut.source_square_nonneg β J
  have he := current_witness β g u hf hj hJ
  have hb := mul_le_mul_of_nonneg_right h hy
  apply le_of_sq_le_sq _ (by positivity)
  rw [sq_abs, mul_pow, mul_pow, Real.sq_sqrt hx, Real.sq_sqrt hy]
  linarith only [hb,he]

end R35.Ward
