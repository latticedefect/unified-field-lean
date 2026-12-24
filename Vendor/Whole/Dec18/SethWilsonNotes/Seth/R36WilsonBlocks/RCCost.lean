import Vendor.Whole.Dec18.SethWilsonNotes.Seth.R36WilsonBlocks.RCTwo
import Vendor.Whole.Dec18.SethWilsonNotes.Seth.R36WilsonBlocks.WTWeight
import Vendor.Whole.Dec18.SethWilsonNotes.Seth.R36WilsonBlocks.BCEnergy

-- PORT: the next two options are the build options of the source project (its lakefile).
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000

set_option autoImplicit false
set_option relaxedAutoImplicit false
open scoped RealInnerProductSpace
noncomputable section
namespace R35.Block

def coeff (a b : ℝ) := a^2 + b^2 - a*b

theorem coeff_floor (a b : ℝ) : 3/4 * a^2 ≤ coeff a b := by
  unfold coeff
  linarith only [sq_nonneg (a - 2*b)]

theorem coeff_pos (a b : ℝ) : 0 ≤ coeff a b :=
  le_trans (by positivity) (coeff_floor a b)

/-- For each orientation pay from a distinct separated square. -/
theorem edge_budget {a b c d z X Y P Q : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hd : d ≤ 1/2)
    (hX : 0 ≤ X) (hY : 0 ≤ Y) (hP : 0 ≤ P) (hQ : 0 ≤ Q)
    (hs : c * coeff a b ≤ d * (a*b))
    (h : -(c * (X + Y) + (3/2*c) * (P + Q)) ≤ 2*a*b*z) :
    -d * (X + Y) ≤ 2 * (coeff a b*z) + 3/4 * P + 3/4 * Q := by
  have h₁ := mul_le_mul_of_nonneg_left h (coeff_pos a b)
  have h₂ := mul_le_mul_of_nonneg_right hs
    (show 0 ≤ X + Y + 3/2*(P + Q) by positivity)
  have h₃ := mul_le_mul_of_nonneg_right hd (show 0 ≤ a*b*(P+Q) by positivity)
  apply le_of_mul_le_mul_left _ (mul_pos ha hb)
  linarith only [h₁, h₂, h₃]

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E] {n : ℕ} (K : Fin n → Submodule ℝ E)

/-- The residual allowance is priced at 3c/2 on each of two second losses.
Neither is needed in the original uniform neighbor test. -/
def Compensated (c : ℝ) : Prop :=
  ∀ i j : Fin n, i ≠ j → ¬ Apart i j → ∀ (x : E) (a b : ℝ), 0 < a → 0 < b →
    -(c * ((a * ‖lossMap K i x‖)^2 + (b * ‖lossMap K j x‖)^2) +
      (3/2*c) * ((a * ‖lossMap K (rescue i j) (lossMap K i x)‖)^2 +
        (b * ‖lossMap K (rescue j i) (lossMap K j x)‖)^2)) ≤
      2*a*b*⟪lossMap K i x, lossMap K j x⟫

end R35.Block
