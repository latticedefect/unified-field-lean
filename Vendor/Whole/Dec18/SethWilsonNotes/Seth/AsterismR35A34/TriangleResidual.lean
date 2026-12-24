import Vendor.Whole.Dec18.SethWilsonNotes.Seth.AsterismR35A34.TriangleBridge
import Vendor.Whole.Dec18.SethWilsonNotes.Seth.AsterismR35A34.KernelResidual

set_option autoImplicit false
set_option maxHeartbeats 160000

open MeasureTheory StatementsV3 YMCentre.Toy2D
open R35.HaarKernel (LPair offL offL_sq offL_norm offSq offSq_eq)

noncomputable section
namespace R35.Triangle

local notation "G" => SUN 2
local notation "H" => sunHaar 2

/-- A coefficient in the full two-wing L² space after deleting the scalar corner. -/
def offVector (β : ℝ) (k : ℕ) (W : G) : LPair := offL (modeKernel β k W)

theorem offVector_sq (β : ℝ) (k : ℕ) (W : G) :
    ‖offVector β k W‖ ^ 2 =
      ∫ I, ∫ O, (F β k W I O - projected β k false false W I O)^2 ∂H ∂H := by
  simp only [offVector, offL_sq, offSq_eq, HaarKernel.hsSq, ContinuousMap.sub_apply, mode_a]
  rfl

theorem offVector_energy (β : ℝ) (k : ℕ) :
    (∫ W, ‖offVector β k W‖ ^ 2 ∂H) = (mass β k).off := by
  simp only [offVector, offL_sq]
  exact mode_off_energy β k

theorem offVector_continuous (β : ℝ) (k : ℕ) : Continuous (offVector β k) :=
  offL.continuous.comp (modeKernels β k).continuous

theorem continuous_remainder (β : ℝ) : Continuous (remainder β) := by
  have he (W : G) : remainder β W = ‖offL (allKernels β W - modeKernels β 0 W)‖ :=
    (offL_norm (kernel β W - modeKernel β 0 W)).symm
  rw [funext he]
  exact (offL.continuous.comp ((allKernels β).continuous.sub (modeKernels β 0).continuous)).norm

/-- The norm of the actual sum of the positive projected modes is the
joint remainder in the operator split. No norm is commuted through the sum. -/
theorem offVector_hasSum {β : ℝ} (hβ : 0 < β) (W : G) :
    HasSum (fun n => offVector β (n+1) W) (offL (kernel β W - modeKernel β 0 W)) :=
  offL.hasSum (positive_kernels_at hβ W)

def modeSquare (β : ℝ) (k : ℕ) (W : G) : ℝ :=
  ∫ I, ∫ O, (F β k W I O - projected β k false false W I O)^2 ∂H ∂H

theorem offVector_even (β : ℝ) (k : ℕ) (c : ℝ)
    (h4 : (∫ W, modeSquare β k W ^ 2 ∂H) ≤ c * (mass β k).off ^ 2) :
    EvenMoments H (fun W => ‖offVector β k W‖) (mass β k).off (c * (mass β k).off ^ 2) := by
  refine ⟨ae_of_all _ (fun _ => norm_nonneg _),
    (offVector_continuous β k).norm.memLp_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _), (offVector_energy β k).le, ?_⟩
  simp only [show 4 = 2 * 2 from rfl, pow_mul, offVector_sq]
  exact h4

theorem residual_bound {β : ℝ} (hβ : 0 < β) (p : ℝ)
    (hpw : ∀ k W, modeSquare β k W ≤ ((k : ℝ) + 1)^2 * (mass β k).off) (W : G) :
    remainder β W ≤ ‖offVector β 1 W‖ + ‖offVector β 2 W‖ +
      Real.sqrt ((readings β p).qg.off - (readings β p).q0.off -
        Real.exp (3/2 * sGross p) * (mass β 1).off -
        Real.exp (4 * sGross p) * (mass β 2).off) := by
  have hs := off_series hβ p
  dsimp only at hs
  rw [q12_eq hβ, q2_eq hβ] at hs
  have hd := polyTailWeights.evaluation (m := fun k => (mass β k).off)
    (fun k => (mass_nonneg β k).off) hs.summable
  have ht := (hasSum_nat_add_iff' 2).mpr (offVector_hasSum hβ W)
  have hu (n : ℕ) : ‖offVector β (n+2+1) W‖ ≤
      ((n : ℝ) + 4) * Real.sqrt (mass β (n+3)).off := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [offVector_sq, mul_pow, Real.sq_sqrt (mass_nonneg β _).off]
    apply (hpw (n+3) W).trans_eq
    push_cast
    ring
  have hb := (ht.norm_le_of_bounded hd.1.hasSum hu).trans hd.2
  rw [one_mul, hs.tsum_eq, Finset.sum_range_succ, Finset.sum_range_one] at hb
  let x := offL (kernel β W - modeKernel β 0 W)
  let y := offVector β 1 W + offVector β 2 W
  calc
    remainder β W = ‖y + (x - y)‖ := by rw [add_sub_cancel]; exact (offL_norm _).symm
    _ ≤ _ := (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) hb)

end R35.Triangle
