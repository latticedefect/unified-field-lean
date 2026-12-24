import Vendor.Whole.Dec18.SethWilsonNotes.Seth.AsterismR35A34.KernelContinuous
import Vendor.Whole.Dec18.SethWilsonNotes.Seth.AsterismR35A34.TriangleOperator
import Vendor.Whole.Dec18.SethWilsonNotes.Seth.AsterismR35A34.TriangleSeries
import Vendor.Whole.Dec18.SethWilsonNotes.Seth.AsterismR35A34.TriangleCorner

set_option autoImplicit false
-- PORT: his lakefile sets this option for every module; this library does not.
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 160000

open MeasureTheory StatementsV3 YMCentre.Toy2D
open R35.HaarKernel (Op transfer transferL avg)

noncomputable section
namespace R35.Triangle

local notation "G" => SUN 2
local notation "H" => sunHaar 2

def allKernels (β : ℝ) : C(G, HaarKernel.K) :=
  (⟨fun z : G × G × G => full β z.1 z.2.1 z.2.2,
    continuous_coeff β (continuous_D β) true true⟩ : C(G × G × G, ℝ)).curry

def modeKernels (β : ℝ) (k : ℕ) : C(G, HaarKernel.K) :=
  (⟨fun z : G × G × G => F β k z.1 z.2.1 z.2.2,
    continuous_projected β k true true⟩ : C(G × G × G, ℝ)).curry

def kernelToOperators : C(G, HaarKernel.K) →L[ℝ] C(G, Op) :=
  transferL.compLeftContinuous ℝ G

theorem continuous_T (β : ℝ) : Continuous (T β) :=
  (kernelToOperators (allKernels β - 1)).continuous

theorem continuous_norm_T (β : ℝ) : Continuous (fun W => ‖T β W‖) :=
  (continuous_T β).norm

variable {β : ℝ}

/-- Uniform convergence jointly in the marked chord and both wing variables. -/
theorem allKernels_hasSum (hβ : 0 < β) :
    HasSum (modeKernels β) (allKernels β) := by
  have hs : Summable (modeKernels β) := by
    apply (majorant_summable hβ).of_norm_bounded
    intro k
    have hn := (norm_nonneg _).trans (projected_le_majorant hβ k true true 1 1 1)
    apply (ContinuousMap.norm_le _ hn).mpr
    intro W
    apply (ContinuousMap.norm_le _ hn).mpr
    rintro ⟨I,O⟩
    exact projected_le_majorant hβ k true true W I O
  convert hs.hasSum using 1
  ext W ⟨I,O⟩
  have hv := (ContinuousMap.evalCLM ℝ (W : G)).hasSum hs.hasSum
  have he := (ContinuousMap.evalCLM ℝ (I,O)).hasSum hv
  exact (full_hasSum hβ W I O).unique he

/-- Positive spins converge to the full difference from the spin-zero kernel. -/
theorem positive_kernels (hβ : 0 < β) :
    HasSum (fun n => modeKernels β (n+1)) (allKernels β - modeKernels β 0) := by
  simpa only [Finset.sum_range_one] using (hasSum_nat_add_iff' 1).mpr (allKernels_hasSum hβ)

/-- Convergence in operator norm, uniform in W. -/
theorem positive_operators (hβ : 0 < β) :
    HasSum (fun n => kernelToOperators (modeKernels β (n+1)))
      (kernelToOperators (allKernels β - modeKernels β 0)) :=
  kernelToOperators.hasSum (positive_kernels hβ)

theorem positive_kernels_at (hβ : 0 < β) (W : G) :
    HasSum (fun n => modeKernel β (n+1) W) (kernel β W - modeKernel β 0 W) :=
  (ContinuousMap.evalCLM ℝ W).hasSum (positive_kernels hβ)

theorem positive_operators_at (hβ : 0 < β) (W : G) :
    HasSum (fun n => transfer (modeKernel β (n+1) W))
      (T β W - transfer (modeKernel β 0 W - 1)) := by
  have h := transferL.hasSum (positive_kernels_at hβ W)
  change HasSum (fun n => transferL (modeKernel β (n+1) W))
    (transferL (kernel β W - 1) - transferL (modeKernel β 0 W - 1))
  rwa [← map_sub, sub_sub_sub_cancel_right]

theorem avg_mode (β : ℝ) (k : ℕ) (W : G) :
    avg (modeKernel β k W) = cornerMode β k * chiK k W := by
  rw [HaarKernel.avg_eq, ← HaarKernel.ka_apply _ 1 1, mode_a, projected_corner]

theorem positive_corner (hβ : 0 < β) (W : G) :
    HasSum (fun n => cornerMode β (n+1) * chiK (n+1) W)
      (∫ I, ∫ O, full β W I O - 1 ∂H ∂H) := by
  have hz : avg (modeKernel β 0 W) = 1 := by
    rw [avg_mode, ← projected_corner β 0 W 1 1, projected_zero hβ]
  have h1 : avg 1 = 1 := by simp [HaarKernel.avg_eq]
  have h := avg.hasSum (positive_kernels_at hβ W)
  rw [map_sub, hz, ← h1, ← map_sub, HaarKernel.avg_eq] at h
  simp only [avg_mode] at h
  exact h

end R35.Triangle
