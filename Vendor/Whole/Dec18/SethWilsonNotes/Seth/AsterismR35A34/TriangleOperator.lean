import Vendor.Whole.Dec18.SethWilsonNotes.Seth.AsterismR35A34.KernelSplit
import Vendor.Whole.Dec18.SethWilsonNotes.Seth.AsterismR35A34.TriangleBlocks
import Vendor.Whole.Dec18.SethWilsonNotes.Seth.AsterismR35A34.TriangleProjection

set_option autoImplicit false
set_option maxHeartbeats 160000

open MeasureTheory StatementsV3
open R35.HaarKernel (hsSq offSq ka kb kc kd eraseI eraseO transfer SumL L pack unpack)

noncomputable section
namespace R35.Triangle

local notation "G" => SUN 2
local notation "H" => sunHaar 2

def kernel (β : ℝ) (W : G) : HaarKernel.K :=
  ⟨fun z => full β W z.1 z.2, continuous_full β W⟩

def modeKernel (β : ℝ) (k : ℕ) (W : G) : HaarKernel.K :=
  ⟨fun z => F β k W z.1 z.2, continuous_F β k W⟩

def T (β : ℝ) (W : G) := transfer (kernel β W - 1)

def corner (β : ℝ) (W : G) := |∫ I, ∫ O, full β W I O - 1 ∂H ∂H|

def remainder (β : ℝ) (W : G) :=
  Real.sqrt (offSq (kernel β W - modeKernel β 0 W))

/-- Read the action in the original function coordinates. -/
theorem T_apply (β : ℝ) (W : G) (f : L) :
    ∀ᵐ I ∂H, unpack (T β W (pack f)) I = ∫ O, (full β W I O - 1) * f O ∂H := by
  unfold T
  rw [HaarKernel.intertwine]
  exact HaarKernel.action_ae (kernel β W - 1) f

theorem mode_I (β : ℝ) (k : ℕ) (W I O : G) :
    eraseI (modeKernel β k W) (I,O) = projected β k false true W I O := by
  rw [HaarKernel.eraseI_apply]
  exact erase_in β k true W I O

theorem mode_O (β : ℝ) (k : ℕ) (W I O : G) :
    eraseO (modeKernel β k W) (I,O) = projected β k true false W I O := by
  rw [HaarKernel.eraseO_apply]
  exact erase_out β k true W I O

theorem mode_a (β : ℝ) (k : ℕ) (W I O : G) :
    ka (modeKernel β k W) (I,O) = projected β k false false W I O := by
  rw [ka, HaarKernel.eraseI_apply]
  simp_rw [mode_O]
  exact erase_in β k false W I O

theorem mode_b (β : ℝ) (k : ℕ) (W I O : G) :
    kb (modeKernel β k W) (I,O) = bCell β k W I O := by
  rw [kb, ContinuousMap.sub_apply, mode_I, mode_a]
  rfl

theorem mode_c (β : ℝ) (k : ℕ) (W I O : G) :
    kc (modeKernel β k W) (I,O) = cCell β k W I O := by
  rw [kc, ContinuousMap.sub_apply, mode_O, mode_a]
  rfl

theorem mode_d (β : ℝ) (k : ℕ) (W I O : G) :
    kd (modeKernel β k W) (I,O) = dCell β k W I O := by
  rw [kd, ContinuousMap.sub_apply, ContinuousMap.sub_apply, mode_O, mode_b]
  rfl

/-- Every coefficient uses the same two projection operators as the actual transfer. -/
theorem mode_off_energy (β : ℝ) (k : ℕ) :
    (∫ W, offSq (modeKernel β k W) ∂H) = (mass β k).off := by
  have hi {f : G → G → G → ℝ}
      (hf : Continuous (fun z : G × G × G => f z.1 z.2.1 z.2.2)) :
      Integrable (fun W => ∫ I, ∫ O, f W I O ^ 2 ∂H ∂H) H := by
    apply YMCentre.Toy2D.integrable_sunHaar
    apply continuous_H
    unfold Function.uncurry
    apply continuous_H
    exact (hf.comp (continuous_fst.fst.prodMk (continuous_fst.snd.prodMk continuous_snd))).pow 2
  have hb := hi (f := bCell β k) (continuous_bCell β k)
  have hc := hi (f := cCell β k) (continuous_cCell β k)
  have hd := hi (f := dCell β k) (continuous_dCell β k)
  simp only [offSq, hsSq, mode_b, mode_c, mode_d]
  erw [integral_add (hb.add hc) hd, integral_add hb hc]
  rfl

/-- The split uses the three spin-zero off-corner masses on the same graph.
W stays fixed. The first corner contains the entire centered scalar response. -/
theorem T_split (β : ℝ) (W : G) :
    OperatorSplit (T β W) (corner β W) (Real.sqrt (mass β 0).b)
      (Real.sqrt (mass β 0).c) (Real.sqrt (mass β 0).d) (remainder β W) := by
  have h := HaarKernel.operator_split (kernel β W) (modeKernel β 0 W)
  simp only [hsSq, mode_b, mode_c, mode_d, b_zero_energy, c_zero_energy, d_zero_energy] at h
  exact h

end R35.Triangle
