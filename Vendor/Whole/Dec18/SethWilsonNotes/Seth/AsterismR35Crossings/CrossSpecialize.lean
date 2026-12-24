import Vendor.Whole.Dec18.SethWilsonNotes.Seth.AsterismR35Crossings.CrossProbe
import Vendor.Whole.Dec18.SethWilsonNotes.Seth.AsterismR35Crossings.CrossRoot
import Vendor.Whole.Dec18.SethWilsonNotes.Seth.AsterismR35A34.TriangleOperator

set_option autoImplicit false
-- PORT: his lakefile sets this option for every module; this library does not.
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 180000

open MeasureTheory StatementsV3
open R35.HaarKernel (L pack unpack norm_pack pack_unpack)

noncomputable section
namespace R35.Cross

local notation "G" => SUN 2
local notation "H" => sunHaar 2

def fiveSource : C(G × G × G, E → G) :=
  ⟨fun z => fiveTwists z.1 z.2.1 z.2.2, by
    apply continuous_pi
    intro e
    unfold fiveTwists
    split_ifs
    · exact continuous_fst
    · exact continuous_snd.fst
    · exact continuous_snd.snd.inv
    · exact continuous_const⟩

/-- With the empty mask the unsplit integral operator is conjugate to the
previous triangle operator by its proved isometric change of coordinates. -/
theorem five_T (β α : ℝ) (W : G) (f : L) :
    pack (T H H β α neutralFive ∅ fiveSource W f) = Triangle.T β W (pack f) := by
  have he : slice β α neutralFive ∅ fiveSource W = Triangle.kernel β W - 1 := by
    ext ⟨I,O⟩
    exact five_kernel β α W I O
  rw [T, he, Triangle.T, HaarKernel.transfer]
  simp only [ContinuousLinearMap.comp_apply, HaarKernel.unpack_pack]
  rfl

theorem five_norm (β α : ℝ) (W : G) :
    ‖T H H β α neutralFive ∅ fiveSource W‖ = ‖Triangle.T β W‖ := by
  apply le_antisymm
  · apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
    intro f
    rw [← norm_pack, five_T]
    simpa only [norm_pack] using (Triangle.T β W).le_opNorm (pack f)
  · apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
    intro z
    have ht := (T H H β α neutralFive ∅ fiveSource W).le_opNorm (unpack z)
    rw [← norm_pack, five_T, pack_unpack] at ht
    rwa [← norm_pack (unpack z), pack_unpack] at ht

theorem five_cross_ae (β α : ℝ) (W : G) (f : L) :
    ∀ᵐ I ∂H, T H H β α neutralFive {(v0,v2)} fiveSource W f I =
      ∫ O, (∫ x, ∫ y, ∫ u, ∫ v,
        seven β W I O x y u v * (Triangle.D β (u * v⁻¹) - 1) ∂H ∂H ∂H ∂H) * f O ∂H := by
  filter_upwards [T_ae H H β α neutralFive {(v0,v2)} fiveSource W f] with I hI
  rw [hI]
  apply integral_congr_ae
  exact ae_of_all _ fun O => congrArg (fun x => x * f O) (five_selected_kernel β α W I O)

/-- The mandatory empty contribution and the additional selected crossing. -/
theorem five_mass (β α p : ℝ) (W : G) :
    mass H H β α p neutralFive fiveSource W =
      ‖Triangle.T β W‖ ^ p + ((Real.sqrt 2)⁻¹ *
        ‖T H H β α neutralFive {(v0,v2)} fiveSource W‖) ^ p := by
  rw [mass, five_masks, Finset.sum_insert (by decide), Finset.sum_singleton, five_norm]
  simp only [fac, Finset.card_empty, Finset.card_singleton, pow_zero, pow_one, one_mul]

end R35.Cross
