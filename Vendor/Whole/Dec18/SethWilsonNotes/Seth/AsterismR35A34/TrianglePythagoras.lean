import Vendor.Whole.Dec18.SethWilsonNotes.Seth.AsterismR35A34.TriangleBlocks
import Vendor.Whole.Dec18.SethWilsonNotes.Seth.AsterismR35A34.TriangleProjection
import Vendor.Whole.Dec18.SethWilsonNotes.Seth.AsterismR35A34.HaarPythagoras

set_option autoImplicit false
set_option maxHeartbeats 140000

open MeasureTheory StatementsV3 YMCentre.Toy2D

namespace R35.Triangle

noncomputable section

local notation "G" => SUN 2
local notation "H" => sunHaar 2

private theorem fibre (f : G → G → G → ℝ)
    (hf : Continuous fun z : G × G × G => f z.1 z.2.1 z.2.2) (W : G) :
    Continuous (Function.uncurry (f W)) := by
  have hu : Continuous (fun z : G × G => (W,z)) := continuous_const.prodMk continuous_id
  change Continuous (fun z : G × G => f W z.1 z.2)
  simpa only [Function.comp_def] using hf.comp hu

theorem b_pythagoras (β : ℝ) (k : ℕ) :
    energy (bCell β k) =
      energy (projected β k false true) - energy (projected β k false false) := by
  have hf := continuous_projected β k false true
  have hg := continuous_projected β k false false
  refine integrate_split (u := projected β k false true) (v := projected β k false false) hf hg ?_
  intro W
  exact out_split (fibre (projected β k false true) hf W) (fibre (projected β k false false) hg W) (erase_out β k false W)

theorem c_pythagoras (β : ℝ) (k : ℕ) :
    energy (cCell β k) =
      energy (projected β k true false) - energy (projected β k false false) := by
  have hf := continuous_projected β k true false
  have hg := continuous_projected β k false false
  refine integrate_split (u := projected β k true false) (v := projected β k false false) hf hg ?_
  intro W
  exact in_split (fibre (projected β k true false) hf W) (fibre (projected β k false false) hg W) (erase_in β k false W)

theorem d_pythagoras (β : ℝ) (k : ℕ) :
    energy (dCell β k) =
      energy (F β k) - energy (projected β k true false) - energy (bCell β k) := by
  let r := fun W I O => F β k W I O - projected β k true false W I O
  have hf := continuous_projected β k true true
  have hg := continuous_projected β k true false
  have hb := continuous_bCell β k
  have hr : Continuous (fun z : G × G × G => r z.1 z.2.1 z.2.2) := hf.sub hg
  have he : energy r = energy (F β k) - energy (projected β k true false) := by
    refine integrate_split (u := F β k) (v := projected β k true false) hf hg ?_
    intro W
    exact out_split (fibre (F β k) hf W) (fibre (projected β k true false) hg W) (erase_out β k true W)
  rw [← he]
  refine integrate_split (u := r) (v := bCell β k) hr hb ?_
  intro W
  apply in_split (fibre (r) hr W) (fibre (bCell β k) hb W)
  intro I O
  have hi (o : Bool) : Integrable (fun t => projected β k true o W t O) H := by
    have hu : Continuous (fun z : G => (W,z,O)) :=
      continuous_const.prodMk (continuous_id.prodMk continuous_const)
    apply integrable_sunHaar
    simpa only [Function.comp_def] using (continuous_projected β k true o).comp hu
  unfold r F bCell
  rw [integral_sub (hi true) (hi false), erase_in β k true W I O, erase_in β k false W I O]

/-- The off-corner norm comprises exactly the three nonconstant private blocks. -/
theorem off_pythagoras (β : ℝ) (k : ℕ) :
    energy (fun W I O => F β k W I O - projected β k false false W I O) =
      (mass β k).off := by
  have hf := continuous_projected β k true true
  have hg := continuous_projected β k true false
  have ha := continuous_projected β k false false
  let r := fun W I O => F β k W I O - projected β k false false W I O
  have hr : Continuous (fun z : G × G × G => r z.1 z.2.1 z.2.2) := hf.sub ha
  have he : energy (fun W I O => F β k W I O - projected β k true false W I O) =
      energy r - energy (cCell β k) := by
    have hm : (fun W I O => F β k W I O - projected β k true false W I O) =
        (fun W I O => r W I O - cCell β k W I O) := by
      funext W I O
      simp only [r, cCell, sub_sub_sub_cancel_right]
    rw [hm]
    refine integrate_split (u := r) (v := cCell β k) hr (continuous_cCell β k) ?_
    intro W
    apply out_split (fibre (r) hr W) (fibre (cCell β k) (continuous_cCell β k) W)
    intro I O
    have hi (i o : Bool) : Integrable (fun t => projected β k i o W I t) H := by
      have hu : Continuous (fun z : G => (W,I,z)) :=
        continuous_const.prodMk (continuous_const.prodMk continuous_id)
      apply integrable_sunHaar
      simpa only [Function.comp_def] using (continuous_projected β k i o).comp hu
    have hz : (∫ t, projected β k false false W I t ∂H) =
        projected β k false false W I O := by
      simp [projected, coeff, wing]
    unfold r F cCell
    rw [integral_sub (hi true true) (hi false false), erase_out β k true W I O, hz]
  have hj : energy (fun W I O => F β k W I O - projected β k true false W I O) =
      energy (F β k) - energy (projected β k true false) := by
    refine integrate_split (u := F β k) (v := projected β k true false) hf hg ?_
    exact fun W => out_split (fibre (F β k) hf W) (fibre (projected β k true false) hg W) (erase_out β k true W)
  change energy r = _
  simp only [mass, Quad.off, d_pythagoras]
  linarith only [he, hj]

end

end R35.Triangle
