import Vendor.Whole.Dec18.SethWilsonNotes.Seth.R35WilsonTransfer.SpokeResponse
import Vendor.Whole.Dec18.SethWilsonNotes.Seth.R35WilsonTransfer.SpokeLaw
import Vendor.Whole.Dec18.SethWilsonNotes.Seth.R35WilsonTransfer.PatchAnchor
import Vendor.Whole.Dec18.SethWilsonNotes.Seth.AsterismR35Crossings.CrossThreshold

set_option autoImplicit false
set_option maxHeartbeats 240000

open MeasureTheory StatementsV3 R35.Cross YMIRBasin.ConcreteHaar

namespace R35.Spokes

local notation "G" => SUN 2

variable {L : ℕ}

theorem full_invariant (β : ℝ) (z : E → G) (a : G) (g : V → G) :
    Patch.full.product β ∅ z ((fun _ => a) * g) = Patch.full.product β ∅ z g := by
  rw [Patch.full_product, Patch.full_product]
  exact Finset.prod_congr rfl fun _ _ => D_shift β a _ _ _

theorem full_continuous (β : ℝ) (z : E → G) :
    Continuous (Patch.full.product β ∅ z) := by
  have hc : Continuous (fun g : V → G => (z,g)) := continuous_const.prodMk continuous_id
  simpa only [Function.comp_def, Function.uncurry] using (Patch.full.continuous_product β ∅).comp hc

theorem centered_identity (β : ℝ) (x : LatticeSite L) (U : LatticeConfig 2 L) :
    inner β x (fun _ => 1) U / temporal β x U - 1 =
      tilted β x U (fun g => Patch.full.product β ∅ (z U x) g - 1) := by
  have hi {f : (V → G) → ℝ} (hc : Continuous f) : Integrable f vertexHaar :=
    hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hm := continuous_mixed_weight β x U
  have hp := full_continuous β (z U x)
  rw [div_sub_one (temporal_pos β x U).ne', tilted]
  congr 1
  simp only [inner, source, one_mul, mul_sub, mul_one, temporal]
  exact (integral_sub (hi (hm.mul hp)) (hi hm)).symm

/-- At every fixed exterior configuration the actual one-site integral of
the full Wilson weight, after removing the spatial prefactor and the exterior
weight, is within 1/40 of one relative to the mixed-only integral. -/
theorem ratio (hL : 2 ≤ L) {β : ℝ} (hβ : 0 ≤ β) (h : β ≤ 3/50)
    (x : LatticeSite L) (U : LatticeConfig 2 L) :
    |inner β x (fun _ => 1) U / temporal β x U - 1| ≤ 1/40 := by
  let f := fun g => Patch.full.product β ∅ (z U x) g - 1
  have hp := full_continuous β (z U x)
  have hf : Continuous f := hp.sub continuous_const
  have hs (g) : f ((fun _ => negOne) * g) = f g := by
    rw [show f ((fun _ => negOne) * g) =
      Patch.full.product β ∅ (z U x) ((fun _ => negOne) * g) - 1 from rfl,
      full_invariant]
  have hm : |∫ g, f g ∂vertexHaar| ≤ 1/160 := by
    have hi := hp.integrable_of_hasCompactSupport
      (μ := vertexHaar) (HasCompactSupport.of_compactSpace _)
    unfold f
    rw [integral_sub hi (integrable_const _), integral_const, probReal_univ, one_smul]
    simpa only [Patch.kernel, if_true] using Patch.full_kernel hβ h (z U x)
  rw [centered_identity]
  apply (tilted_le hL hβ h x U hf hs (show 0 ≤ (6:ℝ)/5 by norm_num) hm
    (Patch.full_delta hβ h (z U x))).trans
  apply le_trans _ (show (1:ℝ)/160 + 6/5 * (53/100 * (3/50)^2) * 6 ≤ 1/40 by norm_num)
  gcongr

theorem relative (hL : 2 ≤ L) {β : ℝ} (hβ : 0 ≤ β) (h : β ≤ 3/50)
    (x : LatticeSite L) (U : LatticeConfig 2 L) :
    |inner β x (fun _ => 1) U - temporal β x U| ≤ 1/40 * temporal β x U := by
  have hp := temporal_pos β x U
  have hr := ratio hL hβ h x U
  rwa [div_sub_one hp.ne', abs_div, abs_of_pos hp, div_le_iff₀ hp] at hr

theorem ratio_contraction (hL : 2 ≤ L) {β : ℝ} (hβ : 0 ≤ β) (h : β ≤ 3/50)
    (x : LatticeSite L) (U : LatticeConfig 2 L) {d : ℕ} (hd : 6 ≤ d) :
    |inner β x (fun _ => 1) U / temporal β x U - 1| / dst d ≤ 2/5 := by
  rw [div_le_iff₀ (dst_pos hd)]
  linarith only [ratio hL hβ h x U, dst_lower hd]

end R35.Spokes
