import Vendor.Whole.Dec18.SethWilsonNotes.Seth.R36WilsonBlocks.JFScale

-- PORT: the next two options are the build options of the source project (its lakefile).
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000

set_option autoImplicit false
set_option relaxedAutoImplicit false
open MeasureTheory Filter StatementsV3 R35.Spokes R35.Cut R35.Block YMIRBasin.ConcreteLink
noncomputable section
namespace R35.Twist

local notation "G" => SUN 2
local notation "ν" => sunHaar 2

def binMean (B g : C(G, ℝ)) : ℝ :=
  (∫ p, B p * g p ∂ν) / ∫ p, B p ∂ν

theorem bin_square (B g W : C(G, ℝ)) (hb : ∀ p, 0 ≤ B p) (hw : ∀ p, 0 ≤ W p)
    (a : ℝ) (ha : 0 ≤ a) (hl : ∀ p, B p ≠ 0 → 99/100 * a ≤ W p)
    (hu : ∀ p, B p ≠ 0 → 99/100 * W p ≤ a) (c y : ℝ) :
    (99/100:ℝ)^2 * (∫ p, B p * (c * binMean B g - y)^2 * W p ∂ν) ≤
      ∫ p, B p * (c*g p-y)^2 * W p ∂ν := by
  let b := binMean B g
  let X := fun p : G => B p * (c*b-y)^2 * W p
  let Y := fun p : G => B p * (c*g p-y)^2 * W p
  change (99/100:ℝ)^2 * (∫ p, X p ∂ν) ≤ ∫ p, Y p ∂ν
  have hi {f : G → ℝ} (hf : Continuous f) : Integrable f ν :=
    hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hB : Integrable B ν := hi B.continuous
  by_cases h : (∫ p, B p ∂ν) = 0
  · have hz : B =ᵐ[ν] (0 : G → ℝ) :=
      (integral_eq_zero_iff_of_nonneg_ae (ae_of_all _ hb) hB).mp h
    have hx : (∫ p, X p ∂ν) = 0 := by
      refine Eq.trans (b := ∫ _p : G, (0 : ℝ) ∂ν) (integral_congr_ae ?_) (by simp)
      filter_upwards [hz] with p hp
      change B p = 0 at hp
      simp [X, hp]
    rw [hx, mul_zero]
    exact integral_nonneg fun p => mul_nonneg (mul_nonneg (hb p) (sq_nonneg _)) (hw p)
  have hm : b * (∫ p, B p ∂ν) = ∫ p, B p * g p ∂ν :=
    div_mul_cancel₀ (∫ p, B p * g p ∂ν) h
  have hg : Integrable (fun p => B p * g p) ν := hi (B.continuous.mul g.continuous)
  let D := fun p : G => b * B p - B p * g p
  have hd : Integrable D ν := (hB.const_mul b).sub hg
  have hz : (∫ p, D p ∂ν) = 0 := by
    unfold D
    rw [integral_sub (hB.const_mul b) hg, integral_const_mul, hm, sub_self]
  have hx : Integrable X ν := hi ((B.continuous.mul continuous_const).mul W.continuous)
  have hy : Integrable Y ν := hi ((B.continuous.mul
    (((continuous_const.mul g.continuous).sub continuous_const).pow 2)).mul W.continuous)
  let k := 99/100 * a * (2*c*(c*b-y))
  have ht (p : G) : (99/100:ℝ)^2 * X p ≤ Y p + k * D p := by
    by_cases hp : B p = 0
    · simp [X, Y, D, hp]
    have h₁ := mul_le_mul_of_nonneg_right (hu p hp) (mul_nonneg (hb p) (sq_nonneg (c*b-y)))
    have h₂ := mul_le_mul_of_nonneg_right (hl p hp) (mul_nonneg (hb p) (sq_nonneg (c*g p-y)))
    have h₃ := mul_nonneg (mul_nonneg ha (hb p)) (sq_nonneg (c*(g p-b)))
    unfold X Y k D
    linarith only [h₁, h₂, h₃]
  have hs := integral_mono (hx.const_mul ((99/100:ℝ)^2)) (hy.add (hd.const_mul k)) ht
  simp only [Pi.add_apply] at hs
  rw [integral_const_mul, integral_add hy (hd.const_mul k), integral_const_mul,
    hz, mul_zero, add_zero] at hs
  exact hs

end R35.Twist
