import Vendor.Whole.Dec18.SethWilsonNotes.Seth.AsterismR35A34.TriangleReproduce
import Vendor.Whole.Dec18.SethWilsonNotes.Seth.AsterismR35A34.TriangleFubini
import Vendor.Whole.Dec18.SethWilsonNotes.Seth.AsterismR35A34.KernelSpace

set_option autoImplicit false
set_option maxHeartbeats 140000

open MeasureTheory StatementsV3 YMCentre.Toy2D
open R35.HaarKernel (embed embed_inner embed_sq)
open scoped RealInnerProductSpace

namespace R35.Triangle

noncomputable section

local notation "G" => SUN 2
local notation "H" => sunHaar 2
local notation "A" => (G × G)
local notation "M" => (Measure.prod H H)

theorem scalar_cs {f g : G → ℝ} (hf : Continuous f) (hg : Continuous g) :
    (∫ x, f x * g x ∂H)^2 ≤ (∫ x, f x^2 ∂H) * ∫ x, g x^2 ∂H := by
  let a : C(G, ℝ) := ⟨f, hf⟩
  let b : C(G, ℝ) := ⟨g, hg⟩
  have he : ⟪embed a, embed b⟫ = ∫ x, f x * g x ∂H := by
    rw [embed_inner]
    apply integral_congr_ae
    filter_upwards [b.coeFn_toLp (p := 2) (𝕜 := ℝ) H] with x hx
    change embed b x = b x at hx
    rw [hx]
    rfl
  have h := pow_le_pow_left₀ (norm_nonneg _) (norm_inner_le_norm (𝕜 := ℝ) (embed a) (embed b)) 2
  rw [he, Real.norm_eq_abs, sq_abs, mul_pow, embed_sq, embed_sq] at h
  exact h

theorem off_eval (β : ℝ) (k : ℕ) (W I O : G) :
    offField β k W I O ^ 2 ≤ ((k : ℝ)+1)^2 * ∫ t, offField β k t I O ^ 2 ∂H := by
  have hc : Continuous (fun t : G => chiK k (W⁻¹ * t)) :=
    (continuous_chiK k).comp (continuous_const.mul continuous_id)
  have h := scalar_cs (continuous_off_at β k I O) hc
  have hχ : (∫ x, chiK k (W⁻¹ * x) ^ 2 ∂H) = 1 := by
    rw [integral_mul_left_eq_self (μ := H) (fun x => chiK k x ^ 2) W⁻¹]
    simp only [sq, char_orthonormal openSU2CharacterStatements, if_true]
  rw [off_repro, div_pow, hχ, mul_one] at h
  rw [mul_comm]
  exact (div_le_iff₀ (by positivity)).mp h

def offVariance (β : ℝ) (k : ℕ) (z : A) : ℝ := ∫ t, offField β k t z.1 z.2 ^ 2 ∂H

theorem continuous_offVariance (β : ℝ) (k : ℕ) : Continuous (offVariance β k) := by
  unfold offVariance
  apply continuous_H
  exact ((continuous_offField β k).comp continuous_swap).pow 2

theorem offVariance_sum (β : ℝ) (k : ℕ) :
    (∫ z, offVariance β k z ∂M) = (mass β k).off := by
  have hc : Continuous (fun t : G × A => offField β k t.1 t.2.1 t.2.2 ^ 2) :=
    (continuous_offField β k).pow 2
  have he := integral_prod_symm _ (hc.integrable_of_hasCompactSupport
    (μ := Measure.prod H M) (HasCompactSupport.of_compactSpace _))
  rw [triple_int _ hc] at he
  exact he.symm.trans (off_pythagoras β k)

theorem continuous_off_sq (β : ℝ) (k : ℕ) (W : G) :
    Continuous (fun z : A => offField β k W z.1 z.2 ^ 2) := by
  have hu : Continuous (fun z : A => (W,z)) := continuous_const.prodMk continuous_id
  have hv : Continuous (fun z : A => offField β k W z.1 z.2) := by
    simpa only [Function.comp_def] using (continuous_offField β k).comp hu
  exact hv.pow 2

theorem off_bound (β : ℝ) (k : ℕ) (W : G) :
    (∫ I, ∫ O, (F β k W I O - projected β k false false W I O)^2 ∂H ∂H) ≤
      ((k : ℝ)+1)^2 * (mass β k).off := by
  have hi := (continuous_off_sq β k W).integrable_of_hasCompactSupport
    (μ := M) (HasCompactSupport.of_compactSpace _)
  have hj := (continuous_offVariance β k).integrable_of_hasCompactSupport
    (μ := M) (HasCompactSupport.of_compactSpace _)
  have h := integral_mono hi (hj.const_mul (((k : ℝ)+1)^2)) (fun z => off_eval β k W z.1 z.2)
  erw [pair_int _ (continuous_off_sq β k W), integral_const_mul, offVariance_sum] at h
  exact h

end

end R35.Triangle
