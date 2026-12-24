import Vendor.Whole.Dec18.SethWilsonNotes.Seth.AsterismR35A34.TriangleOffBound

set_option autoImplicit false
set_option maxHeartbeats 160000

open MeasureTheory StatementsV3 YMCentre.Toy2D

namespace R35.Triangle

noncomputable section

local notation "G" => SUN 2
local notation "H" => sunHaar 2
local notation "A" => (G × G)
local notation "M" => (Measure.prod H H)

/-- Self-pairing gives a vector fourth moment without dividing by a possibly zero mode. -/
theorem fourth_lift (β : ℝ) (k : ℕ) (c : ℝ) (hc : 0 ≤ c)
    (hs : ∀ z : A, (∫ W, offField β k W z.1 z.2 ^ 4 ∂H) ≤ c * offVariance β k z ^ 2) :
    (∫ W, (∫ I, ∫ O, offField β k W I O ^ 2 ∂H ∂H)^2 ∂H) ≤ c * (mass β k).off^2 := by
  let u := fun W => ∫ I, ∫ O, offField β k W I O ^ 2 ∂H ∂H
  let R := ∫ W, u W ^ 2 ∂H
  have hu : Continuous u := by
    unfold u
    apply continuous_H
    unfold Function.uncurry
    apply continuous_H
    exact ((continuous_offField β k).comp (continuous_fst.fst.prodMk
      (continuous_fst.snd.prodMk continuous_snd))).pow 2
  have hR : 0 ≤ R := integral_nonneg fun _ => sq_nonneg _
  have hv (z : A) :
      (∫ W, u W * offField β k W z.1 z.2 ^ 2 ∂H) ≤
        Real.sqrt (R*c) * offVariance β k z := by
    have hn : 0 ≤ offVariance β k z := integral_nonneg fun _ => sq_nonneg _
    apply le_of_sq_le_sq _ (mul_nonneg (Real.sqrt_nonneg _) hn)
    rw [mul_pow, Real.sq_sqrt (mul_nonneg hR hc), mul_assoc]
    have hq : Continuous (fun W => offField β k W z.1 z.2 ^ 2) :=
      (continuous_off_at β k z.1 z.2).pow 2
    refine (scalar_cs hu hq).trans (mul_le_mul_of_nonneg_left ?_ hR)
    simp only [← pow_mul]
    exact hs z
  let g := fun (W : G) (z : A) => u W * offField β k W z.1 z.2 ^ 2
  have hg : Continuous (Function.uncurry g) :=
    (hu.comp continuous_fst).mul ((continuous_offField β k).pow 2)
  have he (W : G) : (∫ z, g W z ∂M) = u W ^ 2 := by
    unfold g
    rw [integral_const_mul, pair_int _ (continuous_off_sq β k W)]
    exact (sq (u W)).symm
  have hswap : (∫ z, ∫ W, g W z ∂H ∂M) = R := by
    rw [← integral_integral_swap
      (hg.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))]
    simp_rw [he]
    rfl
  have hi : Integrable (fun z => ∫ W, g W z ∂H) M :=
    (hg.integrable_of_hasCompactSupport (μ := Measure.prod H M)
      (HasCompactSupport.of_compactSpace _)).integral_prod_right
  have hj := (continuous_offVariance β k).integrable_of_hasCompactSupport
    (μ := M) (HasCompactSupport.of_compactSpace _)
  have h := integral_mono hi (hj.const_mul (Real.sqrt (R*c))) hv
  erw [hswap, integral_const_mul, offVariance_sum] at h
  change R ≤ _
  rcases hR.eq_or_lt with h0 | h0
  · rw [← h0]
    exact mul_nonneg hc (sq_nonneg _)
  have hh := pow_le_pow_left₀ hR h 2
  rw [mul_pow, Real.sq_sqrt (mul_nonneg hR hc), mul_assoc, sq R] at hh
  exact le_of_mul_le_mul_left hh h0

end

end R35.Triangle
