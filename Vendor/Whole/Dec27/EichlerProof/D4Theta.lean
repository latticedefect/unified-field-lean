import Vendor.Whole.Dec27.EichlerProof.D4E8E8
import Vendor.Whole.Dec27.EichlerProof.D4D16

/-!
# The degree-4 theta series of `E8 ⊕ E8` and `D16⁺` differ at `D₄`, and `CountCL` is the Ikeda input alone

`E8 ⊕ E8` has `7257600 = 480 · 56 · 270` `D₄`-frames (`rFrames_e8e8_D4`) and `D16⁺` has `2096640 = 480 · 56 · 78`
(`rFrames_d16_D4`). They have the same 480 roots and 56 neighbours of each root. They differ in how many ways an adjacent
pair of roots completes to a `D₄`: 270 against 78. The difference is `5160960 = 2⁷ · 8! = |W(D₈)|`.

So (S), `ThetaFourDiffers`, is a theorem (`thetaFourDiffers`). `CountCL` for the lattices' own counts is now equivalent to
the Ikeda input `SchottkyEigen` alone (`countCL_iff_schottkyEigen`). Explicitly: at every odd prime, the rank-one frames of
Gram `p²D₄` of `E8 ⊕ E8` exceed those of `D16⁺` by `((τ(p) − 1)(1 + p + p² + p³) + p⁷ − p⁵) · 5160960`
(`countCL_iff_rankOne`). At `p = 3` the excess is `11984 · 5160960 = 61848944640` (`rankOne_three_value`).
-/

set_option autoImplicit false

noncomputable section

namespace RH.EichlerProof

open Matrix Finset RH.D16Rung RH.GluedGenus RH.Rank16Holonomy RH.CodeLadder

/-- **(S) is a theorem**: the `D₄`-coefficients of the degree-4 theta series of `E8 ⊕ E8` and `D16⁺` differ. -/
theorem thetaFourDiffers : ThetaFourDiffers := by
  rw [ThetaFourDiffers, rFrames_e8e8_D4, rFrames_d16_D4]
  norm_num

/-- The `D₄` difference is `5160960 = |W(D₈)|`. -/
theorem theta_D4_difference :
    (rFrames (latA H2) cartanD4 : ℚ) - rFrames (latA d16Gen) cartanD4 = 5160960 := by
  rw [rFrames_e8e8_D4, rFrames_d16_D4]
  norm_num

/-- **`CountCL` from the Ikeda eigenvalue alone.** -/
theorem countCL_of_ikeda (hI : SchottkyEigen) : CountCL genusNbr :=
  countCL_of_schottky thetaFourDiffers hI

/-- **`CountCL` is the Schottky form's Hecke relation at `D₄`.** -/
theorem countCL_iff_schottkyEigen : CountCL genusNbr ↔ SchottkyEigen :=
  ⟨schottky_of_countCL, countCL_of_ikeda⟩

/-- **`CountCL` as a count of rank-one frames**: at every odd prime the rank-one frames of Gram `p²D₄` of `E8 ⊕ E8`
exceed those of `D16⁺` by `((τ(p) − 1)(1 + p + p² + p³) + p⁷ − p⁵) · 5160960`. -/
theorem countCL_iff_rankOne : CountCL genusNbr ↔ ∀ (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2),
    (((latModPA H2 hp2 dot_H2).rankOne ((p : ℤ) ^ 2 • cartanD4)).card : ℚ) -
        ((latModPA d16Gen hp2 dot_D16).rankOne ((p : ℤ) ^ 2 • cartanD4)).card =
      (((tau p : ℚ) - 1) * (1 + p + p ^ 2 + p ^ 3) + (p : ℚ) ^ 7 - (p : ℚ) ^ 5) * 5160960 := by
  rw [countCL_iff_schottkyEigen, schottkyEigen_iff_rankOne, theta_D4_difference]

/-- **At `p = 3`**: the rank-one frames of Gram `9 D₄` of `E8 ⊕ E8` exceed those of `D16⁺` by `61848944640`. -/
theorem rankOne_three_value :
    (((latModPA H2 (p := 3) (by norm_num) dot_H2).rankOne ((3 : ℤ) ^ 2 • cartanD4)).card : ℚ) -
        ((latModPA d16Gen (p := 3) (by norm_num) dot_D16).rankOne ((3 : ℤ) ^ 2 • cartanD4)).card =
      61848944640 := by
  rw [rankOne_three, theta_D4_difference]
  norm_num

end RH.EichlerProof

#print axioms RH.EichlerProof.thetaFourDiffers
#print axioms RH.EichlerProof.theta_D4_difference
#print axioms RH.EichlerProof.countCL_of_ikeda
#print axioms RH.EichlerProof.countCL_iff_schottkyEigen
#print axioms RH.EichlerProof.countCL_iff_rankOne
#print axioms RH.EichlerProof.rankOne_three_value
