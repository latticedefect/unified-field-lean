import Vendor.Whole.Dec18.SethWilsonNotes.Seth.R35WilsonTransfer.SpokeShell
import Vendor.Whole.Dec18.SethWilsonNotes.Seth.AsterismR35Crossings.CrossZero

set_option autoImplicit false
set_option maxHeartbeats 180000

open MeasureTheory StatementsV3 R35.Cross YMCentre.Toy2D
open YMCentre.Compactified (halfReTr)

noncomputable section
namespace R35.Spokes

local notation "G" => SUN 2
local notation "H" => sunHaar 2

variable {L : ℕ}

def mixedTrace (x : LatticeSite L) (U : LatticeConfig 2 L) (g : V → G) : ℝ :=
  ∑ p ∈ mixed x, halfReTr (hol (refill U x g) p)

theorem continuous_mixedTrace (x : LatticeSite L) (U : LatticeConfig 2 L) :
    Continuous (mixedTrace x U) := by
  have hc : Continuous (fun g => refill U x g) :=
    (continuous_refill x).comp (continuous_const.prodMk continuous_id)
  refine continuous_finsetSum _ fun p _ => ?_
  exact continuous_halfReTr.comp ((plaquetteHolonomy_continuous p.1 p.2.1 p.2.2).comp hc)

theorem mixedTrace_le (hL : 2 ≤ L) (x : LatticeSite L) (U : LatticeConfig 2 L) (g : V → G) :
    |mixedTrace x U g| ≤ 12 := by
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  exact (Finset.sum_le_sum (fun p _ => abs_halfReTr_le (hol (refill U x g) p))).trans
    (by simp [mixed_card hL])

theorem mixed_exp (hL : 2 ≤ L) (β : ℝ) (x : LatticeSite L)
    (U : LatticeConfig 2 L) (g : V → G) :
    weight β (mixed x) (refill U x g) =
      Real.exp (-(12 * β)) * Real.exp (β * mixedTrace x U g) := by
  simp only [weight, contribution, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul,
    mixed_card hL, ← Real.exp_add, mixedTrace]
  congr 1
  push_cast
  ring

private theorem chiMean (q : G) : (∫ x, chiK 1 (x * q) ∂H) = 0 := by
  rw [integral_mul_right_eq_self (μ := H) (chiK 1)]
  simpa [chiK_zero] using char_orthonormal openSU2CharacterStatements 1 0

private theorem chiSquare (q : G) : (∫ x, chiK 1 (x * q)^2 ∂H) = 1 := by
  rw [integral_mul_right_eq_self (μ := H) (fun x => chiK 1 x ^ 2)]
  simp only [sq, char_orthonormal openSU2CharacterStatements, if_true]

private theorem chiCont (v : V) (z : G) : Continuous (fun g : V → G => chiK 1 (g v * z)) :=
  (continuous_chiK 1).comp ((continuous_apply v).mul continuous_const)

theorem chi_zero (v : V) (z : G) : (∫ g, chiK 1 (g v * z) ∂vertexHaar) = 0 := by
  rw [average_vertex _ (chiCont v z) v]
  simp only [Pi.mul_apply, Pi.mulSingle_eq_same, mul_assoc, chiMean, integral_zero]

theorem chi_sq (v : V) (z : G) : (∫ g, chiK 1 (g v * z)^2 ∂vertexHaar) = 1 := by
  have hc : Continuous (fun g : V → G => chiK 1 (g v * z)^2) := (chiCont v z).pow 2
  rw [average_vertex _ hc v]
  simp only [Pi.mul_apply, Pi.mulSingle_eq_same, mul_assoc, chiSquare, integral_const,
    probReal_univ, one_smul]

theorem chi_pair {v w : V} (h : v ≠ w) (z t : G) :
    (∫ g, chiK 1 (g v * z) * chiK 1 (g w * t) ∂vertexHaar) = 0 := by
  have hc : Continuous (fun g : V → G => chiK 1 (g v * z) * chiK 1 (g w * t)) :=
    (chiCont v z).mul (chiCont w t)
  rw [average_vertex _ hc v]
  simp only [Pi.mul_apply, Pi.mulSingle_eq_same, Pi.mulSingle_eq_of_ne h.symm, one_mul, mul_assoc,
    integral_mul_const, chiMean, zero_mul, integral_zero]

end R35.Spokes
