import Vendor.Whole.Dec18.SethWilsonNotes.Seth.R35WilsonTransfer.SpokeBase

set_option autoImplicit false
set_option maxHeartbeats 160000

open StatementsV3 YMCentre.Toy2D
open YMCentre.Compactified (halfReTr)

noncomputable section
namespace R35.Spokes

variable {L : ℕ}

def contribution (U : LatticeConfig 2 L) (p : FaceId L) : ℝ := 1 - halfReTr (hol U p)

def weight (β : ℝ) (s : Finset (FaceId L)) (U : LatticeConfig 2 L) : ℝ :=
  Real.exp (-β * ∑ p ∈ s, contribution U p)

def prefactor (β : ℝ) : ℝ := (Real.exp (-β) * Zβ β)^12

theorem prefactor_pos (β : ℝ) : 0 < prefactor β :=
  pow_pos (mul_pos (Real.exp_pos _) (Zβ_pos β)) _

theorem weight_pos (β : ℝ) (s : Finset (FaceId L)) (U : LatticeConfig 2 L) :
    0 < weight β s U := Real.exp_pos _

theorem continuous_contribution (p : FaceId L) :
    Continuous (fun U : LatticeConfig 2 L => contribution U p) :=
  continuous_const.sub
    (continuous_halfReTr.comp (plaquetteHolonomy_continuous p.1 p.2.1 p.2.2))

theorem continuous_weight (β : ℝ) (s : Finset (FaceId L)) :
    Continuous (weight β s) :=
  Real.continuous_exp.comp
    (continuous_const.mul (continuous_finsetSum s fun p _ => continuous_contribution p))

theorem split_weight (β : ℝ) (U : LatticeConfig 2 L) {s t : Finset (FaceId L)}
    (hs : s ⊆ t) :
    weight β t U = weight β (t \ s) U * weight β s U := by
  rw [weight, weight, weight, ← Real.exp_add, ← mul_add, Finset.sum_sdiff hs]

theorem weight_product (β : ℝ) (s : Finset (FaceId L)) (U : LatticeConfig 2 L) :
    weight β s U = (Real.exp (-β) * Zβ β)^s.card * ∏ p ∈ s, Triangle.D β (hol U p) := by
  rw [weight, Finset.mul_sum, Real.exp_sum, ← Finset.prod_const, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun p _ => ?_
  rw [Triangle.D, mul_assoc, mul_div_cancel₀ _ (Zβ_pos _).ne', plaqWeight, ← Real.exp_add,
    contribution]
  congr 1
  ring

variable [NeZero L]

theorem faces_mem (p : FaceId L) : p ∈ faces L ↔ p.2.1 < p.2.2 := by simp [faces]

theorem action_faces (β : ℝ) (U : LatticeConfig 2 L) :
    wilsonAction 2 L β U = β * ∑ p ∈ faces L, contribution U p := by
  simp only [wilsonAction, localWilsonDensity, faces, Finset.sum_filter, Fintype.sum_prod_type,
    contribution, hol, halfReTr, Nat.cast_ofNat]

theorem boltzmann_faces (β : ℝ) (U : LatticeConfig 2 L) :
    Real.exp (-wilsonAction 2 L β U) = weight β (faces L) U := by
  rw [action_faces, weight, neg_mul]

end R35.Spokes
