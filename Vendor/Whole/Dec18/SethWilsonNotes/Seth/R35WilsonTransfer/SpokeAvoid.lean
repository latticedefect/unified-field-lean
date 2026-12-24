import Vendor.Whole.Dec18.SethWilsonNotes.Seth.R35WilsonTransfer.SpokeAction

set_option autoImplicit false

open StatementsV3 R35.Cross YMCentre.StrongCoupling

namespace R35.Spokes

variable {L : ℕ}

private theorem back_comm (x : LatticeSite L) (i j : Fin 4) :
    shiftBack (shiftBack x i) j = shiftBack (shiftBack x j) i := by
  unfold shiftBack
  abel

private theorem shift_ne {x y : LatticeSite L} {i : Fin 4} (h : y ≠ shiftBack x i) :
    latticeShift y i ≠ x := by
  intro he
  exact h (by rw [← he, shiftBack_latticeShift])

/-- A plaquette with none of its four corners at x uses none of the
replaced links. The statement also applies to mixed temporal plaquettes. -/
theorem hol_off (U : LatticeConfig 2 L) (x : LatticeSite L) (g : V → SUN 2)
    {y : LatticeSite L} {i j : Fin 4} (h0 : y ≠ x)
    (hi : y ≠ shiftBack x i) (hj : y ≠ shiftBack x j)
    (hij : y ≠ shiftBack (shiftBack x i) j) :
    hol (refill U x g) (y,i,j) = hol U (y,i,j) := by
  have hji : y ≠ shiftBack (shiftBack x j) i := by rwa [back_comm]
  change plaquetteHolonomy (refill U x g) y i j = plaquetteHolonomy U y i j
  rw [plaquetteHolonomy, refill_out U x g y i h0 hi, refill_out U x g y j h0 hj,
    refill_out U x g _ j (shift_ne hi) (shift_ne hji),
    refill_out U x g _ i (shift_ne hj) (shift_ne hij), plaquetteHolonomy]

/-- The Boltzmann weight of any set of n plaquettes lies between exp(-2βn)
and one. This does not require those plaquettes to be independent. -/
theorem weight_bounds {β : ℝ} (hβ : 0 ≤ β) (s : Finset (FaceId L)) (U : LatticeConfig 2 L) :
    Real.exp (-β * ((s.card:ℝ) * 2)) ≤ weight β s U ∧ weight β s U ≤ 1 := by
  have hc (p : FaceId L) : 0 ≤ contribution U p ∧ contribution U p ≤ 2 := by
    unfold contribution
    have h := abs_le.mp (YMCentre.Toy2D.abs_halfReTr_le (hol U p))
    constructor <;> linarith
  have hz : 0 ≤ ∑ p ∈ s, contribution U p :=
    Finset.sum_nonneg fun p _ => (hc p).1
  have hb : ∑ p ∈ s, contribution U p ≤ (s.card:ℝ) * 2 := by
    simpa using Finset.sum_le_sum (s := s) (fun p _ => (hc p).2)
  exact ⟨Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left hb (neg_nonpos.mpr hβ)),
    Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hβ) hz)⟩

end R35.Spokes
