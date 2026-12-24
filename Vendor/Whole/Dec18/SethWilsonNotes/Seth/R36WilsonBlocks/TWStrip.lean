import Vendor.Whole.Dec18.SethWilsonNotes.Seth.R36WilsonBlocks.TWAngle

set_option autoImplicit false
set_option relaxedAutoImplicit false

open StatementsV3
noncomputable section
namespace R35.Twist

variable {L : ℕ}

def pt (z : LatticeSite L) (t s : ℕ) : LatticeSite L :=
  z + Pi.single (0 : Fin 4) (t : ZMod L) + Pi.single (1 : Fin 4) (s : ZMod L)

theorem pt_time (z : LatticeSite L) (t s : ℕ) :
    latticeShift (pt z t s) 0 = pt z (t+1) s := by
  funext d
  by_cases hd : d = 0
  · subst d
    simp only [pt, latticeShift, Pi.add_apply, Pi.single_eq_same, Nat.cast_succ]
    ac_rfl
  · simp only [pt, latticeShift, Pi.add_apply, Pi.single_eq_of_ne hd, add_zero]

theorem pt_space (z : LatticeSite L) (t s : ℕ) :
    latticeShift (pt z t s) 1 = pt z t (s+1) := by
  funext d
  by_cases hd : d = 1
  · subst d
    simp only [pt, latticeShift, Pi.add_apply, Pi.single_eq_same, Nat.cast_succ]
    exact add_assoc _ _ _
  · simp only [pt, latticeShift, Pi.add_apply, Pi.single_eq_of_ne hd, add_zero]

theorem pt_wrap (z : LatticeSite L) (t : ℕ) : pt z t L = pt z t 0 := by
  simp only [pt, ZMod.natCast_self, Nat.cast_zero]

/-- Ordered horizontal product of the first s links at relative time t. -/
def horizontal (U : LatticeConfig 2 L) (z : LatticeSite L) (t : ℕ) : ℕ → SUN 2
  | 0 => 1
  | s+1 => horizontal U z t s * U (pt z t s) 1

def loop (U : LatticeConfig 2 L) (z : LatticeSite L) (t : ℕ) : SUN 2 :=
  horizontal U z t L

/-- Traverse the left time link, the top row, then return along the right
time link and the reversed bottom row. -/
def stripHol (U : LatticeConfig 2 L) (z : LatticeSite L) (t s : ℕ) : SUN 2 :=
  U (pt z t 0) 0 * horizontal U z (t+1) s * (U (pt z t s) 0)⁻¹ *
    (horizontal U z t s)⁻¹

theorem stripHol_succ (U : LatticeConfig 2 L) (z : LatticeSite L) (t s : ℕ) :
    stripHol U z t (s+1) = stripHol U z t s *
      (horizontal U z t s * plaquetteHolonomy U (pt z t s) 0 1 *
        (horizontal U z t s)⁻¹) := by
  unfold stripHol plaquetteHolonomy
  simp only [horizontal, pt_time, pt_space]
  group

theorem stripHol_le (U : LatticeConfig 2 L) (z : LatticeSite L) (t s : ℕ) :
    phase (stripHol U z t s) ≤
      ∑ i ∈ Finset.range s, phase (plaquetteHolonomy U (pt z t i) 0 1) := by
  induction s with
  | zero => simp [stripHol, horizontal, phase_one]
  | succ s ih =>
    rw [stripHol_succ, Finset.sum_range_succ]
    refine (phase_mul _ _).trans ?_
    rw [phase_conj]
    exact add_le_add ih le_rfl

/-- A winding loop can gain at most the sum of the plaquette phases over
one periodic strip. The conjugating link is the same at both ends. -/
theorem strip [NeZero L] (U : LatticeConfig 2 L) (z : LatticeSite L) (t : ℕ) :
    phase (loop U z (t+1)) ≤ phase (loop U z t) +
      ∑ s ∈ Finset.range L, phase (plaquetteHolonomy U (pt z t s) 0 1) := by
  have hclose : U (pt z t 0) 0 * loop U z (t+1) * (U (pt z t 0) 0)⁻¹ =
      stripHol U z t L * loop U z t := by
    unfold stripHol loop
    rw [pt_wrap]
    group
  rw [← phase_conj (U (pt z t 0) 0) (loop U z (t+1)), hclose]
  refine (phase_mul _ _).trans ?_
  rw [add_comm (phase (stripHol U z t L))]
  exact add_le_add le_rfl (stripHol_le U z t L)

end R35.Twist
