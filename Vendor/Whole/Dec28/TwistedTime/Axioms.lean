import Vendor.Whole.Dec28.TwistedTime.RealTime
import Vendor.Whole.Dec28.TwistedTime.Periods

/-!
# Axioms of `TwistedTime`, and a check that its statement is not empty

The universe `λ = r = 1`, `κ = 0` is twisted and `λ = r = κ = 1` is not, each for a scale factor that exists.
-/

namespace RH.TwistedTime

/-- The flat universe: its glued torus is twisted. -/
theorem flat_twisted : ∃ a, IsComplexUniverse 1 0 1 a ∧ Twisted a := by
  obtain ⟨a, ha⟩ := exists_complexUniverse (lam := 1) (κ := 0) (r := 1) one_pos one_pos (by norm_num)
  exact ⟨a, ha, (ha.twisted_iff one_pos one_pos (by norm_num)).2 (by norm_num)⟩

/-- The universe `3κ = 3`, which recollapses: its glued torus is not twisted. -/
theorem recollapse_not_twisted : ∃ a, IsComplexUniverse 1 1 1 a ∧ ¬ Twisted a := by
  obtain ⟨a, ha⟩ := exists_complexUniverse (lam := 1) (κ := 1) (r := 1) one_pos one_pos (by norm_num)
  exact ⟨a, ha, fun h => by have := (ha.twisted_iff one_pos one_pos (by norm_num)).1 h; norm_num at this⟩

end RH.TwistedTime

#print axioms RH.TwistedTime.exists_complexUniverse
#print axioms RH.TwistedTime.IsComplexUniverse.same
#print axioms RH.TwistedTime.IsComplexUniverse.exists_periodPair
#print axioms RH.TwistedTime.IsComplexUniverse.exists_swap
#print axioms RH.TwistedTime.IsComplexUniverse.twisted_iff
#print axioms RH.TwistedTime.IsComplexUniverse.half_loops
#print axioms RH.TwistedTime.IsComplexUniverse.swap_real_iff
#print axioms RH.TwistedTime.IsComplexUniverse.swap_imag_iff
#print axioms RH.TwistedTime.twisted_iff_never_turns
#print axioms RH.TwistedTime.flat_twisted
#print axioms RH.TwistedTime.recollapse_not_twisted
#print axioms RH.TwistedTime.IsComplexUniverse.isUniverse_near_bang
#print axioms RH.TwistedTime.IsAeon.end_of_time
#print axioms RH.TwistedTime.IsAeon.turn
#print axioms RH.TwistedTime.IsAeon.period_iff
#print axioms RH.TwistedTime.life_of_lt
#print axioms RH.TwistedTime.life_of_gt
#print axioms RH.TwistedTime.conformalLength_eq_integral
#print axioms RH.TwistedTime.conformalLength_eq_mean
#print axioms RH.TwistedTime.conformalLength_eq_mean_of_gt
#print axioms RH.TwistedTime.IsComplexUniverse.period_iff
#print axioms RH.TwistedTime.IsComplexUniverse.real_period_iff
