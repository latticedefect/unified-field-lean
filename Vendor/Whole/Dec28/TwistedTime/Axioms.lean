import Vendor.Whole.Dec28.TwistedTime.RealTime
import Vendor.Whole.Dec28.TwistedTime.GravitationalEntropy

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

/-- A closed universe with more entropy than de Sitter space exists: the hypothesis of `never_turns_of_deSitter_lt` can be met. -/
theorem exists_deSitter_lt : ∃ κ : ℝ, 0 < κ ∧ deSitter 1 1 < |entropy (sphereVolume κ) 1 1 κ 1| := by
  have h := (tendsto_flat (L := 1) (lam := 1) (r := 1) one_ne_zero one_pos one_pos).eventually_gt_atTop (deSitter 1 1)
  obtain ⟨κ, h1, h2⟩ := (h.and self_mem_nhdsWithin).exists
  exact ⟨κ, h2, h1.trans_le (le_abs_self _)⟩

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
#print axioms RH.TwistedTime.loopE_eq
#print axioms RH.TwistedTime.first_law_unit
#print axioms RH.TwistedTime.loopE_tendsto
#print axioms RH.TwistedTime.IsAeon.line_eq
#print axioms RH.TwistedTime.IsAeon.loop_action
#print axioms RH.TwistedTime.exponent_eq
#print axioms RH.TwistedTime.entropy_pos
#print axioms RH.TwistedTime.entropy_static
#print axioms RH.TwistedTime.entropy_neg
#print axioms RH.TwistedTime.first_law
#print axioms RH.TwistedTime.entropy_energy
#print axioms RH.TwistedTime.temperature_neg
#print axioms RH.TwistedTime.temperature_pos
#print axioms RH.TwistedTime.entropy_flat
#print axioms RH.TwistedTime.entropy_eq_rel
#print axioms RH.TwistedTime.rel_strictAnti
#print axioms RH.TwistedTime.tendsto_deSitter
#print axioms RH.TwistedTime.tendsto_flat
#print axioms RH.TwistedTime.entropy_strictAnti
#print axioms RH.TwistedTime.close_to_flat_of_deSitter_lt
#print axioms RH.TwistedTime.never_turns_of_deSitter_lt
#print axioms RH.TwistedTime.exists_loop
#print axioms RH.TwistedTime.exists_deSitter_lt
