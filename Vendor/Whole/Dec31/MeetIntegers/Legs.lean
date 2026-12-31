import Vendor.Whole.Dec31.MeetIntegers.Crossing
import Vendor.Whole.Dec31.EveryLeg.Global

/-!
# A leg of the shtuka is one turn round a closed orbit of the integers

Tom, 2026-12-31: "keep going please and write up the discoveries explaintions".

The tree's shtuka over `ℚ` can carry a leg at every prime of a finite set `S` (`RH.EveryLeg.rungAll`), and its degree is `Σ_{p ∈ S} log p`, balanced by `∞`. In the flow of the integers (`Orbits.lean`) `log p` is the length of the closed orbit of `p`, and constantterm/gln's `primeMeasure` puts exactly that weight at distance `log p`.

* **`degree_eq_length`**: for any finite set of closed orbits, the shtuka with a leg at each of their primes has degree the total length of the orbits. `index_eq_exp`: and index `e^{length}`.
* **`primeMeasure_at_prime`**: the prime measure of the point `log p` is `log p`. `degree_eq_measure`: so the degree is the prime measure of the set of distances `log p`, `p` a leg.

**Triviality check.** Both sides are `Σ log p`, by theorems about different things: an index of lattices, the length of an orbit, the weight in the explicit formula. It is an equality of degrees. No map from their geometry to the lattices is built.
-/

set_option autoImplicit false

noncomputable section

namespace RH.MeetIntegers

open MeasureTheory Set RH.EveryLeg

/-- The primes of a finite set of closed orbits. -/
def OrbitSystem.legs (O : OrbitSystem) (V : Finset O.Orbit) : Finset ℕ := V.map ⟨fun v => (O.pr v : ℕ), fun _ _ h => O.pr_injective (Subtype.ext h)⟩

theorem OrbitSystem.legs_prime (O : OrbitSystem) (V : Finset O.Orbit) : ∀ p ∈ O.legs V, p.Prime := fun p hp => by
  obtain ⟨v, -, rfl⟩ := Finset.mem_map.1 hp
  exact (O.pr v).2

/-- **The degree of the shtuka with a leg at each orbit is the total length of the orbits**, at every rank `8(k + 1)`. -/
theorem degree_eq_length (O : OrbitSystem) (V : Finset O.Orbit) (k : ℕ) : Real.log (rungAll k (O.legs V) (O.legs_prime V)).down = ∑ v ∈ V, O.len v := by
  rw [rungAll_degree, OrbitSystem.legs, Finset.sum_map]
  exact Finset.sum_congr rfl fun v _ => (O.len_eq v).symm

/-- Its index is `e` to that length. -/
theorem index_eq_exp (O : OrbitSystem) (V : Finset O.Orbit) (k : ℕ) : ((rungAll k (O.legs V) (O.legs_prime V)).down : ℝ) = Real.exp (∑ v ∈ V, O.len v) := by
  have h : 0 < (rungAll k (O.legs V) (O.legs_prime V)).down := by
    rw [(rungAll_down_up k (O.legs_prime V)).1]
    exact Finset.prod_pos fun p hp => (O.legs_prime V p hp).pos
  rw [← degree_eq_length O V k, Real.exp_log (by exact_mod_cast h)]

/-- **Their prime measure at the distance `log p` is `log p`.** -/
theorem primeMeasure_at_prime {p : ℕ} (hp : p.Prime) : primeMeasure {Real.log p} = ENNReal.ofReal (Real.log p) := by
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.pos
  have h1 : ((volume.restrict (Ioi (0 : ℝ))).withDensity fun ξ => ENNReal.ofReal (1 - Real.exp (-2 * ξ))⁻¹) {Real.log p} = 0 :=
    withDensity_absolutelyContinuous _ _ (Measure.absolutelyContinuous_of_le Measure.restrict_le_self (measure_singleton _))
  have h2 : ∀ n : ℕ, n ≠ p → (ENNReal.ofReal (ArithmeticFunction.vonMangoldt n) • Measure.dirac (Real.log n)) {Real.log p} = 0 := fun n hn => by
    rw [Measure.smul_apply, Measure.dirac_apply' _ (measurableSet_singleton _), smul_eq_mul]
    by_cases h0 : n = 0
    · subst h0; simp
    · have : Real.log n ≠ Real.log p := fun h => hn (by exact_mod_cast Real.log_injOn_pos (Set.mem_Ioi.2 (by exact_mod_cast Nat.pos_of_ne_zero h0)) (Set.mem_Ioi.2 hp0) h)
      rw [Set.indicator_of_notMem (by simpa using this), mul_zero]
  rw [primeMeasure, Measure.add_apply, h1, zero_add, Measure.sum_apply _ (measurableSet_singleton _), tsum_eq_single p h2, Measure.smul_apply, Measure.dirac_apply' _ (measurableSet_singleton _), Set.indicator_of_mem (mem_singleton _),
    ArithmeticFunction.vonMangoldt_apply_prime hp]
  simp

/-- **The degree of the shtuka is the prime measure of its legs.** -/
theorem degree_eq_measure {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime) (k : ℕ) : Real.log (rungAll k S hS).down = ∑ p ∈ S, (primeMeasure {Real.log p}).toReal := by
  rw [rungAll_degree]
  refine Finset.sum_congr rfl fun p hp => ?_
  rw [primeMeasure_at_prime (hS p hp), ENNReal.toReal_ofReal (Real.log_nonneg (by exact_mod_cast (hS p hp).one_le))]

end RH.MeetIntegers

end

#print axioms RH.MeetIntegers.degree_eq_length
#print axioms RH.MeetIntegers.index_eq_exp
#print axioms RH.MeetIntegers.primeMeasure_at_prime
#print axioms RH.MeetIntegers.degree_eq_measure
