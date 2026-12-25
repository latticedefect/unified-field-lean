import Vendor.Whole.Dec25.WaveDoors.Gauge
import Vendor.Whole.Dec25.WaveDoors.BandWalk

/-!
# WaveDoors, J2b: both families under the gauge weight

**Used by name.** `Gauge.lean`: `band_iff_gauge`; `BandWalk.lean`: `bandPairs`, `both_inputs_iff_band`,
`ramanujanAtTwo_iff_band`; `RH.YangMillsTheta.weight`, `RH.YangMillsTheta.matchedCoupling`; `RH.HurwitzWalk.RamanujanAtTwo`.

**New.**
* `ramanujanAtTwo_iff_gauge`: at a prime `p`, `RamanujanAtTwo n p` holds exactly when every invariant eigenvalue has
  `|Re λ_a(p)|/(p^{n+1} + 1)` at most the fundamental Wilson weight at the coupling matched to the degree `q = p^{n+1}`.
* **`both_inputs_iff_gauge`**: Ramanujan–Petersson for the odd Hecke waves and Ramanujan for the level-2 forms of every weight
  `n + 2 ≥ 3` hold together exactly when every pair `(λ, q)` of either family decays per Hecke step no slower than the
  fundamental representation per plaquette at the coupling matched to `q`.
-/

set_option autoImplicit false

noncomputable section

attribute [-instance] Classical.decEq
attribute [local instance 10000] instDecidableEqFin

open scoped Classical

namespace RH.WaveDoors

open RH.YangMillsTheta RH.HurwitzWalk RH.EichlerHurwitz RH.EichlerLink RH.GravityLaw.WaveRamanujan

theorem one_lt_prime_pow {p : ℕ} (hp : p.Prime) (n : ℕ) : (1 : ℝ) < (p : ℝ) ^ (n + 1) :=
  one_lt_pow₀ (prime_one_lt hp) (Nat.succ_ne_zero n)

/-- **The walk under the gauge weight**, at the coupling matched to `q = p^{n+1}`. -/
theorem ramanujanAtTwo_iff_gauge (n : ℕ) {p : ℕ} (hp : p.Prime) :
    RamanujanAtTwo n p ↔ ∀ a : Idx n, eigenval n a 1 = 1 →
      |(eigenval n a p).re| / ((p : ℝ) ^ (n + 1) + 1) ≤ weight 1 (matchedCoupling ((p : ℝ) ^ (n + 1))) := by
  rw [ramanujanAtTwo_iff_band]
  exact forall₂_congr fun a _ => band_iff_gauge (one_lt_prime_pow hp n)

/-- Every pair of `bandPairs` has `q > 1`. -/
theorem bandPairs_one_lt {x : ℝ × ℝ} (hx : x ∈ bandPairs) : 1 < x.2 := by
  rcases hx with ⟨_, _, _, p, -, hp, rfl⟩ | ⟨n, p, _, -, hp, -, -, rfl⟩
  · exact prime_one_lt hp
  · exact one_lt_prime_pow hp n

/-- **Both open inputs under the gauge weight.** -/
theorem both_inputs_iff_gauge :
    (RamanujanPetersson ∧ ∀ n : ℕ, 1 ≤ n → ∀ p : ℕ, p.Prime → p ≠ 2 → RamanujanAtTwo n p) ↔
      ∀ x ∈ bandPairs, |x.1| / (x.2 + 1) ≤ weight 1 (matchedCoupling x.2) := by
  rw [both_inputs_iff_band]
  exact forall₂_congr fun x hx => band_iff_gauge (bandPairs_one_lt hx)

end RH.WaveDoors

#print axioms RH.WaveDoors.ramanujanAtTwo_iff_gauge
#print axioms RH.WaveDoors.both_inputs_iff_gauge
