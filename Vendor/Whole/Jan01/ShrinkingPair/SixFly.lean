import Vendor.Whole.Jan01.ShrinkingPair.FiveBodies
import Vendor.Whole.Jan01.ShrinkingPair.Horizon
import OAI.MathematicalPhysics.NewtonianGravity.One.SuperhyperbolicEscapeThreshold

/-!
# Six bodies fly off to infinity in less than a second: proved here

Tom, 2027-01-01: "wire it all up and prove it". OpenAI's whole proof of the two thresholds (family 391, Papers I to III, 1,328 modules) is in `Ports/OpenaiErh/OAI/MathematicalPhysics/NewtonianGravity/`, compiled on our pin. So none of the four statements is a hypothesis any more.

* **`six_fly_off`**: `RH.SixBodies.PositiveVolumeEscape`. With six or more bodies, of any positive masses, in the plane or in space, a set of starts of positive volume flies off to infinity within any open interval of times. **`five_outrun`**: `PositiveVolumeSuperhyperbolic`.
* **`simon_is_false`**: Coley's BS1 (A), Simon's conjecture, is false. **`painleve`**: BS1 (B) is true. **`lasts_iff`**: for given masses almost every motion lasts for ever exactly when there are at most five bodies.
* **`escape_iff_six`**, **`outrun_iff_five`**: the two thresholds as equivalences, and **`count_decides`**: the sign of one exponent decides both.
* **`six_leave_newton_first`**: a set of positive volume has, within one unit of time, a pair inside its own horizon and a body faster than light.

**Whose proof.** OpenAI's (openai/math at `a2bbc6fd79ca`, Apache-2.0), repaired for our pin where marked `-- PORT:`. New here: the joins.
-/

set_option autoImplicit false

noncomputable section

namespace RH.ShrinkingPair

open Set Filter Topology MeasureTheory RH.ColeyProblems RH.SixBodies RH.KerrComplexTime

/-- **Six bodies fly off to infinity in less than a second** (OpenAI's `positiveVolumeEscape`, compiled here). -/
theorem six_fly_off : PositiveVolumeEscape := fun hn hd m hm a b ha hab => OAI.MathematicalPhysics.NewtonianMotion.positiveVolumeEscape hn hd m hm a b ha hab

/-- **Five bodies can outrun every speed** (OpenAI's `positiveVolumeSuperhyperbolic`, compiled here). -/
theorem five_outrun : PositiveVolumeSuperhyperbolic := fun hn hd m hm => OAI.MathematicalPhysics.NewtonianMotion.positiveVolumeSuperhyperbolic hn hd m hm

/-- **Simon's conjecture is false.** -/
theorem simon_is_false : ¬ BS1A := not_bs1A six_fly_off

/-- **Painlevé's question, for six bodies**: a singularity that is not a collision. -/
theorem painleve : BS1B := bs1B six_fly_off

variable {N : ℕ} {m : Fin N → ℝ}

/-- **Almost every motion lasts for ever exactly up to five bodies**, whatever the masses. -/
theorem lasts_iff (hm : ∀ i, 0 < m i) : volume {z : (Fin N → E3) × (Fin N → E3) | (∀ i j, i ≠ j → z.1 i ≠ z.1 j) ∧ ¬ HasGlobalSolution m z} = 0 ↔ N ≤ 5 :=
  ⟨fun h => by by_contra hc; exact (bs1A_fails_from_six six_fly_off (by omega) hm).ne' h, fun h => bs1A_through_five h hm⟩

/-- **It takes six to fly off to infinity, and six are enough.** -/
theorem escape_iff_six (h2 : 2 ≤ N) (hm : ∀ i, 0 < m i) :
    0 < volume {z : Phase (Fin N) 3 | ∃ T ∈ Ioo (0 : ℝ) 1, ∃ f, IsNewtonianMotion m z (Ico 0 T) f ∧ Tendsto (fun t => Metric.diam (range (f t).1)) (𝓝[<] T) atTop} ↔ 6 ≤ N :=
  (count_decides_escape' six_fly_off h2 hm).symm.trans (explosive_iff (Or.inr rfl) h2)

/-- **It takes five to outrun every speed, and five are enough.** -/
theorem outrun_iff_five (h2 : 2 ≤ N) (hm : ∀ i, 0 < m i) :
    0 < volume {z : Phase (Fin N) 3 | ∃ f, IsNewtonianMotion m z univ f ∧ Tendsto (fun t => Metric.diam (range (f t).1) / t) atTop atTop} ↔ 5 ≤ N :=
  (count_decides_outrun' five_outrun h2 hm).symm.trans (outrun_iff (Or.inr rfl) h2)

/-- **The sign of one exponent decides both.** -/
theorem count_decides (h2 : 2 ≤ N) (hm : ∀ i, 0 < m i) :
    ((∃ p : ℝ, 2 < p ∧ p < 3 ∧ toll 3 N < p * room 3 N) ↔
      0 < volume {z : Phase (Fin N) 3 | ∃ T ∈ Ioo (0 : ℝ) 1, ∃ f, IsNewtonianMotion m z (Ico 0 T) f ∧ Tendsto (fun t => Metric.diam (range (f t).1)) (𝓝[<] T) atTop}) ∧
    ((∃ p : ℝ, 3 < p ∧ toll 3 N < p * room 3 N) ↔
      0 < volume {z : Phase (Fin N) 3 | ∃ f, IsNewtonianMotion m z univ f ∧ Tendsto (fun t => Metric.diam (range (f t).1) / t) atTop atTop}) :=
  ⟨count_decides_escape' six_fly_off h2 hm, count_decides_outrun' five_outrun h2 hm⟩

/-- **A set of positive volume leaves Newton's law in less than one unit of time**: a pair inside its own horizon, a body faster than light. -/
theorem six_leave_newton_first (hN : 6 ≤ N) (hm : ∀ i, 0 < m i) :
    0 < volume {z : Phase (Fin N) 3 | ∃ T ∈ Ioo (0 : ℝ) 1, ∃ f, IsNewtonianMotion m z (Ico 0 T) f ∧ Tendsto (fun t => Metric.diam (range (f t).1)) (𝓝[<] T) atTop ∧
      ∀ᶠ t in 𝓝[<] T, (∃ i j, i ≠ j ∧ ‖(f t).1 i - (f t).1 j‖ < rp (m i + m j) 0) ∧ ∃ k, 1 < ‖(f t).2 k‖} :=
  six_leave_newton six_fly_off hN hm

end RH.ShrinkingPair

end

#print axioms RH.ShrinkingPair.six_fly_off
#print axioms RH.ShrinkingPair.five_outrun
#print axioms RH.ShrinkingPair.simon_is_false
#print axioms RH.ShrinkingPair.painleve
#print axioms RH.ShrinkingPair.lasts_iff
#print axioms RH.ShrinkingPair.escape_iff_six
#print axioms RH.ShrinkingPair.outrun_iff_five
#print axioms RH.ShrinkingPair.count_decides
#print axioms RH.ShrinkingPair.six_leave_newton_first
