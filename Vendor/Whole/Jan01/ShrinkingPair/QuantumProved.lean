import Vendor.Whole.Jan01.ShrinkingPair.Quantum
import OAI.MathematicalPhysics.NewtonianGravity.Five.NewtonianSemiclassicalEscape
import OAI.MathematicalPhysics.NewtonianGravity.Five.NewtonianEntanglement

/-!
# The quantum limit of Newton's bodies: proved here

Tom, 2027-01-01: "wire it all up and prove it". OpenAI's proofs of the two quantum theorems of family 391 (Paper V) are in `Ports/OpenaiErh/OAI/MathematicalPhysics/NewtonianGravity/Five/`, compiled on our pin. So the two statements of `Quantum.lean` are theorems.

* **`semiclassical_escape`**: `SemiclassicalEscape`. As `ħ → 0` a detector of any radius finds the classical chance to last and to be there; with the radius to infinity first it finds everything. **`orders_agree_iff_five`**: the two orders agree exactly up to five bodies. **`share_lost`**: from six on a positive share is lost from every ball.
* **`six_entangle`**: `SixBodyEntanglement`. **`no_product_again`**: six equal bodies that start with no entanglement do not come back to it, for small `ħ`.

**Whose proof.** OpenAI's (openai/math at `a2bbc6fd79ca`, Apache-2.0), repaired for our pin where marked `-- PORT:`. New here: the joins.
-/

set_option autoImplicit false

noncomputable section

namespace RH.ShrinkingPair.Quantum

open Set Filter Topology MeasureTheory
open scoped ENNReal NNReal

/-- **The semiclassical limit counts the classical survivors** (OpenAI's `semiclassicalEscape`, compiled here). -/
theorem semiclassical_escape : SemiclassicalEscape := fun hn hd m hm => by
  obtain ⟨U, hU, h⟩ := OAI.MathematicalPhysics.NewtonianQuantum.semiclassicalEscape hn hd m hm
  exact ⟨U, fun h hh => ⟨(hU h hh).zero, (hU h hh).add, (hU h hh).continuous, fun hxy => (hU h hh).comm hxy, fun hxy => (hU h hh).equation hxy⟩, h⟩

/-- **Six bodies become entangled without bound** (OpenAI's `sixBodyEntanglement`, compiled here). -/
theorem six_entangle : SixBodyEntanglement := by
  obtain ⟨U, hU, h⟩ := OAI.MathematicalPhysics.NewtonianEntanglement.sixBodyEntanglement
  exact ⟨U, fun h hh => ⟨(hU h hh).zero, (hU h hh).add, (hU h hh).continuous, fun hxy => (hU h hh).comm hxy, fun hxy => (hU h hh).equation hxy⟩, h⟩

/-- **The two orders of the limits agree exactly up to five bodies.** -/
theorem orders_agree_iff_five {n d : ℕ} (hn : 2 ≤ n) (hd : d = 2 ∨ d = 3) (m : Fin n → ℝ) (hm : ∀ i, 0 < m i) (μ : ProbabilityMeasure (Lab n d × Lab n d))
    (h1 : μ.toMeasure ≪ volume) (h2 : volume ≪ μ.toMeasure) (ψ : ℝ → ℕ → Wave (Lab n d)) (hψ : ∀ h, HasSum (fun i => ‖ψ h i‖ ^ 2) 1) (μ₀ : ℝ → ProbabilityMeasure (Lab n d × Lab n d))
    (hμ : ∀ h > 0, (μ₀ h).toMeasure = husimi h (ψ h)) (hl : Tendsto μ₀ (𝓝[>] 0) (𝓝 μ)) {t : ℝ} (ht : 0 < t) :
    ∃ U : ℝ → ℝ → Wave (Lab n d) ≃ₗᵢ[ℂ] Wave (Lab n d), (∀ h > 0, Schrodinger (potential m) h (U h)) ∧
      ∃ (found : ℝ → ℝ≥0) (s : ℝ≥0), (∀ r, Tendsto (fun h => (husimi h (fun i => U h t (ψ h i)) (Metric.ball 0 r)).toNNReal) (𝓝[>] 0) (𝓝 (found r))) ∧ Tendsto found atTop (𝓝 s) ∧
        (∀ h > 0, Tendsto (fun r => (husimi h (fun i => U h t (ψ h i)) (Metric.ball 0 r)).toNNReal) atTop (𝓝 1)) ∧ (s = 1 ↔ n ≤ 5) :=
  orders_agree_iff semiclassical_escape hn hd m hm μ h1 h2 ψ hψ μ₀ hμ hl ht

/-- **From six bodies on a positive share is lost from every ball.** -/
theorem share_lost {n d : ℕ} (hn : 6 ≤ n) (hd : d = 2 ∨ d = 3) (m : Fin n → ℝ) (hm : ∀ i, 0 < m i) (μ : ProbabilityMeasure (Lab n d × Lab n d))
    (h1 : μ.toMeasure ≪ volume) (h2 : volume ≪ μ.toMeasure) (ψ : ℝ → ℕ → Wave (Lab n d)) (hψ : ∀ h, HasSum (fun i => ‖ψ h i‖ ^ 2) 1) (μ₀ : ℝ → ProbabilityMeasure (Lab n d × Lab n d))
    (hμ : ∀ h > 0, (μ₀ h).toMeasure = husimi h (ψ h)) (hl : Tendsto μ₀ (𝓝[>] 0) (𝓝 μ)) {t : ℝ} (ht : 0 < t) :
    ∃ U : ℝ → ℝ → Wave (Lab n d) ≃ₗᵢ[ℂ] Wave (Lab n d), (∀ h > 0, Schrodinger (potential m) h (U h)) ∧
      ∃ s : ℝ≥0, s < 1 ∧ ∀ r, ∃ c ≤ s, Tendsto (fun h => (husimi h (fun i => U h t (ψ h i)) (Metric.ball 0 r)).toNNReal) (𝓝[>] 0) (𝓝 c) :=
  lost_share semiclassical_escape hn hd m hm μ h1 h2 ψ hψ μ₀ hμ hl ht

/-- **Six bodies that start with no entanglement do not come back to it.** -/
theorem no_product_again :
    ∃ (U : ℝ → ℝ → Wave (Lab 6 3) ≃ₗᵢ[ℂ] Wave (Lab 6 3)) (ψ : ℝ → Wave (Lab 6 3)), (∀ h > 0, Schrodinger (potential fun _ : Fin 6 => (1 / 6 : ℝ)) h (U h)) ∧ (∀ S h, entanglement S (ψ h) = 0) ∧
      ∀ J : Set ℝ, IsCompact J → 0 ∉ J → ∀ᶠ h in 𝓝[>] (0 : ℝ), ∀ t ∈ J, ∀ S : Set (Fin 6), S.Nonempty → Sᶜ.Nonempty → entanglement S (U h t (ψ h)) ≠ 0 :=
  never_a_product_again six_entangle

end RH.ShrinkingPair.Quantum

end

#print axioms RH.ShrinkingPair.Quantum.semiclassical_escape
#print axioms RH.ShrinkingPair.Quantum.six_entangle
#print axioms RH.ShrinkingPair.Quantum.orders_agree_iff_five
#print axioms RH.ShrinkingPair.Quantum.share_lost
#print axioms RH.ShrinkingPair.Quantum.no_product_again
