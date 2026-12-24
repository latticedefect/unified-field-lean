import Vendor.Whole.Dec18.SethWilsonNotes.Seth.R35WilsonTransfer.SpokeTilt
import Vendor.Whole.Dec18.SethWilsonNotes.Seth.R35WilsonTransfer.SpokeEven
import Vendor.Whole.Dec18.SethWilsonNotes.Seth.R35WilsonTransfer.PatchCoshSharp

set_option autoImplicit false

open MeasureTheory StatementsV3 R35.Cross YMIRBasin.ConcreteHaar

namespace R35.Spokes

local notation "G" => SUN 2

/-- A spatial observable invariant under simultaneous negation pays only
a quadratic error when averaged in the actual temporal field. -/
theorem tilted_le {L : ℕ} (hL : 2 ≤ L) {β : ℝ} (hβ : 0 ≤ β) (h : β ≤ 3/50)
    (x : LatticeSite L) (U : LatticeConfig 2 L) {f : (V → G) → ℝ}
    (hf : Continuous f) (hs : ∀ g, f ((fun _ => negOne) * g) = f g)
    {m a : ℝ} (ha : 0 ≤ a) (hm : |∫ g, f g ∂vertexHaar| ≤ m)
    (hu : ∀ g, |f g| ≤ a) : |tilted β x U f| ≤ m + a * ((53/100)*β^2) * 6 := by
  rw [tilted_even hL β x U hf hs, abs_div,
    abs_of_pos (zero_lt_one.trans_le (evenTilt_lower β x U))]
  apply (div_le_self (abs_nonneg _) (evenTilt_lower β x U)).trans
  refine even_response vertexHaar f (evenTilt β x U) (mixedTrace x U) hf
    (continuous_evenTilt β x U) (continuous_mixedTrace x U)
    m a (53/100*β^2) 6 ha (by positivity) hm hu ?_ (mixedTrace_sq hL x U)
  intro g
  have hb : |β * mixedTrace x U g| ≤ 18/25 := by
    rw [abs_mul, abs_of_nonneg hβ]
    exact (mul_le_mul h (mixedTrace_le hL x U g) (abs_nonneg _) (by norm_num)).trans
      (by norm_num)
  unfold evenTilt
  exact ⟨Real.one_le_cosh _, (Patch.cosh_error_sharp hb).trans_eq (by ring)⟩

end R35.Spokes
