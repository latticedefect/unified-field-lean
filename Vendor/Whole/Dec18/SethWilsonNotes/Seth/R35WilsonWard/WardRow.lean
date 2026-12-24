import Vendor.Whole.Dec18.SethWilsonNotes.Seth.R35WilsonWard.WardWitness
import Vendor.Whole.Dec18.SethWilsonNotes.Seth.R35WilsonWard.WardLocal

-- PORT: the project builds every module with maxSynthPendingDepth = 3 (leanOptions of its lakefile.toml)
set_option maxSynthPendingDepth 3
set_option autoImplicit false

open StatementsV3 R35.Spokes

namespace R35.Ward

variable {L : ℕ} [NeZero L]
local notation "Ω" => LatticeConfig 2 L

/-- The test may depend on the source. All bulk links away from the
target's spatial links are available. The functions u can use every link. -/
def CurrentTest (β : ℝ) (s t : ZMod L) (c : ℝ) : Prop :=
  ∀ F : C(Slice 0 s, ℝ), rowMean β F = 0 →
    ∃ (n : ℕ) (g : Fin n → Ω) (u : Fin n → C(Ω, ℝ)), (∀ i, Silent t (g i)) ∧
      (1 - c ^ 2) * wilsonExpectation 2 L β (fun U => probe F U ^ 2) ≤ gain β g u (probe F)

theorem current_row (β : ℝ) (s t : ZMod L) {c : ℝ} (hc : 0 ≤ c)
    (ht : CurrentTest β s t c) : ‖rowTransfer 0 β s t‖ ≤ c := by
  apply (row_criterion 0 β s t hc).mpr
  intro F J hF _
  obtain ⟨n,g,u,hg,h⟩ := ht F hF
  exact current_bound β g u (probe F).continuous (probe J).continuous
    (fun i => silent_probe (hg i) J) hc h

end R35.Ward
