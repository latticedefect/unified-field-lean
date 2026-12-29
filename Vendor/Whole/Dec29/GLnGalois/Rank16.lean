import Vendor.Whole.Dec29.GLnGalois.Bound
import Vendor.Dec12.Rank16Count
import Vendor.Whole.Dec24.WittSixteen.Witt

/-!
# The glue at rank 16 on constantterm/gln: one input of the tree is left

Tom, 2026-12-29: "The τ representation. Match its Galois representations to DeligneDelta, the open rank 16 input; no port".

The rank-16 glue `E₈ ⊕ E₈`, `D₁₆⁺` had two inputs, `CountCL` and `DeligneDelta`; its mass gap a third, `DeligneBound`. On the three statements
of `Statement.lean` (hypotheses here) the last two hold, so `CountCL genusNbr`, the lattices' own neighbour count at odd primes, is what is
left. The Ward identity is a theorem (`RH.WittSixteen.wardBalanced16`).
-/

set_option autoImplicit false

noncomputable section

namespace RH.GLnGalois

open RH.GluedGenus RH.Rank16Holonomy RH.D16Rung

/-- **The rank-16 glue as one Galois object, and its gap, from the neighbour count alone**, on constantterm/gln's theorems. The gap at `p` is
`(1 + p + p² + p³)(1 + p¹¹ − τ(p))`, positive at every prime. -/
theorem rank16_of_gln (hG : LanglandsGroup) (hR : EigenformRepresentation) (hT : RepresentationRamanujan) (hC : CountCL genusNbr) :
    GlobalHolonomy (rank16 genusNbr) ∧ ∀ p : ℕ, p.Prime →
      (∀ w, (ham16 genusNbr p).mulVec w = 0 ↔ ∃ c : ℚ, w = c • ![1, 1]) ∧
      (∀ w, w ≠ 0 → ∀ E : ℚ, (ham16 genusNbr p).mulVec w = E • w → E = 0 ∨ E = gap16 p) ∧ 0 < gap16 p := by
  have hW := RH.WittSixteen.wardBalanced16
  refine ⟨globalHolonomy_rank16_of_count_vendored genusNbr hW hC 2 (deligneDelta_of_gln hG hR 2), fun p hp => ?_⟩
  obtain ⟨-, hv, hs, -, -, hpos⟩ := massGap_rank16 genusNbr (clSpectrum_of_count_vendored genusNbr hW hC) (deligneBound_of_gln hR hT) p hp
  exact ⟨hv, hs, hpos⟩

end RH.GLnGalois
