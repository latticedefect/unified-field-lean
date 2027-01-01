import Mathlib
import Vendor.Whole.Dec24.WittSixteen.RankEight.GramTheta
import Vendor.Whole.Dec31.ComputableEq.ComputableEq

/-!
# Thesis chapter 8 (September text), §8.5.1: no even unimodular Euclidean lattice in dimension 26

Tom, 2027-01-01: "work on the remaining open items", "search well". Work list item #107.

**Found in the tree** (`search_tree.sh find unimodular` → `@unimodular`): Tom's `Dec24/WittSixteen/RankEight`, the rank of an
even unimodular lattice is divisible by 8, from its theta series (`RH.WittSixteen.rank_dvd_eight`, a lattice in `ℝⁿ` with
the form `½ x·y`; `RH.WittSixteen.RankN.gram_rank_dvd_eight`, a positive definite even Gram matrix of determinant 1).

**What is proved here.** **`no_even_unimodular_26`**, **`no_even_gram_26`**: there is no even unimodular lattice in `ℝ²⁶`,
and no positive definite even integer `26 × 26` Gram matrix of determinant 1, because `8 ∤ 26`. With
`FanoAut.weight_thirteen_zero` (`M₁₃(SL₂(ℤ)) = 0`: no theta series of weight 13) this is the chapter's "`26 ≢ 0 (mod 8)`: no
Euclidean even unimodular lattice". The Lorentzian `II₂₅,₁ = Λ₂₄ ⊕ II₁,₁` the chapter puts there is its reading.
-/

set_option autoImplicit false

namespace RH.ThesisCh8.Sept

/-- **No even unimodular lattice in `ℝ²⁶`.** -/
theorem no_even_unimodular_26 : ¬ ∃ L : AddSubgroup (Fin 26 → ℝ), (∀ x ∈ L, ∃ z : ℤ, x ⬝ᵥ x = 4 * z) ∧
    (∀ x : Fin 26 → ℝ, (∀ y ∈ L, ∃ z : ℤ, x ⬝ᵥ y = 2 * z) ↔ x ∈ L) := by
  rintro ⟨L, h1, h2⟩
  have := RH.WittSixteen.rank_dvd_eight (by norm_num) h1 h2
  omega

/-- **No positive definite even Gram matrix of determinant 1 in rank 26.** -/
theorem no_even_gram_26 (E : RH.PlaneJoins.EvenGram 26) (hdet : E.G.det = 1) :
    ¬ (E.G.map (Int.cast : ℤ → ℝ)).PosDef := fun hpos => by
  have := RH.WittSixteen.RankN.gram_rank_dvd_eight E hdet hpos
  omega

end RH.ThesisCh8.Sept
