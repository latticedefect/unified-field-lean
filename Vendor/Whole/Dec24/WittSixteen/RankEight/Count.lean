import Mathlib
import Vendor.Whole.Dec24.WittSixteen.RankEight.GaussTwo

/-!
# Kneser's neighbour count for every even unimodular lattice, at every prime, with no hypothesis

Tom, 2026-12-25. `RH.PlaneJoins.card_nbSet_odd` (`NeighbourLines.lean:470`) asks for `Even (k + 1)` in rank `2(k + 1)`,
and at `p = 2` the count `card_nbSet_lagrangian` (:483) asks for a half-rank totally singular subspace of `L/2L`. For a
positive definite even Gram matrix of determinant 1 both come from the theta series:

* `rank_dvd_eight_gram`: `8 ∣ n` (`RH.WittSixteen.RankN.gram_rank_dvd_eight`), so `k + 1` is even.
* at `p = 2` the number of zeros of `q` on `L/2L` is `2^{n−1} + 2^{n/2−1}` (`RH.WittSixteen.RankN.card_qf_zero_two`, from
  the Gauss sum `Σ (−1)^{q(c)} = 2^{n/2}`), which is what `lagrangian_photonCount` gives under the subspace hypothesis.

So `card_nbSet_eq_photonCount`: at every prime `p`, an even unimodular positive definite lattice of rank `2(k + 1)` has
`photonCount (2(k + 1)) p` neighbours.
-/

set_option autoImplicit false

namespace RH.WittSixteen

open RH.PlaneJoins RH.ShtukaFamily

variable {n : ℕ}

/-- **The rank of a positive definite even unimodular Gram matrix is divisible by 8.** -/
theorem rank_dvd_eight_gram (E : EvenGram n) (hdet : E.G.det = 1) (hpos : (E.G.map (Int.cast : ℤ → ℝ)).PosDef) :
    8 ∣ n :=
  RankN.gram_rank_dvd_eight E hdet hpos

theorem even_half_of_dvd_eight {k : ℕ} (h8 : 8 ∣ n) (hn : n = 2 * (k + 1)) : Even (k + 1) := by
  obtain ⟨j, hj⟩ := h8
  exact ⟨2 * j, by omega⟩

/-- **Kneser's count at every odd prime, with no hypothesis on the rank.** -/
theorem card_nbSet_odd_posDef (E : EvenGram n) (hdet : E.G.det = 1) (hpos : (E.G.map (Int.cast : ℤ → ℝ)).PosDef)
    (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) (k : ℕ) (hn : n = 2 * (k + 1)) :
    Nat.card (NbSet E p) = photonCount (2 * (k + 1)) p :=
  card_nbSet_odd E p hdet hp2 k (even_half_of_dvd_eight (rank_dvd_eight_gram E hdet hpos) hn) hn

/-- **Kneser's count at `p = 2`, with no hypothesis**: the zeros of `q` on `L/2L` are counted by the Gauss sum. -/
theorem card_nbSet_two (E : EvenGram n) (hdet : E.G.det = 1) (hpos : (E.G.map (Int.cast : ℤ → ℝ)).PosDef)
    (k : ℕ) (hn : n = 2 * (k + 1)) :
    haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    Nat.card (NbSet E 2) = photonCount (2 * (k + 1)) 2 := by
  haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have h1 := card_lines_eq E 2 hdet
  have h2 := card_lineVecsG E 2
  have h3 := RankN.card_qf_zero_two E hdet hpos k hn
  have h4 := photonCount_mul 2 k
  rw [h1] at h2
  norm_num at h2 h4
  have : (Nat.card (NbSet E 2) : ℤ) = (photonCount (2 * (k + 1)) 2 : ℤ) := by
    rw [Nat.card_coe_set_eq, h2, h3, ← h4]
  exact_mod_cast this

/-- **Kneser's count at every prime, `2` included, for every positive definite even unimodular lattice**: the number of
`p`-neighbours of rank `2(k + 1)` is `photonCount (2(k + 1)) p`. -/
theorem card_nbSet_eq_photonCount (E : EvenGram n) (hdet : E.G.det = 1)
    (hpos : (E.G.map (Int.cast : ℤ → ℝ)).PosDef) (p : ℕ) [Fact p.Prime] (k : ℕ) (hn : n = 2 * (k + 1)) :
    Nat.card (NbSet E p) = photonCount (2 * (k + 1)) p := by
  by_cases hp2 : p = 2
  · subst hp2
    exact card_nbSet_two E hdet hpos k hn
  · exact card_nbSet_odd_posDef E hdet hpos p hp2 k hn

end RH.WittSixteen

#print axioms RH.WittSixteen.rank_dvd_eight_gram
#print axioms RH.WittSixteen.card_nbSet_odd_posDef
#print axioms RH.WittSixteen.card_nbSet_two
#print axioms RH.WittSixteen.card_nbSet_eq_photonCount
