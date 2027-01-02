import Vendor.Whole.Jan02.PrimeClusters.Clusters
import Vendor.Whole.Dec25.CongruentNumbers.Tunnell

/-!
# Curves with points of infinite order come in clusters

Tom, 2027-01-02: "compare folders and lean and see where there are missing joins".

**What the tree had, not joined.** Maynard and Tao's sieve in any class, with no hypothesis (`RH.PrimeClusters.primes_together`, join 1020), which
no file used. Every squarefree `n ≡ 5, 6, 7 mod 8` is a congruent number, with no hypothesis (`RH.CongruentNumber.isCongruent_of_mod_eight`), by
the sign of the functional equation and OpenAI's rank theorem.

* **`congruent_clusters`**: for every `m` there is a length `B` such that past every bound some interval of length `B` holds `m` primes, each the
  area of a right triangle with rational sides, with `L(y² = x³ − p²x, 1) = 0` and a point of infinite order on that curve.

**Triviality check.** One class modulo 8 put into the sieve. New is the statement; both halves were in the tree.
**Not here.** A value of `B`; that the curves have rank one.
-/

set_option autoImplicit false

noncomputable section

namespace RH.FolderJoins

open Finset RH.CongruentNumber RH.DensityFunctional

/-- **Clusters of congruent primes**, in any of the classes `5`, `7` modulo `8`. -/
theorem congruent_clusters {a : ℕ} (ha : a = 5 ∨ a = 7) (m : ℕ) :
    ∃ B : ℕ, ∀ N : ℕ, ∃ n : ℕ, N ≤ n ∧ ∃ S ⊆ Icc n (n + B), m ≤ S.card ∧ ∀ p ∈ S, p.Prime ∧ p % 8 = a ∧ IsCongruent p ∧
      (∃ P : (curve (p : ℚ)).toAffine.Point, ¬ IsOfFinAddOrder P) ∧
      ∀ [(curve (p : ℚ)).IsElliptic], curveL (curve (p : ℚ)) 1 = 0 := by
  have hc : a.Coprime 8 := by rcases ha with rfl | rfl <;> norm_num
  obtain ⟨B, hB⟩ := RH.PrimeClusters.primes_together (q := 8) (by norm_num) hc m
  refine ⟨B, fun N => ?_⟩
  obtain ⟨n, hn, S, hS, hm, h⟩ := hB N
  refine ⟨n, hn, S, hS, hm, fun p hp => ?_⟩
  obtain ⟨hpp, hmod⟩ := h p hp
  have h8 : p % 8 = a := by
    have h1 : p % 8 = a % 8 := hmod
    rcases ha with rfl | rfl <;> simpa using h1
  have hsq : Squarefree p := hpp.prime.squarefree
  have hcl : p % 8 = 5 ∨ p % 8 = 6 ∨ p % 8 = 7 := by omega
  have hcong := isCongruent_of_mod_eight hsq hcl
  exact ⟨hpp, h8, hcong, (isCongruent_iff_exists_not_isOfFinAddOrder hpp.pos).1 hcong, curveL_eq_zero_of_mod_eight hsq hcl⟩

end RH.FolderJoins

#print axioms RH.FolderJoins.congruent_clusters
