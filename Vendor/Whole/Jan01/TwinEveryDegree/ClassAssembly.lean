import Mathlib
import Vendor.Whole.Jan01.TwinEveryDegree.LemmaThreeAssembly
import Vendor.Whole.Jan01.TwinEveryDegree.Section1

/-!
# (I): the comparison of two classes from its cohomology, the assembly

Tom, 2027-01-01: "do (I) and (II)".

Lichtman's Prop. 1 (p. 3): `S_a(1) = Σ_{F ≡ a (g)} Λ(F)` is the twisted trace `Σ_{j,u} (−1)^{u+j+1} j Tr(Fr | H^u_c(B_a, E_j))` on the
ordered-root cover (`RH.TwinEveryDegree.progSum_eq_card`). For the family `a(t) = (1 − t)a + tb`, Artin vanishing and generic base
change make the traces in degrees `u > D + 1` equal for `a` and `b`; Weil II bounds the eigenvalues in degrees `u ≤ D + 1` by
`q^{(D+1)/2}` (times the weight `j ≤ n`); Lemma 2 bounds the total dimension by `b_c(G_a) ≤ 2^{D+5n+1}`.

* **`ClassCohomology`**: those facts, with the eigenvalues (already weighted by `j`) as multisets `A i`, `B i` in each degree.
* **`classComparison_of_classCohomology : ClassCohomology F → ClassComparison F`**: the degrees above `D + 1` cancel, and the rest is at
  most `2 · 2^{D+5n+1} · n q^{(D+1)/2} = n 2^{D+5n+2} q^{(D+1)/2}`.
* **`twinCount_of_cohomology : ClassCohomology F → ArrangementCohomology F → TwinCountEveryDegree F`**: Lichtman's Theorem 1 (twin primes
  over `𝔽_q[t]` at a fixed odd `q > (600ep)²`, every degree, with the singular series) from the Frobenius eigenvalues of the two families of
  explicit varieties.
-/

set_option autoImplicit false

noncomputable section

open Polynomial Finset

namespace RH.TwinEveryDegree

variable (F : Type) [Field F] [Fintype F] [DecidableEq F]

/-- **The cohomological input of (I).** For `q` odd, `g` monic squarefree of degree `1 ≤ m < n`, `D = n − m`, `a, b` prime to `g`: a
degree bound `R` and multisets `A i`, `B i` (the weighted eigenvalues of `Fr` on `Hⁱ_c` of the ordered-root covers over `a` and `b`) with
the trace formulas, equality above `D + 1`, `‖α‖ ≤ n √q^{D+1}` at or below `D + 1`, and total size at most `2^{D+5n+1}` on each side. -/
def ClassCohomology : Prop :=
  ringChar F ≠ 2 → ∀ (n : ℕ) (g a b : F[X]), g.Monic → Squarefree g → 1 ≤ g.natDegree → g.natDegree < n →
    IsCoprime a g → IsCoprime b g →
    ∃ (R : ℕ) (A B : ℕ → Multiset ℂ),
      ((progSum F n g a : ℕ) : ℂ) = ∑ i ∈ range R, (-1) ^ i * (A i).sum ∧
      ((progSum F n g b : ℕ) : ℂ) = ∑ i ∈ range R, (-1) ^ i * (B i).sum ∧
      (∀ i, n - g.natDegree + 1 < i → A i = B i) ∧
      (∀ i ≤ n - g.natDegree + 1, ∀ α ∈ A i + B i,
        ‖α‖ ≤ n * Real.sqrt (Fintype.card F) ^ (n - g.natDegree + 1)) ∧
      ∑ i ∈ range R, Multiset.card (A i) ≤ 2 ^ (n - g.natDegree + 5 * n + 1) ∧
      ∑ i ∈ range R, Multiset.card (B i) ≤ 2 ^ (n - g.natDegree + 5 * n + 1)

omit [DecidableEq F] in
theorem sqrt_pow_eq_rpow (D : ℕ) : Real.sqrt (Fintype.card F) ^ (D + 1) =
    (Fintype.card F : ℝ) ^ (((D : ℕ) + 1 : ℝ) / 2) := by
  rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
  congr 1
  push_cast
  ring

/-- **(I) from its cohomology.** -/
theorem classComparison_of_classCohomology (h : ClassCohomology F) : ClassComparison F := by
  intro hF n g a b hgm hgs hg1 hgn ha hb
  obtain ⟨R, A, B, hA, hB, heq, hw, hcA, hcB⟩ := h hF n g a b hgm hgs hg1 hgn ha hb
  set D := n - g.natDegree with hD
  set r : ℝ := n * Real.sqrt (Fintype.card F) ^ (D + 1) with hr
  have hr0 : 0 ≤ r := by positivity
  -- the difference, degree by degree
  have hdiff : (((progSum F n g a : ℝ) - progSum F n g b : ℝ) : ℂ) =
      ∑ i ∈ range R, (-1) ^ i * ((A i).sum - (B i).sum) := by
    have e1 : (((progSum F n g a : ℝ) - progSum F n g b : ℝ) : ℂ) =
        ((progSum F n g a : ℕ) : ℂ) - ((progSum F n g b : ℕ) : ℂ) := by push_cast; rfl
    rw [e1, hA, hB, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  have hterm : ∀ i ∈ range R, ‖(-1 : ℂ) ^ i * ((A i).sum - (B i).sum)‖ ≤
      (Multiset.card (A i) + Multiset.card (B i) : ℕ) * r := by
    intro i _
    rw [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
    by_cases hi : D + 1 < i
    · rw [heq i hi, sub_self, norm_zero]; positivity
    · have hle : i ≤ D + 1 := by omega
      have hwA : ∀ α ∈ A i, ‖α‖ ≤ r := fun α hα => hw i hle α (Multiset.mem_add.2 (Or.inl hα))
      have hwB : ∀ α ∈ B i, ‖α‖ ≤ r := fun α hα => hw i hle α (Multiset.mem_add.2 (Or.inr hα))
      calc ‖(A i).sum - (B i).sum‖ ≤ ‖(A i).sum‖ + ‖(B i).sum‖ := norm_sub_le _ _
        _ ≤ Multiset.card (A i) * r + Multiset.card (B i) * r :=
          add_le_add (norm_sum_le_card_mul hwA) (norm_sum_le_card_mul hwB)
        _ = (Multiset.card (A i) + Multiset.card (B i) : ℕ) * r := by push_cast; ring
  have hsum : |((progSum F n g a : ℝ) - progSum F n g b)| ≤
      (∑ i ∈ range R, (Multiset.card (A i) + Multiset.card (B i) : ℕ) : ℝ) * r := by
    have habs : |((progSum F n g a : ℝ) - progSum F n g b)| =
        ‖((((progSum F n g a : ℝ) - progSum F n g b : ℝ)) : ℂ)‖ := by
      rw [Complex.norm_real, Real.norm_eq_abs]
    rw [habs, hdiff, Finset.sum_mul]
    exact (norm_sum_le _ _).trans (Finset.sum_le_sum hterm)
  have hcount : (∑ i ∈ range R, (Multiset.card (A i) + Multiset.card (B i) : ℕ) : ℝ) ≤
      2 * 2 ^ (D + 5 * n + 1) := by
    have : (∑ i ∈ range R, (Multiset.card (A i) + Multiset.card (B i) : ℕ)) ≤ 2 * 2 ^ (D + 5 * n + 1) := by
      rw [Finset.sum_add_distrib]; omega
    exact_mod_cast this
  calc |((progSum F n g a : ℝ) - progSum F n g b)|
      ≤ (∑ i ∈ range R, (Multiset.card (A i) + Multiset.card (B i) : ℕ) : ℝ) * r := hsum
    _ ≤ (2 * 2 ^ (D + 5 * n + 1)) * r := mul_le_mul_of_nonneg_right hcount hr0
    _ = n * 2 ^ (D + 5 * n + 2) * (Fintype.card F : ℝ) ^ (((D : ℕ) + 1 : ℝ) / 2) := by
      rw [hr, sqrt_pow_eq_rpow F D, pow_succ]
      ring

/-- **Twin primes over `𝔽_q[t]` at a fixed `q`, every degree, from the cohomology of two explicit families.** -/
theorem twinCount_of_cohomology (hI : ClassCohomology F) (hII : ArrangementCohomology F) : TwinCountEveryDegree F :=
  twinCount_of (classComparison_of_classCohomology F hI) (shortComplete_of_arrangementCohomology F hII)

end RH.TwinEveryDegree

end

#print axioms RH.TwinEveryDegree.classComparison_of_classCohomology
#print axioms RH.TwinEveryDegree.twinCount_of_cohomology
