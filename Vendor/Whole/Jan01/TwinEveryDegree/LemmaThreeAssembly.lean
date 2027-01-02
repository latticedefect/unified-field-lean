import Mathlib
import Vendor.Whole.Jan01.TwinEveryDegree.Defs

/-!
# (II): Lemma 3 from its cohomology, the assembly

Tom, 2027-01-01: "do (I) and (II)", "you could have done it the other way by now".

Lichtman's proof of Lemma 3 (p. 5) compares two trace formulas. On `U = 𝔸ᵗ − (hyperplanes)` the quadratic Kummer sheaf `ℒ` has
`Σ_{deg v < t} Π_P u_P(v mod P) = Σ_i (−1)ⁱ Tr(Fr | H^{2t−i}_c(U, ℒ))`; on the product `W` of the punctured lines (dimension `N = Σ_P deg P`)
the complete sum is `q^N Π_P ⟨u_P⟩ = Σ_i (−1)ⁱ Tr(Fr | H^{2N−i}_c(W, ℒ))`. Weil II bounds the eigenvalues on `H^j_c` by `q^{j/2}`, Lemma 1
bounds the dimensions by `C(M, i)`, and in the low degrees `i < t − 1` restriction from `W` to `U` (Lemma 1, Nakayama, Poincaré duality)
makes the eigenvalues on `H^{2t−i}_c(U)` those on `H^{2N−i}_c(W)` times `q^{t−N}`.

* **`ArrangementCohomology`**: those four facts, with the eigenvalues as multisets `A i` (on `H^{2t−i}_c(U, ℒ)`) and `B i`
  (on `H^{2N−i}_c(W, ℒ)`).
* **`shortComplete_of_arrangementCohomology : ArrangementCohomology F → ShortComplete F`**: the degrees `i < t − 1` cancel, and each
  degree `i ≥ t − 1` leaves at most `C(M, i) q^{−i/2}` on each side: Lemma 3, with Lichtman's constant.

So (II) is exactly `ArrangementCohomology`, a statement about the Frobenius eigenvalues of two explicit varieties with an explicit
sheaf, for the AxiomWeil port.
-/

set_option autoImplicit false

noncomputable section

open Polynomial Finset

namespace RH.TwinEveryDegree

variable (F : Type) [Field F] [Fintype F] [DecidableEq F]

/-- **The cohomological input of Lemma 3.** For Lemma 3's data, with `N = Σ_P deg P` and `M = Σ_P |C_P| deg P`: multisets `A i`, `B i`
(the Frobenius eigenvalues on `H^{2t−i}_c(U, ℒ)` and `H^{2N−i}_c(W, ℒ)`) with
* the trace formulas for the short sum on `U` and the complete sum on `W`;
* no cohomology above twice the dimension: `A i = 0` for `i > 2t`, `B i = 0` for `i > 2N`;
* Weil II: `‖α‖ ≤ √q^{2t−i}` on `A i`, `‖β‖ ≤ √q^{2N−i}` on `B i`;
* Lemma 1: `|A i|, |B i| ≤ C(M, i)`;
* the low degrees: `A i = q^{t−N} B i` for `i < t − 1`. -/
def ArrangementCohomology : Prop :=
  ringChar F ≠ 2 → ∀ (Ps : Finset F[X]) (Cp Sp : F[X] → Finset F[X]) (t : ℕ),
    (∀ P ∈ Ps, P.Monic ∧ Irreducible P) → (∀ P ∈ Ps, Sp P ⊆ Cp P) →
    (∀ P ∈ Ps, ∀ a ∈ Cp P, a.natDegree < P.natDegree) → 1 ≤ t →
    ∃ A B : ℕ → Multiset ℂ,
      (((∑ c : Fin t → F, ∏ P ∈ Ps, uLocal P (Cp P) (Sp P) (lowPoly t c) : ℝ) : ℂ) =
          ∑ i ∈ range (2 * t + 1), (-1) ^ i * (A i).sum) ∧
      ((((Fintype.card F : ℝ) ^ (∑ P ∈ Ps, P.natDegree) * ∏ P ∈ Ps, avgLocal F P (Cp P) (Sp P) : ℝ) : ℂ) =
          ∑ i ∈ range (2 * (∑ P ∈ Ps, P.natDegree) + 1), (-1) ^ i * (B i).sum) ∧
      (∀ i, 2 * t < i → A i = 0) ∧ (∀ i, 2 * (∑ P ∈ Ps, P.natDegree) < i → B i = 0) ∧
      (∀ i ≤ 2 * t, ∀ α ∈ A i, ‖α‖ ≤ Real.sqrt (Fintype.card F) ^ (2 * t - i)) ∧
      (∀ i ≤ 2 * (∑ P ∈ Ps, P.natDegree), ∀ β ∈ B i,
        ‖β‖ ≤ Real.sqrt (Fintype.card F) ^ (2 * (∑ P ∈ Ps, P.natDegree) - i)) ∧
      (∀ i, Multiset.card (A i) ≤ (∑ P ∈ Ps, (Cp P).card * P.natDegree).choose i) ∧
      (∀ i, Multiset.card (B i) ≤ (∑ P ∈ Ps, (Cp P).card * P.natDegree).choose i) ∧
      (∀ i, i + 1 < t → A i = (B i).map fun β =>
        β * ((Fintype.card F : ℂ) ^ t / (Fintype.card F : ℂ) ^ (∑ P ∈ Ps, P.natDegree)))

/-- A multiset of `m` numbers of size at most `r` sums to at most `m r`. -/
theorem norm_sum_le_card_mul {s : Multiset ℂ} {r : ℝ} (h : ∀ α ∈ s, ‖α‖ ≤ r) :
    ‖s.sum‖ ≤ Multiset.card s * r := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    rw [Multiset.sum_cons, Multiset.card_cons]
    have ha := h a (Multiset.mem_cons_self a s)
    have hs := ih fun α hα => h α (Multiset.mem_cons_of_mem hα)
    calc ‖a + s.sum‖ ≤ ‖a‖ + ‖s.sum‖ := norm_add_le _ _
      _ ≤ r + Multiset.card s * r := add_le_add ha hs
      _ = ((Multiset.card s + 1 : ℕ) : ℝ) * r := by push_cast; ring

/-- **Lemma 3 from its cohomology.** -/
theorem shortComplete_of_arrangementCohomology (h : ArrangementCohomology F) : ShortComplete F := by
  intro hF Ps Cp Sp t hPs hS hC ht
  obtain ⟨A, B, hA, hB, hA0, hB0, hwA, hwB, hdA, hdB, hm⟩ := h hF Ps Cp Sp t hPs hS hC ht
  set q : ℝ := (Fintype.card F : ℝ) with hq
  set N := ∑ P ∈ Ps, P.natDegree with hN
  set M := ∑ P ∈ Ps, (Cp P).card * P.natDegree with hM
  set K := 2 * t + 2 * N + M + 1 with hK
  have hq1 : (1 : ℝ) < q := by rw [hq]; exact_mod_cast Fintype.one_lt_card
  have hq0 : (0 : ℝ) < q := by linarith
  have hsq0 : (0 : ℝ) < Real.sqrt q := Real.sqrt_pos.2 hq0
  have hsq : Real.sqrt q ^ 2 = q := Real.sq_sqrt hq0.le
  -- the two trace formulas over one range
  have hA' : ((∑ c : Fin t → F, ∏ P ∈ Ps, uLocal P (Cp P) (Sp P) (lowPoly t c) : ℝ) : ℂ) =
      ∑ i ∈ range K, (-1) ^ i * (A i).sum := by
    rw [hA]
    refine Finset.sum_subset (Finset.range_subset_range.2 (by omega)) fun i hi hni => ?_
    rw [hA0 i (by simp only [Finset.mem_range] at hi hni; omega), Multiset.sum_zero, mul_zero]
  have hB' : (((q ^ N * ∏ P ∈ Ps, avgLocal F P (Cp P) (Sp P) : ℝ)) : ℂ) =
      ∑ i ∈ range K, (-1) ^ i * (B i).sum := by
    rw [hB]
    refine Finset.sum_subset (Finset.range_subset_range.2 (by omega)) fun i hi hni => ?_
    rw [hB0 i (by simp only [Finset.mem_range] at hi hni; omega), Multiset.sum_zero, mul_zero]
  -- the difference, term by term
  set D : ℝ := q⁻¹ ^ t * ∑ c : Fin t → F, ∏ P ∈ Ps, uLocal P (Cp P) (Sp P) (lowPoly t c) -
    ∏ P ∈ Ps, avgLocal F P (Cp P) (Sp P) with hD
  have hqN : (q : ℂ) ^ N ≠ 0 := pow_ne_zero _ (by exact_mod_cast hq0.ne')
  have hqt : (q : ℂ) ^ t ≠ 0 := pow_ne_zero _ (by exact_mod_cast hq0.ne')
  have hDc : (D : ℂ) = ∑ i ∈ range K, (-1) ^ i * ((q : ℂ)⁻¹ ^ t * (A i).sum - (q : ℂ)⁻¹ ^ N * (B i).sum) := by
    have e2 : ((∏ P ∈ Ps, avgLocal F P (Cp P) (Sp P) : ℝ) : ℂ) = (q : ℂ)⁻¹ ^ N *
        ∑ i ∈ range K, (-1) ^ i * (B i).sum := by
      rw [← hB', Complex.ofReal_mul, Complex.ofReal_pow, ← mul_assoc, ← mul_pow,
        inv_mul_cancel₀ (by exact_mod_cast hq0.ne'), one_pow, one_mul]
    rw [hD]
    push_cast
    rw [show ((∏ P ∈ Ps, avgLocal F P (Cp P) (Sp P) : ℝ) : ℂ) = ∏ P ∈ Ps, (avgLocal F P (Cp P) (Sp P) : ℂ) by push_cast; rfl] at e2
    rw [e2]
    have e1 : ((∑ c : Fin t → F, ∏ P ∈ Ps, uLocal P (Cp P) (Sp P) (lowPoly t c) : ℝ) : ℂ) =
        ∑ c : Fin t → F, ∏ P ∈ Ps, (uLocal P (Cp P) (Sp P) (lowPoly t c) : ℂ) := by push_cast; rfl
    rw [← e1, hA', Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    ring
  -- the low degrees cancel
  have hlow : ∀ i, i + 1 < t → (q : ℂ)⁻¹ ^ t * (A i).sum - (q : ℂ)⁻¹ ^ N * (B i).sum = 0 := by
    intro i hi
    have hqc : ((q : ℝ) : ℂ) = ((Fintype.card F : ℕ) : ℂ) := by rw [hq]; push_cast; rfl
    have hq0c : (q : ℂ) ≠ 0 := by exact_mod_cast hq0.ne'
    rw [hm i hi, Multiset.sum_map_mul_right, Multiset.map_id', ← hqc]
    have h1 : (q : ℂ)⁻¹ ^ t * (q : ℂ) ^ t = 1 := by rw [← mul_pow, inv_mul_cancel₀ hq0c, one_pow]
    calc (q : ℂ)⁻¹ ^ t * ((B i).sum * ((q : ℂ) ^ t / (q : ℂ) ^ N)) - (q : ℂ)⁻¹ ^ N * (B i).sum
        = ((q : ℂ)⁻¹ ^ t * (q : ℂ) ^ t) * ((B i).sum * ((q : ℂ) ^ N)⁻¹) - (q : ℂ)⁻¹ ^ N * (B i).sum := by ring
      _ = 0 := by rw [h1, one_mul, ← inv_pow]; ring
  -- each higher degree leaves at most `2 C(M, i) q^{−i/2}`
  have hhigh : ∀ i ∈ range K, ‖(-1 : ℂ) ^ i * ((q : ℂ)⁻¹ ^ t * (A i).sum - (q : ℂ)⁻¹ ^ N * (B i).sum)‖ ≤
      if t - 1 ≤ i then 2 * ((M.choose i : ℕ) : ℝ) * (Real.sqrt q)⁻¹ ^ i else 0 := by
    intro i _
    split_ifs with hti
    · rw [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
      have hAi : ‖(A i).sum‖ ≤ (M.choose i : ℝ) * Real.sqrt q ^ (2 * t - i) := by
        by_cases h2 : i ≤ 2 * t
        · exact (norm_sum_le_card_mul (hwA i h2)).trans
            (mul_le_mul_of_nonneg_right (by exact_mod_cast hdA i) (by positivity))
        · rw [hA0 i (by omega), Multiset.sum_zero, norm_zero]; positivity
      have hBi : ‖(B i).sum‖ ≤ (M.choose i : ℝ) * Real.sqrt q ^ (2 * N - i) := by
        by_cases h2 : i ≤ 2 * N
        · exact (norm_sum_le_card_mul (hwB i h2)).trans
            (mul_le_mul_of_nonneg_right (by exact_mod_cast hdB i) (by positivity))
        · rw [hB0 i (by omega), Multiset.sum_zero, norm_zero]; positivity
      -- `q^{−T} √q^{2T−i} = √q^{−i}` for `i ≤ 2T`
      have hexact : ∀ T : ℕ, i ≤ 2 * T → q⁻¹ ^ T * Real.sqrt q ^ (2 * T - i) = (Real.sqrt q)⁻¹ ^ i := by
        intro T hTi
        have h2 : (Real.sqrt q)⁻¹ ^ 2 = q⁻¹ := by rw [inv_pow, hsq]
        rw [← h2, ← pow_mul]
        obtain ⟨r, hr⟩ : ∃ r, 2 * T = i + r := ⟨2 * T - i, by omega⟩
        rw [hr, Nat.add_sub_cancel_left, pow_add, mul_assoc, ← mul_pow, inv_mul_cancel₀ hsq0.ne', one_pow, mul_one]
      have sideA : q⁻¹ ^ t * ‖(A i).sum‖ ≤ (M.choose i : ℝ) * (Real.sqrt q)⁻¹ ^ i := by
        by_cases h2 : i ≤ 2 * t
        · calc q⁻¹ ^ t * ‖(A i).sum‖ ≤ q⁻¹ ^ t * ((M.choose i : ℝ) * Real.sqrt q ^ (2 * t - i)) :=
                mul_le_mul_of_nonneg_left hAi (by positivity)
            _ = (M.choose i : ℝ) * (q⁻¹ ^ t * Real.sqrt q ^ (2 * t - i)) := by ring
            _ = (M.choose i : ℝ) * (Real.sqrt q)⁻¹ ^ i := by rw [hexact t h2]
        · rw [hA0 i (by omega), Multiset.sum_zero, norm_zero, mul_zero]; positivity
      have sideB : q⁻¹ ^ N * ‖(B i).sum‖ ≤ (M.choose i : ℝ) * (Real.sqrt q)⁻¹ ^ i := by
        by_cases h2 : i ≤ 2 * N
        · calc q⁻¹ ^ N * ‖(B i).sum‖ ≤ q⁻¹ ^ N * ((M.choose i : ℝ) * Real.sqrt q ^ (2 * N - i)) :=
                mul_le_mul_of_nonneg_left hBi (by positivity)
            _ = (M.choose i : ℝ) * (q⁻¹ ^ N * Real.sqrt q ^ (2 * N - i)) := by ring
            _ = (M.choose i : ℝ) * (Real.sqrt q)⁻¹ ^ i := by rw [hexact N h2]
        · rw [hB0 i (by omega), Multiset.sum_zero, norm_zero, mul_zero]; positivity
      calc ‖(q : ℂ)⁻¹ ^ t * (A i).sum - (q : ℂ)⁻¹ ^ N * (B i).sum‖
          ≤ ‖(q : ℂ)⁻¹ ^ t * (A i).sum‖ + ‖(q : ℂ)⁻¹ ^ N * (B i).sum‖ := norm_sub_le _ _
        _ = q⁻¹ ^ t * ‖(A i).sum‖ + q⁻¹ ^ N * ‖(B i).sum‖ := by
          simp only [norm_mul, norm_pow, norm_inv, Complex.norm_real, Real.norm_of_nonneg hq0.le]
        _ ≤ (M.choose i : ℝ) * (Real.sqrt q)⁻¹ ^ i + (M.choose i : ℝ) * (Real.sqrt q)⁻¹ ^ i :=
          add_le_add sideA sideB
        _ = 2 * ((M.choose i : ℕ) : ℝ) * (Real.sqrt q)⁻¹ ^ i := by ring
    · have hlt : i + 1 < t := by omega
      rw [hlow i hlt, mul_zero, norm_zero]
  -- sum up, and cut the range at `M` (the binomials vanish past it)
  have hbound : |D| ≤ ∑ i ∈ range K, if t - 1 ≤ i then 2 * ((M.choose i : ℕ) : ℝ) * (Real.sqrt q)⁻¹ ^ i else 0 := by
    have habs : |D| = ‖(D : ℂ)‖ := by rw [Complex.norm_real, Real.norm_eq_abs]
    rw [habs, hDc]
    exact (norm_sum_le _ _).trans (Finset.sum_le_sum hhigh)
  have hcut : (∑ i ∈ range K, if t - 1 ≤ i then 2 * ((M.choose i : ℕ) : ℝ) * (Real.sqrt q)⁻¹ ^ i else 0) =
      2 * ∑ i ∈ range (M + 1), if t - 1 ≤ i then ((M.choose i : ℕ) : ℝ) * (Real.sqrt q)⁻¹ ^ i else 0 := by
    rw [Finset.mul_sum]
    symm
    rw [← Finset.sum_subset (Finset.range_subset_range.2 (show M + 1 ≤ K by omega)) fun i hi hni => ?_]
    · refine Finset.sum_congr rfl fun i _ => ?_
      split_ifs <;> ring
    · simp only [Finset.mem_range] at hi hni
      rw [Nat.choose_eq_zero_of_lt (by omega)]
      simp
  rw [hcut] at hbound
  exact hbound

end RH.TwinEveryDegree

end

#print axioms RH.TwinEveryDegree.shortComplete_of_arrangementCohomology
