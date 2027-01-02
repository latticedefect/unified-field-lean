import Mathlib

/-!
# At least a quarter of all `n`, half the odd ones, have `n(n + 2)` squarefree

Tom, 2027-01-01: "yes do it we've come a long way here". The twin Frey chain (`Dec30/FreyChain`, `RH.FreyChain.twin_parity_nodes`,
`twin_parity_rank`; `Dec30/TwinPrime`, `RH.TwinPrime.twin_frey_parity`) works at the odd `n` with `n(n + 2)` squarefree. The tree had no count
of them (searched: Mathlib and the tree have no density of squarefree values of any polynomial). Here:

* **`twin_squarefree_count`**: for every `X`, at least `X/4 − 3/4 − 2√(X + 2)` odd `n ≤ X` have `n(n + 2)` squarefree.
* **`twin_squarefree_infinite`**: so infinitely many.

**The proof**, elementary and finite. For odd `n`, `n` and `n + 2` are coprime, so `n(n + 2)` is squarefree exactly when both are
(`Nat.squarefree_mul_iff`). If not, an odd prime `p = 2k + 1 ≤ √(X + 2)` has `p² ∣ n` or `p² ∣ n + 2` (`bad_mem`). The odd multiples of an
odd `d` up to `Y` number at most `Y/(2d) + 1` (`card_odd_dvd_le`), and `Σ_{k ≥ 1} 1/(2k + 1)² ≤ ¼` by `1/(2k + 1)² ≤ 1/(4k(k + 1))`
(`sum_odd_inv_sq`). So at most `(X + 1)/4 + 2√(X + 2)` of the `(X − 1)/2` odd `n ≤ X` are lost. (The true proportion among odd `n` is
`∏_{p odd} (1 − 2/p²) ≈ 0.646`; ½ is what the crude bound gives.)

No `sorry`, no `axiom`.
-/

set_option autoImplicit false

noncomputable section

namespace RH.TwinSquarefree

/-- Odd multiples of an odd `d` up to `Y`: at most `Y/(2d) + 1`. -/
theorem card_odd_dvd_le (Y d : ℕ) (hd : Odd d) :
    ((Finset.range (Y + 1)).filter (fun n => Odd n ∧ d ∣ n)).card ≤ Y / (2 * d) + 1 := by
  have hd0 : 0 < d := hd.pos
  have key : ∀ n, Odd n → d ∣ n → ∃ j, n = 2 * d * j + d ∧ n / (2 * d) = j := by
    intro n hn ⟨b, hb⟩
    have hbodd : Odd b := (Nat.odd_mul.1 (hb ▸ hn)).2
    obtain ⟨j, hj⟩ := hbodd
    refine ⟨j, by rw [hb, hj]; ring, ?_⟩
    rw [hb, hj, show d * (2 * j + 1) = 2 * d * j + d by ring,
      Nat.add_div_of_dvd_right (Dvd.intro j rfl), Nat.mul_div_cancel_left _ (by omega), Nat.div_eq_of_lt (by omega)]
    simp
  calc ((Finset.range (Y + 1)).filter (fun n => Odd n ∧ d ∣ n)).card
      ≤ (Finset.range (Y / (2 * d) + 1)).card := by
        refine Finset.card_le_card_of_injOn (fun n => n / (2 * d)) ?_ ?_
        · intro n hn
          simp only [Finset.coe_filter, Finset.mem_range] at hn
          simp only [Finset.coe_range, Set.mem_Iio]
          exact Nat.lt_succ_of_le (Nat.div_le_div_right (Nat.lt_succ_iff.1 hn.1))
        · intro n hn m hm hnm
          simp only [Finset.coe_filter, Finset.mem_range] at hn hm
          obtain ⟨j, hj, hj'⟩ := key n hn.2.1 hn.2.2
          obtain ⟨i, hi, hi'⟩ := key m hm.2.1 hm.2.2
          simp only at hnm
          rw [hj, hi, ← hj', ← hi', hnm]
    _ = Y / (2 * d) + 1 := Finset.card_range _

/-- Odd `n ≤ X` with `d ∣ n + 2`: at most `(X + 2)/(2d) + 1`. -/
theorem card_odd_dvd_add_two_le (X d : ℕ) (hd : Odd d) :
    ((Finset.range (X + 1)).filter (fun n => Odd n ∧ d ∣ n + 2)).card ≤ (X + 2) / (2 * d) + 1 := by
  refine le_trans ?_ (card_odd_dvd_le (X + 2) d hd)
  refine Finset.card_le_card_of_injOn (fun n => n + 2) ?_ (fun a _ b _ h => by simpa using h)
  intro n hn
  rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_range] at hn ⊢
  dsimp only
  exact ⟨by omega, hn.2.1.add_even even_two, hn.2.2⟩

/-- There are at least `(X − 1)/2` odd `n ≤ X`. -/
theorem card_odd_ge (X : ℕ) : ((X : ℝ) - 1) / 2 ≤ ((Finset.range (X + 1)).filter Odd).card := by
  have h : (Finset.range ((X + 1) / 2)).card ≤ ((Finset.range (X + 1)).filter Odd).card := by
    refine Finset.card_le_card_of_injOn (fun k => 2 * k + 1) ?_ (fun a _ b _ h => by simp at h; omega)
    intro k hk
    rw [Finset.mem_coe, Finset.mem_range] at hk
    rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_range]
    dsimp only
    exact ⟨by omega, ⟨k, rfl⟩⟩
  rw [Finset.card_range] at h
  have : ((X : ℝ) - 1) / 2 ≤ (((X + 1) / 2 : ℕ) : ℝ) := by
    have h2 : (X + 1 : ℝ) < ((X + 1) / 2 : ℕ) * 2 + 2 := by exact_mod_cast (by omega : X + 1 < (X + 1) / 2 * 2 + 2)
    linarith
  exact this.trans (by exact_mod_cast h)

/-- `Σ_{k=1}^{s} 1/(2k + 1)² ≤ ¼ − 1/(4(s + 1))`. -/
theorem sum_odd_inv_sq (s : ℕ) : ∑ k ∈ Finset.Icc 1 s, (1 : ℝ) / ((2 * k + 1 : ℝ) ^ 2) ≤ 1 / 4 - 1 / (4 * (s + 1)) := by
  induction s with
  | zero => simp
  | succ s ih =>
    rw [Finset.sum_Icc_succ_top (by omega)]
    have h : (1 : ℝ) / ((2 * ((s + 1 : ℕ) : ℝ) + 1) ^ 2) ≤ 1 / (4 * (s + 1)) - 1 / (4 * ((s + 1 : ℕ) + 1)) := by
      push_cast
      rw [div_sub_div _ _ (by positivity) (by positivity), div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    push_cast at ih h ⊢
    linarith

/-- An odd `n ≤ X` with `n(n + 2)` not squarefree has an odd prime `2k + 1 ≤ √(X + 2)` whose square divides `n` or `n + 2`. -/
theorem bad_mem (X n : ℕ) (hn : n ≤ X) (ho : Odd n) (hs : ¬ Squarefree (n * (n + 2))) :
    ∃ k ∈ Finset.Icc 1 (Nat.sqrt (X + 2)), (2 * k + 1) ^ 2 ∣ n ∨ (2 * k + 1) ^ 2 ∣ n + 2 := by
  have hcop : Nat.Coprime n (n + 2) := by
    rw [Nat.coprime_self_add_right]; exact Nat.coprime_two_right.mpr ho
  rw [Nat.squarefree_mul_iff, not_and_or, not_and_or] at hs
  have ho2 : Odd (n + 2) := ho.add_even even_two
  have aux : ∀ m, Odd m → m ≤ X + 2 → ¬ Squarefree m →
      ∃ k ∈ Finset.Icc 1 (Nat.sqrt (X + 2)), (2 * k + 1) ^ 2 ∣ m := by
    intro m hm hmX hsq
    rw [Nat.squarefree_iff_prime_squarefree] at hsq
    push Not at hsq
    obtain ⟨p, hp, hpp⟩ := hsq
    have hp2 : p ≠ 2 := by
      rintro rfl; exact (Nat.not_even_iff_odd.2 hm) (even_iff_two_dvd.2 (dvd_trans (dvd_mul_right 2 2) hpp))
    obtain ⟨k, hk⟩ := hp.odd_of_ne_two hp2
    have hm0 : 0 < m := hm.pos
    have hle : p * p ≤ X + 2 := (Nat.le_of_dvd hm0 hpp).trans hmX
    have hpsq : p ≤ Nat.sqrt (X + 2) := Nat.le_sqrt.2 hle
    refine ⟨k, Finset.mem_Icc.2 ⟨?_, by omega⟩, by rw [← hk, sq]; exact hpp⟩
    rcases k with _ | k
    · simp at hk; exact absurd hk hp.one_lt.ne'
    · omega
  rcases hs with h | h | h
  · exact absurd hcop h
  · obtain ⟨k, hk, hd⟩ := aux n ho (by omega) h; exact ⟨k, hk, Or.inl hd⟩
  · obtain ⟨k, hk, hd⟩ := aux (n + 2) ho2 (by omega) h; exact ⟨k, hk, Or.inr hd⟩

/-- The odd `n ≤ X` with `n(n + 2)` squarefree. -/
abbrev good (X : ℕ) : Finset ℕ := (Finset.range (X + 1)).filter (fun n => Odd n ∧ Squarefree (n * (n + 2)))

/-- **At least `X/4 − 3/4 − 2√(X + 2)` odd `n ≤ X` have `n(n + 2)` squarefree.** -/
theorem twin_squarefree_count (X : ℕ) :
    (X : ℝ) / 4 - 3 / 4 - 2 * Real.sqrt (X + 2) ≤ (good X).card := by
  classical
  set s := Nat.sqrt (X + 2)
  set bad := (Finset.range (X + 1)).filter (fun n => Odd n ∧ ¬ Squarefree (n * (n + 2)))
  set A : ℕ → Finset ℕ := fun k => (Finset.range (X + 1)).filter (fun n => Odd n ∧ (2 * k + 1) ^ 2 ∣ n)
  set B : ℕ → Finset ℕ := fun k => (Finset.range (X + 1)).filter (fun n => Odd n ∧ (2 * k + 1) ^ 2 ∣ n + 2)
  have hsplit : ((Finset.range (X + 1)).filter Odd).card = (good X).card + bad.card := by
    rw [← Finset.card_union_of_disjoint]
    · congr 1; ext n; simp only [Finset.mem_filter, Finset.mem_union, good, bad]; tauto
    · rw [Finset.disjoint_filter]; intro n _ h1 h2; exact h2.2 h1.2
  have hsub : bad ⊆ (Finset.Icc 1 s).biUnion (fun k => A k ∪ B k) := by
    intro n hn
    simp only [bad, Finset.mem_filter, Finset.mem_range] at hn
    obtain ⟨k, hk, hd⟩ := bad_mem X n (by omega) hn.2.1 hn.2.2
    rw [Finset.mem_biUnion]
    refine ⟨k, hk, ?_⟩
    rcases hd with hd | hd
    · exact Finset.mem_union_left _ (Finset.mem_filter.2 ⟨Finset.mem_range.2 hn.1, hn.2.1, hd⟩)
    · exact Finset.mem_union_right _ (Finset.mem_filter.2 ⟨Finset.mem_range.2 hn.1, hn.2.1, hd⟩)
  have hodd : ∀ k, Odd ((2 * k + 1) ^ 2) := fun k => (odd_two_mul_add_one k).pow
  have hterm : ∀ k ∈ Finset.Icc 1 s, ((A k ∪ B k).card : ℝ) ≤
      ((X : ℝ) + 1) * (1 / ((2 * k + 1 : ℝ) ^ 2)) + 2 := by
    intro k _
    have h1 := card_odd_dvd_le X _ (hodd k)
    have h2 := card_odd_dvd_add_two_le X _ (hodd k)
    have hu := Finset.card_union_le (A k) (B k)
    have hN : (A k ∪ B k).card ≤ (X / (2 * (2 * k + 1) ^ 2) + 1) + ((X + 2) / (2 * (2 * k + 1) ^ 2) + 1) :=
      hu.trans (Nat.add_le_add h1 h2)
    have e1 := Nat.cast_div_le (α := ℝ) (m := X) (n := 2 * (2 * k + 1) ^ 2)
    have e2 := Nat.cast_div_le (α := ℝ) (m := X + 2) (n := 2 * (2 * k + 1) ^ 2)
    have hN' : ((A k ∪ B k).card : ℝ) ≤ (((X / (2 * (2 * k + 1) ^ 2) + 1) + ((X + 2) / (2 * (2 * k + 1) ^ 2) + 1) : ℕ) : ℝ) := by
      exact_mod_cast hN
    push_cast at e1 e2 hN'
    have hd : (0 : ℝ) < (2 * (k : ℝ) + 1) ^ 2 := by positivity
    have heq : (X : ℝ) / (2 * (2 * (k : ℝ) + 1) ^ 2) + ((X : ℝ) + 2) / (2 * (2 * (k : ℝ) + 1) ^ 2) =
        ((X : ℝ) + 1) * (1 / ((2 * k + 1 : ℝ) ^ 2)) := by
      field_simp; ring
    linarith
  have hbad : (bad.card : ℝ) ≤ (X + 1 : ℝ) / 4 + 2 * s := by
    have h1 : (bad.card : ℝ) ≤ ∑ k ∈ Finset.Icc 1 s, ((A k ∪ B k).card : ℝ) := by
      exact_mod_cast (Finset.card_le_card hsub).trans Finset.card_biUnion_le
    have h2 := Finset.sum_le_sum hterm
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Nat.card_Icc, nsmul_eq_mul] at h2
    have h3 := sum_odd_inv_sq s
    have h4 : (0 : ℝ) ≤ 1 / (4 * (s + 1)) := by positivity
    have hX : (0 : ℝ) ≤ (X : ℝ) + 1 := by positivity
    have h5 : ((X : ℝ) + 1) * ∑ k ∈ Finset.Icc 1 s, 1 / ((2 * k + 1 : ℝ) ^ 2) ≤ ((X : ℝ) + 1) * (1 / 4) :=
      mul_le_mul_of_nonneg_left (by linarith) hX
    have h6 : ((s + 1 - 1 : ℕ) : ℝ) = s := by simp
    rw [h6] at h2
    linarith
  have hs : (s : ℝ) ≤ Real.sqrt (X + 2) := by
    have := Real.nat_sqrt_le_real_sqrt (a := X + 2); push_cast at this; exact this
  have hodd := card_odd_ge X
  have : (((Finset.range (X + 1)).filter Odd).card : ℝ) = (good X).card + bad.card := by exact_mod_cast hsplit
  linarith

/-- **Infinitely many odd `n` have `n(n + 2)` squarefree.** -/
theorem twin_squarefree_infinite : Set.Infinite {n : ℕ | Odd n ∧ Squarefree (n * (n + 2))} := by
  intro hfin
  obtain ⟨M, hM⟩ : ∃ M : ℕ, ∀ n ∈ {n : ℕ | Odd n ∧ Squarefree (n * (n + 2))}, n ≤ M := by
    obtain ⟨M, hM⟩ := hfin.bddAbove; exact ⟨M, hM⟩
  have hcard : ∀ X, (good X).card ≤ M + 1 := fun X =>
    (Finset.card_le_card (fun n hn => by
      simp only [good, Finset.mem_filter] at hn
      exact Finset.mem_range.2 (Nat.lt_succ_of_le (hM n ⟨hn.2.1, hn.2.2⟩)))).trans (Finset.card_range _).le
  obtain ⟨X, hXdef⟩ : ∃ X : ℕ, (X : ℝ) = 64 * ((M : ℝ) + 10) ^ 2 :=
    ⟨64 * (M + 10) ^ 2, by push_cast; ring⟩
  have h := twin_squarefree_count X
  have hc : ((good X).card : ℝ) ≤ M + 1 := by exact_mod_cast hcard X
  rw [hXdef] at h
  have hsq : Real.sqrt (64 * ((M : ℝ) + 10) ^ 2 + 2) ≤ 8 * ((M : ℝ) + 10) + 1 := by
    rw [Real.sqrt_le_left (by positivity)]; nlinarith
  have hM0 : (0 : ℝ) ≤ M := by positivity
  nlinarith

end RH.TwinSquarefree

#print axioms RH.TwinSquarefree.twin_squarefree_count
#print axioms RH.TwinSquarefree.twin_squarefree_infinite
