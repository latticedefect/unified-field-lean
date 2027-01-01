import Vendor.Whole.Jan01.ChowlaMany.Many

/-!
# Tuples of non-residues in `𝔽_q`, with Weil's error

Tom, 2027-01-01: "Build it" (the prime-tuple count over `𝔽_q[t]`).

For distinct `u₁, …, u_k ∈ 𝔽_q`, `q` odd, `n(u) = #{x : x + uᵢ is a non-square for every i}`.

* `charSum_linear_prod`: Weil's bound for a product of distinct linear factors, `|Σ_x χ(∏_{i ∈ t} (x + uᵢ))| ≤ 8|t|(⌊√q⌋ + 1)`
  when `16|t|² ≤ q`, from Stepanov (`P2MW.S_WeilStepanov_weil_stepanov.solution`) and `RH.ChowlaAll.not_square_of_separable`.
* `nonsq_exact`: `2ᵏ n(u) = Σ_x ∏ᵢ (1 − χ(x + uᵢ)) − Σᵢ ∏ⱼ (1 − χ(uⱼ − uᵢ))`, exactly; the second sum is the points
  `x = −uᵢ`, where a factor vanishes (its factor `j = i` is `1`).
* `sum_prod_expand`: `Σ_x ∏ᵢ (1 − χ(x + uᵢ)) = Σ_{t ⊆ [k]} (−1)^{|t|} Σ_x χ(∏_{i ∈ t} (x + uᵢ))`.
* `nonsqCount_bound`: `|2ᵏ n(u) − q| ≤ 2ᵏ (8k(⌊√q⌋ + 1) + k)` for `16k² ≤ q`.
-/

set_option autoImplicit false

noncomputable section

namespace RH.PrimeTuples

open Polynomial Finset RH.ChowlaAll

variable {F : Type} [Field F] [Fintype F] [DecidableEq F]

/-- **Weil for a product of distinct linear factors.** -/
theorem charSum_linear_prod (hq : Odd (Fintype.card F)) {ι : Type*} {s : Finset ι} (hs : s.Nonempty)
    {u : ι → F} (hu : ∀ i ∈ s, ∀ j ∈ s, u i = u j → i = j) (hbig : 16 * s.card ^ 2 ≤ Fintype.card F) :
    |∑ x : F, quadraticChar F (∏ i ∈ s, (x + u i))| ≤ 8 * s.card * (Nat.sqrt (Fintype.card F) + 1) := by
  classical
  have hF : ringChar F ≠ 2 := by
    intro h2; have := FiniteField.even_card_of_char_two h2
    rcases hq with ⟨m, hm⟩; omega
  set P : F[X] := ∏ i ∈ s, (X - C (-u i)) with hP
  have hsep : P.Separable := by
    rw [hP]
    exact separable_prod_X_sub_C_iff'.2 fun i hi j hj h => hu i hi j hj (neg_injective h)
  have hmon : P.Monic := by
    rw [hP]; exact monic_prod_of_monic _ _ fun i _ => monic_X_sub_C _
  have hdeg : P.natDegree = s.card := by
    rw [hP, natDegree_prod_of_monic _ _ fun i _ => monic_X_sub_C _]
    simp
  have hPeval : ∀ x : F, P.eval x = ∏ i ∈ s, (x + u i) := by
    intro x; rw [hP, eval_prod]; simp
  have hPne : P ≠ 0 := hmon.ne_zero
  have hcard1 : 1 ≤ s.card := hs.card_pos
  have hqbig : s.card < Fintype.card F := by nlinarith
  obtain ⟨c, hc⟩ : ∃ c : F, P.eval c ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hPne (eq_zero_of_natDegree_lt_card_of_eval_eq_zero P Function.injective_id hall (by omega))
  set Q := P.comp (X + C c) with hQ
  have hXc : (X + C c : F[X]).natDegree = 1 := natDegree_X_add_C c
  have hQdeg : Q.natDegree = P.natDegree := by rw [hQ, natDegree_comp, hXc, mul_one]
  have hQ0 : Q.coeff 0 ≠ 0 := by
    rw [coeff_zero_eq_eval_zero, hQ, eval_comp]; simpa using hc
  have hQeval : ∀ t : F, Q.eval t = P.eval (t + c) := by
    intro t; rw [hQ, eval_comp]; simp
  let ι := algebraMap F (AlgebraicClosure F)
  have hns : ¬ ∃ g : (AlgebraicClosure F)[X], Q.map ι = g ^ 2 := by
    rintro ⟨g, hg⟩
    apply not_square_of_separable (hsep.map (f := ι)) (by rw [natDegree_map]; omega)
      isCoprime_one_right one_ne_zero
    refine ⟨g.comp (X - C (ι c)), ?_⟩
    have h1 : Q.map ι = (P.map ι).comp (X + C (ι c)) := by
      rw [hQ, Polynomial.map_comp]; simp
    have h2 : P.map ι = (Q.map ι).comp (X - C (ι c)) := by
      rw [h1, comp_assoc]; simp
    rw [mul_one, h2, hg, pow_comp]
  have hstep := P2MW.S_WeilStepanov_weil_stepanov.solution Q hq (by omega) hQ0 hns (by
    rw [hQdeg, hdeg]; exact hbig)
  have hcount := P2MW.S_WeilStepanov_weil_stepanov.Salt.Weil.pointCount_sub_card Q hF
  unfold P2MW.S_WeilStepanov_weil_stepanov.Salt.Weil.pointCount at hcount
  rw [hcount, add_sub_cancel_left] at hstep
  have hsum : ∑ x : F, quadraticChar F (∏ i ∈ s, (x + u i)) = ∑ x : F, quadraticChar F (Q.eval x) := by
    simp_rw [hQeval, ← hPeval]
    exact (Equiv.sum_comp (Equiv.addRight c) (fun x => quadraticChar F (P.eval x))).symm
  rw [hsum]
  refine hstep.trans ?_
  rw [hQdeg, hdeg]

/-- `n(u) = #{x : χ(x + uᵢ) = −1 for every i}`: the `x` with every `x + uᵢ` a non-square. -/
def nonsqCount {k : ℕ} (u : Fin k → F) : ℕ :=
  (univ.filter fun x : F => ∀ i, quadraticChar F (x + u i) = -1).card

theorem abs_one_sub_char_le (a : F) : |1 - quadraticChar F a| ≤ 2 := by
  rcases quadraticChar_isQuadratic F a with h | h | h <;> simp [h] <;> norm_num

/-- Off the points `x = −uᵢ`, `∏ᵢ (1 − χ(x + uᵢ))` is `2ᵏ` when every factor is a non-square and `0` otherwise. -/
theorem prod_eq_boole {k : ℕ} {u : Fin k → F} {x : F} (hx : ∀ i, x + u i ≠ 0) :
    ∏ i, (1 - quadraticChar F (x + u i)) =
      2 ^ k * (if ∀ i, quadraticChar F (x + u i) = -1 then (1 : ℤ) else 0) := by
  by_cases hall : ∀ i, quadraticChar F (x + u i) = -1
  · have h2 : ∀ i ∈ (univ : Finset (Fin k)), (1 - quadraticChar F (x + u i)) = 2 := fun i _ => by
      rw [hall i]; norm_num
    rw [if_pos hall, mul_one, Finset.prod_congr rfl h2, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  · push Not at hall
    obtain ⟨i, hi⟩ := hall
    have h1 : quadraticChar F (x + u i) = 1 := (quadraticChar_dichotomy (hx i)).resolve_right hi
    have hA : ∏ j, (1 - quadraticChar F (x + u j)) = 0 :=
      Finset.prod_eq_zero (mem_univ i) (by rw [h1]; ring)
    rw [hA, if_neg (by push Not; exact ⟨i, hi⟩), mul_zero]

/-- At `x = −uᵢ` the product is `∏ⱼ (1 − χ(uⱼ − uᵢ))`; its factor `j = i` is `1 − χ(0) = 1`. -/
theorem prod_at_root {k : ℕ} (u : Fin k → F) (i : Fin k) :
    ∏ j, (1 - quadraticChar F (-u i + u j)) = ∏ j, (1 - quadraticChar F (u j - u i)) :=
  Finset.prod_congr rfl fun j _ => by rw [neg_add_eq_sub]

/-- **The count, exactly.** `2ᵏ n(u) = Σ_x ∏ᵢ (1 − χ(x + uᵢ)) − Σᵢ ∏ⱼ (1 − χ(uⱼ − uᵢ))`. -/
theorem nonsq_exact {k : ℕ} {u : Fin k → F} (hu : Function.Injective u) :
    2 ^ k * (nonsqCount u : ℤ) = ∑ x : F, ∏ i, (1 - quadraticChar F (x + u i)) -
      ∑ i, ∏ j, (1 - quadraticChar F (u j - u i)) := by
  set Z := (univ : Finset (Fin k)).image (fun i => -u i) with hZ
  have hB : 2 ^ k * (nonsqCount u : ℤ) =
      ∑ x : F, 2 ^ k * (if ∀ i, quadraticChar F (x + u i) = -1 then (1 : ℤ) else 0) := by
    rw [← Finset.mul_sum, nonsqCount, Finset.natCast_card_filter]
  have hf : ∀ x ∈ (univ : Finset F), x ∉ Z →
      (∏ i, (1 - quadraticChar F (x + u i)) -
        2 ^ k * (if ∀ i, quadraticChar F (x + u i) = -1 then (1 : ℤ) else 0)) = 0 := by
    intro x _ hx
    have hx' : ∀ i, x + u i ≠ 0 := by
      intro i h; apply hx; rw [hZ, mem_image]; exact ⟨i, mem_univ _, by linear_combination -h⟩
    rw [prod_eq_boole hx', sub_self]
  have hdiff : ∑ x : F, (∏ i, (1 - quadraticChar F (x + u i)) -
      2 ^ k * (if ∀ i, quadraticChar F (x + u i) = -1 then (1 : ℤ) else 0)) =
      ∑ i, ∏ j, (1 - quadraticChar F (u j - u i)) := by
    rw [← Finset.sum_subset (subset_univ Z) hf, hZ,
      Finset.sum_image (by intro i _ j _ h; exact hu (neg_injective h))]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [if_neg (by push Not; exact ⟨i, by rw [neg_add_cancel, quadraticChar_zero]; norm_num⟩), mul_zero,
      sub_zero, prod_at_root]
  rw [hB, ← hdiff, Finset.sum_sub_distrib]
  ring

/-- **Expanding the product over subsets.** -/
theorem sum_prod_expand {k : ℕ} (u : Fin k → F) :
    ∑ x : F, ∏ i, (1 - quadraticChar F (x + u i)) =
      ∑ t ∈ (univ : Finset (Fin k)).powerset,
        (-1) ^ t.card * ∑ x : F, quadraticChar F (∏ i ∈ t, (x + u i)) := by
  have hx : ∀ x : F, ∏ i, (1 - quadraticChar F (x + u i)) =
      ∑ t ∈ (univ : Finset (Fin k)).powerset, (-1) ^ t.card * quadraticChar F (∏ i ∈ t, (x + u i)) := by
    intro x
    have e : ∀ i ∈ (univ : Finset (Fin k)),
        (1 - quadraticChar F (x + u i)) = -quadraticChar F (x + u i) + 1 := fun i _ => by ring
    rw [Finset.prod_congr rfl e, Finset.prod_add]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [Finset.prod_const_one, mul_one, map_prod, ← Finset.prod_const (-1 : ℤ), ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun i _ => by ring
  rw [Finset.sum_congr rfl fun x _ => hx x, Finset.sum_comm]
  exact Finset.sum_congr rfl fun t _ => by rw [Finset.mul_sum]

/-- **Tuples of non-residues, with Weil's error**: `|2ᵏ n(u) − q| ≤ 2ᵏ (8k(⌊√q⌋ + 1) + k)` for distinct `uᵢ`, `16k² ≤ q`. -/
theorem nonsqCount_bound (hq : Odd (Fintype.card F)) {k : ℕ} {u : Fin k → F} (hu : Function.Injective u)
    (hbig : 16 * k ^ 2 ≤ Fintype.card F) :
    |2 ^ k * (nonsqCount u : ℤ) - Fintype.card F| ≤
      2 ^ k * (8 * k * (Nat.sqrt (Fintype.card F) + 1) + k) := by
  have h0 : (-1 : ℤ) ^ (∅ : Finset (Fin k)).card *
      ∑ x : F, quadraticChar F (∏ i ∈ (∅ : Finset (Fin k)), (x + u i)) = Fintype.card F := by
    simp
  have hA : ∑ x : F, ∏ i, (1 - quadraticChar F (x + u i)) = Fintype.card F +
      ∑ t ∈ (univ : Finset (Fin k)).powerset.erase ∅,
        (-1) ^ t.card * ∑ x : F, quadraticChar F (∏ i ∈ t, (x + u i)) := by
    rw [sum_prod_expand, ← Finset.add_sum_erase _ _ (Finset.empty_mem_powerset _), h0]
  have h1 : |∑ t ∈ (univ : Finset (Fin k)).powerset.erase ∅,
      (-1) ^ t.card * ∑ x : F, quadraticChar F (∏ i ∈ t, (x + u i))| ≤
      2 ^ k * (8 * k * (Nat.sqrt (Fintype.card F) + 1)) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have hcard : ((univ : Finset (Fin k)).powerset.erase ∅).card ≤ 2 ^ k :=
      (Finset.card_erase_le).trans (by rw [Finset.card_powerset, Finset.card_univ, Fintype.card_fin])
    calc ∑ t ∈ (univ : Finset (Fin k)).powerset.erase ∅,
          |(-1) ^ t.card * ∑ x : F, quadraticChar F (∏ i ∈ t, (x + u i))|
        ≤ ∑ _t ∈ (univ : Finset (Fin k)).powerset.erase ∅,
            (8 * k * (Nat.sqrt (Fintype.card F) + 1) : ℤ) := Finset.sum_le_sum fun t ht => by
          rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
          have hne : t.Nonempty := Finset.nonempty_iff_ne_empty.2 (Finset.ne_of_mem_erase ht)
          have htk : t.card ≤ k := by simpa using Finset.card_le_univ t
          have hb := charSum_linear_prod hq hne (fun i _ j _ h => hu h)
            (le_trans (Nat.mul_le_mul_left 16 (Nat.pow_le_pow_left htk 2)) hbig)
          refine hb.trans ?_
          have htk' : (t.card : ℤ) ≤ k := by exact_mod_cast htk
          gcongr
      _ = ((univ : Finset (Fin k)).powerset.erase ∅).card *
            (8 * k * (Nat.sqrt (Fintype.card F) + 1) : ℤ) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ 2 ^ k * (8 * k * (Nat.sqrt (Fintype.card F) + 1) : ℤ) := by
          gcongr
          exact_mod_cast hcard
  have h2 : |∑ i, ∏ j, (1 - quadraticChar F (u j - u i))| ≤ 2 ^ k * k := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ i, |∏ j, (1 - quadraticChar F (u j - u i))| ≤ ∑ _i : Fin k, (2 : ℤ) ^ k :=
          Finset.sum_le_sum fun i _ => by
            rw [Finset.abs_prod]
            calc ∏ j, |1 - quadraticChar F (u j - u i)| ≤ ∏ _j : Fin k, (2 : ℤ) :=
                  Finset.prod_le_prod (fun j _ => abs_nonneg _) (fun j _ => abs_one_sub_char_le _)
              _ = 2 ^ k := by rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      _ = 2 ^ k * k := by simp [mul_comm]
  rw [nonsq_exact hu, hA]
  rw [abs_le] at h1 h2 ⊢
  constructor <;> nlinarith [h1.1, h1.2, h2.1, h2.2]

end RH.PrimeTuples

#print axioms RH.PrimeTuples.charSum_linear_prod
#print axioms RH.PrimeTuples.nonsq_exact
#print axioms RH.PrimeTuples.sum_prod_expand
#print axioms RH.PrimeTuples.nonsqCount_bound
