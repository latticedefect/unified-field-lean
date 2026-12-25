import Vendor.Whole.Dec25.NoEscape.Large

/-!
# Soundararajan's sums for a recursion that holds only at the large primes

The level version of the chain of `HeckeSums.lean`, `Count.lean` and `Large.lean` (this folder). Those lemmas take Hecke's
recursion at every prime (`RH.BilliardBound.HeckeRec`, `Vendor/Whole/Dec22/HartnollAdelic/WaveEuler.lean`), but each one uses
it only at the primes it is about: `sq_eq`, `prime_mul`, `sq_mul`, `G_prime_le`, `G_sq_le`, `sq_A_le` at their prime `p`;
`G_prod_le`, `G_prod_sq_le` at the primes of `T`; `few_sq_divisors`, `few_divisors`, `many_sq_le`, `many_le` at the primes of
`P`. So the whole chain holds for

  `HeckeAbove N b`: `b 1 = 1` and `b(p) b(n) = b(pn) + [p ∣ n] b(n/p)` at every prime `p > N`,

with no condition at all on `b` at the primes `p ≤ N` (a level, a character `ε(p) ∈ {0, 1}`, or anything else), as long as the
primes the lemma is about are `> N`. The proofs below are those of the three files with the extra hypothesis `N < p` (resp.
`∀ p ∈ P, N < p`) threaded through; they are copies, because the originals take `HeckeRec b` and cannot be applied to a
sequence without the recursion at the small primes.

Used by name (`HeckeSums.lean`, `Count.lean`, `Large.lean`): `box`, `mem_box`, `A`, `G`, `A_nonneg`, `A_mono`, `G_nonneg`,
`G_mono`, `G_one`, `norm_ite_sq`, `sum_div_le`, `sum_mul_le`, `G_mul_le`, `norm_sub_sq_le`, `norm_sub_sub_sq_le`,
`norm_add_add_sq_le`, `coprime_prod`, `double_count`, `mem_box_mul`, `omegaSq`, `omegaP`, `norm_sq_sub_ge`, `sum_many_le`.
None of them mentions the recursion.

New: `HeckeAbove`, `HeckeRec.heckeAbove`, `coprime_prime_lv`, and the `_lv` versions of `sq_eq`, `prime_mul`, `sq_mul`,
`G_prime_le`, `G_sq_le`, `G_prod_le`, `G_prod_sq_le`, `sq_A_le`, `few_sq_divisors`, `few_divisors`, `many_sq_le`, `many_le`.
-/

set_option autoImplicit false

noncomputable section

namespace RH.GravityLaw.NoEscapeProof

open Finset RH.BilliardBound

/-- **Hecke's recursion above `N`**: `b 1 = 1` and `b(p) b(n) = b(pn) + [p ∣ n] b(n/p)` at every prime `p > N`, every
`n ≥ 1`. Nothing is asked at the primes `p ≤ N`. -/
structure HeckeAbove (N : ℝ) (b : ℕ → ℂ) : Prop where
  one : b 1 = 1
  hecke : ∀ p : ℕ, p.Prime → N < p → ∀ n : ℕ, 0 < n → b p * b n = b (p * n) + if p ∣ n then b (n / p) else 0

/-- Hecke's recursion at every prime is Hecke's recursion above any `N`. -/
theorem HeckeRec.heckeAbove {b : ℕ → ℂ} (hb : HeckeRec b) (N : ℝ) : HeckeAbove N b :=
  ⟨hb.one, fun p hp _ n hn => hb.hecke p hp n hn⟩

variable {N : ℝ} {b : ℕ → ℂ}

theorem one_le_A_lv (hb : HeckeAbove N b) {X : ℝ} (hX : 1 ≤ X) : 1 ≤ A b X := by
  have h1 : (1 : ℕ) ∈ box X := mem_box.2 ⟨le_rfl, by simpa using hX⟩
  have := single_le_sum (f := fun n => ‖b n‖ ^ 2) (fun _ _ => by positivity) h1
  simp only [hb.one, norm_one, one_pow] at this
  exact this

theorem coprime_prime_lv (hb : HeckeAbove N b) {p n : ℕ} (hp : p.Prime) (hpN : N < p) (hn : 0 < n) (hpn : ¬p ∣ n) :
    b (p * n) = b p * b n := by
  have h := hb.hecke p hp hpN n hn
  rw [if_neg hpn, add_zero] at h
  exact h.symm

theorem sq_eq_lv (hb : HeckeAbove N b) {p : ℕ} (hp : p.Prime) (hpN : N < p) : b (p ^ 2) = b p * b p - 1 := by
  have := hb.hecke p hp hpN p hp.pos
  rw [if_pos dvd_rfl, Nat.div_self hp.pos, hb.one, ← pow_two p] at this
  linear_combination -this

theorem prime_mul_lv (hb : HeckeAbove N b) {p : ℕ} (hp : p.Prime) (hpN : N < p) {m : ℕ} (hm : 0 < m) :
    b (p * m) = b p * b m - (if p ∣ m then b (m / p) else 0) := by
  have := hb.hecke p hp hpN m hm
  linear_combination -this

/-- **Hecke's recursion at `p²`**: `b(p²m) = b(p²) b(m) − [p ∣ m] b(m) − [p² ∣ m] b(m/p²)`. -/
theorem sq_mul_lv (hb : HeckeAbove N b) {p : ℕ} (hp : p.Prime) (hpN : N < p) {m : ℕ} (hm : 0 < m) :
    b (p ^ 2 * m) = b (p ^ 2) * b m - (if p ∣ m then b m else 0) - (if p ^ 2 ∣ m then b (m / p ^ 2) else 0) := by
  have e1 := hb.hecke p hp hpN (p * m) (Nat.mul_pos hp.pos hm)
  rw [if_pos (dvd_mul_right p m), Nat.mul_div_cancel_left m hp.pos] at e1
  have e2 := hb.hecke p hp hpN m hm
  have hpm : p ^ 2 * m = p * (p * m) := by ring
  rw [hpm, sq_eq_lv hb hp hpN]
  by_cases hd : p ∣ m
  · obtain ⟨k, rfl⟩ := hd
    have hk : 0 < k := Nat.pos_of_mul_pos_left (by omega : 0 < p * k)
    rw [if_pos (dvd_mul_right p k), Nat.mul_div_cancel_left k hp.pos] at e2
    have e3 := hb.hecke p hp hpN k hk
    have hdd : (p ^ 2 ∣ p * k) ↔ p ∣ k := by
      rw [pow_two]
      exact Nat.mul_dvd_mul_iff_left hp.pos
    rw [if_pos (dvd_mul_right p k)]
    by_cases hk2 : p ∣ k
    · rw [if_pos (hdd.2 hk2)]
      rw [if_pos hk2] at e3
      have : p * k / p ^ 2 = k / p := by
        rw [pow_two, ← Nat.div_div_eq_div_mul, Nat.mul_div_cancel_left k hp.pos]
      rw [this]
      linear_combination -e1 - b p * e2 - e3
    · rw [if_neg (fun h => hk2 (hdd.1 h))]
      rw [if_neg hk2] at e3
      linear_combination -e1 - b p * e2 - e3
  · rw [if_neg hd] at e2
    rw [if_neg hd, if_neg (fun h => hd ((dvd_pow_self p two_ne_zero).trans h))]
    linear_combination -e1 - b p * e2

/-- **Proposition 3.2 (A), one prime**: `G X (p e) ≤ 2 (1 + |b p|²) G (X/p) e` for a prime `p ∤ e`. -/
theorem G_prime_le_lv (hb : HeckeAbove N b) {X : ℝ} (hX : 0 ≤ X) {p e : ℕ} (hp : p.Prime) (hpN : N < p) (hpe : Nat.Coprime p e) :
    G b X (p * e) ≤ 2 * (1 + ‖b p‖ ^ 2) * G b (X / p) e := by
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.pos
  refine (G_mul_le hp.pos hpe).trans ?_
  have hpt : ∀ m ∈ (box (X / p)).filter (e ∣ ·), ‖b (p * m)‖ ^ 2 ≤
      2 * ‖b p‖ ^ 2 * ‖b m‖ ^ 2 + 2 * (if p ∣ m then ‖b (m / p)‖ ^ 2 else 0) := by
    intro m hm
    have hm1 : 0 < m := (mem_box.1 (mem_filter.1 hm).1).1
    rw [prime_mul_lv hb hp hpN hm1, ← norm_ite_sq]
    refine (norm_sub_sq_le _ _).trans (le_of_eq ?_)
    rw [norm_mul]; ring
  refine (sum_le_sum hpt).trans ?_
  rw [sum_add_distrib, ← mul_sum, ← mul_sum]
  have h1 := sum_div_le (b := b) (Y := X / p) hp.pos hpe
  have h2 : G b (X / p / p) e ≤ G b (X / p) e :=
    G_mono (div_le_self (div_nonneg hX hp0.le) (by exact_mod_cast hp.one_lt.le)) e
  have h3 : 0 ≤ G b (X / p) e := G_nonneg _ _
  change 2 * ‖b p‖ ^ 2 * G b (X / p) e + 2 * _ ≤ _
  nlinarith

/-- **Proposition 3.2 (B), one prime**: `G X (p² e) ≤ 3 (2 + |b(p²)|²) G (X/p²) e` for a prime `p ∤ e`. -/
theorem G_sq_le_lv (hb : HeckeAbove N b) {X : ℝ} (hX : 0 ≤ X) {p e : ℕ} (hp : p.Prime) (hpN : N < p) (hpe : Nat.Coprime p e) :
    G b X (p ^ 2 * e) ≤ 3 * (2 + ‖b (p ^ 2)‖ ^ 2) * G b (X / (p ^ 2 : ℕ)) e := by
  have hq : 0 < p ^ 2 := pow_pos hp.pos 2
  have hq0 : (0 : ℝ) < (p ^ 2 : ℕ) := by exact_mod_cast hq
  have hq1 : (1 : ℝ) ≤ (p ^ 2 : ℕ) := by exact_mod_cast hq
  have hqe : Nat.Coprime (p ^ 2) e := Nat.Coprime.pow_left 2 hpe
  refine (G_mul_le hq hqe).trans ?_
  have hpt : ∀ m ∈ (box (X / (p ^ 2 : ℕ))).filter (e ∣ ·), ‖b (p ^ 2 * m)‖ ^ 2 ≤
      3 * (‖b (p ^ 2)‖ ^ 2 * ‖b m‖ ^ 2 + (if p ∣ m then ‖b m‖ ^ 2 else 0) +
        (if p ^ 2 ∣ m then ‖b (m / p ^ 2)‖ ^ 2 else 0)) := by
    intro m hm
    have hm1 : 0 < m := (mem_box.1 (mem_filter.1 hm).1).1
    rw [sq_mul_lv hb hp hpN hm1, ← norm_ite_sq, ← norm_ite_sq]
    refine (norm_sub_sub_sq_le _ _ _).trans (le_of_eq ?_)
    rw [norm_mul, mul_pow]
  refine (sum_le_sum hpt).trans ?_
  rw [← mul_sum, sum_add_distrib, sum_add_distrib, ← mul_sum]
  have h1 := sum_div_le (b := b) (Y := X / (p ^ 2 : ℕ)) hq hqe
  have h2 : G b (X / (p ^ 2 : ℕ) / (p ^ 2 : ℕ)) e ≤ G b (X / (p ^ 2 : ℕ)) e :=
    G_mono (div_le_self (div_nonneg hX hq0.le) hq1) e
  have h4 : ∑ m ∈ (box (X / (p ^ 2 : ℕ))).filter (e ∣ ·), (if p ∣ m then ‖b m‖ ^ 2 else 0) ≤ G b (X / (p ^ 2 : ℕ)) e :=
    sum_le_sum fun m _ => by split_ifs <;> first | exact le_rfl | positivity
  have h3 : 0 ≤ G b (X / (p ^ 2 : ℕ)) e := G_nonneg _ _
  change 3 * (‖b (p ^ 2)‖ ^ 2 * G b (X / (p ^ 2 : ℕ)) e + _ + _) ≤ _
  nlinarith

/-- **Proposition 3.2 (A)**: for a finite set `T` of primes, `G X (∏_T p) ≤ ∏_T 2 (1 + |b p|²) · A (X / ∏_T p)`. -/
theorem G_prod_le_lv (hb : HeckeAbove N b) (T : Finset ℕ) (hT : ∀ q ∈ T, q.Prime) (hTN : ∀ q ∈ T, N < q) {X : ℝ} (hX : 0 ≤ X) :
    G b X (∏ q ∈ T, q) ≤ (∏ q ∈ T, 2 * (1 + ‖b q‖ ^ 2)) * A b (X / (∏ q ∈ T, q : ℕ)) := by
  induction T using Finset.induction_on generalizing X with
  | empty => simp [G_one]
  | insert p T hpT ih =>
    have hT' : ∀ q ∈ T, q.Prime := fun q hq => hT q (mem_insert_of_mem hq)
    have hTN' : ∀ q ∈ T, N < q := fun q hq => hTN q (mem_insert_of_mem hq)
    have hp := hT p (mem_insert_self p T)
    have hpN := hTN p (mem_insert_self p T)
    have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.pos
    rw [prod_insert hpT, prod_insert hpT]
    have hc : Nat.Coprime p (∏ q ∈ T, q) := by
      simpa using coprime_prod hT' hp hpT 1
    refine (G_prime_le_lv hb hX hp hpN hc).trans ?_
    have := ih hT' hTN' (X := X / p) (div_nonneg hX hp0.le)
    rw [div_div] at this
    push_cast at this ⊢
    have h0 : 0 ≤ 2 * (1 + ‖b p‖ ^ 2) := by positivity
    calc 2 * (1 + ‖b p‖ ^ 2) * G b (X / p) (∏ q ∈ T, q)
        ≤ 2 * (1 + ‖b p‖ ^ 2) * ((∏ q ∈ T, 2 * (1 + ‖b q‖ ^ 2)) * A b (X / (p * ∏ q ∈ T, (q : ℝ)))) :=
          mul_le_mul_of_nonneg_left this h0
      _ = _ := by ring

/-- **Proposition 3.2 (B)**: for a finite set `T` of primes, `G X (∏_T p²) ≤ ∏_T 3 (2 + |b(p²)|²) · A (X / ∏_T p²)`. -/
theorem G_prod_sq_le_lv (hb : HeckeAbove N b) (T : Finset ℕ) (hT : ∀ q ∈ T, q.Prime) (hTN : ∀ q ∈ T, N < q) {X : ℝ} (hX : 0 ≤ X) :
    G b X (∏ q ∈ T, q ^ 2) ≤ (∏ q ∈ T, 3 * (2 + ‖b (q ^ 2)‖ ^ 2)) * A b (X / (∏ q ∈ T, q ^ 2 : ℕ)) := by
  induction T using Finset.induction_on generalizing X with
  | empty => simp [G_one]
  | insert p T hpT ih =>
    have hT' : ∀ q ∈ T, q.Prime := fun q hq => hT q (mem_insert_of_mem hq)
    have hTN' : ∀ q ∈ T, N < q := fun q hq => hTN q (mem_insert_of_mem hq)
    have hp := hT p (mem_insert_self p T)
    have hpN := hTN p (mem_insert_self p T)
    have hq0 : (0 : ℝ) < (p ^ 2 : ℕ) := by exact_mod_cast pow_pos hp.pos 2
    rw [prod_insert hpT, prod_insert hpT]
    refine (G_sq_le_lv hb hX hp hpN (coprime_prod hT' hp hpT 2)).trans ?_
    have := ih hT' hTN' (X := X / (p ^ 2 : ℕ)) (div_nonneg hX hq0.le)
    rw [div_div] at this
    push_cast at this ⊢
    have h0 : 0 ≤ 3 * (2 + ‖b (p ^ 2)‖ ^ 2) := by positivity
    calc 3 * (2 + ‖b (p ^ 2)‖ ^ 2) * G b (X / (p : ℝ) ^ 2) (∏ q ∈ T, q ^ 2)
        ≤ 3 * (2 + ‖b (p ^ 2)‖ ^ 2) *
            ((∏ q ∈ T, 3 * (2 + ‖b (q ^ 2)‖ ^ 2)) * A b (X / ((p : ℝ) ^ 2 * ∏ q ∈ T, (q : ℝ) ^ 2))) :=
          mul_le_mul_of_nonneg_left this h0
      _ = _ := by ring

/-! ## 5. Lemma 3.1 -/

/-- **Soundararajan's Lemma 3.1**: `|b(p²)|² A(X/p²) ≤ 9 A(X)`. -/
theorem sq_A_le_lv (hb : HeckeAbove N b) {X : ℝ} (hX : 0 ≤ X) {p : ℕ} (hp : p.Prime) (hpN : N < p) :
    ‖b (p ^ 2)‖ ^ 2 * A b (X / (p ^ 2 : ℕ)) ≤ 9 * A b X := by
  have hq : 0 < p ^ 2 := pow_pos hp.pos 2
  have hq0 : (0 : ℝ) < (p ^ 2 : ℕ) := by exact_mod_cast hq
  have hq1 : (1 : ℝ) ≤ (p ^ 2 : ℕ) := by exact_mod_cast hq
  have hpt : ∀ m ∈ box (X / (p ^ 2 : ℕ)), ‖b (p ^ 2)‖ ^ 2 * ‖b m‖ ^ 2 ≤
      3 * (‖b (p ^ 2 * m)‖ ^ 2 + (if p ∣ m then ‖b m‖ ^ 2 else 0) +
        (if p ^ 2 ∣ m then ‖b (m / p ^ 2)‖ ^ 2 else 0)) := by
    intro m hm
    have hm1 : 0 < m := (mem_box.1 hm).1
    have e : b (p ^ 2) * b m = b (p ^ 2 * m) + (if p ∣ m then b m else 0) + (if p ^ 2 ∣ m then b (m / p ^ 2) else 0) := by
      rw [sq_mul_lv hb hp hpN hm1]; ring
    rw [← norm_ite_sq, ← norm_ite_sq, ← mul_pow, ← norm_mul, e]
    exact norm_add_add_sq_le _ _ _
  have hsum := sum_le_sum hpt
  rw [← mul_sum, ← mul_sum, sum_add_distrib, sum_add_distrib] at hsum
  -- the three sums
  have s1 : ∑ m ∈ box (X / (p ^ 2 : ℕ)), ‖b (p ^ 2 * m)‖ ^ 2 ≤ A b X := by
    have := sum_mul_le (Y := X) (k := p ^ 2) (e := 1) hq (fun n => ‖b n‖ ^ 2) fun _ => by positivity
    rw [filter_true_of_mem (fun n _ => one_dvd n), filter_true_of_mem (fun n _ => one_dvd n)] at this
    exact this
  have s2 : ∑ m ∈ box (X / (p ^ 2 : ℕ)), (if p ∣ m then ‖b m‖ ^ 2 else 0) ≤ A b X := by
    refine (sum_le_sum (g := fun m => ‖b m‖ ^ 2) fun m _ => ?_).trans (A_mono (div_le_self hX hq1))
    split_ifs <;> first | exact le_rfl | positivity
  have s3 : ∑ m ∈ box (X / (p ^ 2 : ℕ)), (if p ^ 2 ∣ m then ‖b (m / p ^ 2)‖ ^ 2 else 0) ≤ A b X := by
    have := sum_div_le (b := b) (Y := X / (p ^ 2 : ℕ)) (e := 1) hq (Nat.coprime_one_right _)
    rw [filter_true_of_mem (fun n _ => one_dvd n), G_one] at this
    exact this.trans (A_mono (div_le_self (div_nonneg hX hq0.le) hq1) |>.trans (A_mono (div_le_self hX hq1)))
  change ‖b (p ^ 2)‖ ^ 2 * ∑ m ∈ box (X / (p ^ 2 : ℕ)), ‖b m‖ ^ 2 ≤ _
  linarith

/-- **Proposition 3.3 (i).** For a set `P` of primes with `|b p| ≤ ½` and `p² ≤ y`:
`(9/16) (|P| − k) ∑_{n ≤ x/y, #{p ∈ P : p² ∣ n} ≤ k} |b n|² ≤ (k + 1) ∑_{n ≤ x} |b n|²`. -/
theorem few_sq_divisors_lv (hb : HeckeAbove N b) (P : Finset ℕ) {x y : ℝ} (hy : 0 < y)
    (hP : ∀ p ∈ P, p.Prime ∧ ‖b p‖ ≤ 1 / 2 ∧ ((p ^ 2 : ℕ) : ℝ) ≤ y)
    (hPN : ∀ p ∈ P, N < p) (k : ℕ) :
    9 / 16 * ((P.card : ℝ) - k) * ∑ n ∈ (box (x / y)).filter (fun n => omegaSq P n ≤ k), ‖b n‖ ^ 2 ≤
      (k + 1 : ℕ) * A b x := by
  set N := (box (x / y)).filter (fun n => omegaSq P n ≤ k) with hN
  have hdc := double_count (b := b) N P (fun n p => ¬ p ^ 2 ∣ n) (fun p => p ^ 2) x (9 / 16) (k + 1)
    (fun n hn p hp _ => mem_box_mul hy (mem_filter.1 hn).1 (Nat.one_le_iff_ne_zero.2 (pow_ne_zero 2 (hP p hp).1.ne_zero))
      (hP p hp).2.2)
    (fun n hn p hp hnp => by
      obtain ⟨hpr, hbp, -⟩ := hP p hp
      have hn0 : 0 < n := (mem_box.1 (mem_filter.1 hn).1).1
      rw [sq_mul_lv hb hpr (hPN p hp) hn0, if_neg hnp, sub_zero, sq_eq_lv hb hpr (hPN p hp)]
      have e : (b p * b p - 1) * b n - (if p ∣ n then b n else 0) = (b p * b p - (if p ∣ n then 2 else 1)) * b n := by
        split_ifs <;> ring
      rw [e, norm_mul, mul_pow]
      have h34 : 3 / 4 ≤ ‖b p * b p - (if p ∣ n then 2 else 1)‖ :=
        norm_sq_sub_ge hbp (by split_ifs <;> simp)
      have : (9 / 16 : ℝ) ≤ ‖b p * b p - (if p ∣ n then 2 else 1)‖ ^ 2 := by nlinarith
      exact mul_le_mul_of_nonneg_right this (by positivity))
    (fun m s hs hgood => by
      rcases s.eq_empty_or_nonempty with rfl | ⟨⟨n₀, p₀⟩, h₀⟩
      · simp
      have hsub : ∀ x ∈ s, x.2 ∈ P.filter (fun p => p ^ 2 ∣ m) := fun x hx => by
        refine mem_filter.2 ⟨(mem_product.1 (hs hx)).2, ?_⟩
        rw [← (hgood x hx).2]
        exact dvd_mul_right _ _
      have hinj : Set.InjOn (fun x : ℕ × ℕ => x.2) s := by
        intro x hx x' hx' h
        have e1 := (hgood x hx).2
        have e2 := (hgood x' hx').2
        simp only at h
        rw [h] at e1
        have hp0 : 0 < x'.2 ^ 2 := pow_pos (hP _ (mem_product.1 (hs hx')).2).1.pos 2
        exact Prod.ext (Nat.eq_of_mul_eq_mul_left hp0 (e1.trans e2.symm)) h
      have hcard := card_le_card_of_injOn _ hsub hinj
      refine hcard.trans ?_
      have hn₀ : omegaSq P n₀ ≤ k := (mem_filter.1 (mem_product.1 (hs h₀)).1).2
      have hsub2 : P.filter (fun p => p ^ 2 ∣ m) ⊆ insert p₀ (P.filter (fun p => p ^ 2 ∣ n₀)) := by
        intro p hp
        rw [mem_filter] at hp
        rw [mem_insert, mem_filter]
        by_cases hpp : p = p₀
        · exact Or.inl hpp
        · right
          refine ⟨hp.1, ?_⟩
          have hm := (hgood _ h₀).2
          simp only at hm
          have hcop : Nat.Coprime (p ^ 2) (p₀ ^ 2) :=
            Nat.Coprime.pow 2 2 ((Nat.coprime_primes (hP p hp.1).1 (hP p₀ (mem_product.1 (hs h₀)).2).1).2 hpp)
          rw [← hm] at hp
          exact hcop.dvd_of_dvd_mul_left hp.2
      refine (card_le_card hsub2).trans ((card_insert_le _ _).trans ?_)
      exact Nat.succ_le_succ hn₀)
  refine le_trans ?_ hdc
  rw [mul_assoc, mul_sum, mul_sum, mul_sum]
  refine sum_le_sum fun n hn => ?_
  have hk : (P.card : ℝ) - k ≤ ((P.filter (fun p => ¬ p ^ 2 ∣ n)).card : ℝ) := by
    have e := card_filter_add_card_filter_not (s := P) (fun p => p ^ 2 ∣ n)
    have h1 : (omegaSq P n : ℝ) ≤ k := by exact_mod_cast (mem_filter.1 hn).2
    rw [omegaSq] at h1
    have e' : ((P.filter (fun p => p ^ 2 ∣ n)).card : ℝ) + (P.filter (fun p => ¬ p ^ 2 ∣ n)).card = P.card := by
      exact_mod_cast e
    linarith
  have h0 : 0 ≤ ‖b n‖ ^ 2 := by positivity
  nlinarith

/-- **Proposition 3.3 (ii).** For a set `P` of primes with `c ≤ |b p|²` and `p² ≤ y`, and `k + 1 ≤ |P|`:
`c² (|P| − k)(|P| − k − 1) ∑_{n ≤ x/y, #{p ∈ P : p ∣ n} ≤ k} |b n|² ≤ (k + 2)² ∑_{n ≤ x} |b n|²`. -/
theorem few_divisors_lv (hb : HeckeAbove N b) (P : Finset ℕ) {x y : ℝ} (hy : 0 < y) {c : ℝ} (hc : 0 ≤ c)
    (hP : ∀ p ∈ P, p.Prime ∧ c ≤ ‖b p‖ ^ 2 ∧ ((p ^ 2 : ℕ) : ℝ) ≤ y)
    (hPN : ∀ p ∈ P, N < p) (k : ℕ) (hkP : k + 1 ≤ P.card) :
    c ^ 2 * (((P.card : ℝ) - k) * ((P.card : ℝ) - k - 1)) *
        ∑ n ∈ (box (x / y)).filter (fun n => omegaP P n ≤ k), ‖b n‖ ^ 2 ≤ ((k + 2) ^ 2 : ℕ) * A b x := by
  set N := (box (x / y)).filter (fun n => omegaP P n ≤ k) with hN
  have hdc := double_count (b := b) N (P ×ˢ P) (fun n i => i.1 ≠ i.2 ∧ ¬ i.1 ∣ n ∧ ¬ i.2 ∣ n) (fun i => i.1 * i.2) x
    (c ^ 2) ((k + 2) ^ 2)
    (fun n hn i hi _ => by
      obtain ⟨h1, h2⟩ := mem_product.1 hi
      obtain ⟨hp1, -, hy1⟩ := hP _ h1
      obtain ⟨hp2, -, hy2⟩ := hP _ h2
      refine mem_box_mul hy (mem_filter.1 hn).1 (Nat.one_le_iff_ne_zero.2 (Nat.mul_ne_zero hp1.ne_zero hp2.ne_zero)) ?_
      push_cast at hy1 hy2 ⊢
      nlinarith [sq_nonneg ((i.1 : ℝ) - i.2)])
    (fun n hn i hi hg => by
      obtain ⟨h1, h2⟩ := mem_product.1 hi
      obtain ⟨hp1, hc1, -⟩ := hP _ h1
      obtain ⟨hp2, hc2, -⟩ := hP _ h2
      obtain ⟨hne, hd1, hd2⟩ := hg
      have hn0 : 0 < n := (mem_box.1 (mem_filter.1 hn).1).1
      have hnd : ¬ i.1 ∣ i.2 * n := by
        intro h
        rcases (Nat.Prime.dvd_mul hp1).1 h with h | h
        · exact hne ((Nat.prime_dvd_prime_iff_eq hp1 hp2).1 h)
        · exact hd1 h
      have e : b (i.1 * i.2 * n) = b i.1 * b i.2 * b n := by
        rw [mul_assoc, coprime_prime_lv hb hp1 (hPN _ h1) (Nat.mul_pos hp2.pos hn0) hnd, coprime_prime_lv hb hp2 (hPN _ h2) hn0 hd2]
        ring
      rw [e, norm_mul, norm_mul, mul_pow, mul_pow]
      have : c ^ 2 ≤ ‖b i.1‖ ^ 2 * ‖b i.2‖ ^ 2 := by rw [sq]; exact mul_le_mul hc1 hc2 hc (by positivity)
      exact mul_le_mul_of_nonneg_right this (by positivity))
    (fun m s hs hgood => by
      rcases s.eq_empty_or_nonempty with rfl | ⟨⟨n₀, i₀⟩, h₀⟩
      · simp
      set E := P.filter (fun p => p ∣ m) with hE
      have hsub : ∀ x ∈ s, x.2 ∈ E.offDiag := fun x hx => by
        obtain ⟨⟨hne, -, -⟩, hm⟩ := hgood x hx
        obtain ⟨h1, h2⟩ := mem_product.1 (mem_product.1 (hs hx)).2
        rw [mem_offDiag, hE, mem_filter, mem_filter, ← hm]
        exact ⟨⟨h1, (dvd_mul_right _ _).trans (dvd_mul_right _ _)⟩,
          ⟨h2, (dvd_mul_left _ _).trans (dvd_mul_right _ _)⟩, hne⟩
      have hinj : Set.InjOn (fun x : ℕ × (ℕ × ℕ) => x.2) s := by
        intro x hx x' hx' h
        have e1 := (hgood x hx).2
        have e2 := (hgood x' hx').2
        simp only at h
        rw [h] at e1
        obtain ⟨h1, h2⟩ := mem_product.1 (mem_product.1 (hs hx')).2
        have hp0 : 0 < x'.2.1 * x'.2.2 := Nat.mul_pos (hP _ h1).1.pos (hP _ h2).1.pos
        exact Prod.ext (Nat.eq_of_mul_eq_mul_left hp0 (e1.trans e2.symm)) h
      have hcard := card_le_card_of_injOn _ hsub hinj
      refine hcard.trans ?_
      have hn₀ : omegaP P n₀ ≤ k := (mem_filter.1 (mem_product.1 (hs h₀)).1).2
      have hm₀ := (hgood _ h₀).2
      obtain ⟨hi1, hi2⟩ := mem_product.1 (mem_product.1 (hs h₀)).2
      have hsub2 : E ⊆ insert i₀.1 (insert i₀.2 (P.filter (fun p => p ∣ n₀))) := by
        intro p hp
        rw [hE, mem_filter] at hp
        have hpr := (hP p hp.1).1
        rw [mem_insert, mem_insert, mem_filter]
        simp only at hm₀
        rw [← hm₀] at hp
        rcases (Nat.Prime.dvd_mul hpr).1 hp.2 with h | h
        · rcases (Nat.Prime.dvd_mul hpr).1 h with h' | h'
          · exact Or.inl ((Nat.prime_dvd_prime_iff_eq hpr (hP _ hi1).1).1 h')
          · exact Or.inr (Or.inl ((Nat.prime_dvd_prime_iff_eq hpr (hP _ hi2).1).1 h'))
        · exact Or.inr (Or.inr ⟨hp.1, h⟩)
      have hEc : E.card ≤ k + 2 := by
        refine (card_le_card hsub2).trans ((card_insert_le _ _).trans ?_)
        have := card_insert_le i₀.2 (P.filter (fun p => p ∣ n₀))
        rw [omegaP] at hn₀
        omega
      rw [offDiag_card]
      have : E.card * E.card ≤ (k + 2) * (k + 2) := Nat.mul_le_mul hEc hEc
      rw [sq]
      omega)
  refine le_trans ?_ hdc
  rw [mul_assoc, mul_sum, mul_sum, mul_sum]
  refine sum_le_sum fun n hn => ?_
  set D := P.filter (fun p => ¬ p ∣ n) with hD
  have hgood : (P ×ˢ P).filter (fun i => i.1 ≠ i.2 ∧ ¬ i.1 ∣ n ∧ ¬ i.2 ∣ n) = D.offDiag := by
    ext i
    simp only [mem_filter, mem_product, mem_offDiag, hD]
    tauto
  rw [hgood, offDiag_card]
  have hDc : (P.card : ℝ) - k ≤ D.card := by
    have e := card_filter_add_card_filter_not (s := P) (fun p => p ∣ n)
    have h1 : (omegaP P n : ℝ) ≤ k := by exact_mod_cast (mem_filter.1 hn).2
    rw [omegaP] at h1
    have e' : ((P.filter (fun p => p ∣ n)).card : ℝ) + D.card = P.card := by
      rw [hD]; exact_mod_cast e
    linarith
  have hD1 : (1 : ℝ) ≤ (P.card : ℝ) - k := by
    have : ((k + 1 : ℕ) : ℝ) ≤ P.card := by exact_mod_cast hkP
    push_cast at this
    linarith
  have hcast : ((D.card * D.card - D.card : ℕ) : ℝ) = (D.card : ℝ) * (D.card - 1) := by
    rw [Nat.cast_sub (Nat.le_mul_self _)]
    push_cast
    ring
  rw [hcast]
  have hmono : ((P.card : ℝ) - k) * ((P.card : ℝ) - k - 1) ≤ (D.card : ℝ) * (D.card - 1) := by nlinarith
  have h0 : 0 ≤ ‖b n‖ ^ 2 := by positivity
  have hc2 : 0 ≤ c ^ 2 := by positivity
  have := mul_le_mul_of_nonneg_left hmono hc2
  nlinarith

/-- **The `n` divisible by the squares of more than `K` primes of `P`**: if `3 (2 + |b(p²)|²) ≤ c` and `Y ≤ p²` on `P`, then
their mass in `X ≥ 0` is at most `C(|P|, K + 1) c^{K+1} A(X / Y^{K+1})`. -/
theorem many_sq_le_lv (hb : HeckeAbove N b) (P : Finset ℕ) {c Y : ℝ} (hY : 0 < Y)
    (hP : ∀ p ∈ P, p.Prime ∧ 3 * (2 + ‖b (p ^ 2)‖ ^ 2) ≤ c ∧ Y ≤ ((p ^ 2 : ℕ) : ℝ))
    (hPN : ∀ p ∈ P, N < p) (K : ℕ) {X : ℝ} (hX : 0 ≤ X) :
    ∑ n ∈ (box X).filter (fun n => K < omegaSq P n), ‖b n‖ ^ 2 ≤
      ((P.card.choose (K + 1) : ℕ) : ℝ) * (c ^ (K + 1) * A b (X / Y ^ (K + 1))) := by
  have h := sum_many_le (b := b) P (fun p hp => (hP p hp).1) 2 K X
  refine (le_of_eq_of_le rfl h).trans ?_
  rw [← card_powersetCard]
  rw [← nsmul_eq_mul]
  refine sum_le_card_nsmul _ _ _ fun T hT => ?_
  obtain ⟨hTP, hTc⟩ := mem_powersetCard.1 hT
  refine (G_prod_sq_le_lv hb T (fun q hq => (hP q (hTP hq)).1) (fun q hq => hPN q (hTP hq)) hX).trans ?_
  have hc1 : ∏ q ∈ T, 3 * (2 + ‖b (q ^ 2)‖ ^ 2) ≤ c ^ (K + 1) := by
    rw [← hTc, ← prod_const]
    exact prod_le_prod (fun q _ => by positivity) fun q hq => (hP q (hTP hq)).2.1
  have hA : A b (X / (∏ q ∈ T, q ^ 2 : ℕ)) ≤ A b (X / Y ^ (K + 1)) := by
    refine A_mono (div_le_div_of_nonneg_left hX (by positivity) ?_)
    rw [← hTc]
    push_cast
    rw [← prod_const]
    exact prod_le_prod (fun q _ => hY.le) fun q hq => by exact_mod_cast (hP q (hTP hq)).2.2
  exact mul_le_mul hc1 hA (A_nonneg _) (by
    have h0 : ∀ q ∈ T, 0 ≤ 3 * (2 + ‖b (q ^ 2)‖ ^ 2) := fun q _ => by positivity
    exact (prod_nonneg h0).trans hc1)

/-- **The `n` divisible by more than `K` primes of `P`**: if `2 (1 + |b p|²) ≤ c` and `Y ≤ p` on `P`, then their mass in
`X ≥ 0` is at most `C(|P|, K + 1) c^{K+1} A(X / Y^{K+1})`. -/
theorem many_le_lv (hb : HeckeAbove N b) (P : Finset ℕ) {c Y : ℝ} (hY : 0 < Y)
    (hP : ∀ p ∈ P, p.Prime ∧ 2 * (1 + ‖b p‖ ^ 2) ≤ c ∧ Y ≤ (p : ℝ))
    (hPN : ∀ p ∈ P, N < p) (K : ℕ) {X : ℝ} (hX : 0 ≤ X) :
    ∑ n ∈ (box X).filter (fun n => K < omegaP P n), ‖b n‖ ^ 2 ≤
      ((P.card.choose (K + 1) : ℕ) : ℝ) * (c ^ (K + 1) * A b (X / Y ^ (K + 1))) := by
  have h := sum_many_le (b := b) P (fun p hp => (hP p hp).1) 1 K X
  simp only [pow_one] at h
  refine (le_of_eq_of_le rfl h).trans ?_
  rw [← card_powersetCard, ← nsmul_eq_mul]
  refine sum_le_card_nsmul _ _ _ fun T hT => ?_
  obtain ⟨hTP, hTc⟩ := mem_powersetCard.1 hT
  refine (G_prod_le_lv hb T (fun q hq => (hP q (hTP hq)).1) (fun q hq => hPN q (hTP hq)) hX).trans ?_
  have hc1 : ∏ q ∈ T, 2 * (1 + ‖b q‖ ^ 2) ≤ c ^ (K + 1) := by
    rw [← hTc, ← prod_const]
    exact prod_le_prod (fun q _ => by positivity) fun q hq => (hP q (hTP hq)).2.1
  have hA : A b (X / (∏ q ∈ T, q : ℕ)) ≤ A b (X / Y ^ (K + 1)) := by
    refine A_mono (div_le_div_of_nonneg_left hX (by positivity) ?_)
    rw [← hTc]
    push_cast
    rw [← prod_const]
    exact prod_le_prod (fun q _ => hY.le) fun q hq => (hP q (hTP hq)).2.2
  exact mul_le_mul hc1 hA (A_nonneg _) (by
    have h0 : ∀ q ∈ T, 0 ≤ 2 * (1 + ‖b q‖ ^ 2) := fun q _ => by positivity
    exact (prod_nonneg h0).trans hc1)


end RH.GravityLaw.NoEscapeProof

#print axioms RH.GravityLaw.NoEscapeProof.sq_eq_lv
#print axioms RH.GravityLaw.NoEscapeProof.sq_mul_lv
#print axioms RH.GravityLaw.NoEscapeProof.G_prod_le_lv
#print axioms RH.GravityLaw.NoEscapeProof.G_prod_sq_le_lv
#print axioms RH.GravityLaw.NoEscapeProof.sq_A_le_lv
#print axioms RH.GravityLaw.NoEscapeProof.few_sq_divisors_lv
#print axioms RH.GravityLaw.NoEscapeProof.few_divisors_lv
#print axioms RH.GravityLaw.NoEscapeProof.many_sq_le_lv
#print axioms RH.GravityLaw.NoEscapeProof.many_le_lv
