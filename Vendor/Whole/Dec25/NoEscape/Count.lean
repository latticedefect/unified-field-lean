import Vendor.Whole.Dec25.NoEscape.HeckeSums

/-!
# Soundararajan's Proposition 3.3: few divisors from a set of primes

For `b` with Hecke's recursion (`RH.BilliardBound.HeckeRec`, `Vendor/Whole/Dec22/HartnollAdelic/WaveEuler.lean`) and a set of
primes `P` with `p² ≤ y`, the `n ≤ x/y` divisible by few primes of `P` carry little of the mass `∑_{n ≤ x} |b n|²`:

* `double_count`: multiplying each `n` by its good multipliers `q` spreads the mass of `n` over `m = q n ≤ x` with bounded
  multiplicity.
* `few_sq_divisors` (Proposition 3.3 (i)): if `|b p| ≤ ½` on `P`, then
  `(9/16) (|P| − k) ∑_{n ≤ x/y, at most k of the p² ∣ n} |b n|² ≤ (k + 1) ∑_{n ≤ x} |b n|²`.
* `few_divisors` (Proposition 3.3 (ii)): if `|b p|² ≥ c` on `P`, then
  `c² (|P| − k)(|P| − k − 1) ∑_{n ≤ x/y, at most k of the p ∣ n} |b n|² ≤ (k + 2)² ∑_{n ≤ x} |b n|²`.

Used by name: `HeckeRec.coprime_prime` (`WaveEuler.lean`); `box`, `A`, `sq_mul`, `sq_eq` (`HeckeSums.lean`, this folder).
-/

set_option autoImplicit false

noncomputable section

namespace RH.GravityLaw.NoEscapeProof

open Finset RH.BilliardBound

variable {b : ℕ → ℂ}

/-- **Double counting.** If each `n ∈ N` has good multipliers `i ∈ I`, with `q i · n ≤ X` and `c |b n|² ≤ |b(q i · n)|²`, and
each `m` is `q i · n` for at most `M` good pairs, then `c ∑_{n ∈ N} |b n|² #{good i} ≤ M ∑_{m ≤ X} |b m|²`. -/
theorem double_count {ι : Type*} [DecidableEq ι] (N : Finset ℕ) (I : Finset ι) (good : ℕ → ι → Prop)
    [∀ n i, Decidable (good n i)] (q : ι → ℕ) (X c : ℝ) (M : ℕ)
    (hmaps : ∀ n ∈ N, ∀ i ∈ I, good n i → q i * n ∈ box X)
    (hw : ∀ n ∈ N, ∀ i ∈ I, good n i → c * ‖b n‖ ^ 2 ≤ ‖b (q i * n)‖ ^ 2)
    (hfib : ∀ m, ∀ s ⊆ N ×ˢ I, (∀ x ∈ s, good x.1 x.2 ∧ q x.2 * x.1 = m) → s.card ≤ M) :
    c * ∑ n ∈ N, ‖b n‖ ^ 2 * ((I.filter (good n)).card : ℝ) ≤ M * A b X := by
  set S := (N ×ˢ I).filter (fun x => good x.1 x.2) with hS
  have e1 : c * ∑ n ∈ N, ‖b n‖ ^ 2 * ((I.filter (good n)).card : ℝ) = ∑ x ∈ S, c * ‖b x.1‖ ^ 2 := by
    rw [hS, sum_filter, sum_product, mul_sum]
    refine sum_congr rfl fun n _ => ?_
    rw [← sum_filter, card_eq_sum_ones, Nat.cast_sum, mul_sum, mul_sum]
    simp
  have hmapS : ∀ x ∈ S, q x.2 * x.1 ∈ box X := fun x hx => by
    rw [hS, mem_filter, mem_product] at hx
    exact hmaps x.1 hx.1.1 x.2 hx.1.2 hx.2
  have e2 : ∑ x ∈ S, ‖b (q x.2 * x.1)‖ ^ 2 =
      ∑ m ∈ box X, ∑ x ∈ S.filter (fun x => q x.2 * x.1 = m), ‖b (q x.2 * x.1)‖ ^ 2 :=
    (sum_fiberwise_of_maps_to hmapS _).symm
  rw [e1]
  calc ∑ x ∈ S, c * ‖b x.1‖ ^ 2 ≤ ∑ x ∈ S, ‖b (q x.2 * x.1)‖ ^ 2 := by
        refine sum_le_sum fun x hx => ?_
        rw [hS, mem_filter, mem_product] at hx
        exact hw x.1 hx.1.1 x.2 hx.1.2 hx.2
    _ = ∑ m ∈ box X, ∑ x ∈ S.filter (fun x => q x.2 * x.1 = m), ‖b m‖ ^ 2 := by
        rw [e2]
        refine sum_congr rfl fun m _ => sum_congr rfl fun x hx => ?_
        rw [(mem_filter.1 hx).2]
    _ = ∑ m ∈ box X, ((S.filter (fun x => q x.2 * x.1 = m)).card : ℝ) * ‖b m‖ ^ 2 := by
        refine sum_congr rfl fun m _ => ?_
        rw [sum_const, nsmul_eq_mul]
    _ ≤ ∑ m ∈ box X, (M : ℝ) * ‖b m‖ ^ 2 := by
        refine sum_le_sum fun m _ => mul_le_mul_of_nonneg_right ?_ (by positivity)
        refine Nat.cast_le.2 (hfib m _ ?_ fun x hx => ?_)
        · exact (filter_subset _ _).trans (filter_subset _ _)
        · rw [mem_filter, hS, mem_filter] at hx
          exact ⟨hx.1.2, hx.2⟩
    _ = M * A b X := by rw [A, mul_sum]

theorem mem_box_mul {x y : ℝ} (hy : 0 < y) {n q : ℕ} (hn : n ∈ box (x / y)) (hq : 1 ≤ q) (hqy : (q : ℝ) ≤ y) :
    q * n ∈ box x := by
  rw [mem_box] at hn ⊢
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  refine ⟨Nat.one_le_iff_ne_zero.2 (Nat.mul_ne_zero (by omega) (by omega)), ?_⟩
  have h2 : (n : ℝ) * y ≤ x := by rw [le_div_iff₀ hy] at hn; exact hn.2
  push_cast
  nlinarith

/-- The number of primes of `P` whose square divides `n`. -/
def omegaSq (P : Finset ℕ) (n : ℕ) : ℕ := (P.filter (fun p => p ^ 2 ∣ n)).card

/-- The number of primes of `P` dividing `n`. -/
def omegaP (P : Finset ℕ) (n : ℕ) : ℕ := (P.filter (fun p => p ∣ n)).card

/-- For `|t| ≤ ½`, `|t² − 1| ≥ ¾` and `|t² − 2| ≥ ¾`. -/
theorem norm_sq_sub_ge {t : ℂ} (ht : ‖t‖ ≤ 1 / 2) {c : ℂ} (hc : c = 1 ∨ c = 2) : 3 / 4 ≤ ‖t * t - c‖ := by
  have h1 : ‖t‖ * ‖t‖ ≤ 1 / 4 := by nlinarith [norm_nonneg t]
  have h2 := norm_sub_norm_le c (t * t)
  rw [norm_sub_rev, norm_mul] at h2
  rcases hc with rfl | rfl
  · rw [norm_one] at h2; linarith
  · have : ‖(2 : ℂ)‖ = 2 := by simp
    rw [this] at h2; linarith

/-- **Proposition 3.3 (i).** For a set `P` of primes with `|b p| ≤ ½` and `p² ≤ y`:
`(9/16) (|P| − k) ∑_{n ≤ x/y, #{p ∈ P : p² ∣ n} ≤ k} |b n|² ≤ (k + 1) ∑_{n ≤ x} |b n|²`. -/
theorem few_sq_divisors (hb : HeckeRec b) (P : Finset ℕ) {x y : ℝ} (hy : 0 < y)
    (hP : ∀ p ∈ P, p.Prime ∧ ‖b p‖ ≤ 1 / 2 ∧ ((p ^ 2 : ℕ) : ℝ) ≤ y) (k : ℕ) :
    9 / 16 * ((P.card : ℝ) - k) * ∑ n ∈ (box (x / y)).filter (fun n => omegaSq P n ≤ k), ‖b n‖ ^ 2 ≤
      (k + 1 : ℕ) * A b x := by
  set N := (box (x / y)).filter (fun n => omegaSq P n ≤ k) with hN
  have hdc := double_count (b := b) N P (fun n p => ¬ p ^ 2 ∣ n) (fun p => p ^ 2) x (9 / 16) (k + 1)
    (fun n hn p hp _ => mem_box_mul hy (mem_filter.1 hn).1 (Nat.one_le_iff_ne_zero.2 (pow_ne_zero 2 (hP p hp).1.ne_zero))
      (hP p hp).2.2)
    (fun n hn p hp hnp => by
      obtain ⟨hpr, hbp, -⟩ := hP p hp
      have hn0 : 0 < n := (mem_box.1 (mem_filter.1 hn).1).1
      rw [sq_mul hb hpr hn0, if_neg hnp, sub_zero, sq_eq hb hpr]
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
theorem few_divisors (hb : HeckeRec b) (P : Finset ℕ) {x y : ℝ} (hy : 0 < y) {c : ℝ} (hc : 0 ≤ c)
    (hP : ∀ p ∈ P, p.Prime ∧ c ≤ ‖b p‖ ^ 2 ∧ ((p ^ 2 : ℕ) : ℝ) ≤ y) (k : ℕ) (hkP : k + 1 ≤ P.card) :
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
        rw [mul_assoc, hb.coprime_prime hp1 (Nat.mul_pos hp2.pos hn0) hnd, hb.coprime_prime hp2 hn0 hd2]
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

end RH.GravityLaw.NoEscapeProof

#print axioms RH.GravityLaw.NoEscapeProof.double_count
#print axioms RH.GravityLaw.NoEscapeProof.few_sq_divisors
#print axioms RH.GravityLaw.NoEscapeProof.few_divisors
