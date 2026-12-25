import Vendor.Whole.Dec24.OggTheorem.OggCount
import Vendor.Whole.Dec24.OggTheorem.OggMonster
import Vendor.FLT.Theorems.Thm_ModularCurve_card_eq_of_ssJSet
import Vendor.FLT.Theorems.Thm_ModularCurve_ssJSet_finite

/-!
# An explicit class-number bound for imaginary quadratic fields, and the `→` direction of Ogg above 10000

**The bound.** For a number field `K` of degree 2:

* `idealCount_mul_le`: for coprime `m, n`, the ideals of norm `m n` are products of ideals of norms `m` and `n` (in
  any number field): `I = (I + (m))(I + (n))`.
* `idealCount_prime_pow_le`: at most `k + 1` ideals have norm `q^k`, by the three ways a prime `q` meets a degree-2
  field (one prime of norm `q²`, one of norm `q`, or two of norm `q` with product `(q)`).
* `idealCount_le_card_divisors`: so at most `τ(n)` ideals have norm `n`.
* `classNumber_le_sum_idealCount`, `classNumber_le_sum_card_divisors`: Minkowski (Mathlib's
  `NumberField.exists_ideal_in_class_of_norm_le`) puts an ideal of norm `≤ (2/π)√|d|` in every class, so for `K`
  imaginary quadratic `h(K) ≤ ∑_{n ≤ (2/π)√|d|} τ(n)`.
* `sum_card_divisors_le`: `∑_{n ≤ N} τ(n) ≤ N (1 + log N)`; `classNumber_le_explicit`:
  `h(K) ≤ M (6 log 2 + M/64)` with `M = (2/π)√|d|`.

**The link (node).** `SsFpClassBound p`: for `K = ℚ(√−p)` (discriminant `−p` when `p ≡ 3 mod 4`, `−4p` otherwise),
the number of supersingular `j` in `𝔽_p` is at most `2 h(K)` when `p ≡ 3 mod 4`, and at most `h(K)/2` otherwise.
Classically (Deuring, Eichler) it is exactly `h(−4p)/2` for `p ≡ 1 mod 4`, `h(−p)` for `p ≡ 7 mod 8` and `2 h(−p)` for
`p ≡ 3 mod 8`: each `𝔽_p`-rational supersingular `j` is the `j` of a curve over `𝔽_p` whose Frobenius `π`, `π² = −p`,
embeds `ℤ[√−p]` or `ℤ[(1+√−p)/2]` in its endomorphism ring.

**The `→` direction above 10000.** `exists_supersingular_pow_ne_of_classBound`: with `SsFpClassBound p` and
`p > 10000`, the bound and the Fermat tree's count `card_eq_of_ssJSet` (`⌊p/12⌋ + …` supersingular `j`) leave a
supersingular curve with `j^p ≠ j`. With the certificates up to 10000 (`ogg_count_dir_of_le`):
`oggCountDir_of_classBound` and `oggCurves_of_classBound` (with `ogg_monster_dir`, Ogg's theorem on the curves).

On the proof path: `RH.OggShtuka.OggCurves`, on which `OggRings` and its doors rest, from `SsFpClassBound` at the
primes above 10000.
-/

set_option autoImplicit false

open NumberField Ideal Module ModularCurve
open scoped nonZeroDivisors

namespace RH.OggTheorem

/-! ## Ideals of a given norm -/

section IdealCount

variable {K : Type*} [Field K] [NumberField K]

/-- The number of ideals of `𝓞 K` of absolute norm `n`. On the proof path: the class number is at most the number of
ideals of norm below the Minkowski bound. -/
noncomputable def idealCount (K : Type*) [Field K] [NumberField K] (n : ℕ) : ℕ :=
  {I : Ideal (𝓞 K) | absNorm I = n}.ncard

/-- Finitely many ideals have a given norm. On the proof path: the counts are cardinalities of finite sets. -/
theorem finite_absNorm_eq (n : ℕ) : {I : Ideal (𝓞 K) | absNorm I = n}.Finite :=
  finite_setOfPred_absNorm_eq n

/-- Only `𝓞 K` has norm 1. On the proof path: the count at `n = 1`. -/
theorem idealCount_one : idealCount K 1 = 1 := by
  rw [idealCount, Set.ncard_eq_one]
  exact ⟨⊤, by ext I; simp [absNorm_eq_one_iff]⟩

/-- In a field of degree 2, `(q)` has norm `q²`. On the proof path: the primes over `q`. -/
theorem absNorm_span_natCast_eq_sq (hK : finrank ℚ K = 2) (q : ℕ) :
    absNorm (span {(q : 𝓞 K)}) = q ^ 2 := by
  rw [absNorm_span_natCast, RingOfIntegers.rank, hK]

/-- An ideal contains its norm. On the proof path: an ideal of norm `n` divides `(n)`. -/
theorem natCast_mem_of_absNorm_eq {I : Ideal (𝓞 K)} {n : ℕ} (h : absNorm I = n) : (n : 𝓞 K) ∈ I := by
  rw [← h]
  exact absNorm_mem I

/-- Two nonzero ideals `I ≤ J` of the same norm are equal. On the proof path: identifying `(q)` with a prime or a
product of primes. -/
theorem eq_of_le_of_absNorm_eq {I J : Ideal (𝓞 K)} (h : I ≤ J) (hn : absNorm I = absNorm J)
    (h0 : absNorm I ≠ 0) : I = J := by
  obtain ⟨L, rfl⟩ := Ideal.dvd_iff_le.2 h
  rw [map_mul] at hn h0
  have hJ0 : 0 < absNorm J := Nat.pos_of_ne_zero (left_ne_zero_of_mul h0)
  have hL : absNorm L = 1 := Nat.eq_of_mul_eq_mul_left hJ0 (hn.trans (mul_one _).symm)
  rw [absNorm_eq_one_iff.1 hL, Ideal.mul_top]

/-- **Coprime norms multiply.** For coprime `m, n > 0`, every ideal `I` of norm `m n` is `(I + (m))(I + (n))` with
norms `m` and `n`, so `#{N I = m n} ≤ #{N I = m} · #{N I = n}`. On the proof path: the count of ideals of norm `n` is
at most `τ(n)`. -/
theorem idealCount_mul_le {m n : ℕ} (hm : 0 < m) (hn : 0 < n) (hmn : m.Coprime n) :
    idealCount K (m * n) ≤ idealCount K m * idealCount K n := by
  classical
  set A : Ideal (𝓞 K) := span {(m : 𝓞 K)} with hAdef
  set B : Ideal (𝓞 K) := span {(n : 𝓞 K)} with hBdef
  have hAB : A ⊔ B = ⊤ := by
    have h1 : IsCoprime (m : ℤ) (n : ℤ) := Nat.isCoprime_iff_coprime.2 hmn
    have h2 : IsCoprime (m : 𝓞 K) (n : 𝓞 K) := by
      simpa using h1.map (Int.castRingHom (𝓞 K))
    exact Ideal.isCoprime_iff_sup_eq.1 ((Ideal.isCoprime_span_singleton_iff _ _).2 h2)
  have hsub : {I : Ideal (𝓞 K) | absNorm I = m * n} ⊆
      (fun x : Ideal (𝓞 K) × Ideal (𝓞 K) => x.1 * x.2) ''
        ({I : Ideal (𝓞 K) | absNorm I = m} ×ˢ {I : Ideal (𝓞 K) | absNorm I = n}) := by
    intro I hI
    simp only [Set.mem_ofPred_eq] at hI
    have hmnI : A * B ≤ I := by
      rw [hAdef, hBdef, Ideal.span_singleton_mul_span_singleton, Ideal.span_singleton_le_iff_mem,
        ← Nat.cast_mul]
      exact natCast_mem_of_absNorm_eq hI
    have hprod : (I ⊔ A) * (I ⊔ B) = I := by
      apply le_antisymm
      · rw [Ideal.sup_mul, Ideal.mul_sup, Ideal.mul_sup]
        exact sup_le (sup_le Ideal.mul_le_left Ideal.mul_le_left) (sup_le Ideal.mul_le_right hmnI)
      · calc I = I * (A ⊔ B) := by rw [hAB, Ideal.mul_top]
          _ = I * A ⊔ I * B := Ideal.mul_sup _ _ _
          _ ≤ (I ⊔ A) * (I ⊔ B) := sup_le
              (by rw [mul_comm (I ⊔ A)]; exact Ideal.mul_mono le_sup_left le_sup_right)
              (Ideal.mul_mono le_sup_left le_sup_right)
    have hdA : absNorm (I ⊔ A) ∣ m := by
      have h1 : absNorm (I ⊔ A) ∣ m * n := hI ▸ absNorm_dvd_absNorm_of_le le_sup_left
      have h2 : absNorm (I ⊔ A) ∣ m ^ finrank ℤ (𝓞 K) := by
        rw [← absNorm_span_natCast]
        exact absNorm_dvd_absNorm_of_le le_sup_right
      exact (Nat.Coprime.coprime_dvd_left h2 (hmn.pow_left _)).dvd_of_dvd_mul_right h1
    have hdB : absNorm (I ⊔ B) ∣ n := by
      have h1 : absNorm (I ⊔ B) ∣ m * n := hI ▸ absNorm_dvd_absNorm_of_le le_sup_left
      have h2 : absNorm (I ⊔ B) ∣ n ^ finrank ℤ (𝓞 K) := by
        rw [← absNorm_span_natCast]
        exact absNorm_dvd_absNorm_of_le le_sup_right
      exact (Nat.Coprime.coprime_dvd_left h2 (hmn.symm.pow_left _)).dvd_of_dvd_mul_left h1
    have hnorm : absNorm (I ⊔ A) * absNorm (I ⊔ B) = m * n := by rw [← map_mul, hprod, hI]
    have ha := Nat.le_of_dvd hm hdA
    have hb := Nat.le_of_dvd hn hdB
    have hA' : absNorm (I ⊔ A) = m := by
      rcases Nat.eq_or_lt_of_le ha with h | h
      · exact h
      · exfalso
        have := Nat.mul_lt_mul_of_lt_of_le h hb hn
        omega
    have hB' : absNorm (I ⊔ B) = n := by
      rw [hA'] at hnorm
      exact Nat.eq_of_mul_eq_mul_left hm hnorm
    exact ⟨(I ⊔ A, I ⊔ B), ⟨hA', hB'⟩, hprod⟩
  have hfin := (finite_absNorm_eq (K := K) m).prod (finite_absNorm_eq (K := K) n)
  calc idealCount K (m * n) ≤ ((fun x : Ideal (𝓞 K) × Ideal (𝓞 K) => x.1 * x.2) ''
        ({I : Ideal (𝓞 K) | absNorm I = m} ×ˢ {I : Ideal (𝓞 K) | absNorm I = n})).ncard :=
        Set.ncard_le_ncard hsub (hfin.image _)
    _ ≤ ({I : Ideal (𝓞 K) | absNorm I = m} ×ˢ {I : Ideal (𝓞 K) | absNorm I = n}).ncard :=
        Set.ncard_image_le hfin
    _ = idealCount K m * idealCount K n := Set.ncard_prod

/-- An ideal of norm `q^k`, `k ≥ 1`, lies in a maximal ideal containing `q`. On the proof path: the prime factors of an
ideal of norm `q^k` lie over `q`. -/
theorem exists_isMaximal_le_of_absNorm {q k : ℕ} (hq : q.Prime) (hk : 1 ≤ k) {I : Ideal (𝓞 K)}
    (hI : absNorm I = q ^ k) : ∃ M : Ideal (𝓞 K), M.IsMaximal ∧ I ≤ M ∧ (q : 𝓞 K) ∈ M := by
  have hne : I ≠ ⊤ := by
    intro h
    rw [h, absNorm_top] at hI
    have := Nat.one_lt_pow (by omega : k ≠ 0) hq.one_lt
    omega
  obtain ⟨M, hM, hIM⟩ := Ideal.exists_le_maximal I hne
  refine ⟨M, hM, hIM, ?_⟩
  have hmem : ((q ^ k : ℕ) : 𝓞 K) ∈ M := hIM (natCast_mem_of_absNorm_eq hI)
  push_cast at hmem
  exact hM.isPrime.mem_of_pow_mem k hmem

/-- In a field of degree 2, a maximal ideal containing `q` has norm `q` or `q²`. On the proof path: the splitting of
`q`. -/
theorem absNorm_eq_of_isMaximal (hK : finrank ℚ K = 2) {q : ℕ} (hq : q.Prime) {M : Ideal (𝓞 K)}
    (hM : M.IsMaximal) (hqM : (q : 𝓞 K) ∈ M) : absNorm M = q ∨ absNorm M = q ^ 2 := by
  have hd : absNorm M ∣ q ^ 2 := by
    rw [← absNorm_span_natCast_eq_sq hK]
    exact absNorm_dvd_absNorm_of_le ((span_singleton_le_iff_mem _).2 hqM)
  obtain ⟨i, hi, hMi⟩ := (Nat.dvd_prime_pow hq).1 hd
  interval_cases i
  · exact absurd (absNorm_eq_one_iff.1 (by simpa using hMi)) hM.ne_top
  · exact Or.inl (by simpa using hMi)
  · exact Or.inr hMi

/-- The ideals of norm `f m` inside an ideal `Q` of norm `f > 0` are `Q` times the ideals of norm `m`. On the proof
path: removing one prime from an ideal of norm `q^k`. -/
theorem ncard_absNorm_mul_le_eq {Q : Ideal (𝓞 K)} {f : ℕ} (hQ : absNorm Q = f) (hf : 0 < f) (m : ℕ) :
    {I : Ideal (𝓞 K) | absNorm I = f * m ∧ I ≤ Q}.ncard = idealCount K m := by
  have hQ0 : Q ≠ ⊥ := by
    intro h
    rw [h, absNorm_bot] at hQ
    omega
  have himg : {I : Ideal (𝓞 K) | absNorm I = f * m ∧ I ≤ Q} =
      (fun J => Q * J) '' {J : Ideal (𝓞 K) | absNorm J = m} := by
    ext I
    simp only [Set.mem_ofPred_eq, Set.mem_image]
    constructor
    · rintro ⟨hI, hle⟩
      obtain ⟨J, rfl⟩ := Ideal.dvd_iff_le.mpr hle
      refine ⟨J, ?_, rfl⟩
      rw [map_mul, hQ] at hI
      exact Nat.eq_of_mul_eq_mul_left hf hI
    · rintro ⟨J, hJ, rfl⟩
      exact ⟨by rw [map_mul, hQ, hJ], Ideal.mul_le_left⟩
  rw [himg, Set.ncard_image_of_injective _ (fun J J' h => mul_left_cancel₀ hQ0 h)]
  rfl

/-- **At most `k + 1` ideals of norm `q^k`** in a field of degree 2. If a prime over `q` has norm `q²` it is `(q)` and
the count steps down by two; if the only prime over `q` has norm `q` it steps down by one; if two primes `M₁ ≠ M₂` lie
over `q`, `(q) = M₁ M₂`, and the ideals of norm `q^k` not inside `M₁` are `M₂^k` alone. On the proof path: the count of
ideals of norm `n` is at most `τ(n)`. -/
theorem idealCount_prime_pow_le (hK : finrank ℚ K = 2) {q : ℕ} (hq : q.Prime) (k : ℕ) :
    idealCount K (q ^ k) ≤ k + 1 := by
  classical
  have hq0 : 0 < q := hq.pos
  have hspan : absNorm (span {(q : 𝓞 K)}) = q ^ 2 := absNorm_span_natCast_eq_sq hK q
  have hspan0 : absNorm (span {(q : 𝓞 K)}) ≠ 0 := by rw [hspan]; positivity
  have hspan_ne : span {(q : 𝓞 K)} ≠ ⊤ := by
    intro h
    rw [h, absNorm_top] at hspan
    have : 1 < q ^ 2 := Nat.one_lt_pow two_ne_zero hq.one_lt
    omega
  obtain ⟨M1, hM1, hqM1'⟩ := Ideal.exists_le_maximal _ hspan_ne
  have hqM1 : (q : 𝓞 K) ∈ M1 := hqM1' (mem_span_singleton_self _)
  have hfinS : ∀ j, {I : Ideal (𝓞 K) | absNorm I = j}.Finite := finite_absNorm_eq
  rcases absNorm_eq_of_isMaximal hK hq hM1 hqM1 with h1 | h2
  · by_cases hall : ∀ M : Ideal (𝓞 K), M.IsMaximal → (q : 𝓞 K) ∈ M → M = M1
    · have hstep : ∀ j, idealCount K (q ^ (j + 1)) ≤ idealCount K (q ^ j) := by
        intro j
        have hsub : {I : Ideal (𝓞 K) | absNorm I = q ^ (j + 1)} ⊆
            {I : Ideal (𝓞 K) | absNorm I = q * q ^ j ∧ I ≤ M1} := by
          intro I hI
          obtain ⟨M, hM, hIM, hqM⟩ := exists_isMaximal_le_of_absNorm hq (by omega) hI
          refine ⟨by rw [← pow_succ']; exact hI, ?_⟩
          rw [← hall M hM hqM]
          exact hIM
        calc idealCount K (q ^ (j + 1)) ≤ {I : Ideal (𝓞 K) | absNorm I = q * q ^ j ∧ I ≤ M1}.ncard :=
              Set.ncard_le_ncard hsub ((hfinS _).subset fun I hI => hI.1)
          _ = idealCount K (q ^ j) := ncard_absNorm_mul_le_eq h1 hq0 _
      induction k with
      | zero => simp [idealCount_one]
      | succ j ih => exact (hstep j).trans (by omega)
    · push Not at hall
      obtain ⟨M2, hM2, hqM2, hne⟩ := hall
      have hN2 : absNorm M2 = q := by
        rcases absNorm_eq_of_isMaximal hK hq hM2 hqM2 with h | h
        · exact h
        · exfalso
          have heq : span {(q : 𝓞 K)} = M2 :=
            eq_of_le_of_absNorm_eq ((span_singleton_le_iff_mem _).2 hqM2) (by rw [hspan, h]) hspan0
          exact hne (hM2.eq_of_le hM1.ne_top (heq ▸ hqM1'))
      have hcop : M1 ⊔ M2 = ⊤ := by
        by_contra h
        have h12 : M1 = M1 ⊔ M2 := hM1.eq_of_le h le_sup_left
        exact hne (hM2.eq_of_le hM1.ne_top (h12 ▸ le_sup_right))
      have hprod : span {(q : 𝓞 K)} = M1 * M2 := by
        apply eq_of_le_of_absNorm_eq
        · rw [Ideal.mul_eq_inf_of_coprime hcop]
          exact le_inf hqM1' ((span_singleton_le_iff_mem _).2 hqM2)
        · rw [map_mul, h1, hN2, hspan, sq]
        · exact hspan0
      have honly : ∀ M : Ideal (𝓞 K), M.IsMaximal → (q : 𝓞 K) ∈ M → M = M1 ∨ M = M2 := by
        intro M hM hqM
        have hle : M1 * M2 ≤ M := hprod ▸ (span_singleton_le_iff_mem _).2 hqM
        rcases hM.isPrime.mul_le.1 hle with h | h
        · exact Or.inl (hM1.eq_of_le hM.ne_top h).symm
        · exact Or.inr (hM2.eq_of_le hM.ne_top h).symm
      have hC : ∀ j (I : Ideal (𝓞 K)), absNorm I = q ^ j → ¬ I ≤ M1 → I = M2 ^ j := by
        intro j
        induction j with
        | zero =>
          intro I hI _
          rw [pow_zero] at hI ⊢
          rw [Ideal.one_eq_top]
          exact absNorm_eq_one_iff.1 hI
        | succ j ih =>
          intro I hI hI1
          obtain ⟨M, hM, hIM, hqM⟩ := exists_isMaximal_le_of_absNorm hq (by omega) hI
          rcases honly M hM hqM with rfl | rfl
          · exact absurd hIM hI1
          · obtain ⟨J, rfl⟩ := Ideal.dvd_iff_le.2 hIM
            rw [map_mul, hN2, pow_succ'] at hI
            have hJ := Nat.eq_of_mul_eq_mul_left hq0 hI
            have hJ1 : ¬ J ≤ M1 := fun h => hI1 (Ideal.mul_le_right.trans h)
            rw [ih J hJ hJ1, pow_succ']
      have hstep : ∀ j, idealCount K (q ^ (j + 1)) ≤ idealCount K (q ^ j) + 1 := by
        intro j
        have hsub : {I : Ideal (𝓞 K) | absNorm I = q ^ (j + 1)} ⊆
            {I : Ideal (𝓞 K) | absNorm I = q * q ^ j ∧ I ≤ M1} ∪ {M2 ^ (j + 1)} := by
          intro I hI
          by_cases h : I ≤ M1
          · exact Or.inl ⟨by rw [← pow_succ']; exact hI, h⟩
          · exact Or.inr (hC (j + 1) I hI h)
        calc idealCount K (q ^ (j + 1)) ≤
              ({I : Ideal (𝓞 K) | absNorm I = q * q ^ j ∧ I ≤ M1} ∪ {M2 ^ (j + 1)}).ncard :=
              Set.ncard_le_ncard hsub
                (((hfinS _).subset fun I hI => hI.1).union (Set.finite_singleton _))
          _ ≤ {I : Ideal (𝓞 K) | absNorm I = q * q ^ j ∧ I ≤ M1}.ncard +
              ({M2 ^ (j + 1)} : Set (Ideal (𝓞 K))).ncard := Set.ncard_union_le _ _
          _ = idealCount K (q ^ j) + 1 := by rw [ncard_absNorm_mul_le_eq h1 hq0, Set.ncard_singleton]
      induction k with
      | zero => simp [idealCount_one]
      | succ j ih => exact (hstep j).trans (by omega)
  · have hM1eq : span {(q : 𝓞 K)} = M1 :=
      eq_of_le_of_absNorm_eq hqM1' (by rw [hspan, h2]) hspan0
    have hall : ∀ j, 1 ≤ j → ∀ I : Ideal (𝓞 K), absNorm I = q ^ j → I ≤ M1 := by
      intro j hj I hI
      obtain ⟨M, hM, hIM, hqM⟩ := exists_isMaximal_le_of_absNorm hq hj hI
      have hle : M1 ≤ M := hM1eq ▸ (span_singleton_le_iff_mem _).2 hqM
      rw [hM1.eq_of_le hM.ne_top hle]
      exact hIM
    have h1zero : idealCount K q = 0 := by
      rw [idealCount, Set.ncard_eq_zero (hfinS _)]
      ext I
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      intro hI
      have hle := hall 1 le_rfl I (by rw [pow_one]; exact hI)
      have hd := absNorm_dvd_absNorm_of_le hle
      rw [h2, hI] at hd
      have := Nat.le_of_dvd hq0 hd
      nlinarith [hq.two_le]
    have hstep : ∀ j, idealCount K (q ^ (j + 2)) ≤ idealCount K (q ^ j) := by
      intro j
      have hsub : {I : Ideal (𝓞 K) | absNorm I = q ^ (j + 2)} ⊆
          {I : Ideal (𝓞 K) | absNorm I = q ^ 2 * q ^ j ∧ I ≤ M1} := fun I hI =>
        ⟨by rw [← pow_add, add_comm]; exact hI, hall (j + 2) (by omega) I hI⟩
      calc idealCount K (q ^ (j + 2)) ≤ {I : Ideal (𝓞 K) | absNorm I = q ^ 2 * q ^ j ∧ I ≤ M1}.ncard :=
            Set.ncard_le_ncard hsub ((hfinS _).subset fun I hI => hI.1)
        _ = idealCount K (q ^ j) := ncard_absNorm_mul_le_eq h2 (by positivity) _
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      match k with
      | 0 => simp [idealCount_one]
      | 1 => simp [h1zero]
      | j + 2 => exact (hstep j).trans ((ih j (by omega)).trans (by omega))

/-- **At most `τ(n)` ideals of norm `n`** in a field of degree 2. On the proof path: the class number is at most a sum
of divisor counts. -/
theorem idealCount_le_card_divisors (hK : finrank ℚ K = 2) {n : ℕ} (hn : 0 < n) :
    idealCount K n ≤ n.divisors.card := by
  induction n using Nat.recOnPosPrimePosCoprime with
  | prime_pow p k hp _ =>
    have hp' : p.Prime := (Nat.irreducible_iff_nat_prime p).1 hp
    rw [Nat.divisors_prime_pow hp', Finset.card_map, Finset.card_range]
    exact idealCount_prime_pow_le hK hp' k
  | zero => exact absurd hn (lt_irrefl 0)
  | one => simp [idealCount_one]
  | coprime a b ha hb hab iha ihb =>
    calc idealCount K (a * b) ≤ idealCount K a * idealCount K b :=
          idealCount_mul_le (by omega) (by omega) hab
      _ ≤ a.divisors.card * b.divisors.card := Nat.mul_le_mul (iha (by omega)) (ihb (by omega))
      _ = (a * b).divisors.card := (Nat.Coprime.card_divisors_mul hab).symm

end IdealCount

/-! ## The class number -/

section ClassNumber

variable {K : Type*} [Field K] [NumberField K]

/-- **The class number is at most the number of ideals of norm `≤ N`**, when every class has an ideal of norm `≤ N`.
On the proof path: Minkowski's bound turned into a count. -/
theorem classNumber_le_sum_idealCount (N : ℕ)
    (hN : ∀ C : ClassGroup (𝓞 K), ∃ I : (Ideal (𝓞 K))⁰, ClassGroup.mk0 I = C ∧ absNorm (I : Ideal (𝓞 K)) ≤ N) :
    classNumber K ≤ ∑ n ∈ Finset.Icc 1 N, idealCount K n := by
  classical
  set T : Set (Ideal (𝓞 K)) := {I | I ≠ ⊥ ∧ absNorm I ≤ N} with hTdef
  have hT : T.Finite := (finite_setOfPred_absNorm_le N).subset fun I hI => hI.2
  have hsurj : Function.Surjective (fun I : T =>
      ClassGroup.mk0 (⟨I.1, mem_nonZeroDivisors_of_ne_zero I.2.1⟩ : (Ideal (𝓞 K))⁰)) := by
    intro C
    obtain ⟨I, hIC, hIN⟩ := hN C
    exact ⟨⟨I.1, nonZeroDivisors.coe_ne_zero I, hIN⟩, hIC⟩
  have h1 : classNumber K ≤ T.ncard := by
    have := hT.to_subtype
    rw [classNumber, ← Nat.card_eq_fintype_card, ← Nat.card_coe_set_eq]
    exact Nat.card_le_card_of_surjective _ hsurj
  have hsub : T ⊆ ⋃ n ∈ Finset.Icc 1 N, {I : Ideal (𝓞 K) | absNorm I = n} := by
    intro I hI
    simp only [Set.mem_iUnion, Finset.mem_Icc, Set.mem_ofPred_eq, exists_prop]
    exact ⟨absNorm I, ⟨Nat.one_le_iff_ne_zero.2 fun h => hI.1 (absNorm_eq_zero_iff.1 h), hI.2⟩, rfl⟩
  calc classNumber K ≤ T.ncard := h1
    _ ≤ (⋃ n ∈ Finset.Icc 1 N, {I : Ideal (𝓞 K) | absNorm I = n}).ncard :=
        Set.ncard_le_ncard hsub ((Finset.Icc 1 N).finite_toSet.biUnion fun n _ => finite_absNorm_eq n)
    _ ≤ ∑ n ∈ Finset.Icc 1 N, idealCount K n := Finset.set_ncard_biUnion_le _ _

/-- The Minkowski bound `(2/π)√|d|` of a field of degree 2 with one complex place. On the proof path: every ideal
class of an imaginary quadratic field has an ideal of norm at most this. -/
noncomputable def minkowskiQ (K : Type*) [Field K] [NumberField K] : ℝ :=
  2 / Real.pi * Real.sqrt ((discr K).natAbs : ℝ)

/-- **The class number of an imaginary quadratic field** is at most `∑_{n ≤ (2/π)√|d|} τ(n)`. On the proof path: the
class numbers of `ℚ(√−p)` against the count of supersingular `j`. -/
theorem classNumber_le_sum_card_divisors (hK : finrank ℚ K = 2) (hc : InfinitePlace.nrComplexPlaces K = 1) :
    classNumber K ≤ ∑ n ∈ Finset.Icc 1 ⌊minkowskiQ K⌋₊, n.divisors.card := by
  refine (classNumber_le_sum_idealCount _ fun C => ?_).trans
    (Finset.sum_le_sum fun n hn => idealCount_le_card_divisors hK (by simp at hn; omega))
  obtain ⟨I, hIC, hle⟩ := exists_ideal_in_class_of_norm_le C
  refine ⟨I, hIC, Nat.le_floor ?_⟩
  rw [hK, hc] at hle
  refine hle.trans_eq ?_
  rw [minkowskiQ, Nat.cast_natAbs, Int.cast_abs]
  norm_num
  ring

end ClassNumber

/-! ## Divisor sums -/

/-- **`∑_{n ≤ N} τ(n) ≤ N (1 + log N)`**: the sum is `∑_{d ≤ N} ⌊N/d⌋ ≤ N H_N`. On the proof path: the class number
bound in closed form. -/
theorem sum_card_divisors_le (N : ℕ) :
    (∑ n ∈ Finset.Icc 1 N, (n.divisors.card : ℝ)) ≤ N * (1 + Real.log N) := by
  classical
  have h1 : ∑ n ∈ Finset.Icc 1 N, n.divisors.card = ∑ d ∈ Finset.Icc 1 N, N / d := by
    calc ∑ n ∈ Finset.Icc 1 N, n.divisors.card =
          ∑ n ∈ Finset.Icc 1 N, ∑ d ∈ Finset.Icc 1 N, if d ∣ n then 1 else 0 := by
          refine Finset.sum_congr rfl fun n hn => ?_
          rw [Finset.sum_boole, Nat.cast_id]
          congr 1
          ext d
          simp only [Finset.mem_Icc] at hn
          simp only [Nat.mem_divisors, Finset.mem_filter, Finset.mem_Icc]
          constructor
          · rintro ⟨hd, -⟩
            exact ⟨⟨Nat.pos_of_dvd_of_pos hd (by omega), (Nat.le_of_dvd (by omega) hd).trans hn.2⟩, hd⟩
          · rintro ⟨-, hd⟩
            exact ⟨hd, by omega⟩
      _ = ∑ d ∈ Finset.Icc 1 N, ∑ n ∈ Finset.Icc 1 N, if d ∣ n then 1 else 0 := Finset.sum_comm
      _ = ∑ d ∈ Finset.Icc 1 N, N / d := by
          refine Finset.sum_congr rfl fun d _ => ?_
          rw [Finset.sum_boole, Nat.cast_id, ← Nat.Ioc_filter_dvd_card_eq_div]
          rfl
  have h2 : (∑ n ∈ Finset.Icc 1 N, (n.divisors.card : ℝ)) = ∑ d ∈ Finset.Icc 1 N, ((N / d : ℕ) : ℝ) := by
    exact_mod_cast congrArg (fun x : ℕ => (x : ℝ)) h1
  rw [h2]
  calc ∑ d ∈ Finset.Icc 1 N, ((N / d : ℕ) : ℝ) ≤ ∑ d ∈ Finset.Icc 1 N, (N : ℝ) * (d : ℝ)⁻¹ :=
        Finset.sum_le_sum fun d _ => by rw [← div_eq_mul_inv]; exact Nat.cast_div_le
    _ = N * (harmonic N : ℝ) := by
        rw [← Finset.mul_sum, harmonic_eq_sum_Icc]
        push_cast
        rfl
    _ ≤ N * (1 + Real.log N) := mul_le_mul_of_nonneg_left (harmonic_le_one_add_log N) (Nat.cast_nonneg _)

/-- `N (1 + log N) ≤ N (log 64 + N/64)`, the tangent line of `log` at `64`. On the proof path: a closed form that is
monotone in `N`. -/
theorem mul_one_add_log_le (x : ℝ) (hx : 0 ≤ x) : x * (1 + Real.log x) ≤ x * (6 * Real.log 2 + x / 64) := by
  rcases hx.eq_or_lt with rfl | hx
  · simp
  apply mul_le_mul_of_nonneg_left _ hx.le
  have h64 : Real.log 64 = 6 * Real.log 2 := by
    rw [show (64 : ℝ) = 2 ^ 6 by norm_num, Real.log_pow]
    norm_num
  have := Real.log_le_sub_one_of_pos (show 0 < x / 64 by positivity)
  rw [Real.log_div hx.ne' (by norm_num), h64] at this
  linarith

/-- **The explicit class-number bound.** For `K` imaginary quadratic, with `M = (2/π)√|d|`:
`h(K) ≤ M (6 log 2 + M/64)` (`M = minkowskiQ K`). On the proof path: against the `⌊p/12⌋` supersingular `j`. -/
theorem classNumber_le_explicit {K : Type*} [Field K] [NumberField K] (hK : finrank ℚ K = 2)
    (hc : InfinitePlace.nrComplexPlaces K = 1) :
    (classNumber K : ℝ) ≤ minkowskiQ K * (6 * Real.log 2 + minkowskiQ K / 64) := by
  have hM0 : 0 ≤ minkowskiQ K := by rw [minkowskiQ]; positivity
  have hNM : (⌊minkowskiQ K⌋₊ : ℝ) ≤ minkowskiQ K := Nat.floor_le hM0
  have hlog2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  calc (classNumber K : ℝ) ≤ ∑ n ∈ Finset.Icc 1 ⌊minkowskiQ K⌋₊, (n.divisors.card : ℝ) := by
        exact_mod_cast classNumber_le_sum_card_divisors hK hc
    _ ≤ ⌊minkowskiQ K⌋₊ * (1 + Real.log ⌊minkowskiQ K⌋₊) := sum_card_divisors_le _
    _ ≤ ⌊minkowskiQ K⌋₊ * (6 * Real.log 2 + ⌊minkowskiQ K⌋₊ / 64) :=
        mul_one_add_log_le _ (Nat.cast_nonneg _)
    _ ≤ minkowskiQ K * (6 * Real.log 2 + minkowskiQ K / 64) := by
        apply mul_le_mul hNM (by linarith) (by positivity) hM0

/-! ## The link and the `→` direction above 10000 -/

/-- **The `𝔽_p`-rational supersingular `j` against the class number of `ℚ(√−p)` (node).** There is an imaginary
quadratic field `K` with `|disc K| = p` when `p ≡ 3 mod 4` and `4p` otherwise, such that over every algebraically
closed `κ` of characteristic `p` the number of supersingular `j ∈ κ` with `j^p = j` is at most `2 h(K)` when
`p ≡ 3 mod 4`, and at most `h(K)/2` otherwise. Classically `K = ℚ(√−p)` and the count is Deuring's and Eichler's:
`h(−4p)/2`, `h(−p)` or `2 h(−p)` as `p ≡ 1 mod 4`, `7 mod 8` or `3 mod 8`. On the proof path: with the class-number bound
it leaves a supersingular `j ∉ 𝔽_p` at every prime above 10000 (`exists_supersingular_pow_ne_of_classBound`). -/
def SsFpClassBound (p : ℕ) : Prop :=
  ∃ (K : Type) (_ : Field K) (_ : NumberField K), finrank ℚ K = 2 ∧
    InfinitePlace.nrComplexPlaces K = 1 ∧ (discr K).natAbs = (if p % 4 = 3 then p else 4 * p) ∧
    ∀ (κ : Type) [Field κ] [IsAlgClosed κ] [DecidableEq κ] [CharP κ p],
      if p % 4 = 3 then {j : κ | j ∈ ssJSet p κ ∧ j ^ p = j}.ncard ≤ 2 * classNumber K
      else 2 * {j : κ | j ∈ ssJSet p κ ∧ j ^ p = j}.ncard ≤ classNumber K

/-- The numbers: for `p > 10000`, `2 M (6 log 2 + M/64) < p/12` with `M = (2/π)√p`. On the proof path: the case
`p ≡ 3 mod 4`. -/
theorem bound_three_mod_four {p : ℕ} (hp : 10000 < p) :
    2 * ((2 / Real.pi * Real.sqrt p) * (6 * Real.log 2 + (2 / Real.pi * Real.sqrt p) / 64)) < (p : ℝ) / 12 := by
  set x := Real.sqrt p with hx
  have hx0 : 100 < x := by
    rw [hx, show (100 : ℝ) = Real.sqrt (100 ^ 2) by rw [Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_lt_sqrt (by norm_num) (by exact_mod_cast (by omega : 100 ^ 2 < p))
  have hpx : (p : ℝ) = x ^ 2 := by rw [hx, Real.sq_sqrt (Nat.cast_nonneg _)]
  have hpi : 3.14 < Real.pi := Real.pi_gt_d2
  have hM : 2 / Real.pi * x ≤ 0.637 * x := by
    apply mul_le_mul_of_nonneg_right _ (by linarith)
    rw [div_le_iff₀ (by linarith)]
    nlinarith
  have hM0 : 0 ≤ 2 / Real.pi * x := by positivity
  have hl : 6 * Real.log 2 < 4.159 := by have := Real.log_two_lt_d9; linarith
  have hl0 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  rw [hpx]
  calc 2 * ((2 / Real.pi * x) * (6 * Real.log 2 + (2 / Real.pi * x) / 64)) ≤
        2 * ((0.637 * x) * (4.159 + (0.637 * x) / 64)) := by
        gcongr
    _ < x ^ 2 / 12 := by nlinarith

/-- The numbers: for `p > 10000`, `M (6 log 2 + M/64) < p/6 − 2` with `M = (2/π)√(4p)`. On the proof path: the case
`p ≢ 3 mod 4`. -/
theorem bound_one_mod_four {p : ℕ} (hp : 10000 < p) :
    (2 / Real.pi * Real.sqrt (4 * p)) * (6 * Real.log 2 + (2 / Real.pi * Real.sqrt (4 * p)) / 64) <
      (p : ℝ) / 6 - 2 := by
  set x := Real.sqrt p with hx
  have hx0 : 100 < x := by
    rw [hx, show (100 : ℝ) = Real.sqrt (100 ^ 2) by rw [Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_lt_sqrt (by norm_num) (by exact_mod_cast (by omega : 100 ^ 2 < p))
  have hpx : (p : ℝ) = x ^ 2 := by rw [hx, Real.sq_sqrt (Nat.cast_nonneg _)]
  have h4 : Real.sqrt (4 * p) = 2 * x := by
    rw [Real.sqrt_mul (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  rw [h4]
  have hpi : 3.14 < Real.pi := Real.pi_gt_d2
  have hM : 2 / Real.pi * (2 * x) ≤ 1.274 * x := by
    rw [← mul_assoc, show 2 / Real.pi * 2 = 4 / Real.pi by ring]
    apply mul_le_mul_of_nonneg_right _ (by linarith)
    rw [div_le_iff₀ (by linarith)]
    nlinarith
  have hM0 : 0 ≤ 2 / Real.pi * (2 * x) := by positivity
  have hl : 6 * Real.log 2 < 4.159 := by have := Real.log_two_lt_d9; linarith
  have hl0 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  rw [hpx]
  calc (2 / Real.pi * (2 * x)) * (6 * Real.log 2 + (2 / Real.pi * (2 * x)) / 64) ≤
        (1.274 * x) * (4.159 + (1.274 * x) / 64) := by
        gcongr
    _ < x ^ 2 / 6 - 2 := by nlinarith

/-- **A supersingular `j ∉ 𝔽_p` above 10000, from the link.** For a prime `p > 10000` with `SsFpClassBound p`, over every
algebraically closed `κ` of characteristic `p` some supersingular curve has `j^p ≠ j`: if every supersingular `j` were in
`𝔽_p`, the `⌊p/12⌋ + …` of them (`card_eq_of_ssJSet`) would exceed the class-number bound. On the proof path: the `→`
direction of `OggCurves` above 10000. -/
theorem exists_supersingular_pow_ne_of_classBound {p : ℕ} [Fact p.Prime] (hp : 10000 < p)
    (H : SsFpClassBound p) (κ : Type) [Field κ] [IsAlgClosed κ] [DecidableEq κ] [CharP κ p] :
    ∃ (X : WeierstrassCurve κ) (_ : X.IsElliptic), (∀ P : X.toAffine.Point, p • P = 0 → P = 0) ∧
      X.j ^ p ≠ X.j := by
  by_contra hcon
  push Not at hcon
  have hall : ∀ j ∈ ssJSet p κ, j ^ p = j := by
    intro j hj
    have hX := hcon (WeierstrassCurve.ofJ j) inferInstance
      (mem_ssJSet_iff.1 hj _ (WeierstrassCurve.ofJ_j j))
    rwa [WeierstrassCurve.ofJ_j] at hX
  have hset : {j : κ | j ∈ ssJSet p κ ∧ j ^ p = j} = ssJSet p κ := by
    ext j
    exact ⟨fun h => h.1, fun h => ⟨h, hall j h⟩⟩
  have hfin := ssJSet_finite p κ
  have hcard := card_eq_of_ssJSet p (by omega) κ hfin.toFinset (fun j => hfin.mem_toFinset)
  have hn : (ssJSet p κ).ncard = p / 12 + (if p % 3 = 2 then 1 else 0) + (if p % 4 = 3 then 1 else 0) := by
    rw [Set.ncard_eq_toFinset_card _ hfin, hcard]
  obtain ⟨K, _, _, hK, hc, hd, hcount⟩ := H
  have hcountκ := hcount κ
  rw [hset, hn] at hcountκ
  have hbound := classNumber_le_explicit hK hc
  rw [minkowskiQ, hd] at hbound
  have h12 : (p : ℝ) / 12 < (p / 12 : ℕ) + 1 := by
    have := Nat.lt_div_mul_add (a := p) (b := 12) (by norm_num)
    rw [div_lt_iff₀ (by norm_num)]
    exact_mod_cast (by omega : p < (p / 12 + 1) * 12)
  have h12' : (p : ℝ) / 6 - 2 < 2 * (p / 12 : ℕ) := by
    have : p < 12 * (p / 12) + 12 := by omega
    have : (p : ℝ) < 12 * (p / 12 : ℕ) + 12 := by exact_mod_cast this
    linarith
  by_cases h4 : p % 4 = 3
  · simp only [h4, if_true] at hcountκ hbound
    have hb := bound_three_mod_four hp
    have hc' : ((p / 12 + (if p % 3 = 2 then 1 else 0) + 1 : ℕ) : ℝ) ≤ 2 * (classNumber K : ℝ) := by
      exact_mod_cast hcountκ
    have : ((p / 12 : ℕ) : ℝ) + 1 ≤ ((p / 12 + (if p % 3 = 2 then 1 else 0) + 1 : ℕ) : ℝ) := by
      exact_mod_cast (by omega : p / 12 + 1 ≤ p / 12 + (if p % 3 = 2 then 1 else 0) + 1)
    linarith
  · simp only [h4, if_false] at hcountκ hbound
    have hb := bound_one_mod_four hp
    push_cast at hbound
    have hc' : 2 * ((p / 12 + (if p % 3 = 2 then 1 else 0) + 0 : ℕ) : ℝ) ≤ (classNumber K : ℝ) := by
      exact_mod_cast hcountκ
    have : ((p / 12 : ℕ) : ℝ) ≤ ((p / 12 + (if p % 3 = 2 then 1 else 0) + 0 : ℕ) : ℝ) := by
      exact_mod_cast (by omega : p / 12 ≤ p / 12 + (if p % 3 = 2 then 1 else 0) + 0)
    linarith

/-- **The `→` direction of Ogg on the curves at every prime, from the link above 10000.** Up to 10000 by the
certificates (`ogg_count_dir_of_le`), above it by `exists_supersingular_pow_ne_of_classBound`. On the proof path: the
`→` half of `RH.OggShtuka.OggCurves`. -/
theorem oggCountDir_of_classBound (H : ∀ p : ℕ, 10000 < p → p.Prime → SsFpClassBound p) : OggCountDir := by
  intro p _ κ _ _ _ _ _ _ h
  rcases le_or_gt p 10000 with hp | hp
  · exact ogg_count_dir_of_le p hp κ h
  · obtain ⟨X, hX, hss, hne⟩ := exists_supersingular_pow_ne_of_classBound hp (H p hp Fact.out) κ
    exact absurd (h X hss) hne

/-- **Ogg on the curves from the link above 10000.** With `ogg_monster_dir` (`oggCurves_iff_mp`). On the proof path:
`RH.OggShtuka.OggCurves`, on which `OggRings` and its doors rest. -/
theorem oggCurves_of_classBound (H : ∀ p : ℕ, 10000 < p → p.Prime → SsFpClassBound p) :
    RH.OggShtuka.OggCurves :=
  oggCurves_iff_mp.2 (oggCountDir_of_classBound H)

end RH.OggTheorem
