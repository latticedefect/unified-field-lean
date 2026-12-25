import Vendor.Whole.Dec25.SymSqEntire.Shimura.GaussInterface
import Vendor.Whole.Dec25.SymSqEntire.Shimura.EisFourierExpansion

/-!
# The arithmetic of the Eisenstein coefficients, piece 7: the join

`gaussJoin : GaussJoin` (`GaussInterface.lean`): from the twisted multiplicativity `GaussTwist`, the odd local table
`OddValues`, the 2-part `TwoPart`, the zero coefficient `EisArithZero` and the coprime part `CoprimeValues`, the two identities
`EisArithZero ∧ EisArithNonzero`. The first half is the hypothesis itself (true by construction); the content is the second,
`eisArithNonzero_of_values`, which does not use `EisArithZero`.

For `n ≠ 0` put `M = 8n²` and `N = |2n|`.

* `step1`: if `4 ∣ c`, `c > 0` and `K(n, c) ≠ 0`, then `c / gcd(c, M)` is prime to `N`: a power `p^j ∣ c` of a prime
  `p ∣ N` divides `M` (`2^a ∣ 8n` by `TwoPart`; `p^{j−1} ∣ n` by `OddValues` at odd `p`).
* `step2`: `K(n, k m) = K(n, k) g(n, m)` for `4 ∣ k ∣ M` and `m` prime to `N`.
* `hasSum_eis`: `Z(n, u) = ∑_{4 ∣ k ∣ M} K(n, k) k^{−1/2−2u} · ∑_{(m, N) = 1} g(n, m) m^{−1/2−2u}` for `Re u > 1`, each `c`
  being counted at the one `k = gcd(c, M)`.
* The Dirichlet polynomial is `h(k) = K(n, k) k^{−1/2}` on `4 ∣ k ∣ M`, `‖h(k)‖ ≤ k ≤ M`, so its `ℓ¹` norm is at most
  `M² = 64 n⁴`; the modulus is `4|n|`. The constants are `C = 64`, `B = 4`.

**Numerical check** (to stdout, 2026-12-25): `step1` and `step2` for 11 values of `n` and every `c < 1200` with `4 ∣ c`
(3289 pairs), no failure.

**Used by name.** `norm_gaussK_le`, `norm_e` (`EisFourierExpansion.lean`, this folder); `norm_natCast_cpow_neg_le_one`,
`dirPoly` (`EisArith.lean`); the statements of `GaussInterface.lean`; Mathlib's `Function.Injective.hasSum_iff`,
`hasSum_sum`, `Real.summable_nat_rpow`, `Nat.card_divisors_le_self`. **New**: the rest.
-/

set_option autoImplicit false
noncomputable section

namespace RH.GravityLaw.SymSqEntireProof.Shimura

open Complex Finset

namespace GaussJoinAux

/-! ## The divisor bookkeeping -/

lemma exists_two_pow {c : ℕ} (hc : c ≠ 0) (h4 : 4 ∣ c) : ∃ a m : ℕ, 2 ≤ a ∧ Odd m ∧ c = 2 ^ a * m := by
  obtain ⟨a, m, hm, rfl⟩ := Nat.exists_eq_two_pow_mul_odd hc
  refine ⟨a, m, ?_, hm, rfl⟩
  by_contra h
  obtain ⟨t, rfl⟩ := hm
  have : a = 0 ∨ a = 1 := by omega
  rcases this with rfl | rfl <;> omega

lemma eightsq_dvd (n : ℤ) : 8 * n.natAbs ^ 2 ∣ (2 * n).natAbs ^ 3 :=
  ⟨n.natAbs, by rw [Int.natAbs_mul]; simp; ring⟩

/-- `g(n, p^j) ≠ 0` at an odd prime `p ∣ n` forces `p^j ∣ n²`. -/
lemma odd_pow_dvd (hO : OddValues) {n : ℤ} {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hpn : (p : ℤ) ∣ n) (j : ℕ)
    (h : oddG n (p ^ j) ≠ 0) : (p : ℤ) ^ j ∣ n ^ 2 := by
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · simp
  have key : (p : ℤ) ^ (j - 1) ∣ n := by
    obtain ⟨i, hi | hi⟩ : ∃ i, j = 2 * i + 1 ∨ j = 2 * i + 2 := ⟨(j - 1) / 2, by omega⟩
    · subst hi
      rw [(hO p hp hp2 n i).1] at h
      by_contra hd
      exact h (if_neg (by simpa using hd))
    · subst hi
      rw [(hO p hp hp2 n i).2] at h
      have hd : ¬¬ (p : ℤ) ^ (2 * i + 1) ∣ n := by
        intro hd
        refine h ?_
        rw [if_neg (fun h2 => hd ((pow_dvd_pow _ (by omega)).trans h2)), if_neg hd]
      simpa using not_not.1 hd
  have := mul_dvd_mul hpn key
  rwa [← pow_succ', Nat.sub_add_cancel hj, ← sq] at this

/-- A power of a prime of `2n` dividing `c` divides `8n²` as soon as `K(n, c) ≠ 0`. -/
lemma pow_dvd_eightsq (hT : GaussTwist) (hO : OddValues) (h2 : TwoPart) {n : ℤ} (hn : n ≠ 0) {c : ℕ} (hc : c ≠ 0)
    (h4 : 4 ∣ c) (hK : gaussK n c ≠ 0) {p : ℕ} (hp : p.Prime) (hpN : p ∣ (2 * n).natAbs) (j : ℕ) (hj : p ^ j ∣ c) :
    p ^ j ∣ 8 * n.natAbs ^ 2 := by
  obtain ⟨a, m, ha, hm, rfl⟩ := exists_two_pow hc h4
  rw [hT.1 n a m ha hm] at hK
  have hK2 := left_ne_zero_of_mul hK
  have hKm := right_ne_zero_of_mul hK
  have hm0 : m ≠ 0 := by rintro rfl; simp at hm
  by_cases hp2 : p = 2
  · subst hp2
    have h1 : 2 ^ j ∣ 2 ^ a :=
      Nat.Coprime.dvd_of_dvd_mul_right (Nat.Coprime.pow_left _ (Nat.coprime_two_left.2 hm)) hj
    have h3 : 2 ^ a ∣ 8 * n.natAbs := by
      have := Int.natAbs_dvd_natAbs.2 (h2.2 n hn a ha hK2)
      simpa [Int.natAbs_mul, Int.natAbs_pow] using this
    exact h1.trans (h3.trans ⟨n.natAbs, by ring⟩)
  · have hpn : p ∣ n.natAbs := by
      rw [Int.natAbs_mul] at hpN
      rcases hp.dvd_mul.1 hpN with h | h
      · exact absurd ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).1 h) hp2
      · exact h
    obtain ⟨e, m', hm', rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd hm0 p hp.ne_one
    have hodd := Nat.odd_mul.1 hm
    have hcop : Nat.Coprime (p ^ e) m' := Nat.Coprime.pow_left _ ((Nat.Prime.coprime_iff_not_dvd hp).2 hm')
    rw [hT.2 n _ _ hodd.1 hodd.2 hcop] at hKm
    have h5 := odd_pow_dvd hO hp hp2 (Int.natCast_dvd.2 hpn) e (left_ne_zero_of_mul hKm)
    have h6 : p ^ e ∣ n.natAbs ^ 2 := by
      have := Int.natAbs_dvd_natAbs.2 h5
      simpa [Int.natAbs_pow] using this
    have h7 : p ^ j ∣ p ^ e := by
      have hc2 : Nat.Coprime (p ^ j) (2 ^ a) :=
        Nat.Coprime.pow _ _ ((Nat.coprime_primes hp Nat.prime_two).2 hp2)
      have hc3 : Nat.Coprime (p ^ j) m' := Nat.Coprime.pow_left _ ((Nat.Prime.coprime_iff_not_dvd hp).2 hm')
      exact hc3.dvd_of_dvd_mul_right (hc2.dvd_of_dvd_mul_left hj)
    exact h7.trans (h6.trans (Dvd.intro_left _ rfl))

/-- **Step 1.** If `K(n, c) ≠ 0` then `c / gcd(c, 8n²)` is prime to `2n`. -/
lemma step1 (hT : GaussTwist) (hO : OddValues) (h2 : TwoPart) {n : ℤ} (hn : n ≠ 0) {c : ℕ} (hc : c ≠ 0)
    (h4 : 4 ∣ c) (hK : gaussK n c ≠ 0) {m : ℕ} (hm : c = Nat.gcd c (8 * n.natAbs ^ 2) * m) :
    Nat.Coprime m (2 * n).natAbs := by
  set k := Nat.gcd c (8 * n.natAbs ^ 2) with hk
  have hk0 : k ≠ 0 := Nat.gcd_ne_zero_left hc
  refine Nat.Coprime.symm (Nat.coprime_of_dvd fun p hp hpN hpm => ?_)
  obtain ⟨e, k', hk', hke⟩ := Nat.exists_eq_pow_mul_and_not_dvd hk0 p hp.ne_one
  have h1 : p ^ (e + 1) ∣ c := by
    obtain ⟨t, rfl⟩ := hpm
    rw [hm, hke]
    exact ⟨k' * t, by ring⟩
  have h3 : p ^ (e + 1) ∣ k :=
    Nat.dvd_gcd h1 (pow_dvd_eightsq hT hO h2 hn hc h4 hK hp hpN _ h1)
  rw [hke, pow_succ] at h3
  exact hk' (Nat.dvd_of_mul_dvd_mul_left (pow_pos hp.pos e) h3)

lemma coprime_eightsq {n : ℤ} {m : ℕ} (hm : Nat.Coprime m (2 * n).natAbs) : Nat.Coprime m (8 * n.natAbs ^ 2) :=
  Nat.Coprime.coprime_dvd_right (eightsq_dvd n) (hm.pow_right 3)

lemma odd_of_coprime_two {n : ℤ} {m : ℕ} (hm : Nat.Coprime m (2 * n).natAbs) : Odd m :=
  Nat.coprime_two_right.1 (Nat.Coprime.coprime_dvd_right ⟨n.natAbs, by rw [Int.natAbs_mul]; rfl⟩ hm)

/-- **Step 2.** `K(n, k m) = K(n, k) g(n, m)` for `4 ∣ k ∣ 8n²` and `m` prime to `2n`. -/
lemma step2 (hT : GaussTwist) {n : ℤ} {k m : ℕ} (hk0 : k ≠ 0) (hk : k ∣ 8 * n.natAbs ^ 2) (h4 : 4 ∣ k)
    (hm : Nat.Coprime m (2 * n).natAbs) : gaussK n (k * m) = gaussK n k * oddG n m := by
  have hkm : Nat.Coprime m k := Nat.Coprime.coprime_dvd_right hk (coprime_eightsq hm)
  have hmo := odd_of_coprime_two hm
  obtain ⟨a, k', ha, hk', rfl⟩ := exists_two_pow hk0 h4
  rw [mul_assoc, hT.1 n a _ ha (hk'.mul hmo), hT.1 n a _ ha hk',
    hT.2 n _ _ hk' hmo (hkm.symm.coprime_dvd_left (Dvd.intro_left _ rfl)), mul_assoc]

/-! ## The series -/

lemma norm_epsD (d : ℤ) : ‖epsD d‖ = 1 := by unfold epsD; split_ifs <;> simp

lemma norm_oddG_le (n : ℤ) (m : ℕ) : ‖oddG n m‖ ≤ m := by
  unfold oddG
  rw [norm_mul, norm_inv, norm_epsD, inv_one, one_mul]
  refine (norm_sum_le_of_le _ (fun y _ => ?_ : ∀ y ∈ _, _ ≤ (1 : ℝ))).trans (by simp)
  rw [norm_mul, EisF.norm_e, mul_one]
  rcases jacobiSym.trichotomy y m with h | h | h <;> rw [h] <;> simp

/-- The term of the coprime series. -/
def cop (n : ℤ) (u : ℂ) (m : ℕ) : ℂ :=
  if Nat.Coprime m (2 * n).natAbs then oddG n m * (m : ℂ) ^ (-(1 / 2 + 2 * u)) else 0

lemma summable_cop (n : ℤ) {u : ℂ} (hu : 1 < u.re) : Summable (cop n u) := by
  refine Summable.of_norm_bounded (g := fun m : ℕ => (m : ℝ) ^ (1 / 2 - 2 * u.re))
    (Real.summable_nat_rpow.2 (by linarith)) fun m => ?_
  unfold cop
  split_ifs with h
  · rcases Nat.eq_zero_or_pos m with rfl | hm
    · have : oddG n 0 = 0 := by simp [oddG]
      rw [this, zero_mul, norm_zero]
      positivity
    · have hm' : (0 : ℝ) < m := Nat.cast_pos.2 hm
      rw [norm_mul, Complex.norm_natCast_cpow_of_pos hm]
      calc ‖oddG n m‖ * (m : ℝ) ^ (-(1 / 2 + 2 * u)).re
          ≤ (m : ℝ) ^ (1 : ℝ) * (m : ℝ) ^ (-(1 / 2 + 2 * u)).re := by
            rw [Real.rpow_one]
            exact mul_le_mul_of_nonneg_right (norm_oddG_le n m) (Real.rpow_nonneg hm'.le _)
        _ = (m : ℝ) ^ (1 / 2 - 2 * u.re) := by
            rw [← Real.rpow_add hm']
            congr 1
            simp
            ring
  · rw [norm_zero]
    positivity

/-- The term of `Z(n, u)`. -/
def eisF (n : ℤ) (u : ℂ) (c : ℕ) : ℂ :=
  if 0 < c ∧ 4 ∣ c then gaussK n c * (c : ℂ) ^ (-(1 / 2 + 2 * u)) else 0

/-- The indices `4 ∣ k ∣ 8n²`. -/
def idx (n : ℤ) : Finset ℕ := (8 * n.natAbs ^ 2).divisors.filter (4 ∣ ·)

lemma mem_idx {n : ℤ} (hn : n ≠ 0) {k : ℕ} : k ∈ idx n ↔ k ∣ 8 * n.natAbs ^ 2 ∧ 4 ∣ k := by
  have : 8 * n.natAbs ^ 2 ≠ 0 := by have := Int.natAbs_ne_zero.2 hn; positivity
  simp [idx, hn]

/-- The part of the series with `gcd(c, 8n²) = k`. -/
lemma hasSum_part (hT : GaussTwist) (hO : OddValues) (h2 : TwoPart) {n : ℤ} (hn : n ≠ 0) {u : ℂ} (hu : 1 < u.re)
    {k : ℕ} (hk : k ∈ idx n) :
    HasSum (fun c => if Nat.gcd c (8 * n.natAbs ^ 2) = k then eisF n u c else 0)
      (gaussK n k * (k : ℂ) ^ (-(1 / 2 + 2 * u)) * ∑' m, cop n u m) := by
  obtain ⟨hkM, h4⟩ := (mem_idx hn).1 hk
  have hM : 0 < 8 * n.natAbs ^ 2 := by have := Int.natAbs_pos.2 hn; positivity
  have hk0 : k ≠ 0 := (Nat.pos_of_dvd_of_pos hkM hM).ne'
  have hinj : Function.Injective fun m : ℕ => k * m := fun a b h => Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero hk0) h
  refine (hinj.hasSum_iff ?_).1 ?_
  · intro c hc
    refine if_neg fun h => hc ?_
    obtain ⟨m, hm⟩ : k ∣ c := h ▸ Nat.gcd_dvd_left _ _
    exact ⟨m, hm.symm⟩
  · refine ((summable_cop n hu).hasSum.mul_left (gaussK n k * (k : ℂ) ^ (-(1 / 2 + 2 * u)))).congr_fun ?_
    intro m
    simp only [Function.comp]
    by_cases hm : Nat.Coprime m (2 * n).natAbs
    · have hg : Nat.gcd (k * m) (8 * n.natAbs ^ 2) = k := by
        rw [Nat.Coprime.gcd_mul_right_cancel k (coprime_eightsq hm), Nat.gcd_eq_left hkM]
      have hm0 : 0 < m := (odd_of_coprime_two hm).pos
      rw [if_pos hg, eisF, if_pos ⟨Nat.mul_pos (Nat.pos_of_ne_zero hk0) hm0, h4.mul_right m⟩, step2 hT hk0 hkM h4 hm,
        cop, if_pos hm, Nat.cast_mul, Complex.natCast_mul_natCast_cpow]
      ring
    · rw [cop, if_neg hm, mul_zero]
      split_ifs with hg
      · unfold eisF
        split_ifs with hc
        · by_cases hK : gaussK n (k * m) = 0
          · rw [hK, zero_mul]
          · exact absurd (step1 hT hO h2 hn hc.1.ne' hc.2 hK (by rw [hg])) hm
        · rfl
      · rfl

/-- **Step 3.** `Z(n, u)` is the finite sum over `4 ∣ k ∣ 8n²` times the coprime series. -/
lemma eisZ_eq (hT : GaussTwist) (hO : OddValues) (h2 : TwoPart) {n : ℤ} (hn : n ≠ 0) {u : ℂ} (hu : 1 < u.re) :
    eisZ n u = (∑ k ∈ idx n, gaussK n k * (k : ℂ) ^ (-(1 / 2 + 2 * u))) * ∑' m, cop n u m := by
  have h := hasSum_sum (fun k (hk : k ∈ idx n) => hasSum_part hT hO h2 hn hu hk)
  rw [← Finset.sum_mul] at h
  rw [← h.tsum_eq]
  refine tsum_congr fun c => ?_
  rw [Finset.sum_ite_eq]
  change eisF n u c = _
  split_ifs with hc
  · rfl
  · refine if_neg fun h => hc ((mem_idx hn).2 ⟨Nat.gcd_dvd_right _ _, Nat.dvd_gcd h.2 ?_⟩)
    exact Dvd.dvd.mul_right (by norm_num) _

/-! ## The Dirichlet polynomial -/

/-- `h(k) = K(n, k) k^{−1/2}` on `4 ∣ k ∣ 8n²`. -/
def hPoly (n : ℤ) : ℕ →₀ ℂ := Finsupp.indicator (idx n) fun k _ => gaussK n k * (k : ℂ) ^ (-(1 / 2 : ℂ))

lemma hPoly_apply {n : ℤ} {k : ℕ} (hk : k ∈ idx n) : hPoly n k = gaussK n k * (k : ℂ) ^ (-(1 / 2 : ℂ)) :=
  Finsupp.indicator_of_mem hk _

lemma support_hPoly (n : ℤ) : (hPoly n).support ⊆ idx n := by
  intro k hk
  by_contra h
  exact (Finsupp.mem_support_iff.1 hk) (Finsupp.indicator_of_notMem h _)

lemma pos_of_mem_idx {n : ℤ} (hn : n ≠ 0) {k : ℕ} (hk : k ∈ idx n) : 1 ≤ k := by
  have hM : 0 < 8 * n.natAbs ^ 2 := by have := Int.natAbs_pos.2 hn; positivity
  exact Nat.pos_of_dvd_of_pos ((mem_idx hn).1 hk).1 hM

lemma dirPoly_hPoly {n : ℤ} (hn : n ≠ 0) (u : ℂ) :
    dirPoly (hPoly n) (2 * u) = ∑ k ∈ idx n, gaussK n k * (k : ℂ) ^ (-(1 / 2 + 2 * u)) := by
  unfold dirPoly
  rw [Finset.sum_subset (support_hPoly n) fun k _ hk => by rw [Finsupp.notMem_support_iff.1 hk, zero_mul]]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hk0 : (k : ℂ) ≠ 0 := by exact_mod_cast (show k ≠ 0 by have := pos_of_mem_idx hn hk; omega)
  rw [hPoly_apply hk, mul_assoc, ← Complex.cpow_add _ _ hk0]
  congr 2
  ring

/-- The `ℓ¹` norm of `h` is at most `(8n²)²`. -/
lemma l1_hPoly_le {n : ℤ} (hn : n ≠ 0) :
    ∑ k ∈ (hPoly n).support, ‖hPoly n k‖ ≤ ((8 * n.natAbs ^ 2 : ℕ) : ℝ) * ((8 * n.natAbs ^ 2 : ℕ) : ℝ) := by
  have hM : 0 < 8 * n.natAbs ^ 2 := by have := Int.natAbs_pos.2 hn; positivity
  refine (Finset.sum_le_card_nsmul _ _ ((8 * n.natAbs ^ 2 : ℕ) : ℝ) fun k hk => ?_).trans ?_
  · have hk' := support_hPoly n hk
    rw [hPoly_apply hk', norm_mul]
    calc ‖gaussK n k‖ * ‖(k : ℂ) ^ (-(1 / 2 : ℂ))‖ ≤ (k : ℝ) * 1 :=
          mul_le_mul (EisF.norm_gaussK_le n k)
            (norm_natCast_cpow_neg_le_one (pos_of_mem_idx hn hk') (by norm_num)) (norm_nonneg _) (Nat.cast_nonneg _)
      _ ≤ ((8 * n.natAbs ^ 2 : ℕ) : ℝ) := by
          rw [mul_one]
          exact_mod_cast Nat.le_of_dvd hM ((mem_idx hn).1 hk').1
  · rw [nsmul_eq_mul]
    refine mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _)
    exact_mod_cast (Finset.card_le_card (support_hPoly n)).trans
      ((Finset.card_filter_le _ _).trans (Nat.card_divisors_le_self _))

end GaussJoinAux

open GaussJoinAux

/-- **The `n ≠ 0` identity from the local data and the coprime series**, with `C = 64`, `B = 4`. -/
theorem eisArithNonzero_of_values (hT : GaussTwist) (hO : OddValues) (h2 : TwoPart) (hC : CoprimeValues) :
    EisArithNonzero := by
  refine ⟨64, 4, fun n hn => ?_⟩
  obtain ⟨q, χ, hq, hL⟩ := hC n hn
  have habs : ((n.natAbs : ℕ) : ℝ) = |(n : ℝ)| := by rw [Nat.cast_natAbs, Int.cast_abs]
  have hx : 0 ≤ |(n : ℝ)| := abs_nonneg _
  have hpow : (1 + |(n : ℝ)|) ^ (4 : ℝ) = (1 + |(n : ℝ)|) ^ 4 := by
    rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  refine ⟨q, χ, hPoly n, (2 * n).natAbs.primeFactors, ?_, fun k hk => pos_of_mem_idx hn (support_hPoly n hk), ?_,
    fun p hp => ⟨Nat.prime_of_mem_primeFactors hp, Nat.dvd_of_mem_primeFactors hp⟩, fun u hu => ?_⟩
  · rw [hq, hpow, Nat.cast_mul, habs]
    push_cast
    nlinarith [pow_nonneg hx 2, pow_nonneg hx 3, pow_nonneg hx 4]
  · refine (l1_hPoly_le hn).trans ?_
    rw [hpow, Nat.cast_mul, Nat.cast_pow, habs]
    push_cast
    have : |(n : ℝ)| ^ 4 ≤ (1 + |(n : ℝ)|) ^ 4 := pow_le_pow_left₀ hx (by linarith) 4
    nlinarith
  · have h := hL u hu
    rw [eisZ_eq hT hO h2 hn hu, dirPoly_hPoly hn]
    unfold cop
    linear_combination (∑ k ∈ idx n, gaussK n k * (k : ℂ) ^ (-(1 / 2 + 2 * u))) * h

/-- **Piece 7, the join.** -/
theorem gaussJoin : GaussJoin := fun hT hO h2 h0 hC => ⟨h0, eisArithNonzero_of_values hT hO h2 hC⟩

end RH.GravityLaw.SymSqEntireProof.Shimura

#print axioms RH.GravityLaw.SymSqEntireProof.Shimura.eisArithNonzero_of_values
#print axioms RH.GravityLaw.SymSqEntireProof.Shimura.gaussJoin
