import Vendor.Whole.Jan01.TwinParity.Defs

/-!
# Squarefree as a sum over squares, truncated

`μ(n) = λ(n) Σ_{d² ∣ n} μ(d)` (`λ` is completely multiplicative with `λ(d²) = 1`, and `Σ_{d² ∣ n} μ(d)` is `1` on squarefree `n`
and `0` otherwise). Keep `d, e ≤ D`: the main term is `Σ_{d, e ≤ D} μ(d) μ(e) S(d, e, K)`. The tail with some `e > D` is at most
`Σ_{d ≤ D} Σ_{D < e ≤ √(2K+1)} (K/(d²e²) + 1) ≤ 2K/D + D √(2K+1)` (one class mod `d²e²` when `gcd(d, e) = 1`, none otherwise,
`Σ 1/d² ≤ 2`, `Σ_{e > D} 1/e² ≤ 1/D`), and the tail with `d > D` at most `Σ_{D < d ≤ √(2K)} (K/d² + 1) ≤ K/D + √(2K)`.
-/

set_option autoImplicit false

noncomputable section

namespace RH.TwinParity

open Finset

namespace Truncation

/-- `μ(d)` when `d² ∣ n`, else `0`. -/
def sqInd (d n : ℕ) : ℝ := if d ^ 2 ∣ n then (ArithmeticFunction.moebius d : ℝ) else 0

/-- `1` when `d² ∣ n`, else `0`. -/
def ind (d n : ℕ) : ℝ := if d ^ 2 ∣ n then 1 else 0

/-- `Σ_{d ∈ I, d² ∣ n} μ(d)`. -/
def sqSum (I : Finset ℕ) (n : ℕ) : ℝ := ∑ d ∈ I, sqInd d n

/-- `λ(2k − 1) λ(2k + 1)`. -/
def lamPair (k : ℕ) : ℝ :=
  (ArithmeticFunction.liouville (2 * k - 1) : ℝ) * (ArithmeticFunction.liouville (2 * k + 1) : ℝ)

/-- `#{1 ≤ k ≤ K : d² ∣ 2k − 1, e² ∣ 2k + 1}`. -/
def cnt (d e K : ℕ) : ℕ := ((Icc 1 K).filter (fun k => d ^ 2 ∣ 2 * k - 1 ∧ e ^ 2 ∣ 2 * k + 1)).card

theorem Icc_one_eq_Ioc (n : ℕ) : Icc 1 n = Ioc 0 n := by
  ext x; simp only [mem_Icc, mem_Ioc]; omega

theorem sqSum_split {D M : ℕ} (hDM : D ≤ M) (n : ℕ) :
    sqSum (Icc 1 M) n = sqSum (Icc 1 D) n + sqSum (Ioc D M) n := by
  unfold sqSum
  rw [Icc_one_eq_Ioc, Icc_one_eq_Ioc, Finset.sum_Ioc_consecutive _ (Nat.zero_le D) hDM]

/-- `d² ∣ b² a` with `a` squarefree forces `d ∣ b`. -/
theorem dvd_of_sq_dvd {a b d : ℕ} (ha : Squarefree a) (hb : b ≠ 0) (h : d ^ 2 ∣ b ^ 2 * a) : d ∣ b := by
  have ha0 : a ≠ 0 := ha.ne_zero
  have hn0 : b ^ 2 * a ≠ 0 := mul_ne_zero (pow_ne_zero 2 hb) ha0
  have hd : d ≠ 0 := by
    rintro rfl
    rw [zero_pow two_ne_zero, zero_dvd_iff] at h
    exact hn0 h
  rw [← Nat.factorization_le_iff_dvd hd hb]
  have h2 := (Nat.factorization_le_iff_dvd (pow_ne_zero 2 hd) hn0).2 h
  rw [Finsupp.le_def]
  intro p
  have hp := Finsupp.le_def.1 h2 p
  rw [Nat.factorization_mul (pow_ne_zero 2 hb) ha0, Nat.factorization_pow, Nat.factorization_pow] at hp
  simp only [Finsupp.coe_add, Finsupp.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hp
  have h1 := ha.natFactorization_le_one p
  omega

/-- `Σ_{d ∣ b} μ(d) = [b = 1]`. -/
theorem sum_divisors_moebius (b : ℕ) :
    ∑ d ∈ b.divisors, (ArithmeticFunction.moebius d : ℝ) = if b = 1 then 1 else 0 := by
  have h := congrArg (fun f : ArithmeticFunction ℤ => f b) ArithmeticFunction.moebius_mul_coe_zeta
  simp only [ArithmeticFunction.coe_mul_zeta_apply, ArithmeticFunction.one_apply] at h
  rw [← Int.cast_sum, h]
  split_ifs <;> simp

/-- `Σ_{d ≤ M, d² ∣ n} μ(d) = [n squarefree]` for `1 ≤ n ≤ M`. -/
theorem sqSum_full {n M : ℕ} (hn : 0 < n) (hnM : n ≤ M) :
    sqSum (Icc 1 M) n = if Squarefree n then 1 else 0 := by
  obtain ⟨a, b, ha0, hb0, hab, ha⟩ := Nat.sq_mul_squarefree_of_pos hn
  have hfilt : (Icc 1 M).filter (fun d => d ^ 2 ∣ n) = b.divisors := by
    ext d
    simp only [mem_filter, mem_Icc, Nat.mem_divisors]
    constructor
    · rintro ⟨-, hd⟩
      exact ⟨dvd_of_sq_dvd ha hb0.ne' (hab ▸ hd), hb0.ne'⟩
    · rintro ⟨hd, -⟩
      have hdpos : 0 < d := Nat.pos_of_dvd_of_pos hd hb0
      have hdb : d ≤ b := Nat.le_of_dvd hb0 hd
      have hbn : b ≤ n := by
        rw [← hab]
        calc b ≤ b ^ 2 := Nat.le_self_pow two_ne_zero b
          _ ≤ b ^ 2 * a := Nat.le_mul_of_pos_right _ ha0
      refine ⟨⟨hdpos, by omega⟩, ?_⟩
      rw [← hab]
      exact Dvd.dvd.mul_right (pow_dvd_pow_of_dvd hd 2) a
  unfold sqSum sqInd
  rw [← Finset.sum_filter, hfilt, sum_divisors_moebius]
  by_cases hb1 : b = 1
  · subst hb1
    simp only [one_pow, one_mul] at hab
    subst hab
    simp [ha]
  · rw [if_neg hb1, if_neg]
    intro hsq
    apply hb1
    have hbb : b * b ∣ n := by
      rw [← hab]; exact Dvd.intro a (by ring)
    exact Nat.isUnit_iff.1 (hsq b hbb)

/-- `μ(n) = λ(n) [n squarefree]` for `n ≠ 0`. -/
theorem moebius_eq_liouville_mul {n : ℕ} (hn : n ≠ 0) :
    (ArithmeticFunction.moebius n : ℝ) =
      (ArithmeticFunction.liouville n : ℝ) * (if Squarefree n then 1 else 0) := by
  by_cases hsq : Squarefree n
  · rw [if_pos hsq, mul_one, ArithmeticFunction.moebius_apply_of_squarefree hsq,
      ArithmeticFunction.liouville_apply hn]
  · rw [if_neg hsq, mul_zero, ArithmeticFunction.moebius_eq_zero_of_not_squarefree hsq, Int.cast_zero]

theorem abs_liouville_le (n : ℕ) : |(ArithmeticFunction.liouville n : ℝ)| ≤ 1 := by
  by_cases hn : n = 0
  · subst hn; simp
  · rw [ArithmeticFunction.liouville_apply hn]
    push_cast
    rw [abs_pow, abs_neg, abs_one, one_pow]

theorem abs_lamPair_le (k : ℕ) : |lamPair k| ≤ 1 := by
  unfold lamPair
  rw [abs_mul]
  have h1 := abs_liouville_le (2 * k - 1)
  have h2 := abs_liouville_le (2 * k + 1)
  calc _ ≤ (1 : ℝ) * 1 := mul_le_mul h1 h2 (abs_nonneg _) zero_le_one
    _ = 1 := one_mul 1

theorem abs_sqInd_le (d n : ℕ) : |sqInd d n| ≤ ind d n := by
  unfold sqInd ind
  split_ifs
  · have := ArithmeticFunction.abs_moebius_le_one (n := d)
    exact_mod_cast this
  · simp

theorem ind_nonneg (d n : ℕ) : 0 ≤ ind d n := by
  unfold ind; split_ifs <;> norm_num

theorem abs_sqSum_le (I : Finset ℕ) (n : ℕ) : |sqSum I n| ≤ ∑ d ∈ I, ind d n :=
  (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun d _ => abs_sqInd_le d n)

/-- A set of naturals `≤ K` in one residue class mod `m` has at most `K / m + 1` elements. -/
theorem card_le_of_mod_eq {K m : ℕ} (s : Finset ℕ) (hs : ∀ k ∈ s, k ≤ K)
    (hmod : ∀ k ∈ s, ∀ k' ∈ s, k % m = k' % m) : s.card ≤ K / m + 1 := by
  have h := Finset.card_le_card_of_injOn (s := s) (fun k => k / m) (t := range (K / m + 1)) ?_ ?_
  · simpa using h
  · intro k hk
    have hk' : k ∈ s := hk
    show k / m ∈ (↑(range (K / m + 1)) : Set ℕ)
    rw [Finset.mem_coe, Finset.mem_range]
    exact Nat.lt_succ_of_le (Nat.div_le_div_right (hs k hk'))
  · intro k hk k' hk' hkk'
    have h1 := Nat.div_add_mod k m
    have h2 := Nat.div_add_mod k' m
    simp only at hkk'
    rw [← h1, ← h2, hkk', hmod k hk k' hk']

/-- `d² ∣ 2k − 1`, `e² ∣ 2k + 1` and the same for `k'` put `k ≡ k' (mod d² e²)`. -/
theorem mod_eq_of_dvd {d e k k' : ℕ} (hk : 1 ≤ k) (hk' : 1 ≤ k')
    (hd : d ^ 2 ∣ 2 * k - 1) (he : e ^ 2 ∣ 2 * k + 1)
    (hd' : d ^ 2 ∣ 2 * k' - 1) (he' : e ^ 2 ∣ 2 * k' + 1) :
    k % (d ^ 2 * e ^ 2) = k' % (d ^ 2 * e ^ 2) := by
  have cast1 : ∀ j : ℕ, 1 ≤ j → (((2 * j - 1 : ℕ)) : ℤ) = 2 * (j : ℤ) - 1 := by
    intro j hj
    have : 1 ≤ 2 * j := by omega
    push_cast [this]
    ring
  have cast2 : ∀ j : ℕ, (((2 * j + 1 : ℕ)) : ℤ) = 2 * (j : ℤ) + 1 := by
    intro j; push_cast; ring
  have hdZ : ((d ^ 2 : ℕ) : ℤ) ∣ 2 * (k : ℤ) - 1 := by
    rw [← cast1 k hk]; exact Int.natCast_dvd_natCast.2 hd
  have hdZ' : ((d ^ 2 : ℕ) : ℤ) ∣ 2 * (k' : ℤ) - 1 := by
    rw [← cast1 k' hk']; exact Int.natCast_dvd_natCast.2 hd'
  have heZ : ((e ^ 2 : ℕ) : ℤ) ∣ 2 * (k : ℤ) + 1 := by
    rw [← cast2 k]; exact Int.natCast_dvd_natCast.2 he
  have heZ' : ((e ^ 2 : ℕ) : ℤ) ∣ 2 * (k' : ℤ) + 1 := by
    rw [← cast2 k']; exact Int.natCast_dvd_natCast.2 he'
  have c1 : IsCoprime (2 * (k : ℤ) - 1) 2 := ⟨-1, k, by ring⟩
  have c2 : IsCoprime (2 * (k : ℤ) + 1) 2 := ⟨1, -k, by ring⟩
  have c3 : IsCoprime (2 * (k : ℤ) - 1) (2 * (k : ℤ) + 1) := ⟨-((k : ℤ) + 1), k, by ring⟩
  have cd2 : IsCoprime ((d ^ 2 : ℕ) : ℤ) 2 := c1.of_isCoprime_of_dvd_left hdZ
  have ce2 : IsCoprime ((e ^ 2 : ℕ) : ℤ) 2 := c2.of_isCoprime_of_dvd_left heZ
  have cde : IsCoprime ((d ^ 2 : ℕ) : ℤ) ((e ^ 2 : ℕ) : ℤ) :=
    (c3.of_isCoprime_of_dvd_left hdZ).of_isCoprime_of_dvd_right heZ
  have hdiff_d : ((d ^ 2 : ℕ) : ℤ) ∣ 2 * ((k : ℤ) - k') := by
    have := dvd_sub hdZ hdZ'
    convert this using 1; ring
  have hdiff_e : ((e ^ 2 : ℕ) : ℤ) ∣ 2 * ((k : ℤ) - k') := by
    have := dvd_sub heZ heZ'
    convert this using 1; ring
  have hd2 : ((d ^ 2 : ℕ) : ℤ) ∣ (k : ℤ) - k' := cd2.dvd_of_dvd_mul_left hdiff_d
  have he2 : ((e ^ 2 : ℕ) : ℤ) ∣ (k : ℤ) - k' := ce2.dvd_of_dvd_mul_left hdiff_e
  have hde : ((d ^ 2 * e ^ 2 : ℕ) : ℤ) ∣ (k : ℤ) - k' := by
    rw [Nat.cast_mul]; exact cde.mul_dvd hd2 he2
  exact (Nat.modEq_iff_dvd.2 hde).symm

theorem cnt_le_nat (d e K : ℕ) : cnt d e K ≤ K / (d ^ 2 * e ^ 2) + 1 := by
  apply card_le_of_mod_eq
  · intro k hk
    rw [mem_filter, mem_Icc] at hk
    exact hk.1.2
  · intro k hk k' hk'
    rw [mem_filter, mem_Icc] at hk hk'
    exact mod_eq_of_dvd hk.1.1 hk'.1.1 hk.2.1 hk.2.2 hk'.2.1 hk'.2.2

theorem cnt_le (d e K : ℕ) :
    (cnt d e K : ℝ) ≤ K * (1 / (d : ℝ) ^ 2 * (1 / (e : ℝ) ^ 2)) + 1 := by
  have h := cnt_le_nat d e K
  have h2 : ((K / (d ^ 2 * e ^ 2) : ℕ) : ℝ) ≤ (K : ℝ) / ((d ^ 2 * e ^ 2 : ℕ) : ℝ) := Nat.cast_div_le
  have h3 : (K : ℝ) / ((d ^ 2 * e ^ 2 : ℕ) : ℝ) = K * (1 / (d : ℝ) ^ 2 * (1 / (e : ℝ) ^ 2)) := by
    push_cast
    rw [one_div_mul_one_div, mul_one_div]
  calc (cnt d e K : ℝ) ≤ ((K / (d ^ 2 * e ^ 2) + 1 : ℕ) : ℝ) := by exact_mod_cast h
    _ = ((K / (d ^ 2 * e ^ 2) : ℕ) : ℝ) + 1 := by rw [Nat.cast_add, Nat.cast_one]
    _ ≤ _ := by rw [← h3]; linarith

theorem cnt_eq_zero_of_e {d e K : ℕ} (h : 2 * K + 1 < e ^ 2) : cnt d e K = 0 := by
  unfold cnt
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro k hk hke
  rw [mem_Icc] at hk
  have := Nat.le_of_dvd (by omega) hke.2
  omega

theorem cnt_eq_zero_of_d {d e K : ℕ} (h : 2 * K + 1 < d ^ 2) : cnt d e K = 0 := by
  unfold cnt
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro k hk hke
  rw [mem_Icc] at hk
  have := Nat.le_of_dvd (by omega) hke.1
  omega

theorem cnt_le_e (d e K : ℕ) :
    (cnt d e K : ℝ) ≤ K * (1 / (d : ℝ) ^ 2 * (1 / (e : ℝ) ^ 2)) + if e ^ 2 ≤ 2 * K + 1 then 1 else 0 := by
  split_ifs with h
  · exact cnt_le d e K
  · rw [cnt_eq_zero_of_e (by omega), Nat.cast_zero, add_zero]
    positivity

theorem cnt_le_d (d e K : ℕ) :
    (cnt d e K : ℝ) ≤ K * (1 / (d : ℝ) ^ 2 * (1 / (e : ℝ) ^ 2)) + if d ^ 2 ≤ 2 * K + 1 then 1 else 0 := by
  split_ifs with h
  · exact cnt_le d e K
  · rw [cnt_eq_zero_of_d (by omega), Nat.cast_zero, add_zero]
    positivity

theorem sum_ind_mul (d e K : ℕ) :
    ∑ k ∈ Icc 1 K, ind d (2 * k - 1) * ind e (2 * k + 1) = (cnt d e K : ℝ) := by
  unfold cnt ind
  rw [Finset.card_filter]
  push_cast
  refine Finset.sum_congr rfl fun k _ => ?_
  by_cases h1 : d ^ 2 ∣ 2 * k - 1 <;> by_cases h2 : e ^ 2 ∣ 2 * k + 1 <;> simp [h1, h2]

theorem sum_swap (I J : Finset ℕ) (K : ℕ) :
    ∑ k ∈ Icc 1 K, (∑ d ∈ I, ind d (2 * k - 1)) * (∑ e ∈ J, ind e (2 * k + 1)) =
      ∑ d ∈ I, ∑ e ∈ J, (cnt d e K : ℝ) := by
  simp_rw [Finset.sum_mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun e _ => sum_ind_mul d e K

theorem sum_inv_sq_Ioc {A : ℕ} (hA : 1 ≤ A) (B : ℕ) (hB : A ≤ B) :
    ∑ e ∈ Ioc A B, 1 / (e : ℝ) ^ 2 ≤ 1 / (A : ℝ) - 1 / (B : ℝ) := by
  induction B, hB using Nat.le_induction with
  | base => simp [Finset.Ioc_self]
  | succ B hAB ih =>
    rw [Finset.sum_Ioc_succ_top hAB]
    have hB1 : (1 : ℝ) ≤ B := by exact_mod_cast hA.trans hAB
    have hB0 : (0 : ℝ) < B := by linarith
    have e1 : 1 / (B : ℝ) - 1 / ((B : ℝ) + 1) = 1 / ((B : ℝ) * ((B : ℝ) + 1)) := by
      field_simp
      ring
    have e2 : 1 / ((B : ℝ) + 1) ^ 2 ≤ 1 / ((B : ℝ) * ((B : ℝ) + 1)) :=
      one_div_le_one_div_of_le (by positivity) (by nlinarith)
    push_cast
    linarith

theorem sum_inv_sq_Icc {D : ℕ} (hD : 1 ≤ D) : ∑ d ∈ Icc 1 D, 1 / (d : ℝ) ^ 2 ≤ 2 := by
  rw [Icc_one_eq_Ioc, ← Finset.sum_Ioc_consecutive _ (Nat.zero_le 1) hD]
  have h := sum_inv_sq_Ioc (le_refl 1) D hD
  have h1 : ∑ d ∈ (Ioc 0 1 : Finset ℕ), 1 / (d : ℝ) ^ 2 = 1 := by
    rw [show Ioc 0 1 = ({1} : Finset ℕ) by decide]
    simp
  have h2 : (0 : ℝ) ≤ 1 / (D : ℝ) := by positivity
  push_cast at h
  linarith

theorem card_sq_le (D M K : ℕ) :
    (((Ioc D M).filter (fun e => e ^ 2 ≤ 2 * K + 1)).card : ℝ) ≤ Real.sqrt (2 * K + 1) := by
  have hsub : (Ioc D M).filter (fun e => e ^ 2 ≤ 2 * K + 1) ⊆ Ioc 0 (Nat.sqrt (2 * K + 1)) := by
    intro e he
    rw [mem_filter, mem_Ioc] at he
    rw [mem_Ioc]
    exact ⟨by omega, Nat.le_sqrt'.2 he.2⟩
  have h1 := Finset.card_le_card hsub
  rw [Nat.card_Ioc, Nat.sub_zero] at h1
  have h2 : ((Nat.sqrt (2 * K + 1) : ℕ) : ℝ) ≤ Real.sqrt ((2 * K + 1 : ℕ) : ℝ) :=
    Real.nat_sqrt_le_real_sqrt
  push_cast at h2
  calc _ ≤ ((Nat.sqrt (2 * K + 1) : ℕ) : ℝ) := by exact_mod_cast h1
    _ ≤ _ := h2

/-- `μ(2k−1) μ(2k+1) = λλ · s_D s_D + λλ · (s_D t + t s)` for `1 ≤ k`, `2k + 1 ≤ M`. -/
theorem pointwise {D M k : ℕ} (hDM : D ≤ M) (hk : 1 ≤ k) (hkM : 2 * k + 1 ≤ M) :
    (ArithmeticFunction.moebius (2 * k - 1) : ℝ) * (ArithmeticFunction.moebius (2 * k + 1) : ℝ) =
      lamPair k * (sqSum (Icc 1 D) (2 * k - 1) * sqSum (Icc 1 D) (2 * k + 1)) +
      lamPair k * (sqSum (Icc 1 D) (2 * k - 1) * sqSum (Ioc D M) (2 * k + 1) +
          sqSum (Ioc D M) (2 * k - 1) * sqSum (Icc 1 M) (2 * k + 1)) := by
  have ha : 2 * k - 1 ≠ 0 := by omega
  have hb : 2 * k + 1 ≠ 0 := by omega
  rw [moebius_eq_liouville_mul ha, moebius_eq_liouville_mul hb,
    ← sqSum_full (n := 2 * k - 1) (M := M) (by omega) (by omega),
    ← sqSum_full (n := 2 * k + 1) (M := M) (by omega) hkM,
    sqSum_split hDM (2 * k - 1), sqSum_split hDM (2 * k + 1)]
  unfold lamPair
  ring

/-- The main term, sums swapped. -/
theorem main_term (D K : ℕ) :
    ∑ d ∈ Icc 1 D, ∑ e ∈ Icc 1 D,
        (ArithmeticFunction.moebius d : ℝ) * (ArithmeticFunction.moebius e : ℝ) * S d e K =
      ∑ k ∈ Icc 1 K, lamPair k * (sqSum (Icc 1 D) (2 * k - 1) * sqSum (Icc 1 D) (2 * k + 1)) := by
  have key : ∀ d e k : ℕ, (ArithmeticFunction.moebius d : ℝ) * (ArithmeticFunction.moebius e : ℝ) *
      (if d ^ 2 ∣ 2 * k - 1 ∧ e ^ 2 ∣ 2 * k + 1 then
        (ArithmeticFunction.liouville (2 * k - 1) : ℝ) * (ArithmeticFunction.liouville (2 * k + 1) : ℝ)
        else 0) =
      lamPair k * (sqInd d (2 * k - 1) * sqInd e (2 * k + 1)) := by
    intro d e k
    unfold sqInd lamPair
    by_cases h1 : d ^ 2 ∣ 2 * k - 1 <;> by_cases h2 : e ^ 2 ∣ 2 * k + 1 <;> simp [h1, h2]
    ring
  calc _ = ∑ d ∈ Icc 1 D, ∑ e ∈ Icc 1 D, ∑ k ∈ Icc 1 K,
        lamPair k * (sqInd d (2 * k - 1) * sqInd e (2 * k + 1)) := by
        refine Finset.sum_congr rfl fun d _ => Finset.sum_congr rfl fun e _ => ?_
        unfold S
        rw [Finset.sum_filter, Finset.mul_sum]
        exact Finset.sum_congr rfl fun k _ => key d e k
    _ = ∑ d ∈ Icc 1 D, ∑ k ∈ Icc 1 K, ∑ e ∈ Icc 1 D,
        lamPair k * (sqInd d (2 * k - 1) * sqInd e (2 * k + 1)) :=
        Finset.sum_congr rfl fun d _ => Finset.sum_comm
    _ = ∑ k ∈ Icc 1 K, ∑ d ∈ Icc 1 D, ∑ e ∈ Icc 1 D,
        lamPair k * (sqInd d (2 * k - 1) * sqInd e (2 * k + 1)) := Finset.sum_comm
    _ = _ := by
        refine Finset.sum_congr rfl fun k _ => ?_
        unfold sqSum
        rw [Finset.sum_mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun d _ => ?_
        rw [Finset.mul_sum]

end Truncation

open Truncation in
/-- **The truncation.** -/
theorem truncation (D : ℕ) (hD : 1 ≤ D) (K : ℕ) :
    |T K - ∑ d ∈ Icc 1 D, ∑ e ∈ Icc 1 D,
        (ArithmeticFunction.moebius d : ℝ) * (ArithmeticFunction.moebius e : ℝ) * S d e K| ≤
      4 * (K : ℝ) / D + 2 * ((D : ℝ) + 1) * Real.sqrt (2 * K + 1) := by
  set M := D + 2 * K + 1 with hM
  have hDM : D ≤ M := by omega
  have hT : T K = ∑ k ∈ Icc 1 K, lamPair k * (sqSum (Icc 1 D) (2 * k - 1) * sqSum (Icc 1 D) (2 * k + 1)) +
      ∑ k ∈ Icc 1 K, lamPair k * (sqSum (Icc 1 D) (2 * k - 1) * sqSum (Ioc D M) (2 * k + 1) +
          sqSum (Ioc D M) (2 * k - 1) * sqSum (Icc 1 M) (2 * k + 1)) := by
    unfold T
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [mem_Icc] at hk
    exact pointwise hDM hk.1 (by omega)
  rw [hT, main_term, add_sub_cancel_left]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have hterm : ∀ k ∈ Icc 1 K, |lamPair k * (sqSum (Icc 1 D) (2 * k - 1) * sqSum (Ioc D M) (2 * k + 1) +
        sqSum (Ioc D M) (2 * k - 1) * sqSum (Icc 1 M) (2 * k + 1))| ≤
      (∑ d ∈ Icc 1 D, ind d (2 * k - 1)) * (∑ e ∈ Ioc D M, ind e (2 * k + 1)) +
        ∑ d ∈ Ioc D M, ind d (2 * k - 1) * ind 1 (2 * k + 1) := by
    intro k hk
    rw [mem_Icc] at hk
    have hs : |sqSum (Icc 1 M) (2 * k + 1)| ≤ 1 := by
      rw [sqSum_full (by omega) (by omega)]
      split_ifs <;> simp
    have hlam : |lamPair k| ≤ 1 := abs_lamPair_le k
    have h1 := abs_sqSum_le (Icc 1 D) (2 * k - 1)
    have h2 := abs_sqSum_le (Ioc D M) (2 * k + 1)
    have h3 := abs_sqSum_le (Ioc D M) (2 * k - 1)
    have hind1 : ∀ d, ind d (2 * k - 1) * ind 1 (2 * k + 1) = ind d (2 * k - 1) := fun d => by
      simp [ind]
    simp_rw [hind1]
    rw [abs_mul]
    have hX : |sqSum (Icc 1 D) (2 * k - 1) * sqSum (Ioc D M) (2 * k + 1) +
        sqSum (Ioc D M) (2 * k - 1) * sqSum (Icc 1 M) (2 * k + 1)| ≤
        (∑ d ∈ Icc 1 D, ind d (2 * k - 1)) * (∑ e ∈ Ioc D M, ind e (2 * k + 1)) +
          ∑ d ∈ Ioc D M, ind d (2 * k - 1) := by
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_mul]
      refine add_le_add (mul_le_mul h1 h2 (abs_nonneg _) ((abs_nonneg _).trans h1)) ?_
      calc |sqSum (Ioc D M) (2 * k - 1)| * |sqSum (Icc 1 M) (2 * k + 1)|
          ≤ |sqSum (Ioc D M) (2 * k - 1)| * 1 := mul_le_mul_of_nonneg_left hs (abs_nonneg _)
        _ = |sqSum (Ioc D M) (2 * k - 1)| := mul_one _
        _ ≤ _ := h3
    calc |lamPair k| * |sqSum (Icc 1 D) (2 * k - 1) * sqSum (Ioc D M) (2 * k + 1) +
        sqSum (Ioc D M) (2 * k - 1) * sqSum (Icc 1 M) (2 * k + 1)|
        ≤ 1 * |sqSum (Icc 1 D) (2 * k - 1) * sqSum (Ioc D M) (2 * k + 1) +
          sqSum (Ioc D M) (2 * k - 1) * sqSum (Icc 1 M) (2 * k + 1)| :=
          mul_le_mul_of_nonneg_right hlam (abs_nonneg _)
      _ ≤ _ := by rw [one_mul]; exact hX
  refine (Finset.sum_le_sum hterm).trans ?_
  have hsecond : ∑ k ∈ Icc 1 K, ∑ d ∈ Ioc D M, ind d (2 * k - 1) * ind 1 (2 * k + 1) =
      ∑ d ∈ Ioc D M, (cnt d 1 K : ℝ) := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun d _ => sum_ind_mul d 1 K
  rw [Finset.sum_add_distrib, sum_swap, hsecond]
  -- the two counts
  set C : ℝ := ∑ e ∈ Ioc D M, (if e ^ 2 ≤ 2 * K + 1 then (1 : ℝ) else 0) with hC
  set A : ℝ := ∑ d ∈ Icc 1 D, 1 / (d : ℝ) ^ 2 with hA
  set B : ℝ := ∑ e ∈ Ioc D M, 1 / (e : ℝ) ^ 2 with hB
  have herr1 : ∑ d ∈ Icc 1 D, ∑ e ∈ Ioc D M, (cnt d e K : ℝ) ≤ K * (A * B) + D * C := by
    calc _ ≤ ∑ d ∈ Icc 1 D, ∑ e ∈ Ioc D M,
          ((K : ℝ) * (1 / (d : ℝ) ^ 2 * (1 / (e : ℝ) ^ 2)) + if e ^ 2 ≤ 2 * K + 1 then (1 : ℝ) else 0) :=
          Finset.sum_le_sum fun d _ => Finset.sum_le_sum fun e _ => cnt_le_e d e K
      _ = ∑ d ∈ Icc 1 D, ∑ e ∈ Ioc D M, (K : ℝ) * (1 / (d : ℝ) ^ 2 * (1 / (e : ℝ) ^ 2)) +
          ∑ d ∈ Icc 1 D, C := by
          rw [← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun d _ => Finset.sum_add_distrib
      _ = _ := by
          congr 1
          · rw [hA, hB, Finset.sum_mul_sum, Finset.mul_sum]
            exact Finset.sum_congr rfl fun d _ => by rw [Finset.mul_sum]
          · rw [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]
  have herr2 : ∑ d ∈ Ioc D M, (cnt d 1 K : ℝ) ≤ K * B + C := by
    calc _ ≤ ∑ d ∈ Ioc D M,
          ((K : ℝ) * (1 / (d : ℝ) ^ 2 * (1 / ((1 : ℕ) : ℝ) ^ 2)) +
            if d ^ 2 ≤ 2 * K + 1 then (1 : ℝ) else 0) :=
          Finset.sum_le_sum fun d _ => cnt_le_d d 1 K
      _ = _ := by
          rw [Finset.sum_add_distrib, hB, Finset.mul_sum]
          congr 1
          exact Finset.sum_congr rfl fun d _ => by simp
  have hA2 : A ≤ 2 := sum_inv_sq_Icc hD
  have hA0 : 0 ≤ A := Finset.sum_nonneg fun d _ => by positivity
  have hB0 : 0 ≤ B := Finset.sum_nonneg fun e _ => by positivity
  have hBD : B ≤ 1 / D := by
    have := sum_inv_sq_Ioc hD M hDM
    have : (0 : ℝ) ≤ 1 / (M : ℝ) := by positivity
    linarith
  have hCs : C ≤ Real.sqrt (2 * K + 1) := by
    rw [hC, Finset.sum_boole]
    exact card_sq_le D M K
  have hC0 : 0 ≤ C := Finset.sum_nonneg fun e _ => by split_ifs <;> norm_num
  have hK0 : (0 : ℝ) ≤ K := Nat.cast_nonneg K
  have hD1 : (1 : ℝ) ≤ D := by exact_mod_cast hD
  have hsq0 : 0 ≤ Real.sqrt (2 * K + 1) := Real.sqrt_nonneg _
  have hq : (K : ℝ) / D = K * (1 / D) := by ring
  have hq0 : 0 ≤ (K : ℝ) * (1 / D) := by positivity
  have P1 : (K : ℝ) * (A * B) ≤ 2 * ((K : ℝ) * (1 / D)) := by
    have : A * B ≤ 2 * (1 / D) := mul_le_mul hA2 hBD hB0 (by norm_num)
    nlinarith
  have P2 : (K : ℝ) * B ≤ (K : ℝ) * (1 / D) := mul_le_mul_of_nonneg_left hBD hK0
  have P3 : (D : ℝ) * C ≤ D * Real.sqrt (2 * K + 1) := mul_le_mul_of_nonneg_left hCs (by positivity)
  have hgoal : 4 * (K : ℝ) / D = 4 * ((K : ℝ) * (1 / D)) := by ring
  rw [hgoal]
  nlinarith

end RH.TwinParity

#print axioms RH.TwinParity.truncation
