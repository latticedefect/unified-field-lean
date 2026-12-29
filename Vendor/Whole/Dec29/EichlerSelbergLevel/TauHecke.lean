import Vendor.Whole.Dec18.TurokCmHartnollMp.DeltaEuler

/-!
# The Hecke relation for `τ` at every pair `(n, N)`: `τ(n)τ(N) = Σ_{d ∣ (n, N)} d¹¹ τ(nN/d²)`

From the record's `RH.HeckeTau.tau_prime_pow` (`τ(p^e)` are the coefficients of `1/(1 − τ(p)X + p¹¹X²)`) and
`RH.HeckeTau.tau_mul_of_coprime` (Mordell):

* `eulerCoeff_mul`: for the recursion `e_{m+2} = t e_{m+1} − d e_m`, `e_k e_e = Σ_{j ≤ k} d^j e_{k+e−2j}` (`k ≤ e`), the
  Clebsch–Gordan rule of `SU(2)` characters, by two-step induction from `t e_m = e_{m+1} + d e_{m−1}`;
* `tau_prime_pow_mul`: `τ(p^k)τ(p^e) = Σ_{j ≤ min(k, e)} p^{11j} τ(p^{k+e−2j})`;
* **`tau_hecke`**: `τ(n)τ(N) = Σ_{d ∣ gcd(n, N)} d¹¹ τ(nN/d²)` for all `n, N ≥ 1`, by strong induction on `n`, splitting off
  the full power of the least prime of `n` from both `n` and `N`.
-/

set_option autoImplicit false

noncomputable section

namespace RH.EichlerSelbergLevel

open RH.HeckeTau OAI.NumberTheory.Transcendence.Modularity

/-- `t e_m = e_{m+1} + d e_{m−1}` for `m ≥ 1`. -/
theorem eulerCoeff_pieri {R : Type*} [CommRing R] (t d : R) {m : ℕ} (hm : 1 ≤ m) :
    t * eulerCoeff t d m = eulerCoeff t d (m + 1) + d * eulerCoeff t d (m - 1) := by
  obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
  rw [show m' + 1 + 1 = m' + 2 by ring, eulerCoeff_add_two, show m' + 1 - 1 = m' by omega]
  ring

/-- **The Clebsch–Gordan rule**: `e_k e_e = Σ_{j ≤ k} d^j e_{k+e−2j}` for `k ≤ e`. -/
theorem eulerCoeff_mul {R : Type*} [CommRing R] (t d : R) (k : ℕ) :
    ∀ e, k ≤ e → eulerCoeff t d k * eulerCoeff t d e =
      ∑ j ∈ Finset.range (k + 1), d ^ j * eulerCoeff t d (k + e - 2 * j) := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro e hke
    rcases k with _ | _ | k
    · simp [eulerCoeff_zero]
    · rw [eulerCoeff_one, eulerCoeff_pieri t d (by omega : 1 ≤ e), Finset.sum_range_succ, Finset.sum_range_one]
      rw [show 0 + 1 + e - 2 * 0 = e + 1 by omega, show 0 + 1 + e - 2 * 1 = e - 1 by omega]
      ring
    · have h1 := ih (k + 1) (by omega) e (by omega)
      have h0 := ih k (by omega) e (by omega)
      rw [eulerCoeff_add_two, sub_mul, mul_assoc, mul_assoc, h1, h0, Finset.mul_sum, Finset.mul_sum]
      -- `t e_{k+1+e−2j} = e_{k+2+e−2j} + d e_{k+e−2j}`
      have hp : ∀ j ∈ Finset.range (k + 1 + 1), t * (d ^ j * eulerCoeff t d (k + 1 + e - 2 * j)) =
          d ^ j * eulerCoeff t d (k + 2 + e - 2 * j) + d ^ (j + 1) * eulerCoeff t d (k + e - 2 * j) := by
        intro j hj
        have hj' := Finset.mem_range.1 hj
        rw [mul_left_comm, eulerCoeff_pieri t d (by omega), show k + 1 + e - 2 * j + 1 = k + 2 + e - 2 * j by omega,
          show k + 1 + e - 2 * j - 1 = k + e - 2 * j by omega]
        ring
      rw [Finset.sum_congr rfl hp, Finset.sum_add_distrib, Finset.sum_range_succ (fun j => d ^ (j + 1) * _)]
      rw [Finset.sum_range_succ (fun j => d ^ j * eulerCoeff t d (k + 1 + 1 + e - 2 * j)) (k + 1 + 1)]
      have hs : ∀ j ∈ Finset.range (k + 1), d * (d ^ j * eulerCoeff t d (k + e - 2 * j)) =
          d ^ (j + 1) * eulerCoeff t d (k + e - 2 * j) := fun j _ => by ring
      rw [Finset.sum_congr rfl hs]
      have hsum : ∑ j ∈ Finset.range (k + 1 + 1), d ^ j * eulerCoeff t d (k + 2 + e - 2 * j) =
          ∑ j ∈ Finset.range (k + 1 + 1), d ^ j * eulerCoeff t d (k + 1 + 1 + e - 2 * j) := by
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [show k + 2 + e - 2 * j = k + 1 + 1 + e - 2 * j by omega]
      rw [hsum, show k + e - 2 * (k + 1) = k + 1 + 1 + e - 2 * (k + 1 + 1) by omega]
      ring

/-- `τ(p^k)τ(p^e) = Σ_{j ≤ min(k, e)} p^{11j} τ(p^{k+e−2j})`. -/
theorem tau_prime_pow_mul (p : Nat.Primes) (k e : ℕ) :
    tau (p.val ^ k) * tau (p.val ^ e) =
      ∑ j ∈ Finset.range (min k e + 1), ((p : ℂ) ^ 11) ^ j * tau (p.val ^ (k + e - 2 * j)) := by
  simp only [tau_prime_pow]
  rcases le_total k e with h | h
  · rw [min_eq_left h, eulerCoeff_mul _ _ k e h]
  · rw [min_eq_right h, mul_comm, eulerCoeff_mul _ _ e k h]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [add_comm e k]

/-- `p^a ∣ n` and `y ∣ g` with `g` coprime to `p`: the coprime factorization of a divisor of `p^a g`. -/
theorem sum_divisors_prime_pow_mul {p : ℕ} (hp : p.Prime) (a g : ℕ) (hg : Nat.Coprime p g) (f : ℕ → ℂ) :
    ∑ d ∈ (p ^ a * g).divisors, f d = ∑ i ∈ Finset.range (a + 1), ∑ y ∈ g.divisors, f (p ^ i * y) := by
  rw [Nat.divisors_mul, Finset.mul_def, Finset.sum_image (Nat.Coprime.mul_injOn_divisors (Nat.Coprime.pow_left a hg)),
    Finset.sum_product, Nat.sum_divisors_prime_pow hp]

/-- **The Hecke relation for `τ`**: `τ(n)τ(N) = Σ_{d ∣ gcd(n, N)} d¹¹ τ(nN/d²)`, for all `n, N ≥ 1`. -/
theorem tau_hecke (n : ℕ) : ∀ N : ℕ, 0 < n → 0 < N →
    tau n * tau N = ∑ d ∈ (Nat.gcd n N).divisors, (d : ℂ) ^ 11 * tau (n * N / d ^ 2) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro N hn hN
    rcases Nat.lt_or_ge 1 n with hn1 | hn1
    swap
    · have : n = 1 := by omega
      subst this
      simp [tau_one]
    -- the least prime of `n`, to its full power, in `n` and in `N`
    set p := n.minFac with hpdef
    have hp : p.Prime := Nat.minFac_prime (by omega)
    set k := n.factorization p with hk
    set e := N.factorization p with he
    set m := n / p ^ k with hm
    set M := N / p ^ e with hM
    have hn0 : n ≠ 0 := by omega
    have hN0 : N ≠ 0 := by omega
    have hnm : p ^ k * m = n := Nat.ordProj_mul_ordCompl_eq_self n p
    have hNM : p ^ e * M = N := Nat.ordProj_mul_ordCompl_eq_self N p
    have hcm : Nat.Coprime p m := Nat.coprime_ordCompl hp hn0
    have hcM : Nat.Coprime p M := Nat.coprime_ordCompl hp hN0
    have hm0 : 0 < m := Nat.ordCompl_pos p hn0
    have hM0 : 0 < M := Nat.ordCompl_pos p hN0
    have hk1 : 1 ≤ k := by
      rw [hk]
      exact (hp.dvd_iff_one_le_factorization hn0).1 (Nat.minFac_dvd n)
    have hmn : m < n := by
      rw [← hnm]
      have : 2 ≤ p ^ k := le_trans hp.two_le (Nat.le_self_pow (by omega) p)
      nlinarith
    -- `gcd(n, N) = p^{min(k, e)} gcd(m, M)`
    have hgcd : Nat.gcd n N = p ^ (min k e) * Nat.gcd m M := by
      rw [← hnm, ← hNM, Nat.Coprime.gcd_mul _ (Nat.Coprime.pow_left e hcM),
        Nat.Coprime.gcd_mul_right_cancel (p ^ k) (Nat.Coprime.pow_left e hcm).symm,
        Nat.Coprime.gcd_mul_left_cancel m (Nat.Coprime.pow_left k hcM)]
      congr 1
      rcases le_total k e with h | h
      · rw [min_eq_left h, Nat.gcd_eq_left (Nat.pow_dvd_pow p h)]
      · rw [min_eq_right h, Nat.gcd_eq_right (Nat.pow_dvd_pow p h)]
    have hcg : Nat.Coprime p (Nat.gcd m M) := Nat.Coprime.coprime_dvd_right (Nat.gcd_dvd_left m M) hcm
    rw [hgcd, sum_divisors_prime_pow_mul hp _ _ hcg]
    -- each term factors
    have hcmM : Nat.Coprime p (m * M) := Nat.Coprime.mul_right hcm hcM
    have hterm : ∀ i ∈ Finset.range (min k e + 1), ∀ y ∈ (Nat.gcd m M).divisors,
        ((p ^ i * y : ℕ) : ℂ) ^ 11 * tau (n * N / (p ^ i * y) ^ 2) =
          (((p : ℂ) ^ 11) ^ i * tau (p ^ (k + e - 2 * i))) * ((y : ℂ) ^ 11 * tau (m * M / y ^ 2)) := by
      intro i hi y hy
      have hi' : i ≤ min k e := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
      have hyg : y ∣ Nat.gcd m M := Nat.dvd_of_mem_divisors hy
      have hy2 : y ^ 2 ∣ m * M := by
        rw [sq]; exact Nat.mul_dvd_mul (hyg.trans (Nat.gcd_dvd_left m M)) (hyg.trans (Nat.gcd_dvd_right m M))
      have hp2 : p ^ (2 * i) ∣ p ^ (k + e) := Nat.pow_dvd_pow p (by omega)
      have hsplit : n * N / (p ^ i * y) ^ 2 = p ^ (k + e - 2 * i) * (m * M / y ^ 2) := by
        rw [← hnm, ← hNM, show p ^ k * m * (p ^ e * M) = p ^ (k + e) * (m * M) by ring,
          show (p ^ i * y) ^ 2 = p ^ (2 * i) * y ^ 2 by ring, ← Nat.div_mul_div_comm hp2 hy2,
          Nat.pow_div (by omega) hp.pos]
      have hcop : Nat.Coprime (p ^ (k + e - 2 * i)) (m * M / y ^ 2) :=
        Nat.Coprime.pow_left _ (Nat.Coprime.coprime_dvd_right (Nat.div_dvd_of_dvd hy2) hcmM)
      rw [hsplit, tau_mul_of_coprime hcop]
      push_cast
      ring
    rw [Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl (hterm i hi), ← Finset.sum_mul_sum]
    rw [← ih m hmn M hm0 hM0]
    have hpp : ((⟨p, hp⟩ : Nat.Primes) : ℕ) = p := rfl
    have hpk := tau_prime_pow_mul ⟨p, hp⟩ k e
    simp only at hpk
    rw [← hpk, ← hnm, ← hNM, tau_mul_of_coprime (Nat.Coprime.pow_left k hcm),
      tau_mul_of_coprime (Nat.Coprime.pow_left e hcM)]
    ring

end RH.EichlerSelbergLevel
