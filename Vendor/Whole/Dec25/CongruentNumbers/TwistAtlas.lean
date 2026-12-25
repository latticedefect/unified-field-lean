import Mathlib
import OAI.NumberTheory.RankCircuits.XL.Classic.Song
import OAI.NumberTheory.RankCircuits.XL.Classic.Notes
import OAI.NumberTheory.RankCircuits.XL.North.Prime
import Vendor.Whole.Dec25.CongruentNumbers.Local
import Vendor.Whole.Dec25.CongruentNumbers.Character

/-!
# The Euler data of `y² = x³ − x`, twisted by `(· / D)`

`twistAtlas A D`: the Euler data of OpenAI's `Atlas` `A` twisted by the Jacobi symbol `(· / D)`, with good primes those of
`A` not dividing `D` and traces `(q/D) a_q`. Its prime-power coefficients are `(q/D)^k` times those of `A` (`pp_twist`, by
the two-term recursion), so by OpenAI's `coeff_pp` and `coeff_mul` its coefficients are `(n/D) aₙ` (`coeff_twist`), that
is `χ̄(n) aₙ` for `χ = jacobiChar D` (`tune_twist`).

**`twistAtlas_poly`**: if `A` carries the local polynomials of `y² = x³ − x` at every prime, and `d ≡ 1 mod 4` is
squarefree, then `twistAtlas A |d|` carries those of `y² = x³ − d²x` at every prime: `1` at `p ∣ 2d`, and
`1 − (d/p) a_p X + pX²` elsewhere, with `(d/p) = (p/|d|)` by reciprocity (`jacobiSym_disc`).
-/

set_option autoImplicit false

open WeierstrassCurve OAI.NumberTheory.RankCircuits.XL.Classic IsLocalRing Polynomial
open scoped OAI.NumberTheory.RankCircuits.XL

namespace RH.CongruentNumber

/-- The Euler data of `A` twisted by `(· / D)`. -/
def twistAtlas (A : Atlas) (D : ℕ) (hD : D ≠ 0) : Atlas where
  good q := A.good q ∧ ¬ (q : ℕ) ∣ D
  trace q := jacobiSym q D * A.trace q
  often := by
    refine A.often.and ?_
    have hfin : {q : Nat.Primes | (q : ℕ) ∣ D}.Finite :=
      ((D.divisors.finite_toSet).preimage Subtype.val_injective.injOn).subset
        fun q hq => by simp [Nat.mem_divisors, hD]; exact hq
    simpa [Filter.eventually_cofinite] using hfin
  hasse q := by
    have h := A.hasse q
    rcases jacobiSym.trichotomy (q : ℤ) D with h0 | h0 | h0 <;> rw [h0] <;> nlinarith [sq_nonneg (A.trace q)]
  bad q hq := by
    by_cases hg : A.good q
    · have hqD : (q : ℕ) ∣ D := by simpa [hg] using hq
      have : jacobiSym q D = 0 := by
        have : NeZero D := ⟨hD⟩
        rw [jacobiSym.eq_zero_iff_not_coprime, Int.gcd_natCast_natCast]
        exact fun hc => q.2.one_lt.ne' (Nat.Coprime.eq_one_of_dvd hc hqD)
      simp [this]
    · rw [abs_mul]
      have h1 := A.bad q hg
      have h2 : |jacobiSym q D| ≤ 1 := by
        rcases jacobiSym.trichotomy (q : ℤ) D with h | h | h <;> rw [h] <;> norm_num
      calc |jacobiSym q D| * |A.trace q| ≤ 1 * 1 := mul_le_mul h2 h1 (abs_nonneg _) zero_le_one
        _ = 1 := one_mul 1

theorem jacobiSym_prime_eq_zero {D : ℕ} (hD : D ≠ 0) {q : Nat.Primes} (h : (q : ℕ) ∣ D) :
    jacobiSym q D = 0 := by
  have : NeZero D := ⟨hD⟩
  rw [jacobiSym.eq_zero_iff_not_coprime, Int.gcd_natCast_natCast]
  exact fun hc => q.2.one_lt.ne' (Nat.Coprime.eq_one_of_dvd hc h)

theorem jacobiSym_prime_sq {D : ℕ} {q : Nat.Primes} (h : ¬ (q : ℕ) ∣ D) : jacobiSym q D ^ 2 = 1 := by
  apply jacobiSym.sq_one
  rw [Int.gcd_natCast_natCast]
  exact (Nat.Prime.coprime_iff_not_dvd q.2).2 h

/-- **The twist of the prime-power coefficients**: `ppᵈ_q(k) = (q/D)^k pp_q(k)`. -/
theorem pp_twist (A : Atlas) {D : ℕ} (hD : D ≠ 0) (q : Nat.Primes) (k : ℕ) :
    (twistAtlas A D hD).pp q k = jacobiSym q D ^ k * A.pp q k := by
  by_cases hq : (q : ℕ) ∣ D
  · have hJ := jacobiSym_prime_eq_zero hD hq
    have hdet : (twistAtlas A D hD).det q = 0 := by
      simp [Atlas.det, twistAtlas, hq]
    have htr : (twistAtlas A D hD).trace q = 0 := by simp [twistAtlas, hJ]
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      match k, ih with
      | 0, _ => simp [Atlas.pp]
      | 1, _ => simp [Atlas.pp, htr, hJ]
      | k + 2, ih => simp [Atlas.pp, htr, hdet, hJ]
  · have hJ2 := jacobiSym_prime_sq hq
    have hdet : (twistAtlas A D hD).det q = A.det q := by
      by_cases hg : A.good q <;> simp [Atlas.det, twistAtlas, hq, hg]
    have htr : (twistAtlas A D hD).trace q = jacobiSym q D * A.trace q := rfl
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      match k, ih with
      | 0, _ => simp [Atlas.pp]
      | 1, _ => simp [Atlas.pp, htr]
      | k + 2, ih =>
        simp only [Atlas.pp]
        rw [ih (k + 1) (by omega), ih k (by omega), htr, hdet]
        linear_combination (A.det q * jacobiSym q D ^ k * A.pp q k) * hJ2

/-- **The twisted coefficients**: `aᵈₙ = (n/D) aₙ`. -/
theorem coeff_twist (A : Atlas) {D : ℕ} (hD : D ≠ 0) (n : ℕ) :
    (twistAtlas A D hD).coeff n = jacobiSym n D * A.coeff n := by
  induction n using Nat.recOnPosPrimePosCoprime with
  | prime_pow p k hp hk =>
    let q : Nat.Primes := ⟨p, hp⟩
    have h1 : (twistAtlas A D hD).coeff (q.val ^ k) = (twistAtlas A D hD).pp q k :=
      (twistAtlas A D hD).coeff_pp q k
    have h2 : A.coeff (q.val ^ k) = A.pp q k := A.coeff_pp q k
    change (twistAtlas A D hD).coeff (q.val ^ k) = jacobiSym ((q.val ^ k : ℕ) : ℤ) D * A.coeff (q.val ^ k)
    rw [h1, h2, pp_twist]
    push_cast
    rw [jacobiSym.pow_left]
  | zero => simp
  | one => simp [jacobiSym.one_left]
  | coprime a b _ _ hab iha ihb =>
    rw [Atlas.coeff_mul _ hab, Atlas.coeff_mul _ hab, iha, ihb]
    push_cast
    rw [jacobiSym.mul_left]
    ring

/-- The twisted coefficients as `χ̄(n) aₙ`, `χ = (· / D)`. -/
theorem tune_twist (A : Atlas) {D : ℕ} (hD1 : 1 < D) (n : ℕ) :
    (twistAtlas A D (by omega)).tune n = (jacobiChar D hD1)⁻¹ (n : ZMod D) * A.tune n := by
  rw [jacobiChar_inv, jacobiChar_natCast, Atlas.tune, Atlas.tune, coeff_twist]
  push_cast; rfl

theorem poly_coeff_one (a b : ℤ) : (1 - C a * X + C b * X ^ 2 : ℤ[X]).coeff 1 = -a := by
  rw [coeff_add, coeff_sub, coeff_one, coeff_C_mul_X, coeff_C_mul, coeff_X_pow]; simp

theorem poly_coeff_two (a b : ℤ) : (1 - C a * X + C b * X ^ 2 : ℤ[X]).coeff 2 = b := by
  rw [coeff_add, coeff_sub, coeff_one, coeff_C_mul_X, coeff_C_mul, coeff_X_pow]; simp

/-- **The twisted atlas carries the local polynomials of `y² = x³ − d²x`** at every prime, when `A` carries those of
`y² = x³ − x` and `d ≡ 1 mod 4` is squarefree. -/
theorem twistAtlas_poly {d : ℤ} (hd1 : d % 4 = 1) (hd0 : d ≠ 0) (hsq : Squarefree d) {A : Atlas}
    (hA : ∀ q : Nat.Primes, ((cn 1).baseChange (Padic q.val)).localPolynomial (PadicInt q.val) = A.poly q)
    (q : Nat.Primes) :
    ((cn d).baseChange (Padic q.val)).localPolynomial (PadicInt q.val) =
      (twistAtlas A d.natAbs (Int.natAbs_ne_zero.2 hd0)).poly q := by
  have hodd : Odd d := Int.odd_iff.2 (by omega)
  have hD : d.natAbs ≠ 0 := Int.natAbs_ne_zero.2 hd0
  have hA' := hA q
  by_cases hq : ((q : ℕ) : ℤ) ∣ 2 * d
  · rw [localPolynomial_cn_bad q hd0 hodd hsq hq]
    have htr : (twistAtlas A d.natAbs hD).trace q = 0 ∧ ¬ (twistAtlas A d.natAbs hD).good q := by
      by_cases hqD : (q : ℕ) ∣ d.natAbs
      · exact ⟨by simp [twistAtlas, jacobiSym_prime_eq_zero hD hqD], fun h => h.2 hqD⟩
      · have hq2 : ((q : ℕ) : ℤ) ∣ 2 := by
          rcases (Nat.prime_iff_prime_int.1 q.2).dvd_or_dvd hq with h | h
          · exact h
          · exact absurd (Int.natCast_dvd.1 (Int.dvd_natAbs.2 h)) hqD
        rw [localPolynomial_cn_bad q one_ne_zero odd_one squarefree_one (dvd_mul_of_dvd_left hq2 1)] at hA'
        have ht : A.trace q = 0 := by
          have := congrArg (fun P : ℤ[X] => P.coeff 1) hA'
          simp only [Atlas.poly, poly_coeff_one, coeff_one] at this
          simp at this; linarith
        have hdet : A.det q = 0 := by
          have := congrArg (fun P : ℤ[X] => P.coeff 2) hA'
          simp only [Atlas.poly, poly_coeff_two, coeff_one] at this
          simpa using this.symm
        have hg : ¬ A.good q := by
          intro hg; simp [Atlas.det, hg] at hdet; exact q.2.ne_zero (by exact_mod_cast hdet)
        exact ⟨by simp [twistAtlas, ht], fun h => hg h.1⟩
    simp [Atlas.poly, Atlas.det, htr.1, htr.2]
  · have hq1 : ¬ ((q : ℕ) : ℤ) ∣ 2 * 1 := fun h => hq (dvd_mul_of_dvd_left (by simpa using h) d)
    rw [localPolynomial_cn_good q hd0 hq]
    rw [localPolynomial_cn_good q one_ne_zero hq1] at hA'
    have ht : A.trace q = traceOf ((cnModel q 1).map (residue ℤ_[q])) := by
      have := congrArg (fun P : ℤ[X] => P.coeff 1) hA'
      simp only [Atlas.poly, poly_coeff_one] at this
      linarith
    have hdet : A.det q = q := by
      have := congrArg (fun P : ℤ[X] => P.coeff 2) hA'
      simp only [Atlas.poly, poly_coeff_two] at this
      exact this.symm
    have hg : A.good q := by
      by_contra hg; simp [Atlas.det, hg] at hdet; exact q.2.ne_zero (by exact_mod_cast hdet.symm)
    have hqD : ¬ (q : ℕ) ∣ d.natAbs :=
      fun h => hq (dvd_mul_of_dvd_right (Int.natAbs_dvd_natAbs.1 (by simpa using h)) 2)
    have hqodd : Odd (q : ℕ) := q.2.odd_of_ne_two (by rintro h; exact hq (by rw [h]; exact dvd_mul_right 2 d))
    rw [traceOf_cnModel q d hq, jacobiSym.legendreSym.to_jacobiSym, jacobiSym_disc hd1 hqodd, ← ht]
    simp [Atlas.poly, Atlas.det, twistAtlas, hg, hqD]

/-- At every odd prime `y² = x³ − x` has good reduction, so the atlas carrying its local polynomials is good there. -/
theorem good_of_odd {A : Atlas}
    (hA : ∀ q : Nat.Primes, ((cn 1).baseChange (Padic q.val)).localPolynomial (PadicInt q.val) = A.poly q)
    {q : Nat.Primes} (hq : (q : ℕ) ≠ 2) : A.good q := by
  have hq1 : ¬ ((q : ℕ) : ℤ) ∣ 2 * 1 := by
    intro h
    have : (q : ℕ) ∣ 2 := by exact_mod_cast (by simpa using h : ((q : ℕ) : ℤ) ∣ 2)
    exact hq ((Nat.prime_dvd_prime_iff_eq q.2 Nat.prime_two).1 this)
  have hA' := hA q
  rw [localPolynomial_cn_good q one_ne_zero hq1] at hA'
  have hdet : A.det q = q := by
    have := congrArg (fun P : ℤ[X] => P.coeff 2) hA'
    simp only [Atlas.poly, poly_coeff_two] at this
    exact this.symm
  by_contra hg; simp [Atlas.det, hg] at hdet; exact q.2.ne_zero (by exact_mod_cast hdet.symm)

end RH.CongruentNumber
