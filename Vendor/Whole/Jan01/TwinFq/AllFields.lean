import Vendor.Whole.Jan01.TwinFq.VacuumCircle
import Mathlib.NumberTheory.LucasPrimality

/-!
# For all `N`: a twin prime pair is exactly a pair on which every quadratic field reads Frobenius as its symbol

Tom, 2027-01-01: "can you prove for all z", "the cycles continue we have for all N".

Joins 860 and 866 read a twin pair on two fields (`√2`, `√−2`), then on the seven quadratic fields of `ℚ(ζ₂₄)`, then on the points
`x₂`, `x₃`, `x₅` of `ℤ_N`. Here every `N` at once.

## Used by name

* `RH.TwinPrime.no_polynomial_character` (`Dec30/TwinPrime/FrickeCharacter.lean`): no character of a fixed modulus gives `μ(m² − 1)`;
  so no finite set of fields decides a twin pair. This file is the other half: all of them together do.
* `RH.TwinFq.twin_frobenius_signs` (`TwoFields.lean`): the law below at `N = 2` and `N = −2`. Checked in numbers earlier today: those
  two alone hold at every twin prime pair below 200,000 and also at 25 pairs that are not prime (the first is `561, 563`).
* `RH.TwinFq.BisectorPoint`, `bisectorPoint_iff_jacobi`, `split_circle` (`VacuumCircle.lean`).
* `RH.SpinningTop.one_era`, `cycle_holes` (`Dec31/SpinningTop/CycleHoles.lean`): for every `n` the one-era cycle `(n 1; 1 0)` has its
  holes over the primes of `n`; `moebius_eq_rank` (`TwinRule.lean`): for every `n`, `μ(n) μ(n + 2)` is minus the rank parity of the
  epoch at `u = n/2`. Read whole; both take `n` as given.
* Mathlib: `legendreSym.eq_pow` (Euler's criterion), `lucas_primality_iff`.

## Here

* **`exists_euler_witness`**: an odd `n > 1` that is not prime has an `a` with `a^{(n−1)/2} ≢ (a/n) (mod n)`.
* **`prime_iff_euler_all`**: an odd `n > 1` is prime exactly when `a^{(n−1)/2} ≡ (a/n) (mod n)` for every integer `a` (Solovay and
  Strassen's criterion): Frobenius on `ℚ(√a)` is read off as the Jacobi symbol, in every field.
* **`twin_iff_all_fields`**: odd `n > 1`: `n` and `n + 2` are twin primes exactly when for every `a` both
  `a^{(n−1)/2} ≡ (a/n) (mod n)` and `a^{(n+1)/2} ≡ (a/(n + 2)) (mod n + 2)`.
* **`twin_shares_iff`**: for every `N` with `2 ≤ N < p`, the twins share the point `x_N` of `ℤ_N` exactly when `N` has Jacobi symbol
  `+1` modulo `p(p + 2) = K² − 1`.
* **`upper_twin_iff_cycle`**: `K + 1` is prime exactly when `ℤ/(K + 1)` has a cycle of exact length `K` (Lucas): the split circle of
  `split_circle`, as a criterion.

**What it teaches.** A fixed field, or any finite set of them, cannot tell a twin pair from an impostor
(`no_polynomial_character`; `561, 563` pass at `√2` and `√−2`). All fields together can: the pair is prime exactly when Euler's
criterion holds in every `ℚ(√a)` at both members. So the twin prime statement is: there are infinitely many odd `n` at which every
quadratic field reads Frobenius as its symbol, at `n` and at `n + 2`.

**Not here.** That there are infinitely many such `n`: `RH.TwinPrime.TwinPrimeStatement`. The criterion tests a given `n`; it does
not produce one. The matching criterion for the lower twin by the compact circle (a cycle of exact length `K` among the norm-one
elements modulo `K − 1`).

**Triviality check.** `prime_iff_euler_all` is a classical theorem (Solovay–Strassen 1977); its proof here is the standard one, a
non-residue at one prime glued to `1` at the rest, and `1 + n/p` when `p² ∣ n`. The rest are restatements through it.
-/

set_option autoImplicit false

noncomputable section

namespace RH.TwinFq

/-- In a commutative ring, `(1 + t)^k = 1 + k t` when `t² = 0`. -/
theorem one_add_pow_of_sq_zero {R : Type*} [CommRing R] {t : R} (ht : t * t = 0) (k : ℕ) : (1 + t) ^ k = 1 + k * t := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, ih]
    push_cast
    linear_combination (k : R) * ht

/-- **A composite odd number fails Euler's criterion in some field**: for odd `n > 1` not prime there is an `a` with
`a^{(n−1)/2} ≢ (a/n) (mod n)`. -/
theorem exists_euler_witness {n : ℕ} (hodd : Odd n) (h1 : 1 < n) (hnp : ¬ n.Prime) :
    ∃ a : ℤ, (a : ZMod n) ^ (n / 2) ≠ ((jacobiSym a n : ℤ) : ZMod n) := by
  have hn2 : n % 2 = 1 := Nat.odd_iff.1 hodd
  by_cases hsq : Squarefree n
  · -- squarefree: a non-residue at one prime, `1` at the rest
    obtain ⟨p, hp, hpn⟩ := Nat.exists_prime_and_dvd (by omega : n ≠ 1)
    obtain ⟨m, rfl⟩ := hpn
    have hm1 : 1 < m := by
      by_contra h
      have hm : m = 0 ∨ m = 1 := by omega
      rcases hm with rfl | rfl
      · simp at h1
      · exact hnp (by rwa [mul_one])
    have hco : Nat.Coprime p m := (Nat.squarefree_mul_iff.1 hsq).1
    have hp2 : p ≠ 2 := by
      rintro rfl
      have : (2 * m) % 2 = 0 := Nat.mul_mod_right 2 m
      omega
    have hmodd : m % 2 = 1 := by
      rcases Nat.even_or_odd m with ⟨j, rfl⟩ | h
      · exfalso
        have : (p * (j + j)) % 2 = 0 := by
          rw [show p * (j + j) = 2 * (p * j) by ring]; exact Nat.mul_mod_right 2 _
        omega
      · exact Nat.odd_iff.1 h
    have : Fact p.Prime := ⟨hp⟩
    have : NeZero p := ⟨hp.ne_zero⟩
    have : NeZero m := ⟨by omega⟩
    obtain ⟨g, hg⟩ := FiniteField.exists_nonsquare (F := ZMod p) (by rw [ZMod.ringChar_zmod_n]; exact hp2)
    obtain ⟨k, hk1, hk2⟩ := Nat.chineseRemainder hco g.val 1
    refine ⟨(k : ℤ), ?_⟩
    have hkp : ((k : ℤ) : ZMod p) = g := by
      rw [Int.cast_natCast, (ZMod.natCast_eq_natCast_iff _ _ _).2 hk1, ZMod.natCast_zmod_val]
    have hkm : ((k : ℤ) : ZMod m) = 1 := by
      rw [Int.cast_natCast, (ZMod.natCast_eq_natCast_iff _ _ _).2 hk2, Nat.cast_one]
    have hJp : jacobiSym (k : ℤ) p = -1 := by
      rw [← jacobiSym.legendreSym.to_jacobiSym, legendreSym.eq_neg_one_iff, hkp]; exact hg
    have hJm : jacobiSym (k : ℤ) m = 1 := by
      have hmod : (k : ℤ) % (m : ℤ) = 1 % (m : ℤ) :=
        (ZMod.intCast_eq_intCast_iff' (k : ℤ) 1 m).1 (by rw [hkm, Int.cast_one])
      rw [jacobiSym.mod_left' hmod]
      exact jacobiSym.one_left m
    have hJ : jacobiSym (k : ℤ) (p * m) = -1 := by rw [jacobiSym.mul_right, hJp, hJm]; norm_num
    rw [hJ]
    intro h
    have h' := congrArg (ZMod.castHom (dvd_mul_left m p) (ZMod m)) h
    rw [map_pow, map_intCast, map_intCast, hkm, one_pow] at h'
    have h2 : ((2 : ℕ) : ZMod m) = 0 := by
      push_cast at h' ⊢
      linear_combination h'
    have hd := (ZMod.natCast_eq_zero_iff 2 m).1 h2
    have hle := Nat.le_of_dvd (by norm_num) hd
    omega
  · -- a square factor: `a = 1 + n/p` has order `p`, prime to `n − 1`
    obtain ⟨p, hp, hpp⟩ : ∃ p, p.Prime ∧ p * p ∣ n := by
      by_contra hcon
      push Not at hcon
      exact hsq (Nat.squarefree_iff_prime_squarefree.2 hcon)
    obtain ⟨c, rfl⟩ := hpp
    have hc0 : 0 < c := by
      rcases Nat.eq_zero_or_pos c with rfl | h
      · simp at h1
      · exact h
    refine ⟨1 + ((p * c : ℕ) : ℤ), ?_⟩
    have hself : ((p : ZMod (p * p * c)) * p * c) = 0 := by
      have := ZMod.natCast_self (p * p * c)
      push_cast at this
      exact this
    set t : ZMod (p * p * c) := (p : ZMod (p * p * c)) * c with ht
    have hcast : ((1 + ((p * c : ℕ) : ℤ) : ℤ) : ZMod (p * p * c)) = 1 + t := by push_cast; rfl
    have htt : t * t = 0 := by rw [ht]; linear_combination (c : ZMod (p * p * c)) * hself
    have hpt : (p : ZMod (p * p * c)) * t = 0 := by rw [ht]; linear_combination hself
    have hpow : (1 + t) ^ p = 1 := by rw [one_add_pow_of_sq_zero htt, hpt, add_zero]
    have ht0 : t ≠ 0 := by
      intro h0
      have hz : ((p * c : ℕ) : ZMod (p * p * c)) = 0 := by push_cast; exact h0
      have hd := (ZMod.natCast_eq_zero_iff _ _).1 hz
      have hle := Nat.le_of_dvd (Nat.mul_pos hp.pos hc0) hd
      have h2le : 2 * (p * c) ≤ p * (p * c) := Nat.mul_le_mul_right _ hp.two_le
      have hpc : 0 < p * c := Nat.mul_pos hp.pos hc0
      have e : p * p * c = p * (p * c) := by ring
      omega
    have hcop : IsCoprime (1 + ((p * c : ℕ) : ℤ)) ((p * p * c : ℕ) : ℤ) :=
      ⟨1 - ((p * c : ℕ) : ℤ), (c : ℤ), by push_cast; ring⟩
    have hJsq := jacobiSym.sq_one (Int.isCoprime_iff_gcd_eq_one.1 hcop)
    intro h
    have hN : (p * p * c) / 2 * 2 = p * p * c - 1 := by omega
    have hpow2 : (1 + t) ^ (p * p * c - 1) = 1 := by
      rw [← hN, pow_mul, ← hcast, h, ← Int.cast_pow, hJsq, Int.cast_one]
    have hdvd : p ∣ p * p * c := ⟨p * c, by ring⟩
    have hg1 : Nat.gcd p (p * p * c - 1) = 1 := by
      refine (Nat.Prime.coprime_iff_not_dvd hp).2 fun hd => ?_
      have h1' : p ∣ 1 := (Nat.dvd_add_right hd).1 (by rwa [show p * p * c - 1 + 1 = p * p * c by omega])
      exact hp.one_lt.ne' (Nat.dvd_one.1 h1')
    have hone : (1 + t) ^ Nat.gcd p (p * p * c - 1) = 1 := pow_gcd_eq_one.2 ⟨hpow, hpow2⟩
    rw [hg1, pow_one] at hone
    exact ht0 (by linear_combination hone)

/-- **An odd `n > 1` is prime exactly when Euler's criterion holds in every quadratic field**: `a^{(n−1)/2} ≡ (a/n) (mod n)` for every
integer `a`. -/
theorem prime_iff_euler_all {n : ℕ} (hodd : Odd n) (h1 : 1 < n) :
    n.Prime ↔ ∀ a : ℤ, (a : ZMod n) ^ (n / 2) = ((jacobiSym a n : ℤ) : ZMod n) := by
  constructor
  · intro hp a
    have : Fact n.Prime := ⟨hp⟩
    rw [← jacobiSym.legendreSym.to_jacobiSym, legendreSym.eq_pow]
  · intro h
    by_contra hnp
    obtain ⟨a, ha⟩ := exists_euler_witness hodd h1 hnp
    exact ha (h a)

/-- **A twin prime pair is exactly a pair on which every quadratic field reads Frobenius as its symbol.** For odd `n > 1`: `n` and
`n + 2` are both prime exactly when, for every integer `a`, `a^{(n−1)/2} ≡ (a/n) (mod n)` and `a^{(n+1)/2} ≡ (a/(n+2)) (mod n + 2)`. -/
theorem twin_iff_all_fields {n : ℕ} (hodd : Odd n) (h1 : 1 < n) :
    (n.Prime ∧ (n + 2).Prime) ↔
      ∀ a : ℤ, (a : ZMod n) ^ (n / 2) = ((jacobiSym a n : ℤ) : ZMod n) ∧
        (a : ZMod (n + 2)) ^ ((n + 2) / 2) = ((jacobiSym a (n + 2) : ℤ) : ZMod (n + 2)) := by
  have hodd2 : Odd (n + 2) := hodd.add_even even_two
  rw [prime_iff_euler_all hodd h1, prime_iff_euler_all hodd2 (by omega)]
  exact ⟨fun h a => ⟨h.1 a, h.2 a⟩, fun h => ⟨fun a => (h a).1, fun a => (h a).2⟩⟩

/-- **Which points of `ℤ_N` a twin pair shares, for every `N`**: for twin primes `p, p + 2` and `2 ≤ N < p`, the point `x_N` is at both
twins or at neither exactly when `N` has Jacobi symbol `+1` modulo `p(p + 2) = (p + 1)² − 1`. -/
theorem twin_shares_iff {N p : ℕ} (hp : p.Prime) (hq : (p + 2).Prime) (hN : 2 ≤ N) (hlt : N < p) :
    (BisectorPoint N p ↔ BisectorPoint N (p + 2)) ↔ jacobiSym N (p * (p + 2)) = 1 := by
  have : NeZero p := ⟨hp.ne_zero⟩
  rw [bisectorPoint_iff_jacobi hp hN hlt, bisectorPoint_iff_jacobi hq hN (by omega), jacobiSym.mul_right]
  have g1 : Int.gcd (N : ℤ) (p : ℤ) = 1 := by
    rw [Int.gcd_natCast_natCast]
    exact ((Nat.Prime.coprime_iff_not_dvd hp).2 (Nat.not_dvd_of_pos_of_lt (by omega) hlt)).symm
  have g2 : Int.gcd (N : ℤ) ((p + 2 : ℕ) : ℤ) = 1 := by
    rw [Int.gcd_natCast_natCast]
    exact ((Nat.Prime.coprime_iff_not_dvd hq).2 (Nat.not_dvd_of_pos_of_lt (by omega) (by omega))).symm
  rcases jacobiSym.eq_one_or_neg_one g1 with e1 | e1 <;> rcases jacobiSym.eq_one_or_neg_one g2 with e2 | e2 <;>
    rw [e1, e2] <;> norm_num

/-- **The upper twin by its cycle** (Lucas): `K + 1` is prime exactly when `ℤ/(K + 1)` has an element of exact order `K`. -/
theorem upper_twin_iff_cycle (K : ℕ) :
    (K + 1).Prime ↔ ∃ a : ZMod (K + 1), a ^ K = 1 ∧ ∀ q : ℕ, q.Prime → q ∣ K → a ^ (K / q) ≠ 1 := by
  simpa using lucas_primality_iff (K + 1)

end RH.TwinFq

#print axioms RH.TwinFq.prime_iff_euler_all
#print axioms RH.TwinFq.twin_iff_all_fields
#print axioms RH.TwinFq.twin_shares_iff
#print axioms RH.TwinFq.upper_twin_iff_cycle
