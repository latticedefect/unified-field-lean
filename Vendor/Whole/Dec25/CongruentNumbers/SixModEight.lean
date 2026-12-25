import Vendor.Whole.Dec25.CongruentNumbers.FiveModEight
import Vendor.Whole.Dec25.CongruentNumbers.Ten
import Vendor.Whole.Dec25.CongruentNumbers.TwoAdic

/-!
# Every squarefree `n ≡ 6 mod 8` is a congruent number

Tom, 2026-12-25: "Do even n". **`isCongruent_of_mod_eight_eq_six`**: for every squarefree `n ≡ 6 mod 8` there is a right
triangle with rational sides and area `n`; with `FiveModEight` and `SevenModEight`, every squarefree `n ≡ 5, 6, 7 mod 8`
(`isCongruent_of_mod_eight`).

Write `n = 2m`, `m ≡ 3 mod 4`, `d = −m ≡ 1 mod 4`. The base is `y² = x³ − 4x` (not `y² = x³ − x`: the twist by `(2m/·)` has
even conductor, which the twist of `Twist.lean` does not take). Its cusp form on `Γ₀(N)` (OpenAI's modularity) has sign
`+1`, since `2` is not congruent (`not_isCongruent_two`, by Fermat's `x⁴ + y⁴ = z²`) and the rank is `0`; its level is
`N = 2^k` (`level_eq_two_pow2`). The twist by `(· / m)` carries the local polynomials of `y² = x³ − 4m²x` at every prime
(`twistAtlas_poly2`, with the `2`-adic minimality `economical_cn_two`), so it completes `L(y² = x³ − n²x, s)` with sign
`(−2^k / m)` (`twist_completion2`):
* `m ≡ 7 mod 8`: `(−1/m)(2/m)^k = −1`;
* `m ≡ 3 mod 8`: `(−1/m)(2/m)^k = (−1)^(k+1)`, and `k` is even, read off `y² = x³ − 100x` (`d = 5`): its sign is
  `(−2^k/5) = (−1)^k`, and its rank is `0` because `10` is not congruent (`not_isCongruent_ten`, `Ten.lean`).

So the sign at `n` is `−1`, the rank is odd, and a point of infinite order gives the triangle.
-/

set_option autoImplicit false

open OAI.NumberTheory.RankCircuits OAI.NumberTheory.RankCircuits.HW OAI.NumberTheory.RankCircuits.XL.Classic
  OAI.NumberTheory.Transcendence.MixedTate.Modular CongruenceSubgroup UpperHalfPlane
open scoped OAI.NumberTheory.RankCircuits.XL

namespace RH.CongruentNumber

/-- **`y² = x³ − 4x` has rank `0`**: every rational point has finite order (`2` is not congruent). -/
theorem finrank_cn_two : Module.finrank ℤ (cn 2).toAffine.Point = 0 := by
  have : (cn 2).IsElliptic := cn_isElliptic two_ne_zero
  rw [RH.DensityFunctional.finrank_eq_zero_iff_finite]
  have hfg : AddGroup.FG (cn 2).toAffine.Point := WeierstrassCurve.Affine.fg_point_of_numberField
  apply AddCommGroup.finite_of_fg_isAddTorsion
  have e : cn 2 = curve 2 := by simp [cn, curve]
  have key : ∀ W : WeierstrassCurve ℚ, W = curve 2 → ∀ P : W.toAffine.Point, IsOfFinAddOrder P := by
    rintro W rfl P; exact isOfFinAddOrder_curve_two P
  exact key _ e

/-- **`y² = x³ − 100x` has rank `0`**: every rational point has finite order (`10` is not congruent). -/
theorem finrank_cn_ten : Module.finrank ℤ (cn (2 * 5)).toAffine.Point = 0 := by
  have : (cn (2 * 5)).IsElliptic := cn_isElliptic (by norm_num)
  rw [RH.DensityFunctional.finrank_eq_zero_iff_finite]
  have hfg : AddGroup.FG (cn (2 * 5)).toAffine.Point := WeierstrassCurve.Affine.fg_point_of_numberField
  apply AddCommGroup.finite_of_fg_isAddTorsion
  have e : cn (2 * 5) = curve 10 := by norm_num [cn, curve]
  have key : ∀ W : WeierstrassCurve ℚ, W = curve 10 → ∀ P : W.toAffine.Point, IsOfFinAddOrder P := by
    rintro W rfl P; exact isOfFinAddOrder_curve_ten P
  exact key _ e

/-- **The twist of `y² = x³ − 4x` by `(· / |d|)`**: from the cusp form of `y² = x³ − 4x` on `Γ₀(N)` with sign `w`, a
completion of `L(y² = x³ − 4d²x, s)` with sign `w (−N / |d|)`, for squarefree `d ≡ 1 mod 4`, `|d| > 1`. -/
theorem twist_completion2 {A : Atlas}
    (hpoly : ∀ q : Nat.Primes, ((cn 2).baseChange (Padic q.val)).localPolynomial (PadicInt q.val) = A.poly q)
    {N : ℕ} [NeZero N] (hN : A.StrongAt N) (f : CuspForm (Gamma0 N) 2) (hs : Score f A.tune) {w : ℂ}
    (hw : w = 1 ∨ w = -1) (he : fricke N f = -w • (f : ℍ → ℂ)) {d : ℤ} (hd1 : d % 4 = 1) (hd0 : d ≠ 0)
    (hdsq : Squarefree d) (hD1 : 1 < d.natAbs) [(cn (2 * d)).IsElliptic] :
    ∃ Λ : ℂ → ℂ, IsCompletion (cn (2 * d)) (RH.DensityFunctional.curveL (cn (2 * d))) Λ ∧
      ∀ s, Λ (2 - s) = w * (jacobiSym (-(N : ℤ)) d.natAbs : ℂ) * Λ s := by
  have : NeZero d.natAbs := ⟨by omega⟩
  have hDodd : Odd d.natAbs := by
    have : Odd d := Int.odd_iff.2 (by omega)
    exact Int.natAbs_odd.2 this
  have hDsq : Squarefree d.natAbs := Int.squarefree_natAbs.2 hdsq
  have hNpow := level_eq_two_pow2 hpoly hN
  have hND : IsUnit (N : ZMod d.natAbs) := by
    rw [hNpow]; push_cast
    exact ((ZMod.isUnit_iff_coprime 2 d.natAbs).2 (Nat.coprime_two_left.2 hDodd)).pow _
  obtain ⟨Λ, L, hc, hfe⟩ := isCompletion_twist (jacobiChar d.natAbs hD1)
    (jacobiChar_isPrimitive hD1 hDodd hDsq) (jacobiChar_sq _ hD1) (gaussSum_jacobiChar_ne_zero hD1 hDodd hDsq)
    (E := cn 2) (E' := cn (2 * d)) (A := A) (A' := twistAtlas A d.natAbs (by omega))
    (twistAtlas_poly2 hd1 hd0 hdsq hpoly) (tune_twist A hD1) hND f hs hw he
  rw [RH.DensityFunctional.eq_curveL hc.1] at hc
  refine ⟨Λ, hc, fun s => ?_⟩
  rw [hfe s, show (-(N : ZMod d.natAbs)) = ((-(N : ℤ) : ℤ) : ZMod d.natAbs) by push_cast; rfl, jacobiChar_intCast]

/-- **Every squarefree `n ≡ 6 mod 8` is a congruent number**: the area of a right triangle with rational sides. -/
theorem isCongruent_of_mod_eight_eq_six {n : ℕ} (hsq : Squarefree n) (h6 : n % 8 = 6) :
    IsCongruent n := by
  obtain ⟨m, rfl⟩ : ∃ m, n = 2 * m := ⟨n / 2, by omega⟩
  have hmsq : Squarefree m := hsq.of_mul_right
  have hm38 : m % 8 = 3 ∨ m % 8 = 7 := by omega
  set d : ℤ := -(m : ℤ) with hd
  have hd1 : d % 4 = 1 := by omega
  have hd0 : d ≠ 0 := by omega
  have hdsq : Squarefree d := Int.squarefree_natAbs.1 (by rw [hd, Int.natAbs_neg, Int.natAbs_natCast]; exact hmsq)
  have hDm : d.natAbs = m := by simp [hd]
  -- the cusp form of `y² = x³ − 4x`, of sign `+1`
  have h2E : (cn 2).IsElliptic := cn_isElliptic two_ne_zero
  obtain ⟨A, ⟨N, hN⟩, hpoly⟩ := LT.modularity (cn 2) h2E
  have : NeZero N := ⟨hN.pos.ne'⟩
  obtain ⟨f, hs, hfr⟩ := hN.cusp
  obtain ⟨w, hw, he⟩ : ∃ w : ℂ, (w = 1 ∨ w = -1) ∧ fricke N f = -w • (f : ℍ → ℂ) := by
    rcases hfr with h | h
    · exact ⟨-1, Or.inr rfl, by simpa using h⟩
    · exact ⟨1, Or.inl rfl, by simpa using h⟩
  have hs' : Score f A.tune := hs
  obtain ⟨hc1, hfe1⟩ := isCompletion_of_cusp hpoly f hs' hw he
  rw [RH.DensityFunctional.eq_curveL hc1.1] at hc1
  have hw1 : w = 1 := by
    have := RH.DensityFunctional.sign_eq_neg_one_pow_rank (cn 2) hc1 hfe1
    rwa [finrank_cn_two, pow_zero] at this
  have hNpow := level_eq_two_pow2 hpoly hN
  set k := N.factorization 2
  -- `k` is even, from `y² = x³ − 100x`
  have hk : Even k := by
    have : (cn (2 * 5)).IsElliptic := cn_isElliptic (by norm_num)
    obtain ⟨Λ, hc, hfe⟩ := twist_completion2 hpoly hN f hs' hw he (d := 5) (by norm_num) (by norm_num)
      prime_five_int.squarefree (by norm_num)
    have hsign := RH.DensityFunctional.sign_eq_neg_one_pow_rank (cn (2 * 5)) hc hfe
    rw [finrank_cn_ten, pow_zero, hw1, one_mul, hNpow, show (5 : ℤ).natAbs = 5 from rfl,
      jacobiSym_neg_two_pow_five (by norm_num)] at hsign
    have : ((-1 : ℤ) : ℂ) ^ k = 1 := by push_cast at hsign ⊢; exact hsign
    rw [Int.cast_neg, Int.cast_one] at this
    exact (neg_one_pow_eq_one_iff_even (by norm_num)).1 this
  -- the sign at `n` is `−1`
  have : (cn (2 * d)).IsElliptic := cn_isElliptic (mul_ne_zero two_ne_zero hd0)
  obtain ⟨Λ, hc, hfe⟩ := twist_completion2 hpoly hN f hs' hw he hd1 hd0 hdsq (by rw [hDm]; omega)
  have hJ : jacobiSym (-(N : ℤ)) d.natAbs = -1 := by
    rw [hDm, hNpow]
    rcases hm38 with h3 | h7
    · rw [jacobiSym_neg_two_pow_three h3, pow_succ, hk.neg_one_pow, one_mul]
    · exact jacobiSym_neg_two_pow h7 _
  have hneg : ∀ s, Λ (2 - s) = -Λ s := fun s => by rw [hfe s, hw1, hJ]; simp
  obtain ⟨P, hP⟩ := RH.DensityFunctional.exists_infinite_order_of_sign (cn (2 * d)) hc hneg
  have e : cn (2 * d) = curve ((2 * m : ℕ) : ℚ) := by simp [cn, curve, hd]
  have key : ∀ W : WeierstrassCurve ℚ, W = curve ((2 * m : ℕ) : ℚ) → ∀ P : W.toAffine.Point,
      ¬IsOfFinAddOrder P → IsCongruent ((2 * m : ℕ) : ℚ) := by
    rintro W rfl P hP
    exact isCongruent_of_not_isOfFinAddOrder (by exact_mod_cast (by omega : 0 < 2 * m)) hP
  exact key _ e P hP

/-- **Every squarefree `n ≡ 5, 6` or `7 mod 8` is a congruent number.** -/
theorem isCongruent_of_mod_eight {n : ℕ} (hsq : Squarefree n) (h : n % 8 = 5 ∨ n % 8 = 6 ∨ n % 8 = 7) :
    IsCongruent n := by
  rcases h with h | h | h
  · exact isCongruent_of_mod_eight_eq_five hsq h
  · exact isCongruent_of_mod_eight_eq_six hsq h
  · exact isCongruent_of_mod_eight_eq_seven hsq h

end RH.CongruentNumber
