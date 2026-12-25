import Vendor.Whole.Dec25.CongruentNumbers.SevenModEight
import Vendor.Whole.Dec25.CongruentNumbers.Three

/-!
# Every squarefree `n ≡ 5 mod 8` is a congruent number

Tom, 2026-12-25: "Do n ≡ 5 mod 8 first". **`isCongruent_of_mod_eight_eq_five`**: for every squarefree `n ≡ 5 mod 8` there is a
right triangle with rational sides and area `n`.

The twist of `y² = x³ − x` (cusp form on `Γ₀(N)`, `N = 2^k`, sign `+1`) by `(· / |d|)`, `d ≡ 1 mod 4`, completes
`L(y² = x³ − d²x, s)` with sign `(−N / |d|)` (`twist_completion`). For `n ≡ 5 mod 8` (`d = n`) that sign is
`(−1/n)(2/n)^k = (−1)^k`, so the parity of `k` decides. It is read off `y² = x³ − 9x` (`d = −3`): its sign is
`(−1/3)(2/3)^k = (−1)^(k+1)`, and its rank is `0` because `3` is not congruent (`not_isCongruent_three`, `Three.lean`), so
`(−1)^(k+1) = 1` and `k` is odd (`odd_level_exponent`). Then the sign at `n` is `−1`, the rank is odd, and a point of infinite
order gives the triangle.
-/

set_option autoImplicit false

open OAI.NumberTheory.RankCircuits OAI.NumberTheory.RankCircuits.HW OAI.NumberTheory.RankCircuits.XL.Classic
  OAI.NumberTheory.Transcendence.MixedTate.Modular CongruenceSubgroup UpperHalfPlane
open scoped OAI.NumberTheory.RankCircuits.XL

namespace RH.CongruentNumber

/-- For `D ≡ 3 mod 8`, `(−2^k / D) = (−1)^(k+1)`. -/
theorem jacobiSym_neg_two_pow_three {D : ℕ} (hD : D % 8 = 3) (k : ℕ) :
    jacobiSym (-((2 ^ k : ℕ) : ℤ)) D = (-1) ^ (k + 1) := by
  have hodd : Odd D := Nat.odd_iff.2 (by omega)
  rw [neg_eq_neg_one_mul, jacobiSym.mul_left, jacobiSym.at_neg_one hodd]
  push_cast
  rw [jacobiSym.pow_left, jacobiSym.at_two hodd]
  have h4 : ZMod.χ₄ (D : ZMod 4) = -1 := by rw [ZMod.χ₄_nat_three_mod_four (by omega)]
  have h8 : ZMod.χ₈ (D : ZMod 8) = -1 := by
    rw [ZMod.χ₈_nat_eq_if_mod_eight, if_neg (by omega), if_neg (by omega)]
  rw [h4, h8, pow_succ]; ring

/-- For `D ≡ 5 mod 8`, `(−2^k / D) = (−1)^k`. -/
theorem jacobiSym_neg_two_pow_five {D : ℕ} (hD : D % 8 = 5) (k : ℕ) :
    jacobiSym (-((2 ^ k : ℕ) : ℤ)) D = (-1) ^ k := by
  have hodd : Odd D := Nat.odd_iff.2 (by omega)
  rw [neg_eq_neg_one_mul, jacobiSym.mul_left, jacobiSym.at_neg_one hodd]
  push_cast
  rw [jacobiSym.pow_left, jacobiSym.at_two hodd]
  have h4 : ZMod.χ₄ (D : ZMod 4) = 1 := by rw [ZMod.χ₄_nat_one_mod_four (by omega)]
  have h8 : ZMod.χ₈ (D : ZMod 8) = -1 := by
    rw [ZMod.χ₈_nat_eq_if_mod_eight, if_neg (by omega), if_neg (by omega)]
  rw [h4, h8, one_mul]

/-- **`y² = x³ − 9x` has rank `0`**: every rational point has finite order (`3` is not congruent). -/
theorem finrank_cn_neg_three : Module.finrank ℤ (cn (-3)).toAffine.Point = 0 := by
  have : (cn (-3)).IsElliptic := cn_isElliptic (by norm_num)
  rw [RH.DensityFunctional.finrank_eq_zero_iff_finite]
  have hfg : AddGroup.FG (cn (-3)).toAffine.Point := WeierstrassCurve.Affine.fg_point_of_numberField
  apply AddCommGroup.finite_of_fg_isAddTorsion
  have e : cn (-3) = curve 3 := by simp [cn, curve]
  have key : ∀ W : WeierstrassCurve ℚ, W = curve 3 → ∀ P : W.toAffine.Point, IsOfFinAddOrder P := by
    rintro W rfl P; exact isOfFinAddOrder_curve_three P
  exact key _ e

/-- **The twist of `y² = x³ − x` by `(· / |d|)`**: from the cusp form of `y² = x³ − x` on `Γ₀(N)` with sign `w`, a completion
of `L(y² = x³ − d²x, s)` with sign `w (−N / |d|)`, for squarefree `d ≡ 1 mod 4`, `|d| > 1`. -/
theorem twist_completion {A : Atlas}
    (hpoly : ∀ q : Nat.Primes, ((cn 1).baseChange (Padic q.val)).localPolynomial (PadicInt q.val) = A.poly q)
    {N : ℕ} [NeZero N] (hN : A.StrongAt N) (f : CuspForm (Gamma0 N) 2) (hs : Score f A.tune) {w : ℂ}
    (hw : w = 1 ∨ w = -1) (he : fricke N f = -w • (f : ℍ → ℂ)) {d : ℤ} (hd1 : d % 4 = 1) (hd0 : d ≠ 0)
    (hdsq : Squarefree d) (hD1 : 1 < d.natAbs) [(cn d).IsElliptic] :
    ∃ Λ : ℂ → ℂ, IsCompletion (cn d) (RH.DensityFunctional.curveL (cn d)) Λ ∧
      ∀ s, Λ (2 - s) = w * (jacobiSym (-(N : ℤ)) d.natAbs : ℂ) * Λ s := by
  have : NeZero d.natAbs := ⟨by omega⟩
  have hDodd : Odd d.natAbs := by
    have : Odd d := Int.odd_iff.2 (by omega)
    exact Int.natAbs_odd.2 this
  have hDsq : Squarefree d.natAbs := Int.squarefree_natAbs.2 hdsq
  have hNpow := level_eq_two_pow hpoly hN
  have hND : IsUnit (N : ZMod d.natAbs) := by
    rw [hNpow]; push_cast
    exact ((ZMod.isUnit_iff_coprime 2 d.natAbs).2 (Nat.coprime_two_left.2 hDodd)).pow _
  obtain ⟨Λ, L, hc, hfe⟩ := isCompletion_twist (jacobiChar d.natAbs hD1)
    (jacobiChar_isPrimitive hD1 hDodd hDsq) (jacobiChar_sq _ hD1) (gaussSum_jacobiChar_ne_zero hD1 hDodd hDsq)
    (E := cn 1) (E' := cn d) (A := A) (A' := twistAtlas A d.natAbs (by omega)) (twistAtlas_poly hd1 hd0 hdsq hpoly)
    (tune_twist A hD1) hND f hs hw he
  rw [RH.DensityFunctional.eq_curveL hc.1] at hc
  refine ⟨Λ, hc, fun s => ?_⟩
  rw [hfe s, show (-(N : ZMod d.natAbs)) = ((-(N : ℤ) : ℤ) : ZMod d.natAbs) by push_cast; rfl, jacobiChar_intCast]

/-- **Every squarefree `n ≡ 5 mod 8` is a congruent number**: the area of a right triangle with rational sides. -/
theorem isCongruent_of_mod_eight_eq_five {n : ℕ} (hsq : Squarefree n) (h5 : n % 8 = 5) :
    IsCongruent n := by
  -- the cusp form of `y² = x³ − x`, of sign `+1`
  have h1E : (cn 1).IsElliptic := cn_isElliptic one_ne_zero
  obtain ⟨A, ⟨N, hN⟩, hpoly⟩ := LT.modularity (cn 1) h1E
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
    have := RH.DensityFunctional.sign_eq_neg_one_pow_rank (cn 1) hc1 hfe1
    rwa [finrank_cn_one, pow_zero] at this
  have hNpow := level_eq_two_pow hpoly hN
  set k := N.factorization 2
  -- `k` is odd, from `y² = x³ − 9x`
  have hk : Odd k := by
    have : (cn (-3)).IsElliptic := cn_isElliptic (by norm_num)
    have hsq3 : Squarefree (-3 : ℤ) := by
      apply Int.squarefree_natAbs.1
      simpa using Nat.prime_three.prime.squarefree
    obtain ⟨Λ, hc, hfe⟩ := twist_completion hpoly hN f hs' hw he (d := -3) (by norm_num) (by norm_num) hsq3
      (by norm_num)
    have hsign := RH.DensityFunctional.sign_eq_neg_one_pow_rank (cn (-3)) hc hfe
    rw [finrank_cn_neg_three, pow_zero, hw1, one_mul, hNpow,
      show (-3 : ℤ).natAbs = 3 from rfl, jacobiSym_neg_two_pow_three (by norm_num)] at hsign
    have : ((-1 : ℤ) : ℂ) ^ (k + 1) = 1 := by push_cast at hsign ⊢; exact hsign
    have he1 : Even (k + 1) := by
      rw [Int.cast_neg, Int.cast_one] at this
      exact (neg_one_pow_eq_one_iff_even (by norm_num)).1 this
    exact Nat.odd_iff.2 (by obtain ⟨j, hj⟩ := he1; omega)
  -- the sign at `n` is `−1`
  have : (cn (n : ℤ)).IsElliptic := cn_isElliptic (by exact_mod_cast (by omega : n ≠ 0))
  have hsqn : Squarefree (n : ℤ) := Int.squarefree_natCast.2 hsq
  obtain ⟨Λ, hc, hfe⟩ := twist_completion hpoly hN f hs' hw he (d := (n : ℤ)) (by omega)
    (by exact_mod_cast (by omega : n ≠ 0)) hsqn (by simp; omega)
  have hJ : jacobiSym (-(N : ℤ)) (n : ℤ).natAbs = -1 := by
    rw [Int.natAbs_natCast, hNpow, jacobiSym_neg_two_pow_five h5, hk.neg_one_pow]
  have hneg : ∀ s, Λ (2 - s) = -Λ s := fun s => by rw [hfe s, hw1, hJ]; simp
  obtain ⟨P, hP⟩ := RH.DensityFunctional.exists_infinite_order_of_sign (cn (n : ℤ)) hc hneg
  have e : cn (n : ℤ) = curve (n : ℚ) := by simp [cn, curve]
  have key : ∀ W : WeierstrassCurve ℚ, W = curve n → ∀ P : W.toAffine.Point, ¬IsOfFinAddOrder P →
      IsCongruent n := by
    rintro W rfl P hP
    exact isCongruent_of_not_isOfFinAddOrder (by exact_mod_cast (by omega : 0 < n)) hP
  exact key _ e P hP

end RH.CongruentNumber
