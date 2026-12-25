import Vendor.Whole.Dec25.CongruentNumbers.Triangle
import Vendor.Whole.Dec25.CongruentNumbers.Twist
import Vendor.Whole.Dec25.CongruentNumbers.TwistAtlas
import Vendor.Whole.Dec24.DensityFunctional.WeakBSDApplied
import OAI.NumberTheory.RankCircuits.LT.Coda

/-!
# Every squarefree `n ≡ 7 mod 8` is a congruent number

Tom, 2026-12-25: "come on man are you looking at this math? We're solving this". **`isCongruent_of_mod_eight_eq_seven`**: for
every squarefree `n ≡ 7 mod 8` there is a right triangle with rational sides and area `n`.

The proof, by name:
1. OpenAI's modularity (`LT.modularity`) gives `y² = x³ − x` a cusp form `f` on `Γ₀(N)` carrying its Euler data, with
   `f | W(N) = −w f`; the completion it gives has sign `w` (`isCompletion_of_cusp`, `Twist.lean`).
2. `1` is not congruent (Fermat, `not_isCongruent_one`, `Triangle.lean`), so `y² = x³ − x` has rank `0`
   (`finrank_cn_one`), and the parity of the rank (`RH.DensityFunctional.sign_eq_neg_one_pow_rank`) gives `w = 1`.
3. `y² = x³ − x` has good reduction at every odd prime, so `N` is a power of `2` (`level_eq_two_pow`), prime to `n`.
4. With `d = −n ≡ 1 mod 4`, `y² = x³ − n²x` is the twist by `χ = (· / n)`: its Euler data are those of `y² = x³ − x` twisted
   by `χ` at every prime (`twistAtlas_poly`, `TwistAtlas.lean`), so the twisted form `f_χ` on `Γ₀(N n²)` completes its
   `L`-function with sign `w χ(−N)` (`isCompletion_twist`).
5. `χ(−N) = (−1/n)(2/n)^k = −1` for `n ≡ 7 mod 8` (`jacobiSym_neg_two_pow`), so the sign is `−1`, the rank is odd
   (`RH.DensityFunctional.exists_infinite_order_of_sign`), and a point of infinite order gives the triangle
   (`isCongruent_of_not_isOfFinAddOrder`).
-/

set_option autoImplicit false

open OAI.NumberTheory.RankCircuits OAI.NumberTheory.RankCircuits.HW OAI.NumberTheory.RankCircuits.XL.Classic
  OAI.NumberTheory.Transcendence.MixedTate.Modular CongruenceSubgroup UpperHalfPlane
open scoped OAI.NumberTheory.RankCircuits.XL

namespace RH.CongruentNumber

/-- The level of the cusp form of `y² = x³ − x` is a power of `2`. -/
theorem level_eq_two_pow {A : Atlas}
    (hA : ∀ q : Nat.Primes, ((cn 1).baseChange (Padic q.val)).localPolynomial (PadicInt q.val) = A.poly q)
    {N : ℕ} (hN : A.StrongAt N) : N = 2 ^ (N.factorization 2) := by
  apply Nat.eq_pow_of_factorization_eq_single hN.pos.ne'
  ext q
  by_cases hq : q.Prime
  · by_cases h2 : q = 2
    · subst h2; simp
    · have : N.factorization q = 0 := (hN.good ⟨q, hq⟩).1 (good_of_odd hA (q := ⟨q, hq⟩) h2)
      rw [this, Finsupp.single_apply, if_neg (Ne.symm h2)]
  · have h2 : q ≠ 2 := by rintro rfl; exact hq Nat.prime_two
    rw [Nat.factorization_eq_zero_of_not_prime N hq, Finsupp.single_apply, if_neg (Ne.symm h2)]

/-- For `D ≡ 7 mod 8`, `(−2^k / D) = −1`. -/
theorem jacobiSym_neg_two_pow {D : ℕ} (hD : D % 8 = 7) (k : ℕ) : jacobiSym (-((2 ^ k : ℕ) : ℤ)) D = -1 := by
  have hodd : Odd D := Nat.odd_iff.2 (by omega)
  rw [neg_eq_neg_one_mul, jacobiSym.mul_left, jacobiSym.at_neg_one hodd]
  push_cast
  rw [jacobiSym.pow_left, jacobiSym.at_two hodd]
  have h4 : ZMod.χ₄ (D : ZMod 4) = -1 := by
    rw [ZMod.χ₄_nat_three_mod_four (by omega)]
  have h8 : ZMod.χ₈ (D : ZMod 8) = 1 := by
    rw [ZMod.χ₈_nat_eq_if_mod_eight, if_neg (by omega), if_pos (by omega)]
  rw [h4, h8, one_pow, mul_one]

/-- **`y² = x³ − x` has rank `0`**: every rational point has finite order (Fermat). -/
theorem finrank_cn_one : Module.finrank ℤ (cn 1).toAffine.Point = 0 := by
  have : (cn 1).IsElliptic := cn_isElliptic one_ne_zero
  rw [RH.DensityFunctional.finrank_eq_zero_iff_finite]
  have hfg : AddGroup.FG (cn 1).toAffine.Point := WeierstrassCurve.Affine.fg_point_of_numberField
  apply AddCommGroup.finite_of_fg_isAddTorsion
  have e : cn 1 = curve 1 := by simp [cn, curve]
  have key : ∀ W : WeierstrassCurve ℚ, W = curve 1 → ∀ P : W.toAffine.Point, IsOfFinAddOrder P := by
    rintro W rfl P; exact isOfFinAddOrder_curve_one P
  exact key _ e

/-- **Every squarefree `n ≡ 7 mod 8` is a congruent number**: the area of a right triangle with rational sides. -/
theorem isCongruent_of_mod_eight_eq_seven {n : ℕ} (hsq : Squarefree n) (h7 : n % 8 = 7) :
    IsCongruent n := by
  set d : ℤ := -(n : ℤ) with hd
  have hd1 : d % 4 = 1 := by omega
  have hd0 : d ≠ 0 := by omega
  have hdsq : Squarefree d := Int.squarefree_natAbs.1 (by rw [hd, Int.natAbs_neg, Int.natAbs_natCast]; exact hsq)
  set D := d.natAbs with hDdef
  have hDn : D = n := by simp [hDdef, hd]
  have hD1 : 1 < D := by omega
  have hDodd : Odd D := Nat.odd_iff.2 (by omega)
  have hDsq : Squarefree D := hDn ▸ hsq
  have hD7 : D % 8 = 7 := by omega
  have : NeZero D := ⟨by omega⟩
  -- 1. the cusp form of `y² = x³ − x`
  have h1E : (cn 1).IsElliptic := cn_isElliptic one_ne_zero
  obtain ⟨A, ⟨N, hN⟩, hpoly⟩ := LT.modularity (cn 1) h1E
  have : NeZero N := ⟨hN.pos.ne'⟩
  obtain ⟨f, hs, hfr⟩ := hN.cusp
  obtain ⟨w, hw, he⟩ : ∃ w : ℂ, (w = 1 ∨ w = -1) ∧ fricke N f = -w • (f : ℍ → ℂ) := by
    rcases hfr with h | h
    · exact ⟨-1, Or.inr rfl, by simpa using h⟩
    · exact ⟨1, Or.inl rfl, by simpa using h⟩
  have hs' : Score f A.tune := hs
  -- 2. its sign is `+1`, the rank being `0`
  obtain ⟨hc1, hfe1⟩ := isCompletion_of_cusp hpoly f hs' hw he
  rw [RH.DensityFunctional.eq_curveL hc1.1] at hc1
  have hw1 : w = 1 := by
    have := RH.DensityFunctional.sign_eq_neg_one_pow_rank (cn 1) hc1 hfe1
    rwa [finrank_cn_one, pow_zero] at this
  -- 3. the level is a power of `2`, prime to `n`
  have hNpow := level_eq_two_pow hpoly hN
  have hND : IsUnit (N : ZMod D) := by
    rw [hNpow]; push_cast
    exact ((ZMod.isUnit_iff_coprime 2 D).2 (Nat.coprime_two_left.2 hDodd)).pow _
  -- 4. the twist completes `L(y² = x³ − n²x, s)` with sign `w χ(−N)`
  obtain ⟨Λ, L, hc, hfe⟩ := isCompletion_twist (jacobiChar D hD1) (jacobiChar_isPrimitive hD1 hDodd hDsq)
    (jacobiChar_sq D hD1) (gaussSum_jacobiChar_ne_zero hD1 hDodd hDsq) (E := cn 1) (E' := cn d) (A := A)
    (A' := twistAtlas A D (by omega)) (twistAtlas_poly hd1 hd0 hdsq hpoly) (tune_twist A hD1) hND f hs' hw he
  -- 5. `χ(−N) = −1`
  have hJ : jacobiSym (-(N : ℤ)) D = -1 := by
    rw [hNpow]; exact jacobiSym_neg_two_pow hD7 _
  have hχN : jacobiChar D hD1 (-(N : ZMod D)) = -1 := by
    rw [show (-(N : ZMod D)) = ((-(N : ℤ) : ℤ) : ZMod D) by push_cast; rfl, jacobiChar_intCast, hJ]
    simp
  have : (cn d).IsElliptic := cn_isElliptic hd0
  rw [RH.DensityFunctional.eq_curveL hc.1] at hc
  have hneg : ∀ s, Λ (2 - s) = -Λ s := fun s => by rw [hfe s, hw1, hχN]; ring
  obtain ⟨P, hP⟩ := RH.DensityFunctional.exists_infinite_order_of_sign (cn d) hc hneg
  have e : cn d = curve (n : ℚ) := by simp [cn, curve, hd]
  have key : ∀ W : WeierstrassCurve ℚ, W = curve n → ∀ P : W.toAffine.Point, ¬IsOfFinAddOrder P →
      IsCongruent n := by
    rintro W rfl P hP
    exact isCongruent_of_not_isOfFinAddOrder (by exact_mod_cast (by omega : 0 < n)) hP
  exact key _ e P hP

end RH.CongruentNumber
