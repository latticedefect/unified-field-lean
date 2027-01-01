import Vendor.Whole.Dec25.CongruentNumbers.Local

/-!
# The twist is Frobenius turned by a half-turn: the local factors of the base change

Mined from OpenAI's release of 31 December 2026, paper XV ("Leading terms and arithmetic volumes for abelian varieties"),
§5.2: `L(E/K, s) = L(E/ℚ, s) L(E₂₁/ℚ, s)` for the Schwarzschild epoch `E : y² = x³ − x`, `K = ℚ(√21)`. At a split prime both
sides have two copies of one factor; at an inert prime the twist replaces geometric Frobenius `Φ` by `−Φ`, and
`det(1 − ZΦ) det(1 + ZΦ) = det(1 − Z²Φ²)`.

Proved here, for every `d ≠ 0` and every prime `p ∤ 2d`, with the tree's local factors of `y² = x³ − d²x`
(`RH.CongruentNumber.localPolynomial_cn_good`) and the twist of traces `a_p(E_d) = (d/p) a_p(E)`
(`RH.CongruentNumber.traceOf_cnModel`):
* `inert_product`: if `(d/p) = −1`, then `P_p(E_d) · P_p(E) = 1 − (a² − 2p)X² + p²X⁴`, with `a = a_p(E)`: a polynomial in `X²`,
  the local factor of `E` over `𝔽_{p²}` in the variable `X²` (`frobenius_square`: with `a = α + β`, `p = αβ`, it is
  `(1 − α²X²)(1 − β²X²)`);
* `split_product`: if `(d/p) = 1`, then `P_p(E_d) · P_p(E) = P_p(E)²`;
* `inert_product_twentyOne`, `split_product_twentyOne`: XV's case `d = 21`.

What it teaches: the twist by `d` is Frobenius turned by a half-turn at the primes where `d` is not a square, and the product of
the two hands is one step of Frobenius squared: the base change sees only `Φ²`.

Not proved here: the factorization of the global `L`-functions (the tree has no `L`-function of `E` over `ℚ(√21)`), and the
factors at the primes dividing `2d`.
-/

set_option autoImplicit false

open WeierstrassCurve IsLocalRing Polynomial

namespace RH.EpochTwist

open RH.CongruentNumber

variable (p : ℕ) [Fact p.Prime]

/-- The trace of Frobenius of the Schwarzschild epoch `y² = x³ − x` at `p`. -/
noncomputable def epochTrace : ℤ := traceOf ((cnModel p 1).map (residue ℤ_[p]))

theorem not_dvd_two {d : ℤ} (hp : ¬ (p : ℤ) ∣ 2 * d) : ¬ (p : ℤ) ∣ 2 * 1 := fun h =>
  hp (by rw [mul_one] at h; exact dvd_mul_of_dvd_left h d)

/-- **At an inert prime the product of the two local factors is a polynomial in `X²`.** -/
theorem inert_product {d : ℤ} (hd : d ≠ 0) (hp : ¬ (p : ℤ) ∣ 2 * d) (hinert : legendreSym p d = -1) :
    ((cn d).baseChange ℚ_[p]).localPolynomial ℤ_[p] * ((cn 1).baseChange ℚ_[p]).localPolynomial ℤ_[p] =
      1 - C (epochTrace p ^ 2 - 2 * (p : ℤ)) * X ^ 2 + C ((p : ℤ) ^ 2) * X ^ 4 := by
  rw [localPolynomial_cn_good p hd hp, localPolynomial_cn_good p one_ne_zero (not_dvd_two p hp),
    traceOf_cnModel p d hp, hinert, epochTrace]
  simp only [neg_one_mul, map_neg, map_sub, map_mul, map_pow, map_ofNat]
  ring

/-- **At a split prime the product is the square of the epoch's factor.** -/
theorem split_product {d : ℤ} (hd : d ≠ 0) (hp : ¬ (p : ℤ) ∣ 2 * d) (hsplit : legendreSym p d = 1) :
    ((cn d).baseChange ℚ_[p]).localPolynomial ℤ_[p] * ((cn 1).baseChange ℚ_[p]).localPolynomial ℤ_[p] =
      ((cn 1).baseChange ℚ_[p]).localPolynomial ℤ_[p] ^ 2 := by
  rw [localPolynomial_cn_good p hd hp, localPolynomial_cn_good p one_ne_zero (not_dvd_two p hp),
    traceOf_cnModel p d hp, hsplit, one_mul]
  ring

/-- **`det(1 − ZΦ) det(1 + ZΦ) = det(1 − Z²Φ²)`**: with `a = α + β`, `p = αβ`,
`1 − (a² − 2p)Y + p²Y² = (1 − α²Y)(1 − β²Y)`, and it is the product of `(1 ∓ αX)(1 ∓ βX)` at `Y = X²`. -/
theorem frobenius_square {R : Type*} [CommRing R] (α β X : R) :
    ((1 - α * X) * (1 - β * X)) * ((1 + α * X) * (1 + β * X)) =
        1 - ((α + β) ^ 2 - 2 * (α * β)) * X ^ 2 + (α * β) ^ 2 * X ^ 4 ∧
      1 - ((α + β) ^ 2 - 2 * (α * β)) * X ^ 2 + (α * β) ^ 2 * X ^ 4 = (1 - α ^ 2 * X ^ 2) * (1 - β ^ 2 * X ^ 2) := by
  constructor <;> ring

/-- XV's case: `E₂₁` and the epoch at a prime `p ∤ 42` where `21` is not a square. -/
theorem inert_product_twentyOne (hp : ¬ (p : ℤ) ∣ 2 * 21) (hinert : legendreSym p 21 = -1) :
    ((cn 21).baseChange ℚ_[p]).localPolynomial ℤ_[p] * ((cn 1).baseChange ℚ_[p]).localPolynomial ℤ_[p] =
      1 - C (epochTrace p ^ 2 - 2 * (p : ℤ)) * X ^ 2 + C ((p : ℤ) ^ 2) * X ^ 4 :=
  inert_product p (by norm_num) hp hinert

/-- XV's case at a prime `p ∤ 42` where `21` is a square. -/
theorem split_product_twentyOne (hp : ¬ (p : ℤ) ∣ 2 * 21) (hsplit : legendreSym p 21 = 1) :
    ((cn 21).baseChange ℚ_[p]).localPolynomial ℤ_[p] * ((cn 1).baseChange ℚ_[p]).localPolynomial ℤ_[p] =
      ((cn 1).baseChange ℚ_[p]).localPolynomial ℤ_[p] ^ 2 :=
  split_product p (by norm_num) hp hsplit

end RH.EpochTwist

#print axioms RH.EpochTwist.inert_product
#print axioms RH.EpochTwist.split_product
#print axioms RH.EpochTwist.frobenius_square
#print axioms RH.EpochTwist.inert_product_twentyOne
#print axioms RH.EpochTwist.split_product_twentyOne
