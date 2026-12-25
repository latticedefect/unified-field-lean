import Vendor.Whole.Dec25.CongruentNumbers.Tunnell
import Vendor.Whole.Dec25.CongruentNumbers.TunnellPrimeCount

/-!
# Where Tunnell's vanishing statement stands, class by class

`TunnellVanishing` (`Tunnell.lean`) is `L(E_n, 1) = 0 ⟺ a(n) = 0` for every squarefree `n`; `tunnellVanishing_iff` makes it the
same as Tunnell's criterion `n congruent ⟺ #{x² + t y² + 8z² = m} = 2 #{x² + t y² + 32z² = m}` for every squarefree `n`.

* **`tunnellVanishing_iff_classes`**: it is enough to prove the criterion for squarefree `n ≡ 1, 2, 3 mod 8`; for `n ≡ 5, 6, 7` it
  holds with no hypothesis (`isCongruent_iff_tunnellCondition_of_mod_eight`), and no squarefree `n` is `0` or `4 mod 8`.
* **`isCongruent_iff_tunnellCondition_of_prime`**, no hypothesis: the criterion holds at every prime `p ≡ 3 mod 8`, both sides
  false (`not_isCongruent_prime`, Genocchi's descent; `not_tunnellCondition_prime`, the count `≡ 4 mod 8`).
* `curveL_eq_zero_iff_coeff_of_prime`: so `L(E_p, 1) = 0 ⟺ a(p) = 0` at those primes, both sides false.
-/

set_option autoImplicit false

namespace RH.CongruentNumber

open PowerSeries RH.DensityFunctional

/-- **Tunnell's criterion at every prime `p ≡ 3 mod 8`**, with no hypothesis: `p` is not congruent and Tunnell's condition fails. -/
theorem isCongruent_iff_tunnellCondition_of_prime {p : ℕ} [Fact p.Prime] (hp8 : p % 8 = 3) :
    IsCongruent p ↔ TunnellCondition p :=
  ⟨fun h => absurd h (not_isCongruent_prime hp8), fun h => absurd h (not_tunnellCondition_prime Fact.out hp8)⟩

/-- At a prime `p ≡ 3 mod 8`, `L(E_p, 1) ≠ 0` and Tunnell's coefficient `a(p) ≠ 0`: the vanishing statement holds there. -/
theorem curveL_eq_zero_iff_coeff_of_prime {p : ℕ} [Fact p.Prime] (hp8 : p % 8 = 3) [(curve (p : ℚ)).IsElliptic] :
    curveL (curve (p : ℚ)) 1 = 0 ↔ coeff p (tunnellSeries 2) = 0 := by
  rw [← isCongruent_iff_curveL_eq_zero (by omega), coeff_eq_zero_iff even_two (by norm_num) (by omega)]
  have h := isCongruent_iff_tunnellCondition_of_prime hp8
  unfold TunnellCondition at h
  rwa [if_pos (by omega)] at h

/-- **Tunnell's vanishing statement comes down to the classes `1, 2, 3 mod 8`.** -/
theorem tunnellVanishing_iff_classes : TunnellVanishing ↔ ∀ n : ℕ, 0 < n → Squarefree n →
    (n % 8 = 1 ∨ n % 8 = 2 ∨ n % 8 = 3) → (IsCongruent n ↔ TunnellCondition n) := by
  rw [tunnellVanishing_iff]
  refine ⟨fun h n hn hsq _ => h n hn hsq, fun h n hn hsq => ?_⟩
  by_cases hc : n % 8 = 1 ∨ n % 8 = 2 ∨ n % 8 = 3
  · exact h n hn hsq hc
  · rcases (by omega : n % 8 = 0 ∨ n % 8 = 4 ∨ n % 8 = 5 ∨ n % 8 = 6 ∨ n % 8 = 7) with h0 | h0 | h0 | h0 | h0
    · exact absurd (hsq 2 ⟨n / 4, by omega⟩) (by decide)
    · exact absurd (hsq 2 ⟨n / 4, by omega⟩) (by decide)
    · exact isCongruent_iff_tunnellCondition_of_mod_eight hsq (Or.inl h0)
    · exact isCongruent_iff_tunnellCondition_of_mod_eight hsq (Or.inr (Or.inl h0))
    · exact isCongruent_iff_tunnellCondition_of_mod_eight hsq (Or.inr (Or.inr h0))

end RH.CongruentNumber
