import Vendor.Whole.Dec30.TwinLink.CoxeterSteps
import Vendor.Nov01.E8Arithmetic

/-!
# Why 13 is prime: it is an exponent of E8, one Coxeter step past the pentagram turn

Tom, 2026-12-30: "Why 13 is prime. Chase 13 = 1 + 12, the radius-1 ball, against the twin pair (11, 13)".

E8's Coxeter element has the 30th cyclotomic polynomial for its characteristic polynomial (E8Arithmetic, `coxE8_charpoly_vendored`), so its
eigenvalues are `e^{2πi m/30}` with `m` coprime to `30` (`coxE8_eigenvalue_iff_vendored`): the exponents `1, 7, 11, 13, 17, 19, 23, 29`. The
Coxeter number `30 = 2 · 3 · 5` is the product of the primes below 7, and every exponent is below `7² = 49`; so every exponent other than 1
is prime (`prime_of_coprime_thirty`, `exponents_prime`). 13 is one of them.

Where it sits: the twin middle 12 is the Coxeter power `C¹²`, which is the pentagram turn `x ↦ ζ² x` on the icosians (join 472), twelve
Coxeter steps of `2π/30`, i.e. `4π/5`, the thin rhomb's 144°. For a multiple `K` of 6, `C^K` is `x ↦ ζ^{K mod 5} x` (`middle_turn`), and
`K ± 1` are both exponents exactly when `C^K` is not a pentagon turn: a pentagon turn (`K ≡ ±1 mod 5`) puts a multiple of 5 next to `K`. So
every twin pair past `(5, 7)` has its middle at the identity or a pentagram turn of the Coxeter element (`twin_middle_turn`), sitting in
one of the three exponent pairs `(11, 13)`, `(17, 19)`, `(29, 1)` mod 30 (`twin_classes`); below 49 every such pair is a twin pair
(`classes_twin`). `(11, 13)` is the pair around `C¹²`: 11 an H₄ exponent (the golden place, `11 ≡ 1 mod 5`, the pentagon), 13 in the
conjugate class (`13 ≡ 3 mod 5`, the pentagram).

**What was there**, used by name: `RH.Connect.E8Arithmetic.coxE8_charpoly_vendored`, `coxE8_eigenvalue_iff_vendored`,
`e8Exponents_eq_units_vendored`, `prime_mod_thirty_mem_vendored`, `coprime_mod_thirty_vendored`, `h4_iff_vendored`, `e8Exponents`,
`h4Exponents` (Nov01); `coxeter_pow_turn`, `zeta5_pow_five`, `omega6_pow_six`, `omega6_pow_five` (join 470), `coxeter_twelve` (join 472);
Mathlib's `Nat.minFac_sq_le_self`.

* **`prime_of_coprime_thirty`**: `1 < m < 49` and `m` coprime to 30 ⇒ `m` prime (a composite `m` has a prime factor below `√49 = 7`).
* **`exponents_prime`**: every exponent of E8 is 1 or a prime. **`thirteen_prime`**: `13 = 1 + 12` is an exponent, so prime.
* **`twin_classes`**, **`classes_twin`**: twin pairs past `(5, 7)` sit at `11, 17, 29` mod 30, and below 49 those classes are twin pairs.
* **`middle_turn`**, **`twin_middle_turn`**: `C^K = x ↦ ζ^{K mod 5} x` for `6 ∣ K`; a twin middle past 6 has `K mod 5 ∈ {0, 2, 3}`: the
  identity or a pentagram turn.
* **`twin_powers`**: `C¹¹ = x ↦ ζ x ω̄`, `C¹² = x ↦ ζ² x`, `C¹³ = x ↦ ζ³ x ω` (`ζ³ = ζ⁻²`, the pentagram turn back).
* **`twin_eigenvalues`**: `e^{2πi·11/30}`, `e^{2πi·13/30}` are eigenvalues of E8Fold's `coxE8`, `e^{2πi·12/30}` is not (`coxE8_same`:
  E8Arithmetic's and E8Fold's matrices are the same).
* `ThirteenHold`, `thirteen_hold`: the matrix statements in one, for the chain.

**Triviality check.** `prime_of_coprime_thirty` is the sieve of Eratosthenes up to 7: 13 is prime because 2, 3, 5 do not divide it and
`13 < 49`. The content is where the sieve sits: the Coxeter number of E8 is the primorial 30, its exponents are exactly the residues the
sieve keeps, and the twin pair `(11, 13)` is the pair of exponents straddling the pentagram turn `C¹²`. It does not make the twin prime
conjecture easier: above 49 the classes `11, 17, 29` mod 30 no longer force primality.
-/

set_option autoImplicit false

noncomputable section

namespace RH.TwinLink

open GoldenIcosian RH.SeedShell
open scoped Matrix

local notation "φ" => Real.goldenRatio

/-! ### The sieve of 30 -/

/-- **Below `7² = 49`, coprime to `30 = 2 · 3 · 5` means prime.** -/
theorem prime_of_coprime_thirty {m : ℕ} (h1 : 1 < m) (h49 : m < 49) (hc : m.Coprime 30) : m.Prime := by
  by_contra hp
  have hq := Nat.minFac_prime (show m ≠ 1 by omega)
  have hsq := Nat.minFac_sq_le_self (show 0 < m by omega) hp
  have hlt : m.minFac < 7 := by
    by_contra h
    push_neg at h
    have := Nat.pow_le_pow_left h 2
    omega
  have hq2 := hq.two_le
  have h30 : m.minFac ∣ 30 := by
    interval_cases hmf : m.minFac <;> first | (norm_num; done) | exact absurd hq (by decide)
  have h1' := Nat.dvd_gcd (Nat.minFac_dvd m) h30
  rw [hc] at h1'
  exact hq.one_lt.ne' (Nat.dvd_one.1 h1')

/-- **Every exponent of E8 is 1 or a prime.** -/
theorem exponents_prime : ∀ m ∈ RH.Connect.E8Arithmetic.e8Exponents, m = 1 ∨ m.Prime := by
  intro m hm
  rw [RH.Connect.E8Arithmetic.e8Exponents_eq_units_vendored, Finset.mem_filter, Finset.mem_range] at hm
  rcases Nat.lt_or_ge m 2 with h | h
  · left
    interval_cases m
    · exact absurd hm.2 (by norm_num)
    · rfl
  · exact Or.inr (prime_of_coprime_thirty (by omega) (by omega) hm.2)

/-- **13 is prime because it is an exponent of E8**: `13 = 1 + 12` is coprime to `30` and below `49`. -/
theorem thirteen_prime : 13 = 1 + 12 ∧ 13 ∈ RH.Connect.E8Arithmetic.e8Exponents ∧ Nat.Coprime 13 30 ∧ 13 < 7 ^ 2 ∧ Nat.Prime 13 :=
  ⟨rfl, by decide, by decide, by norm_num, prime_of_coprime_thirty (by norm_num) (by norm_num) (by decide)⟩

/-- **Twin pairs past `(5, 7)` sit at `11, 17, 29` mod 30**, the three pairs of exponents two apart: `(11, 13)`, `(17, 19)`, `(29, 1)`. -/
theorem twin_classes {p : ℕ} (hp : p.Prime) (hq : (p + 2).Prime) (h7 : 7 ≤ p) :
    p % 30 = 11 ∨ p % 30 = 17 ∨ p % 30 = 29 := by
  have h1 := RH.Connect.E8Arithmetic.prime_mod_thirty_mem_vendored hp (by omega)
  have h2 := RH.Connect.E8Arithmetic.prime_mod_thirty_mem_vendored hq (by omega)
  simp only [RH.Connect.E8Arithmetic.e8Exponents, Finset.mem_insert, Finset.mem_singleton] at h1 h2
  omega

/-- **Below 49 the classes are twin pairs.** -/
theorem classes_twin {p : ℕ} (h7 : 7 ≤ p) (h49 : p + 2 < 49) (hc : p % 30 = 11 ∨ p % 30 = 17 ∨ p % 30 = 29) :
    p.Prime ∧ (p + 2).Prime := by
  have c1 : (p % 30).Coprime 30 := by rcases hc with h | h | h <;> rw [h] <;> decide
  have c2 : ((p + 2) % 30).Coprime 30 := by
    have e : (p + 2) % 30 = 13 ∨ (p + 2) % 30 = 19 ∨ (p + 2) % 30 = 1 := by omega
    rcases e with h | h | h <;> rw [h] <;> decide
  rw [RH.Connect.E8Arithmetic.coprime_mod_thirty_vendored] at c1 c2
  exact ⟨prime_of_coprime_thirty (by omega) (by omega) c1, prime_of_coprime_thirty (by omega) (by omega) c2⟩

/-- **A twin middle past 6 is the identity or a pentagram turn of the Coxeter element**: `6 ∣ K` and `K mod 5 ∈ {0, 2, 3}`. -/
theorem twin_middle_turn {p : ℕ} (hp : p.Prime) (hq : (p + 2).Prime) (h7 : 7 ≤ p) :
    6 ∣ p + 1 ∧ ((p + 1) % 5 = 0 ∨ (p + 1) % 5 = 2 ∨ (p + 1) % 5 = 3) := by
  have := twin_classes hp hq h7
  constructor <;> omega

/-! ### The Coxeter powers at the twin pair -/

/-- **For a multiple `K` of 6, `C^K` is `x ↦ ζ^{K mod 5} x`.** -/
theorem middle_turn {K : ℕ} (h6 : 6 ∣ K) (v : Fin 8 → ℤ) :
    R φ (ico (coxW *ᵥ (RH.Connect.E8Fold.coxE8 ^ K *ᵥ v))) = R φ zeta5 ^ (K % 5) * R φ (ico (coxW *ᵥ v)) := by
  obtain ⟨j, rfl⟩ := h6
  have hw : R φ omega6 ^ (6 * j) = 1 := by rw [pow_mul, omega6_pow_six, one_pow]
  have hz : R φ zeta5 ^ (6 * j) = R φ zeta5 ^ (6 * j % 5) := by
    conv_lhs => rw [← Nat.div_add_mod (6 * j) 5, pow_add, pow_mul, zeta5_pow_five, one_pow, one_mul]
  rw [coxeter_pow_turn, hw, mul_one, hz]

/-- **The Coxeter powers around 12**: `C¹¹ = x ↦ ζ x ω̄`, `C¹² = x ↦ ζ² x`, `C¹³ = x ↦ ζ³ x ω`. -/
theorem twin_powers (v : Fin 8 → ℤ) :
    R φ (ico (coxW *ᵥ (RH.Connect.E8Fold.coxE8 ^ 11 *ᵥ v))) = R φ zeta5 * R φ (ico (coxW *ᵥ v)) * (1 - R φ omega6) ∧
    R φ (ico (coxW *ᵥ (RH.Connect.E8Fold.coxE8 ^ 12 *ᵥ v))) = R φ zeta5 * R φ zeta5 * R φ (ico (coxW *ᵥ v)) ∧
    R φ (ico (coxW *ᵥ (RH.Connect.E8Fold.coxE8 ^ 13 *ᵥ v))) = R φ zeta5 ^ 3 * R φ (ico (coxW *ᵥ v)) * R φ omega6 := by
  have z11 : R φ zeta5 ^ 11 = R φ zeta5 := by
    rw [show (11 : ℕ) = 5 * 2 + 1 by norm_num, pow_succ, pow_mul, zeta5_pow_five, one_pow, one_mul]
  have w11 : R φ omega6 ^ 11 = 1 - R φ omega6 := by
    rw [show (11 : ℕ) = 6 + 5 by norm_num, pow_add, omega6_pow_six, one_mul, omega6_pow_five]
  have z13 : R φ zeta5 ^ 13 = R φ zeta5 ^ 3 := by
    rw [show (13 : ℕ) = 5 * 2 + 3 by norm_num, pow_add, pow_mul, zeta5_pow_five, one_pow, one_mul]
  have w13 : R φ omega6 ^ 13 = R φ omega6 := by
    rw [show (13 : ℕ) = 6 * 2 + 1 by norm_num, pow_succ, pow_mul, omega6_pow_six, one_pow, one_mul]
  exact ⟨by rw [coxeter_pow_turn, z11, w11], coxeter_twelve v, by rw [coxeter_pow_turn, z13, w13]⟩

/-- E8Arithmetic's Coxeter matrix is E8Fold's. -/
theorem coxE8_same : RH.Connect.E8Arithmetic.coxE8 = RH.Connect.E8Fold.coxE8 := rfl

/-- **The twin pair as eigenvalues**: `e^{2πi·11/30}` and `e^{2πi·13/30}` are eigenvalues of E8's Coxeter element, `e^{2πi·12/30}` is
not. -/
theorem twin_eigenvalues :
    (RH.Connect.E8Fold.coxE8.charpoly.map (Int.castRingHom ℂ)).IsRoot (Complex.exp (2 * Real.pi * Complex.I / 30) ^ 11) ∧
    (RH.Connect.E8Fold.coxE8.charpoly.map (Int.castRingHom ℂ)).IsRoot (Complex.exp (2 * Real.pi * Complex.I / 30) ^ 13) ∧
    ¬ (RH.Connect.E8Fold.coxE8.charpoly.map (Int.castRingHom ℂ)).IsRoot (Complex.exp (2 * Real.pi * Complex.I / 30) ^ 12) := by
  rw [← coxE8_same]
  refine ⟨(RH.Connect.E8Arithmetic.coxE8_eigenvalue_iff_vendored 11).2 (by decide),
    (RH.Connect.E8Arithmetic.coxE8_eigenvalue_iff_vendored 13).2 (by decide), fun h => ?_⟩
  have := (RH.Connect.E8Arithmetic.coxE8_eigenvalue_iff_vendored 12).1 h
  exact absurd this (by decide)

/-- The matrix statements of this file in one. -/
def ThirteenHold : Prop :=
  (∀ K : ℕ, 6 ∣ K → ∀ v : Fin 8 → ℤ,
    R φ (ico (coxW *ᵥ (RH.Connect.E8Fold.coxE8 ^ K *ᵥ v))) = R φ zeta5 ^ (K % 5) * R φ (ico (coxW *ᵥ v))) ∧
  (∀ v : Fin 8 → ℤ,
    R φ (ico (coxW *ᵥ (RH.Connect.E8Fold.coxE8 ^ 11 *ᵥ v))) = R φ zeta5 * R φ (ico (coxW *ᵥ v)) * (1 - R φ omega6) ∧
    R φ (ico (coxW *ᵥ (RH.Connect.E8Fold.coxE8 ^ 12 *ᵥ v))) = R φ zeta5 * R φ zeta5 * R φ (ico (coxW *ᵥ v)) ∧
    R φ (ico (coxW *ᵥ (RH.Connect.E8Fold.coxE8 ^ 13 *ᵥ v))) = R φ zeta5 ^ 3 * R φ (ico (coxW *ᵥ v)) * R φ omega6) ∧
  (RH.Connect.E8Fold.coxE8.charpoly.map (Int.castRingHom ℂ)).IsRoot (Complex.exp (2 * Real.pi * Complex.I / 30) ^ 11) ∧
  (RH.Connect.E8Fold.coxE8.charpoly.map (Int.castRingHom ℂ)).IsRoot (Complex.exp (2 * Real.pi * Complex.I / 30) ^ 13) ∧
  ¬ (RH.Connect.E8Fold.coxE8.charpoly.map (Int.castRingHom ℂ)).IsRoot (Complex.exp (2 * Real.pi * Complex.I / 30) ^ 12)

theorem thirteen_hold : ThirteenHold :=
  ⟨fun _ h6 v => middle_turn h6 v, twin_powers, twin_eigenvalues.1, twin_eigenvalues.2.1, twin_eigenvalues.2.2⟩

end RH.TwinLink
