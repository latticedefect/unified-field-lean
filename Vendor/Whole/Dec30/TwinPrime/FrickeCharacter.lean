import Vendor.Whole.Dec30.TwinPrime.ParityInput
import Mathlib.NumberTheory.LegendreSymbol.JacobiSymbol

/-!
# The polynomial whose character is the Fricke sign: where it exists, where the twin parity sits, and what no polynomial can do

Tom, 2026-12-30, after `ParityInput.lean`: "find the polynomial whose character is the Fricke sign".

Over `𝔽_q[t]` the parity of `f` is a character of a polynomial in its coefficients, the discriminant (`RH.TwinPrime.pellet`,
`polyMoebius_quad`). Over `ℤ` the parity of a level is the Fricke sign of the Möbius vector of its holes (`moebius_fricke`), and the twin
parity is that sign at `m² − 1` (`twin_parity_level`). This file says where that sign is a character of a polynomial, and where it is not.

**1. Where the Fricke sign is a character: quadratic twists** (outside this file, by name). In OpenAI's BSD port the root number of an
elliptic curve is minus the Fricke eigenvalue of its newform, and along quadratic twists by an odd squarefree `d` coprime to the conductor
`N` it is a character of the twist: `T.rootNumber = E.rootNumber * nchi d (−E.conductor)`
(`OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC.GeometricTwist.tame_sign`, `Ports/OpenaiErh/.../BSD/TameSign.lean`; the port is
compiled in this tree, its environment is not imported here). In a twist family the polynomial is the twist parameter `d` and the
character is `χ_d(−N)`: Pellet over `ℤ`.

**2. The twin parity: the local signs of the twin Frey curve.** The twin pair `n, n + 2` has the Frey curve
`E_n : y² = x(x − n)(x + 2)`, the curve of `n + 2 = (n + 2)`, whose discriminant is `16 (2n(n + 2))²`. At an odd prime `p ∣ n` the cubic is
`x²(x + 2) = 2x² + x³` mod `p`: a node with tangent cone `y² = 2x²`, split exactly when 2 is a square, so its multiplicative sign is `−(2/p)`;
at an odd `p ∣ n + 2` it is `−(−2/p)` (**`twin_frey_reduction`**). **`frey_local_signs`**: for odd squarefree `n`, the product of the
multiplicative signs `Π_{p∣n} (−(a/p))` is `μ(n) · (a/n)`. **`twin_frey_parity`**: for odd `n` with `n(n + 2)` squarefree,
`μ(n) μ(n + 2) = [Π_{p∣n} (−(2/p))] · [Π_{p∣n+2} (−(−2/p))] · χ₈(n) χ₈′(n + 2)`: the twin parity is the product of the Frey curve's local
multiplicative signs, times a character of `n` mod 8. With the classical local root numbers (`w_p = −a_p` at multiplicative primes), that
product is the Frey curve's root number up to its factors at 2 and ∞, which also depend only on `n` mod a power of 2.

**3. What no polynomial can do.** **`twin_fricke_not_periodic`**: for no `M > 0` is `m ↦ μ(m² − 1)` periodic with period `M`.
**`no_polynomial_character`**: so for no `M > 0`, no integer polynomial `D` and no function `g` on `ℤ/M` is `μ(m² − 1) = g(D(m) mod M)` for
every `m`. A fixed character of a one-variable polynomial is periodic; the Fricke sign at the twin levels is not.

**What it teaches.** The Fricke sign is a character exactly where the curves are twists of one another: a twist adds additive primes, and
their signs multiply up to a character, `χ_d(−N)`. The twin pair's curve is not a twist of a fixed curve: its `j`-invariant moves with `n`,
its primes are multiplicative, and each multiplicative prime adds `−a_p`. The `a_p` multiply up to a character, `(2/n)(−2/(n + 2))`, periodic
mod 8. What is left is one minus sign per multiplicative prime, `μ(n) μ(n + 2)`, and that is not a character of any polynomial in `n`
(`no_polynomial_character`). So the polynomial Tom asks for exists for twist families and is the twist parameter; for the twin pair the
missing sign is the count of multiplicative primes of its Frey curve, the root number's own parity. Over `𝔽_q[t]` Pellet gets past this
because a polynomial has coefficients, many variables, and the discriminant is a polynomial in all of them.

**Triviality check.** `twin_frey_reduction` is two ring identities; `frey_local_signs` is the Jacobi symbol's multiplicativity over the
primes of a squarefree `n`; `twin_frey_parity` adds `J(2|n) = χ₈(n)`, `J(−2|n + 2) = χ₈′(n + 2)` and `J² = 1`; `twin_fricke_not_periodic` is
the Chinese remainder theorem with one prime above `M`. The content is where the twin parity sits: on the multiplicative primes of the twin
Frey curve, against the twist families where the Fricke sign is a character. Not here: the local root number theory linking the product to
the Frey curve's root number (classical, Rohrlich), and the parity input itself (`TwinParityZ`).
-/

set_option autoImplicit false

noncomputable section

open Finset

namespace RH.TwinPrime

/-! ## 2. The twin Frey curve's local signs -/

/-- **The reduction of the twin Frey curve**: `x(x − n)(x + 2) = x²(x + 2) − n x(x + 2)`, and `x²(x + 2) = 2x² + x³` (a node at `0` with tangent cone
`y² = 2x²` when `p ∣ n`); at `x = u − 2`, `x(x + 2)² = −2u² + u³` (a node with cone `y² = −2u²` when `p ∣ n + 2`). -/
theorem twin_frey_reduction (n x u : ℤ) :
    x * (x - n) * (x + 2) = x ^ 2 * (x + 2) - n * x * (x + 2) ∧ x ^ 2 * (x + 2) = 2 * x ^ 2 + x ^ 3 ∧
      (u - 2) * (u - 2 + 2) ^ 2 = -2 * u ^ 2 + u ^ 3 := by
  refine ⟨by ring, by ring, by ring⟩

/-- The Jacobi symbol of a product of distinct nonzero numbers is the product of the symbols. -/
theorem jacobi_finset_prod (a : ℤ) (s : Finset ℕ) (hs : ∀ p ∈ s, p ≠ 0) :
    jacobiSym a (∏ p ∈ s, p) = ∏ p ∈ s, jacobiSym a p := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert q s hq ih =>
    rw [Finset.prod_insert hq, Finset.prod_insert hq]
    have h1 : q ≠ 0 := hs q (Finset.mem_insert_self q s)
    have h2 : ∏ p ∈ s, p ≠ 0 := Finset.prod_ne_zero_iff.2 fun p hp => hs p (Finset.mem_insert_of_mem hp)
    rw [jacobiSym.mul_right' a h1 h2, ih fun p hp => hs p (Finset.mem_insert_of_mem hp)]

/-- **The multiplicative signs of a squarefree number**: `Π_{p∣n} (−(a/p)) = μ(n) · (a/n)`. -/
theorem frey_local_signs {n : ℕ} (hs : Squarefree n) (a : ℤ) :
    ∏ p ∈ n.primeFactors, -jacobiSym a p = (ArithmeticFunction.moebius n : ℤ) * jacobiSym a n := by
  have hn0 : n ≠ 0 := fun h => by subst h; simp at hs
  rw [Finset.prod_neg]
  have hJ : jacobiSym a n = ∏ p ∈ n.primeFactors, jacobiSym a p := by
    conv_lhs => rw [← Nat.prod_primeFactors_of_squarefree hs]
    exact jacobi_finset_prod a _ fun p hp => (Nat.prime_of_mem_primeFactors hp).ne_zero
  have hmu : (ArithmeticFunction.moebius n : ℤ) = (-1) ^ n.primeFactors.card := by
    rw [ArithmeticFunction.moebius_apply_of_squarefree hs, ArithmeticFunction.cardFactors_apply]
    congr 1
    rw [Nat.primeFactors, List.toFinset_card_of_nodup ((Nat.squarefree_iff_nodup_primeFactorsList hn0).1 hs)]
  rw [hJ, hmu]

/-- **The twin parity is the product of the twin Frey curve's local signs, up to a character mod 8**: for odd `n` with `n(n + 2)` squarefree,
`μ(n) μ(n + 2) = [Π_{p∣n} (−(2/p))] [Π_{p∣n+2} (−(−2/p))] χ₈(n) χ₈′(n + 2)`. -/
theorem twin_frey_parity {n : ℕ} (hn : Odd n) (hs : Squarefree (n * (n + 2))) :
    (ArithmeticFunction.moebius n : ℤ) * ArithmeticFunction.moebius (n + 2) =
      (∏ p ∈ n.primeFactors, -jacobiSym 2 p) * (∏ p ∈ (n + 2).primeFactors, -jacobiSym (-2) p) *
        (ZMod.χ₈ (n : ZMod 8) * ZMod.χ₈' ((n + 2 : ℕ) : ZMod 8)) := by
  have hs1 : Squarefree n := Squarefree.of_mul_left hs
  have hs2 : Squarefree (n + 2) := Squarefree.of_mul_right hs
  have hn2 : Odd (n + 2) := hn.add_even even_two
  rw [frey_local_signs hs1, frey_local_signs hs2, ← jacobiSym.at_two hn, ← jacobiSym.at_neg_two hn2]
  have g1 : (2 : ℤ).gcd n = 1 := by
    show Int.gcd ((2 : ℕ) : ℤ) (n : ℤ) = 1
    rw [Int.gcd_natCast_natCast]; exact Nat.coprime_two_left.2 hn
  have g2 : (-2 : ℤ).gcd (n + 2 : ℕ) = 1 := by
    rw [Int.neg_gcd]
    show Int.gcd ((2 : ℕ) : ℤ) ((n + 2 : ℕ) : ℤ) = 1
    rw [Int.gcd_natCast_natCast]; exact Nat.coprime_two_left.2 hn2
  have e1 := jacobiSym.eq_one_or_neg_one g1
  have e2 := jacobiSym.eq_one_or_neg_one g2
  rcases e1 with h1 | h1 <;> rcases e2 with h2 | h2 <;> rw [h1, h2] <;> ring

/-! ## 3. What no polynomial can do -/

/-- **The Fricke sign at the twin levels is not periodic**: for no `M > 0` is `μ((m + M)² − 1) = μ(m² − 1)` for every `m`. -/
theorem twin_fricke_not_periodic {M : ℕ} (hM : 0 < M) :
    ¬ ∀ m : ℕ, ArithmeticFunction.moebius ((m + M) ^ 2 - 1) = ArithmeticFunction.moebius (m ^ 2 - 1) := by
  intro hper
  obtain ⟨p, hpM, hp⟩ := Nat.exists_infinite_primes (M + 1)
  have hpnd : ¬ p ∣ M := fun h => by have := Nat.le_of_dvd hM h; omega
  have hcop : Nat.Coprime M (p ^ 2) := Nat.Coprime.pow_right 2 ((Nat.Prime.coprime_iff_not_dvd hp).2 hpnd).symm
  haveI : NeZero (p ^ 2) := ⟨pow_ne_zero 2 hp.ne_zero⟩
  set u := ZMod.unitOfCoprime M hcop
  set k : ℕ := ((-(u⁻¹ : (ZMod (p ^ 2))ˣ) : ZMod (p ^ 2))).val
  have hdiv : p ^ 2 ∣ 1 + M * k := by
    rw [← ZMod.natCast_eq_zero_iff]
    push_cast
    rw [show (k : ZMod (p ^ 2)) = (-(u⁻¹ : (ZMod (p ^ 2))ˣ) : ZMod (p ^ 2)) from ZMod.natCast_zmod_val _]
    have hu : (M : ZMod (p ^ 2)) = (u : ZMod (p ^ 2)) := (ZMod.coe_unitOfCoprime M hcop).symm
    rw [hu, mul_neg, Units.mul_inv]
    ring
  have hiter : ∀ j : ℕ, ArithmeticFunction.moebius ((2 + M * j) ^ 2 - 1) = ArithmeticFunction.moebius (2 ^ 2 - 1) := by
    intro j
    induction j with
    | zero => simp
    | succ j ih => rw [show 2 + M * (j + 1) = (2 + M * j) + M by ring, hper, ih]
  have h3 : ArithmeticFunction.moebius (2 ^ 2 - 1) = -1 := by
    rw [show 2 ^ 2 - 1 = 3 by norm_num, ArithmeticFunction.moebius_apply_prime Nat.prime_three]
  have hzero : ArithmeticFunction.moebius ((2 + M * k) ^ 2 - 1) = 0 := by
    apply ArithmeticFunction.moebius_eq_zero_of_not_squarefree
    intro hsq
    have hfac : (2 + M * k) ^ 2 - 1 = (1 + M * k) * (3 + M * k) := by
      rw [show (2 + M * k) ^ 2 = (1 + M * k) * (3 + M * k) + 1 by ring]; simp
    rw [hfac] at hsq
    have hpp : p * p ∣ (1 + M * k) * (3 + M * k) := by rw [← sq]; exact Dvd.dvd.mul_right hdiv _
    exact (Nat.squarefree_iff_prime_squarefree.1 hsq) p hp hpp
  have := hiter k
  rw [hzero, h3] at this
  norm_num at this

/-- **No fixed character of a polynomial gives the Fricke sign at the twin levels**: for no `M > 0`, no integer polynomial `D` and no function `g`
on `ℤ/M` is `μ(m² − 1) = g(D(m) mod M)` for every `m`. -/
theorem no_polynomial_character {M : ℕ} (hM : 0 < M) (D : Polynomial ℤ) (g : ZMod M → ℤ) :
    ¬ ∀ m : ℕ, ArithmeticFunction.moebius (m ^ 2 - 1) = g ((D.eval (m : ℤ) : ℤ) : ZMod M) := by
  intro h
  apply twin_fricke_not_periodic hM
  intro m
  rw [h, h]
  congr 1
  rw [ZMod.intCast_eq_intCast_iff_dvd_sub]
  have := Polynomial.sub_dvd_eval_sub ((m : ℤ) + M) (m : ℤ) D
  push_cast
  rw [show ((m : ℤ) + M - m) = (M : ℤ) by ring] at this
  exact dvd_sub_comm.1 this

/-! ## The polynomial, start to finish -/

/-- **The Fricke sign and its polynomial.** The twin Frey curve reduces to a node with cone `y² = 2x²` at `p ∣ n` and `y² = −2u²` at `p ∣ n + 2`; the
multiplicative signs of a squarefree `n` multiply to `μ(n)(a/n)`; so the twin parity is the product of the Frey curve's local signs times
`χ₈(n) χ₈′(n + 2)`; and no fixed character of any integer polynomial in `m` gives `μ(m² − 1)`, which is not periodic. -/
theorem fricke_character_chain :
    (∀ n x u : ℤ, x * (x - n) * (x + 2) = x ^ 2 * (x + 2) - n * x * (x + 2) ∧ x ^ 2 * (x + 2) = 2 * x ^ 2 + x ^ 3 ∧
      (u - 2) * (u - 2 + 2) ^ 2 = -2 * u ^ 2 + u ^ 3) ∧
    (∀ n : ℕ, Squarefree n → ∀ a : ℤ, ∏ p ∈ n.primeFactors, -jacobiSym a p = (ArithmeticFunction.moebius n : ℤ) * jacobiSym a n) ∧
    (∀ n : ℕ, Odd n → Squarefree (n * (n + 2)) →
      (ArithmeticFunction.moebius n : ℤ) * ArithmeticFunction.moebius (n + 2) =
        (∏ p ∈ n.primeFactors, -jacobiSym 2 p) * (∏ p ∈ (n + 2).primeFactors, -jacobiSym (-2) p) *
          (ZMod.χ₈ (n : ZMod 8) * ZMod.χ₈' ((n + 2 : ℕ) : ZMod 8))) ∧
    (∀ M : ℕ, 0 < M → ¬ ∀ m : ℕ, ArithmeticFunction.moebius ((m + M) ^ 2 - 1) = ArithmeticFunction.moebius (m ^ 2 - 1)) ∧
    (∀ M : ℕ, 0 < M → ∀ (D : Polynomial ℤ) (g : ZMod M → ℤ),
      ¬ ∀ m : ℕ, ArithmeticFunction.moebius (m ^ 2 - 1) = g ((D.eval (m : ℤ) : ℤ) : ZMod M)) :=
  ⟨twin_frey_reduction, fun _ hs a => frey_local_signs hs a, fun _ hn hs => twin_frey_parity hn hs,
    fun _ hM => twin_fricke_not_periodic hM, fun _ hM D g => no_polynomial_character hM D g⟩

end RH.TwinPrime
