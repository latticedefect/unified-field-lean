# 5. The first object: a right triangle of area `n`

## Where it sits

At hub 4, the inversion, and it is the first place the picture is run forwards until it produces a thing you can
draw.

## What it does for the picture

Everything else in the picture is a statement that two descriptions agree. This one uses the agreement. The chain is:

1. the sign of the functional equation of a curve's `L`-function, its parity under `s ↦ 2 − s`;
2. the sign is `(−1)` to the rank of the curve (`sign_eq_neg_one_pow_rank`), because the order of vanishing at the
   centre is the rank;
3. so sign `−1` gives a rational point of infinite order;
4. on the curve `y² = x³ − n²x` such a point is a right triangle with rational sides and area `n`.

In the dictionary the inversion is the exchange of the two horizons, and step 2 is the density functional: the rank
is the residue of the excess of the primes' densities. So the triangle exists because the wave of its curve is odd
under the exchange. The only arithmetic input for each `n` is one Jacobi symbol.

It also shows the picture used as an instrument. The level of the base curve is a power of 2 whose exponent is never
computed. Its parity is read off a curve whose rank is known by descent: `3` is not such an area, so the curve of 3
has rank 0, so its sign is `+1`, and that fixes the parity. A known rank calibrates the sign; the sign then gives the
rank elsewhere.

## The statement

Every squarefree `n ≡ 5, 6` or `7 mod 8` is the area of a right triangle with rational sides.

```lean
def IsCongruent (n : ℚ) : Prop   -- the area of a right triangle with rational sides

theorem RH.CongruentNumber.isCongruent_of_mod_eight {n : ℕ} (hsq : Squarefree n)
    (h : n % 8 = 5 ∨ n % 8 = 6 ∨ n % 8 = 7) : IsCongruent n
```

File: `Vendor/Whole/Dec25/CongruentNumbers/SixModEight.lean` (with `FiveModEight.lean`, `SevenModEight.lean`).

## What it rests on

- **Ported, used by name.** OpenAI's rank statement (`weakBSD`, as `RH.DensityFunctional.weakBSD_rat`) and OpenAI's
  modularity theorem (`LT.modularity`). The theorem is exactly as sound as those two.
- **This project's.** The twist of a weight-two cusp form by a quadratic character and the sign of its functional
  equation (`twistF_fricke`, `isCompletion_of_cusp`); the local factors of `y² = x³ − d²x` at every prime, the prime 2
  included (`twistAtlas_poly`, `economical_cn_two`); and the descents that fix the base signs: Fermat's proof that 1
  is not such an area, and the same for 2, 3 and 10 (`not_isCongruent_one`, `not_isCongruent_two`,
  `not_isCongruent_three`, `not_isCongruent_ten`).

That these three classes follow from the conjecture of Birch and Swinnerton-Dyer is classical. What is new is that
the hypothesis is gone.

## Where it is not closed

- The classes `1, 2, 3 mod 8` have sign `+1`, and parity does not decide. The tree has infinite families that are not
  such areas (`not_isCongruent_prime` and two more). A full criterion there is Tunnell's theorem; files for it
  are in the same folder (`Tunnell*.lean`) and were not read for this note.
- The theorem says a triangle exists. It does not construct it.

## Axioms

`isCongruent_of_mod_eight`, `sign_eq_neg_one_pow_rank`: each `[propext, Classical.choice, Quot.sound]`, printed
2026-12-25 at commit `ac703b521` by `docs/notes/check/FirstObject.lean` against the existing build. This check loads
the port of OpenAI's proof and took about three and a half minutes.
