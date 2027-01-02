# What the number-field gas (join 906) latches on to — 2027-01-01

Tom: "follow the tree what else should this latch on to". `Vendor/Whole/Jan01/GasCharge/NumberField.lean` gives every number field `K` its gas, with the charge
`d₁(p) − 1` at `p`, the charged quotient `H` analytic on `Re s > ½` (`H = ζ_K/ζ` right of `1`), and the value at `s = 1` the class number formula
(`field_charge`, `field_gas`, `field_gas_at_one`). Found in the tree, by the objects:

**Status.** Items 1–3 built (Tom: "Build 1–3"): `Vendor/Whole/Jan01/GasCharge/Fields.lean`, join 915, standard axioms. Items 4–6 open.

## 1. One lemma: the charge is `χ` whenever `ζ_K = ζ · L(χ)` (cheap, exact)

- `d₁(p) = idealCount K p` for prime `p` (an ideal of prime norm is a prime of degree one).
- With `ζ_K = ζ L(χ)` right of `1`, the coefficients give `idealCount K p = 1 + χ(p)`, so `chargeK K p = χ(p)` at every prime, and
  `H = L(χ, ·)` on all of `Re s > ½` (identity theorem; `L(χ)` entire).
- The tree has three such fields: `RH.ShtukaRH.dedekindZeta_eq_gaussLFun` (`ℚ(i)`, `χ₄`), `RH.EisensteinCount.dedekindZeta_eq_leta0`
  (`ℚ(ω)`, `χ₋₃`), `RH.GoldenResidue.dedekindZeta_eq` (`ℚ(√5)`, `χ₅`).

## 2. The Kerr hole is the gas of `ℚ(i)`, the crystal the gas of `ℚ(ω)` (cheap, from 1)

- `hole_mass_gases`, `mass_over_time` (Corners, join 878): `4π^{−s}Γ(s)·s/(s − 1)·(neutral · charged χ₄) → 2E*(i, s)`. With 1, that is the gas of
  `ℚ(i)`: the hole's mass over all its times is the Gaussian field's gas.
- `crystal_gases`, `colour_over_time`: the same for `ℚ(ω)` and the crystal's colour.
- At `s = 1`: `RH.TwinObjects.residue_three` gives `π/(3√3)` for `ℚ(ω)`; six times it is `hex_mean`, the mean number of points on the
  hexagonal shells, `2π/√3`, four times the density of the hexagonal packing. The crystal's gas at the photon's point is read off the packing.
- `ℚ(i)`'s residue `π/4` is not in the tree; it is `residue_three`'s proof with `h = 1`, `w = 4`, `D = −4`, and then the gas gives Leibniz's
  `L(1, χ₄) = π/4`, as `GoldenResidue` got `L(1, χ₅)`.

## 3. The Gaussian field is the `ℤ²` shtuka rung (cheap, from 1)

- `RH.ShtukaRH`: the rung `1 ⊕ χ₄` (`gaussRep`) has `det(1 − X ρ(Frob_p)) = (1 − X)(1 − χ₄(p)X)` (`charpolyRev_gaussRep_frob`), trace `gaussCount p`.
- With 1: `d₁(p) = 1 + χ₄(p)` = the trace of Frobenius on the rung, so the field's charge is the rung's trace less its trivial part, and the
  field gas of `ℚ(i)` is the rung's gas. The cyclotomic-power rungs `∏ⱼ ζ(s − e j)` are shifted neutral gases, one counterterm each.

## 4. **[the product at `s = 1`: done 2027-01-02, join 1077; the charge as a sum of characters and the quotient at each prime: join 1098; the product over all primes right of `½` open]** Every cyclotomic field: join 906 is join 886, and the class number formula in `L(1, χ)` (moderate)

- For `p ∤ N`: all places over `p` have norm `p^{ord_N p}` and `#places · ord_N p = φ(N)` (`RH.CyclotomicStitch.absNorm_eq_and_deg_eq`,
  `card_pPlaces_mul_orderOf`), so `d₁(p) = φ(N)[p ≡ 1 (N)]` and `chargeK = Σ_{χ ≠ 1} χ(p)`: the field's charge is the sum of the
  `φ(N) − 1` charges of `cyclotomic_gases`.
- `H = ∏_{χ ≠ 1} L(χ, ·)` times the finitely many factors over `N`, on all of `Re s > ½`; at `s = 1`, Mathlib's residue of `ℚ(ζ_N)`
  (`2^{r₁}(2π)^{r₂} R h/(w√|D|)`) `= ∏_{χ ≠ 1} L(1, χ) ·` (factors over `N` at `1`). Not in the tree.

## 5. **[done 2027-01-02: the finite half join 1098, the count and the window join 1105, `RH.SplitPrimes`, on OpenAI's bound for Galois fields; the classes other than the identity open]** Split primes with square-root error (moderate to heavy)

- For Galois `K`, unramified `p`: `d₁(p) = [K:ℚ]` if `p` splits completely, else `0`. So `degree_one_primes` counts the split primes,
  `Σ_{p ≤ x split} log p = x/[K:ℚ] + O(√x log² x)`: a split prime in every `[x, x + C √x log² x]`, against OpenAI's `Chebotarev.auxPrime` (one in
  each window `[e^{m²}, e^{2m²}]`).
- Every rational class of `Gal(K/ℚ)` from the subfields' gases (permutation characters, Artin's induction). The constant depends on `K`, so this
  does not give `RH.InputJoins.ZilberPinkInput.ChebotarevBound` (uniform in the discriminant).

## 6. **[done 2027-01-02, join 1078]** The warm gas of the ideals (cheap to moderate)

- `RH.FrontPage.World.ofEnergies` with the ideals of `K` and energies `log N(I)`: warm exactly for `β > 1`, partition function `ζ_K(β)`, and it
  freezes at `β = 1` at the rate of the class number formula (`tendsto_sub_one_mul_dedekindZeta_nhdsGT`), as `primes_warm` does for `ζ`.
