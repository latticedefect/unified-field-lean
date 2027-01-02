# Chebotarev with the error of a square root, 2027-01-02

**Superseded the same day, nothing built.** Chebotarev with the error of a square root, for every class and with the constant uniform in the discriminant (Lagarias–Odlyzko under GRH), is already proved: Alpöge's `w085756`, in his accepted Lean, in the tree as `RH.InputJoins.ZilberPinkInputFrobenius.ChebotarevBound` (`Vendor/Whole/Dec25/InputJoins/ZilberPinkInputFrobenius.lean`, named, not built at this pin). Joins 1105 and 1106 are special cases of it (the identity class, constant depending on the field). Tom 2027-01-02: "I feel we're doing basic math already done". The route below was not needed.

Tom: "can we keep chasing this all the way". After join 1105 (the primes that split completely, `RH.SplitPrimes.split_primes`) and join 1106 (OpenAI's auxiliary split prime from it).

## Where it stands

For `K` Galois over `ℚ` with group `G` of order `n`, and a prime `p` that does not ramify, the places over `p` have Frobenius elements that fill one conjugacy class `C_p`. OpenAI's weight `mass g p` (`OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.mass`) is the share of the places over `p` with Frobenius `g`: `1/|C_p|` on `C_p`, zero elsewhere, and `Σ_g mass g p = 1`. Chebotarev with error says: for every `g`,

`Σ_{p ≤ x} mass g p · log p = x/n + O(√x log² x)`,

so the primes with Frobenius in a class `C` are `|C|/n` of all primes.

What the tree has:
- **analytic, every number field `k`**: the places of degree one counted with the error of a square root (`RH.GasCharge.degree_one_primes`, from von Koch for every field, `RH.NFExplicit.psiBoundK_all`).
- **OpenAI, the bridge**: for a subfield `k ⊂ K`, the places of `k` of degree one over `p` are `[k:ℚ] Σ_{h ∈ Gal(K/k)} mass h p`, for all but finitely many `p` (`Primes.eventually_sum_ones`, used in `Primes.frobZeta`).
- **OpenAI, every class, no error**: the series `Σ mass g p · log p · p^(−s)` continues to `Re s > ½` with one pole, at 1, of residue `1/n` (`Primes.frobAnalytic`, through Hecke characters and class field theory), and the qualitative Chebotarev (`RH.InputJoins.RestD9.openai_chebotarev`).

## The route: the subfields give every cyclic subgroup, and Möbius gives the generators

With `μ_x(A) = Σ_{p ≤ x} Σ_{h ∈ A} mass h p · log p` for a set `A ⊂ G`:

1. **Every subgroup.** For a subgroup `H` with fixed field `k`: `μ_x(H) = x/[G:H] + O(√x log² x)`. From the bridge and the analytic count for `k`; the finitely many exceptional primes cost a constant.
2. **The generators of a cyclic subgroup.** For `g` of order `m`, the subgroups of `⟨g⟩` are `⟨g^(m/d)⟩`, `d | m`, and `[ord h = m] = Σ_{d | m} μ(m/d) [h ∈ ⟨g^(m/d)⟩]` on `⟨g⟩` (Möbius). So `μ_x(gen ⟨g⟩) = φ(m)/n · x + O(√x log² x)`.
3. **Classes up to rationality.** `mass` is constant on conjugacy classes (the Frobenius of `σ v` is `σ g σ⁻¹`). So for the set of `h` with `⟨h⟩` conjugate to `⟨g⟩` (the *division* of `g`), `μ_x = |div g|/n · x + O(√x log² x)`.
4. **Rational groups.** Where every class is a division (`Sₙ`, every `G` of exponent 2, 3, 4 or 6 with rational characters), this is Chebotarev with error for every class.

## Fixed statements

```lean
-- 1
theorem subgroup_count (H : Subgroup Gal(K/ℚ)) : ∃ C, 0 < C ∧ ∀ t ≥ 0,
  |∑ p ∈ primesLE t, (∑ h ∈ H, mass h p) * logp p - Real.exp t / H.index| ≤ C * Real.exp (t/2) * (1 + t)^2
-- 2
theorem generator_count (g : Gal(K/ℚ)) : ∃ C, 0 < C ∧ ∀ t ≥ 0,
  |∑ p ∈ primesLE t, (∑ h with Subgroup.zpowers h = Subgroup.zpowers g, mass h p) * logp p
     - (orderOf g).totient / Nat.card Gal(K/ℚ) * Real.exp t| ≤ C * Real.exp (t/2) * (1 + t)^2
-- 3
theorem division_count (g : Gal(K/ℚ)) : ... the same for {h | ∃ σ, zpowers h = σ • zpowers g}, with |div g| / n
-- 4
theorem chebotarev_rational (hG : ∀ g h, zpowers h = zpowers g → IsConj g h) (g) : ... for the class of g, |class g| / n
```

## Not on this route

The classes that are not divisions (the non-rational characters) need Hecke `L`-functions with the error term: the count of `Σ χ(𝔭) log N𝔭` for a Hecke character, the tree's von Koch for `ζ_K` redone for `L(χ)`. OpenAI's `frobAnalytic` gives the continuation to `Re s > ½`; the error term would need growth bounds for it as well. A uniform constant in the discriminant (`RH.InputJoins.ZilberPinkInput.ChebotarevBound`) is a further step again.

## Log

| Step | Status | Lean, commit |
|---|---|---|
| 1 subgroups | | |
| 2 generators | | |
| 3 divisions | | |
| 4 rational groups | | |
