# Twin primes over `𝔽_q[t]` for fixed `q`, in every degree: the route, what the tree has, what it lacks (2027-01-01)

Tom, 2027-01-01: "degrees above 4, and the twin prime statement over ℤ is what we need to solve", then "Fixed-q every degree".

## Target

Sawin–Shusterman (Ann. of Math. 2022); the short proof read on 2026-12-13 is J. D. Lichtman, "A short proof of the twin prime and
Goldbach conjectures over F_q[T]" (`primitiveprime/TwinGoldFqt` @ `67d6ad6`, 6 pages; notes in
`intake/raw/plans_2026-12-13/twin_gold_fqt/NOTES.md`, the PDF not on disk).

**Theorem 1 (as read).** `q = p^f` odd, `q > (600ep)²`. There is `c = c_q > 0` such that uniformly for `0 ≠ h`, `deg h < n`:
`Σ_{F monic, deg n} Λ(F) Λ(F + h) = 𝔖_q(h) qⁿ + O_q(q^{(1−c)n})`, `𝔖_q(h) = Π_{P | h} (1 − |P|⁻¹)⁻¹ Π_{P ∤ h} (1 − (|P| − 1)⁻²)`.
So `#{F monic of degree n : F, F + h irreducible} ~ 𝔖_q(h) qⁿ/n²` as `n → ∞` with `q` fixed.

Degree 2, 3, 4 are exact in the tree for every odd `q` (`card_twin_quadratic_chi4`, `nine_card_twin_cubic_*`,
`sixteen_card_twin_quartic`, `degreeFourCount`); every degree for `q` large against the degree is Bary-Soroker's count, in progress
(`2027-01-01_prime_tuples_every_degree.md`); infinitely many twin pairs for each `q ≥ 7` is `RH.TwinFq.twinPrimeStatementFq`. This
plan is the asymptotic count in every degree at one fixed `q`.

## The proof in four parts (as the 12-13 notes record it; exact statements to be taken from the paper)

1. **Split.** `Λ(F) = −Σ_{C | F} μ(C) deg C`, divisors split at `J = ⌊101n/200⌋`.
2. **Short divisors (Prop. 1).** For squarefree `g` of degree `m ≤ J` and a unit `a` mod `g`:
   `Σ_{F ≡ a (g)} Λ(F) = qⁿ/φ(g) + O(q^{(1−δ)(n−m)})`, `δ = ½ log_q(√q/(600ep))`. Two classes `a, b` are compared through the family
   `a(t) = (1 − t)a + tb` on the ordered-root cover; the difference of point counts `S_a(s) − S_b(s) = Σ c_α α^s` (trace formula) has
   every `|α| ≤ q^{(D+1)/2}` (Weil II, the top degree cancelling), and `Σ |c_α| ≤ b_c(G_a) ≤ 2^{D+5n+1}` (Lemma 2, Betti numbers of
   an intersection of quadrics) makes the bound explicit at `s = 1` (the pole argument). Averaging over `b` gives the main term.
3. **Long divisors (Prop. 2).** `μ(C)` and `μ(C)μ(Z)` in progressions: Pellet, `μ(f) = (−1)^{deg f} χ(disc f)`, turns them into
   quadratic-character sums, bounded by a short-versus-complete trace-sum comparison (Lemma 3, Sawin–Shusterman's conductor bound
   for Kummer local systems).
4. **Main term.** `A_h(z) = Σ μ(C)/φ(C) z^{deg C} = (1 − z) H_h(z)`; the short-divisor main terms sum to `−A_h′(1) = 𝔖_q(h)`;
   Cauchy on `|z| ≤ √q` for the tail.

## What the tree has (searched 2027-01-01)

| piece | in the tree |
|---|---|
| **Weil II**, weights `≤ i` on `Hⁱ_c(X_k̄, ℱ_ρ)` for `X` connected, separated, of finite type over `𝔽_q`, every dimension, no hypothesis | `Stacks.EtaleCohomology.LAdicSheaf.weightBound` (Tag 03VH), `Ports/AxiomWeil/StacksFrontier/AlgebraicGeometry/EtaleCohomology/Trace/WeilIIWeightBound.lean`; constant coefficients through `hasDeligneConclusions_one` (`Ports/AxiomWeil/Weil/.../DeligneConjectureConclusions.lean`). The 12-13 notes said Weil II was not in the record; it is now (the port compiles on our pin). |
| **Trace formula** in every dimension, with finiteness of `Hⁱ_c` and `0 ≤ i ≤ 2 dim X` | `Stacks.EtaleCohomology.LAdicSheaf.traceFormula` (Tag 03V2), `.../Trace/LAdicTraceFormulaFinal.lean` |
| Weil I in every dimension (smooth proper) | `RH.WeilDischarge.weilConjectures` |
| the pole argument (a bound `C R^s` for every `s` gives `‖α‖ ≤ R` and the constant `Σ‖c_i‖`) | `RH.TwinGoldFqt.pole_argument`, `pole_argument_bound`, `Vendor/Whole/Dec13/TwinGoldFqt/PoleArgument.lean` |
| Pellet's formula | `RH.TwinPrime.pellet` |
| two-point Chowla in every degree, `q` large against `n` | `RH.ChowlaAll.chowla_two_point` |
| twisted Chebotarev on a cover of the line, field size `q²` | `RH.PrimeTuples.chebotarev_twisted` (join 872) |
| Stepanov for hyperelliptic curves; Schwartz–Zippel | `P2MW.S_WeilStepanov_weil_stepanov.solution`; `MvPolynomial.schwartz_zippel_totalDegree` |

## What it lacks

- **(a) The bridge.** An affine variety `{x ∈ 𝔸ᴺ : f₁ = … = f_r = 0}` over `𝔽_q` as a scheme of the port (`B.Scheme`, separated, of finite
  type, with a `CompactificationOf`), its `𝔽_{q^s}`-points matched to the solutions in `𝔽_{q^s}ᴺ`, and the Frobenius traces on `Hⁱ_c`
  giving `#X(𝔽_{q^s}) = Σ_i (−1)^i Tr(F^s | Hⁱ_c)`. Without it, 03V2 and 03VH say nothing about a concrete count. The `τ` work left
  exactly this as a hypothesis (`TowerPointSide`, `Dec29/TauWeilII`), so the bridge serves both.
- **(b) The Betti bound** (Lemma 2): `Σ_i dim Hⁱ_c(G_a) ≤ 2^{D+5n+1}`. Not in the tree or the port (the port's `bettiNumber` has only
  the vanishing above `2 dim`). The pole argument needs only `Σ |c_α|`, which is at most the total degree of the zeta function, so
  Bombieri's bound on that degree (1978) would serve as well as Katz's bound on sums of Betti numbers (2001).
- **(c) Lemma 3**: Sawin–Shusterman's conductor bound, short against complete trace sums of Kummer local systems.
- **(d) The setting**: residues modulo `g`, the unit group `G_a`, the ordered-root cover and the family `a(t)`; the combinatorics of
  parts 1 and 4.

## The paper, read whole (2027-01-01)

Downloaded at Tom's word from `primitiveprime/TwinGoldFqt` @ `67d6ad6bf08ec995e388916cc9f79ba55e717019`, sha256 `8e99933b…5ffee96c` (the
hash recorded on 12-13); kept as `literature/papers/lichtman_2026-12-12_twin_goldbach_fqt.pdf`. Six pages, all read. It says the
proof uses only Deligne's bound (Weil II 3.3.1), 2-adic étale cohomology, Artin vanishing and generic affine weak Lefschetz
(Katz, JAMS 1993, Appendix A).

**The proof splits into an elementary layer and exactly two cohomological inequalities.** Both inequalities have elementary
statements (sums over polynomials over `𝔽_q`); only their proofs use cohomology.

- **(I) Comparison of two classes** (the cohomological core of Prop. 1, p. 3). `q` odd; `g` monic squarefree of degree `m ≥ 1`,
  `n > m`, `D = n − m`; `a, b` units mod `g`; `S_a(1) = Σ_{F monic, deg n, F ≡ a (g)} Λ(F)`. Then
  `|S_a(1) − S_b(1)| ≤ n 2^{D+5n+2} q^{(D+1)/2}`.
  Proof: the twisted trace formula on the ordered-root cover `X_a` (`S_a(s) = Σ_i (−1)^i Tr(σ Fr^s | Hⁱ_c(X_a))`, `σ` an `n`-cycle);
  the family over the line `a(t) = (1 − t)a + tb` and its compactification in `(ℙ¹)ⁿ × C` (boundary strata étale-locally a
  product, so `K = R(f̄z)_* z^* Ru_* ℚ₂` has lisse cohomology sheaves); Artin vanishing and generic base change for `i > D + 1`, so
  the traces agree there; Weil II for `i ≤ D + 1` gives `|S_a(s) − S_b(s)| ≤ C q^{s(D+1)/2}`. Total multiplicity: the unit group
  `G_a` of `O[T]/(F)`, the sheaves `E_j = R^{2n−j}π_! ℚ₂(n − j)` with stalks `Λ^j` of the permutation representation on the roots,
  `S_a(s) = Σ_{j,u} (−1)^{u+j+1} j Tr(Fr^s | H^u_c(B_a, E_j))`, the Leray sequence degenerating by the weights of `[L] : u ↦ u^L`,
  so `Σ_j b_c(B_a, E_j) = b_c(G_a)`; Bézout presents `G_a` by `2n` quadrics in `D + 3n` variables; Lemma 2 gives
  `b_c(G_a) ≤ 2^{D+5n+1}`; the pole argument (`RH.TwinGoldFqt.pole_argument_bound`) gives (I).
  - **Lemma 1** (p. 4): the complement `U` of at most `s` affine hyperplanes, odd characteristic: products of `i` Kummer classes span
    `Hⁱ(U, 𝔽₂)`, `dim Hⁱ(U, 𝔽₂) ≤ C(s, i)`.
  - **Lemma 2** (p. 4): `V ⊂ 𝔸ᴺ` smooth of pure dimension `N − r`, cut out by `r` equations of degree `≤ 2`, odd characteristic:
    `b_c(V) ≤ 2^r C(N + 1, r + 1)`. Weak Lefschetz on a flag of sections, a pencil to diagonal quadrics, squaring maps and Kummer
    sheaves, Lemma 1.
- **(II) Lemma 3, short against complete sums** (p. 5). Finitely many primes `P`, punctures `C_P ⊂ k_P = 𝔽_q[T]/P`, `u_P` vanishing on
  `C_P` and elsewhere a product of `η_P(x − a)` over a subset of `a ∈ C_P` (`u_P = 1` at other primes), `M = Σ_P |C_P| deg P`,
  `⟨u_P⟩ = |P|⁻¹ Σ_{x ∈ k_P} u_P(x)`. For `t ≥ 1`:
  `|q^{−t} Σ_{deg v < t} Π_P u_P(v mod P) − Π_P ⟨u_P⟩| ≤ 2 Σ_{i ≥ t−1} C(M, i) q^{−i/2}`.
  Proof: a quadratic Kummer local system on a product of punctured lines, Lemma 1 for the restriction to the affine `t`-space,
  integral vanishing by Nakayama, the trace formula, duality and Weil II weights.

**The elementary layer** (no cohomology; the tree's inputs are Pellet, the pole argument, counting):
- **Section 1** (pp. 1–2): `S_n(h) = Σ Λ(F) Λ(F + h)`, `Λ(F) = −Σ_{C | F} μ(C) deg C`; the split at `J = ⌊101n/200⌋`; dropping
  `(B, h) = 1` costs `< n`; Prop. 1 for `j ≤ J`, Prop. 2 for `j > J`; `A_h(z) = Σ_{(C,h)=1} μ(C)/φ(C) z^{deg C} = (1 − z) H_h(z)`,
  `Π_P (1 − z^{deg P}/|P|)⁻¹ = 1/(1 − z)`; `ω(R) = o(n)` for `deg R ≤ 2n`; Cauchy on `|z| ≤ √q`; `Σ_j j [z^j] A_h = −𝔖_q(h)`;
  `c < min(101/400, 49δ/100, c₁)`.
- **Prop. 1 from (I)** (p. 3): `Σ_{F ∈ M_n} Λ(F) = qⁿ`; the average `φ(g)⁻¹ Σ*_b S_b(1) = (qⁿ − E_g(n))/φ(g)`, `E_g(n) ≤ m`;
  `D ≥ 49n/100`, `2^{1+500/49} < 1800e ≤ 600ep < √q`.
- **Prop. 2 from (II) and Pellet** (pp. 4–6): `N = BC + h = QZ` with `deg Q ≤ n/2` (5); `W = r + s^p` over the derivative;
  Pellet with the derivative, `μ(f) = ε Π_{P^e ∥ D, P ∤ A} η_P(s + c_P)^e`; Section 5: `M < 3n`, `R = 600p`, `|⟨u_P⟩| ≤ |P|⁻¹` at
  `P | A` (`Σ_x η_P((x − a)(x − b)) = −1`), the count of `Y` with `λAGY² ≡ Qu′ − Q′u (mod Q²)`,
  `0 < c₁ ≤ min(1/3200, ϵ/(200p))`, `ϵ = 2δ`.
- **The end** (p. 6): proper prime powers contribute `≪ n q^{n/2}`; `𝔖_q(h) ≥ 𝔖_q(1) > 0`.

**The cohomology (I) and (II) need, against the port** (`Ports/AxiomWeil`, searched 2027-01-01): Weil II (`LAdicSheaf.weightBound`,
03VH) and the trace formula (`LAdicSheaf.traceFormula`, 03V2) are there; twisted trace formulas (`Trace/Coefficient*TwistedTraceFormula*`),
Poincaré duality (`Duality/PoincareDuality*`), proper base change (`ProperBaseChange/`), Leray (`*Leray*`), Kummer theory
(`Purity/Kummer*`) and affine vanishing for higher direct images (`SmoothBaseChange/HigherDirectImageAffineVanishing`) appear by
name; no file is named for Künneth, Artin vanishing on affine varieties, generic base change or Katz's affine weak Lefschetz. Each of
these is to be searched by statement before any is called missing. And the bridge (a) above.

## In Lean so far (2027-01-01)

- `Vendor/Whole/Jan01/TwinEveryDegree/Defs.lean` (`RH.TwinEveryDegree`, compiles, no `sorry`, in `Vendor.lean`): `polyLambda`,
  `twinSum`, `progSum`, `polyNorm`, `singFactor`, `singSeries` (`𝔖_q(h)` as a product over `MonicIrr F`), `quadChar`, `lowPoly`,
  `uLocal`, `avgLocal`, and the three statements as `Prop`s: **`TwinCountEveryDegree`** (Theorem 1, the target), **`ClassComparison`**
  ((I)), **`ShortComplete`** ((II)). Nothing assumes them.
- **Proved** (`PrimePoly.lean`, standard axioms, in `Vendor.lean`): `sum_polyLambda_monicOf`, the prime polynomial theorem
  `Σ_{F monic, deg n} Λ(F) = qⁿ`; with `sum_natDegree_irreducible_dvd` (`Σ_{d | n} d π(d) = qⁿ`, the normalized factors of
  `X^{qⁿ} − X`), `polyLambda_pow` (`Λ(Pᵏ) = deg P`), `exists_of_polyLambda_ne_zero`. Neither Mathlib nor the tree had the exact count
  (Alpöge's `IrredCountUpper`, `IrredCountLower` bound it).
- **Statements fixed and type-checked with the assembly** (`Statements.lean`, in `Vendor.lean`): `polyTotient`, `aSum`, `longSum`,
  `deltaQ`; `MainTermBound`, `ShortDivisors`, `LongDivisors`; the assembly
  `twinCountEveryDegree_of_inputs : ClassComparison F → ShortComplete F → TwinCountEveryDegree F` type-checks against stubs
  (`mainTermBound`, `shortDivisors_of`, `longDivisors_of`, `twinCount_of … (hM : MainTermBound F)`).
- **Proved, for the main term** (standard axioms, in `Vendor.lean`): `PrimeCount.lean`: `card_monicIrrDeg_mul_le` (`d π(d) ≤ q^d`),
  `sum_natDegree_primeDivisors_le`, `card_primeDivisors_le` (`ω(h) ≤ Σ_{d ≤ K} π(d) + deg h/(K + 1)`), `card_primeDivisors_le_pow`
  (`ω(h) ≤ q^{K+1} + deg h/(K + 1)`); `Totient.lean`: `coeff_lowPoly`, `lowPoly_injective`, `natDegree_lowPoly_lt`,
  `polyTotient_of_irreducible` (`φ(P) = q^d − 1`); `TotientMul.lean`: `isUnit_mk_iff`, `polyTotient_eq_card_units`
  (`φ(C) = |(F[X]/(C))ˣ|`), **`polyTotient_mul`** (Chinese remainder theorem), `polyTotient_prod`
  (`φ(Π_{P ∈ T} P) = Π (q^{deg P} − 1)`); `ASum.lean`: `primesUpTo`, `prod_primeDivisors_of_squarefree`, `primeDivisors_prod`,
  `moebius_div_totient_prod`, **`aSum_eq_sum_subsets`** (`a_j(h) = Σ_{T, Σ deg = j, P ∤ h} Π_{P ∈ T} (−1/(|P| − 1))`); `UFCount.lean`: `expMultiset`,
  `expVecs`, **`card_expVecs`** (exponent vectors over the primes of degree `≤ N` with `Σ m_P deg P = i ≤ N` number `q^i`: unique
  factorisation as a count, (A) below); `GenPoly.lean`: `aPoly`, `ePoly`, **`coeff_aPoly`** (`a_j(h)`), **`coeff_ePoly`** (`1`,
  so `ePoly = 1/(1 − X)` in degrees `≤ N`), **`coeff_aPoly_mul_ePoly`** (`b_i(h) = Σ_{j ≤ i} a_j(h)` are the coefficients of
  `aPoly · ePoly = Π_P (1 − [P ∤ h] X^{deg P}/(|P| − 1)) Σ_m X^{m deg P}/|P|^m`, the truncation of `H_h`); `Majorant.lean`: `Maj`,
  `maj_add`, `maj_sub`, `maj_mul`, `maj_prod`, `maj_sum`, `maj_C_mul_X_pow`, **`coeff_le_eval`** (`|fᵢ| rⁱ ≤ g(r)`).
- **Proved, the local factors** (`LocalFactor.lean`): `ePart`, `locPoly`, `aPoly_mul_ePoly_eq`, **`locPoly_expand`** (the
  telescoping below), `locMaj`, **`maj_locPoly`**. `HBound.lean`: `eval_ePart_le` (`≤ 1/θ` at `P ∣ h`),
  `eval_locMaj_le_of_not_dvd` (`≤ 1 + (4/θ) q^{−3 deg P/2}` at `P ∤ h`); `BBound.lean`: `sum_primes_le`, `prod_eval_locMaj_le`,
  **`abs_bSum_le`**: `|b_i(h)| = |Σ_{j ≤ i} a_j(h)| ≤ θ^{−ω(h)} e^{4/θ²} q^{−i/2}` for every `h ≠ 0` and `i`, `θ = 1 − q^{−1/2}` (the
  Cauchy-bound step of p. 2, proved). **Left for the main term**: (C) `θ^{−ω(h)} ≤ C_ε q^{εn}` from `card_primeDivisors_le_pow`;
  (D, half done: `SingSeries.lean`, `summable_singFactor_sub_one`, **`multipliable_singFactor`**,
  **`tendsto_prod_singFactor`**: `𝔖_q(h) = lim_N Π_{deg P ≤ N} singFactor h P`; done: `SingLimit.lean`, `summable_bSum`,
  `eval_one_locPoly`, `tendsto_prod_one_sub`, `abs_eval_one_G_sub_le`, **`singSeries_eq_tsum`**) `𝔖_q(h) = Σ_i b_i(h)`: `eval 1 (Π_{deg P ≤ N} L_P) = Π singFactor · Π (1 − |P|^{−(N+1)})`, the tail of the coefficients, the
  multipliability of `singFactor` and the partial products along `N`; (E) `Σ_{1 ≤ j ≤ J} j a_j + 𝔖 = J b_J + Σ_{i ≥ J} b_i`. The local factors, `d = deg P`, `Q = q^d`, `a = aCoef h P`, `E_P = Σ_{m ≤ N} Q^{−m} X^{dm}`:
  for `P ∣ h`, `L_P = E_P`, its own majorant, value at `√q` `Σ_{m ≤ N} x^m ≤ 1/(1 − x)`, `x = q^{−d/2}`; for `P ∤ h`,
  `L_P = (1 − aX^d) E_P = 1 + Σ_{m < N} (Q^{−(m+1)} − aQ^{−m}) X^{d(m+1)} − aQ^{−N} X^{d(N+1)}` (telescoping), majorant value at `√q`
  `1 + Σ_{m < N} x^{m+1}/(Q − 1) + x^{N+1} Q/(Q − 1) ≤ 1 + x/((Q − 1)(1 − x)) + 2x^{N+1}` (`|Q^{−(m+1)} − Q^{−m}/(Q−1)| = Q^{−m}/(Q(Q−1))`).
  Then `Π_{P ∤ h} ≤ exp(Σ_d π(d) c_d) ≤ K_q` (`card_monicIrrDeg_le`, `N ≥ 4`), `Π_{P ∣ h} ≤ (1 − q^{−1/2})^{−ω(h)}`, so
  `|b_i| ≤ K_q (1 − q^{−1/2})^{−ω(h)} q^{−i/2}` (`coeff_le_eval` at `r = √q`, `coeff_aPoly_mul_ePoly`).
- **The main term is proved** (2027-01-01, `MainTerm.lean`, standard axioms): **`mainTermBound : MainTermBound F`** for every
  finite field, i.e. `|Σ_{1 ≤ j ≤ J} j a_j(h) + 𝔖_q(h)| ≤ C_ε q^{εn − J/2}` for `h ≠ 0`, `deg h < n`, `J ≤ n`; via `sum_mul_aSum`
  (summation by parts), `main_identity` (`= J b_J + Σ_i b_{i+J}`), `main_abs_le`, and `ω(h) = o(n)`. So the assembly needs
  only `ShortDivisors` and `LongDivisors`: left in the elementary layer are Prop. 1 from (I) and Prop. 2 from (II), and the
  assembly of Section 1.
- **The main term, route as carried out** (coefficients, no complex analysis): `H_h(z) = Σ_i b_i z^i`; `a_j = b_j − b_{j−1}`, so
  `Σ_{1 ≤ j ≤ J} j a_j + 𝔖_q(h) = Σ_{i ≥ J} b_i + J b_J` once `𝔖_q(h) = Σ_i b_i`; `|b_i| ≤ G(√q) q^{−i/2}` with `G` the majorant product
  (nonnegative coefficients), `G(√q) ≤ (1 − q^{−1/2})^{−ω(h)} K_q`, `ω(h) = o(n)` from `card_primeDivisors_le_pow`. Next bricks: (A, done as `card_expVecs`) the
  unique-factorisation identity `Π_{deg P ≤ N} Σ_k (X^{deg P}/|P|)^k ≡ Σ_{i ≤ N} Xⁱ (mod X^{N+1})` (monic polynomials of degree `i`
  counted by multisets of primes); (B) the local factors of `H_h` and the majorant evaluated at `√q`; (C) `ω(h) = o(n)` as
  `(1 − q^{−1/2})^{−ω(h)} ≤ C_ε q^{εn}`; (D) `singSeries` as the limit of the finite products, `𝔖_q(h) = Σ_i b_i`; (E) the assembly.
- Stopped 2027-01-01 at Tom's word ("no massive agents swarms", "you do it"): the four agents for the main term, Prop. 1, Prop. 2 and
  the assembly were stopped; no file of theirs was left. The work goes on in the main session, one part at a time.
- To fix next against `Defs.lean`: `polyTotient` and `a_j(h) = Σ_{C monic, deg j, (C, h) = 1} μ(C)/φ(C)`; the Euler product and
  `Σ_j j a_j(h) = −𝔖_q(h)` with the tail bound; Prop. 1 from `ClassComparison`; Prop. 2 from `ShortComplete` and Pellet; the assembly
  `ClassComparison F → ShortComplete F → TwinCountEveryDegree F`. Then (I) and (II) themselves, in the port.

## Order of work

1. Paper read whole (done); statements fixed above.
2. The elementary layer in Lean, against (I) and (II) as fixed statements: Theorem 1 from (I), (II) and Pellet. One agent per
   part: the prime polynomial theorem and the Euler product (`Σ_{F ∈ M_n} Λ(F) = qⁿ`, `A_h = (1 − z) H_h`); Section 1; Prop. 1
   from (I); Prop. 2 from (II).
3. The bridge (a), in the port's cone (building there starts the rebuild of about 2,164 port modules: at a quiet time, one build).
4. Prop. 1 on (a), 03V2, 03VH, the pole argument and (b).
5. Prop. 2 on Pellet and (c); the assembly.
