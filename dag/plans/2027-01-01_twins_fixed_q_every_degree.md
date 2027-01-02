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
- **Prop. 1 is proved** (2027-01-01, `ShortAvg.lean`, `Short.lean`, standard axioms): **`shortDivisors_of : ClassComparison F →
  ShortDivisors F`**. `sum_progSum_unitRes` (the classes prime to `g` average to `Σ_{(F,g)=1} Λ(F)`), `sum_lambda_not_coprime_le`
  (the prime powers not prime to `g` weigh `≤ n ω(g)`), `progSum_sub_avg_le` (`|S_a − qⁿ/φ(g)| ≤ n 2^{D+5n+2} q^{(D+1)/2} + nm`), then
  the numerics with `(1 − δ) log q = (3/4) log q + (1/2) log(600ep)`.
- **Prop. 2, the plan** (pp. 4–6). (a) The von Mangoldt identity over `F[X]`: `Λ(N) = −Σ_{L ∣ N monic} μ(L) deg L` (also the first
  line of Section 1). (b) The factorisation (5): for `j > J`, `N = BC + h = QZ` with `deg Q ≤ n/2`, `C = u + QW`, `Z = v₀ + BW`,
  `W ∈ M_d`, `d = j − k > n/200`, so `longSum` is a sum over at most `q^{n−d}` pairs `(B, Q)` (weights `≤ 2n⁴` in all) of the two
  `W`-sums `Σ_W μ(C)` and `Σ_W μ(C) μ(Z)`. (c) The `W`-sums are `O(q^{d − c₁ n})`: the fibres `W = r + s^p` over the derivative;
  `D = Af′ − A′f = A²r′ + Aa′ − A′a` is constant on a fibre; Pellet with the derivative,
  `μ(f) = ε Π_{P^e ∥ D, P ∤ A} η_P(s + c_P)^e`, `c_P^p = r + a/A (mod P)`; `ShortComplete` on each fibre with `R = 600p`; the local
  averages `|⟨u_P⟩| ≤ |P|⁻¹` at `P ∣ A`; the count `q^{d/2 + o(n)}` of the `Y` with `λAGY² ≡ Qu′ − Q′u (mod Q²)`; and
  `0 < c₁ ≤ min(1/3200, ϵ/(200p))`, `ϵ = 2δ`. Order: (a) first (it is needed by the assembly too), then (b), then (c).
  **(a) is proved** (`VonMangoldt.lean`, standard axioms): `sum_powerset_signed`, `polyLambda_eq_signed`, `sum_moebius_dvd_eq`,
  **`polyLambda_eq_neg_sum`**: `Λ(N) = −Σ_{j ≤ n} j Σ_{C ∈ M_j, C ∣ N} μ(C)` for `N` monic of degree `n`.
  **The split, stated** (`LongStatements.lean`): `WSumBound F c₁ K` (the two `W`-sums `≤ K q^{d − c₁ n}` for all the data of (5));
  `LongFromWSum F` ((b): `WSumBound → LongDivisors`), `WSumFromShortComplete F` ((c): `ShortComplete → ∃ c₁ K, WSumBound`);
  `longDivisors_of_halves` (proved). (b) in pieces: the parametrisation `C = u + QW` of the `C ∈ M_j` with `Q ∣ BC + h`
  (`(B, Q) = (Q, h) = 1`, `u ≡ −h/B (mod Q)`); complementary divisors `L ↔ N/L`; the bound
  `Σ_{k'} k' · q^{k} · K q^{j−k−c₁n} ≤ n(n+1) K q^{j − c₁ n}` per `(j, B)`, then `Σ_B`, `Σ_j j` to `2n⁴ K q^{(1−c₁)n}`.
  **(b) is proved** (2027-01-01, `LongParam.lean`, `LongWSum.lean`, `LongAssembly.lean`, standard axioms): **`longFromWSum :
  LongFromWSum F`**, with no hypothesis on `q`. `sum_dvd_eq_sum_W` (the `C ∈ M_j` with `Q ∣ BC + h` are `u + QW`, `W ∈ M_{j−k}`),
  `divByMonic_eq` (`Z = v₀ + BW`), `sum_dvd_compl` (`L ↦ N/L` exchanges the divisors of degree `k` and `n − k`), `coprime_of_dvd`
  (the terms with `(B, Q) ≠ 1` or `(Q, h) ≠ 1` are empty), `abs_sum_Q_le` (one `Q`), `abs_Y_le` (one degree of divisors:
  `≤ K q^{j − c₁n}`), `expand_X`, `abs_X_le` (one `B`: `≤ (n+1)n K q^{j−c₁n}`), `abs_longSum_le` (`|longSum n h| ≤ 2K n⁴ q^{(1−c₁)n}`),
  and `longDivisors_of : WSumFromShortComplete F → ShortComplete F → LongDivisors F`. Left of Prop. 2: (c).
  **(c) in six pieces.** (c1) The error of Lemma 3 is `O(q^{−ϵt})`: **proved** (`LemmaThreeTail.lean`): `tail_le` (Rankin with
  `z = t/M`: `Σ_{t−1 ≤ i ≤ M} C(M,i) xⁱ ≤ e^t (Rx)^{t−1}` for `xR ≤ 1`, `M ≤ Rt`), `shortComplete_err_le`
  (`2 Σ_{i ≥ t−1} C(M,i) q^{−i/2} ≤ 2√q (600ep/√q)^t` when `(600ep)² < q`, `M ≤ 600p·t`). (c2) The local averages: **proved**
  (`LocalAvg.lean`): `resEquiv` (residues of degree `< deg C` ≃ `F[X]/(C)`), `quadChar_eq_quadraticChar` (`quadChar P` is the
  quadratic character of the field `F[X]/(P)`), `quadChar_congr`, `quadChar_mul`, `sum_quadraticChar_sub` (`Σ χ(y − α) = 0`),
  `sum_quadraticChar_sub_mul` (`Σ χ(y − α)χ(y − β) = −1`, `α ≠ β`), `abs_avgLocal_le_one`, `abs_avgLocal_le`
  (`|⟨u_P⟩| ≤ |P|⁻¹` when `∅ ≠ S_P ⊆ C_P`, `|C_P| ≤ 2`). (c3) The fibres over the derivative: **proved** (`Fibres.lean`):
  `sum_fibres` (`Σ_{W ∈ M_d} G(W) = Σ_ρ Σ_{deg s < t} G(r_ρ + s^p)`, `r_ρ = X^d + Σ_{p ∤ i} ρᵢ Xⁱ`, `t = ⌈d/p⌉`), `fib_monic`,
  `coeff_fib`, `derivative_fib` (`(r_ρ + s^p)′ = r_ρ′`), `derivative_repPoly_injective`, `card_NPIdx` (`q^{d−t}` fibres).
  (c4) Pellet with the derivative: **proved** (`NormChar.lean`, `PelletDeriv.lean`, standard axioms). `quadraticChar_norm`
  (`χ_F ∘ N_{K/F} = χ_K`, from Mathlib's `FiniteField.algebraMap_norm_eq_pow`), `quadChar_eq_resultant` (`η_P(x) = χ_q(Res(P, x))`,
  through `AdjoinRoot.norm_mk_eq_resultant` of Stoll's Mordell–Weil port, `Dec19/MordellWeil/Stoll/Mathlib/Polynomial.lean`),
  `exists_pth_root_mod`, `quadChar_fib` (`η_P(g + As^p) = η_P(A) η_P(s + c_P)`), `dvd_fib_iff` (`P ∣ g + As^p ⟺ P ∣ s + c_P`);
  `eq_C_mul_prod_nf`, `resultant_multiset_prod`, **`pellet_deriv`** (`A f′ = D + fA′`, `D ≠ 0`:
  `μ(f) = (−1)^m χ(c₀) Π_{P ∈ nf(D)} η_P(f)`), **`pellet_deriv_zero`** (`D = 0 ⇒ μ(f) = 0`), **`pellet_fib`**
  (`μ(g + As^p) = ε Π_{P ∈ nf(D), P ∤ A} η_P(s + c_P)`, `|ε| ≤ 1`, `ε` constant on the fibre).
  (c5) The count: **proved** (`YCount.lean`, standard axioms): `pow_dvd_mul_split` (`P^{n+m+1} ∣ ab ⇒ P^{n+1} ∣ a ∨ P^{m+1} ∣ b`),
  `pow_dvd_of_squarefree`, `dvd_of_forall_pow_dvd` (CRT over the prime powers of `Q`), `card_le_of_congr` (one class mod `Q`:
  `≤ q^{e − k + 1}`), **`card_Y_le`** (`R` squarefree: the `Y` of degree `≤ e` with `Q² ∣ RY² − E` number `≤ 2^{ω(Q)} q^{e−k+1}`,
  by `Y ≡ ±Y₀ (mod P^b)`), `decomp` (`D = λ·A·G·Y²`, `oddOut`, `oddIn`, `sqPart`), `squarefree_oddPart`, `sum_inv_pow_deg_le`,
  **`sum_degOdd_le`** (`Σ_{D ≡ E (Q²), deg D < L} q^{−deg A(D)} ≤ L·q·2^{|Z|}·2^{ω(Q)}·q^{(L−1)/2 − k + 1}`). Tom asked (2027-01-01,
  mid-(c5)) to look at the new Frobenius ideal and the 167/π work (`PlaneSeven/TwoFrobenius.lean`, `FrobeniusShtuka.lean`,
  join 875): read whole; nothing in them enters (c5) (it is a square-root count modulo prime powers in `𝔽_q[T]`; their congruence
  is the anisotropy of `7a² + b²` modulo 167). (c6) The assembly: **proved** (2027-01-01; `LocalProd.lean`, `FibreBound.lean`, `FibreSum.lean`, `WSumAssembly.lean`, standard
  axioms). `uLocal_mul` (`u_P(C₁,S₁)·u_P(C₂,S₂) = u_P(C₁∪C₂, S₁∆S₂)`: at a shared residue the exponents add mod 2),
  `isCoprime_iff_primes`, `rootMod`/`resid` (the chosen `c_P` and `a_P = −c_P mod P`), `mu_fib_local`, `isCoprime_fib_iff`,
  `coprime_indicator`; `local_identity`, **`fibre_local_bound`** (one fibre: `≤ q^t (q^{−Σ_{A′} deg P} + 2√q (600ep/√q)^t)` from
  `ShortComplete`, `shortComplete_err_le`, `abs_avgLocal_le`); `param_facts` (`Qv₀ = Bu + h`, `(u,Q) = (v₀,B) = 1`), `fib_setup`
  (`deg h + deg D₁ + deg D₂ ≤ 3n − 1 < 600d ≤ 600p·t`), `resid_ne` (`a_P ≠ b_P` at `P ∤ BQh`, from `Qg₂ − Bg₁ = h`),
  **`fibre_one`**, **`fibre_two`**; `sum_over_fibres`, `sum_phi_le` (`Σ_ρ q^{−deg A(D₁(ρ))} ≤ 1 + L q 2^{ω(Qh)} 2^{ω(Q)} q^{d/2+1}`),
  `numerics` (`c₁ = min(1/10000, θ/(200p))`, `q^{−θ} = 600ep/√q`, `K = 14400 q³ 2^{2q^{10800}} + 2√q`, `ω ≤ q^{10800} + deg/10800`),
  **`wSumFromShortComplete : WSumFromShortComplete F`**, and **`longDivisors_of_shortComplete : ShortComplete F → LongDivisors F`**:
  **Prop. 2 is proved from Lemma 3.**
- **Section 1, the assembly: proved** (2027-01-01; `Section1Expand.lean`, `Section1.lean`, standard axioms). `sum_affine`
  (`Σ_{B ∈ M_{n−j}} f(h + CB) = Σ_{G ∈ M_n, C ∣ G − h} f(G)`), `isCoprime_of_lambda_pair` (`Λ(F)Λ(F + h) ≠ 0 ⇒ (F, h) = 1`),
  **`twinSum_eq`** (the expansion (1): `S_n(h) = −Σ_{j ≤ n} j Y_j`), `twinSum_split` (`= −Σ_{1 ≤ j ≤ J} j Y_j − longSum n h`),
  `progSum_eq`, `sum_not_coprime_B_le` (dropping `(B, h) = 1` costs `≤ n ω(h) ≤ n²`), `ySum_sub_le`
  (`|Y_j − qⁿ a_j(h)| ≤ q^j (C₀ q^{(1−δ)(n−j)} + n²)` from `ShortDivisors`), `pow_four_le`, **`twinCount_of_parts :
  ShortDivisors F → LongDivisors F → MainTermBound F → TwinCountEveryDegree F`** (`c = ½ min(1/4, 99δ/200, 99/200, c₁)`), and
  **`twinCount_of : ClassComparison F → ShortComplete F → TwinCountEveryDegree F`**. **Lichtman's Theorem 1 (twin primes over
  `𝔽_q[t]` for fixed odd `q > (600ep)²`, every degree, with the singular series) is proved from the two cohomological inputs**
  (I) `ClassComparison` (Prop. 1's comparison of two classes, Weil II through the ordered-root cover, the Betti bound of Lemma 2 and
  the pole argument) and (II) `ShortComplete` (Lemma 3, Sawin–Shusterman's short-against-complete bound); the elementary layer is
  complete. Left: (I) and (II), in the AxiomWeil port (`weightBound` 03VH, `traceFormula` 03V2) with the bridge from concrete
  affine varieties, Lemma 1 and Lemma 2.
  `WSumBound` now also assumes `(B, h) = 1` (2027-01-01): the second sum needs `(v₀, B) = 1`, which is `Qv₀ ≡ h (mod B)` with
  `(B, h) = 1`; `longSum` has that condition, so `abs_sum_Q_le` passes it on and (b) stays proved. For (c6): at `P ∣ h` the two
  zeros coincide (`c₂^p − c₁^p ≡ h/(BQ) ≡ 0`), so `S_P` is taken by the parity of the summed exponent at each residue.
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

## (I) and (II) themselves (Tom, 2027-01-01: "do (I) and (II)")

**Neither has an elementary route to its range** (checked 2027-01-01). (II): Fourier duality over `Π_P k_P` with Weil's bound for one variable
reaches `t > ½ Σ deg P` (Pólya–Vinogradov); Lemma 3 is used at `t ≈ M/(600p)`, far below, where only square-root cancellation in all `t`
variables (Deligne, with the Betti numbers of the arrangement) serves. (I): GRH for the Dirichlet `L`-functions mod `g` (Weil for curves, in
the tree) gives `|S_a − qⁿ/φ(g)| ≤ m q^{n/2}`, below the main term `q^{n−m}` only for `m < n/2`; Prop. 1 needs `m ≤ 101n/200`, level beyond
`½`, which is what (I) is.

**Done, no port** (`Arrangement.lean`, `RH.TwinEveryDegree.Arrangement`, standard axioms, built, in `Vendor.lean`): **`shortSum_eq_arrangement`**:
Lemma 3's short sum is `Σ_{c ∈ 𝔽_qᵗ} 1[c off the hyperplanes ℓ_{σθ_P,a}, a ∈ C_P] χ_q(Π_P Π_{a ∈ S_P} N(v_c − a))`; `norm_eq_prod_hyperplane`: each
norm is `Π_σ ℓ_{σθ_P,a}(c)` in `F̄`, `ℓ_{θ,a}(c) = Σ_{i<t} cᵢθⁱ − a(θ)`; `card_embeddings`: `deg P` of them, so `M = Σ_P |C_P| deg P`
hyperplanes in `𝔸ᵗ`.

**Done, no port, 2027-01-01 (cont.)** (standard axioms, in `Vendor.lean`):
- `AffinePoints.lean` (`RH.TwinEveryDegree.AffinePoints`): **`specPointsEquiv`** (the port's `fieldValuedPoints` of `Spec A` over `Spec k` are
  the `k`-algebra maps `A → K`), `awayPointsEquiv`, `quotPointsEquiv`, `arrangementPointsEquiv`, `coverPointsEquiv`, `card_arrangementPoints`,
  `card_coverPoints`, **`sum_quadraticChar_eq_card_sub_card`**: `Σ_{c ∈ Kᵗ, g(c) ≠ 0} χ_K(f(c)) = #V_{g,f}(K) − #U_g(K)`,
  `U_g = Spec k[c][1/g]`, `V_{g,f} = Spec k[c, y][1/g]/(y² − f)`. With `shortSum_eq_arrangement`, Lemma 3's short sum is `#V − #U` for two explicit
  affine varieties: the bridge (a) for (II).
- `ClassPoints.lean`: **`sum_polyLambda_mul`** (the prime polynomial theorem with a weight), **`card_minpoly_eq`** (`deg P` elements of `L` have
  minimal polynomial `P` when `deg P ∣ [L : F]`), **`progSum_eq_card`**: `S_a(1) = #{x ∈ L : (minpoly x)^{n/deg} ≡ a (mod g)}` for any `L ⊇ F` of
  degree `n`: the fixed points of `σ ∘ Fr` on the ordered-root cover, the bridge for (I).

- `LemmaThreeAssembly.lean`: **`shortComplete_of_arrangementCohomology : ArrangementCohomology F → ShortComplete F`**. `ArrangementCohomology` is Lemma 3's cohomology as Frobenius eigenvalue multisets `A i` on `H^{2t−i}_c(U, ℒ)` and `B i` on `H^{2N−i}_c(W, ℒ)` (`W` the product of the punctured lines, `N = Σ deg P`): the two trace formulas, vanishing above `2 dim`, Weil II (`‖α‖ ≤ √q^{2t−i}`), Lemma 1 (`|A i|, |B i| ≤ C(M, i)`) and the low degrees (`A i = q^{t−N} B i` for `i < t − 1`). The degrees `i < t − 1` cancel and each `i ≥ t − 1` leaves `≤ 2 C(M, i) q^{−i/2}`: Lichtman's constant exactly. So (II) is `ArrangementCohomology`, for the port.

- `ClassAssembly.lean`: **`classComparison_of_classCohomology : ClassCohomology F → ClassComparison F`** (`ClassCohomology`: the weighted Frobenius eigenvalues on `Hⁱ_c` of the ordered-root covers over `a` and `b`, equal above `D + 1`, `≤ n q^{(D+1)/2}` at or below, total size `≤ 2^{D+5n+1}` each), and **`twinCount_of_cohomology : ClassCohomology F → ArrangementCohomology F → TwinCountEveryDegree F`**: Theorem 1 from the Frobenius eigenvalues of the two explicit families, standard axioms.

**The rest is in the AxiomWeil port** (Weil II `LAdicSheaf.weightBound` 03VH, the trace formula 03V2, twisted trace formulas, Poincaré duality,
purity and Kummer theory are there). The first build in the port's cone recompiles the ~2,164 stale modules (an hour or more), then one module
at a time.

(II), in order:
1. `U = 𝔸ᵗ − ⋃ ℓ = 0` over `𝔽_q` as a scheme of the port (separated, finite type, a compactification), `U(𝔽_q)` = the `c` off the hyperplanes.
2. The Kummer sheaf `ℒ_χ(f)`, `f = Π_{S} ℓ ∈ 𝔽_q[c]`, as `ρ : π₁(U) → GL₁(ℚ₂)` of order 2, continuous, with `HasDeligneConclusions` (finite image).
3. Its trace function: the Frobenius trace at `c ∈ U(𝔽_q)` is `χ_q(f(c))`; with 03V2, `Σ_{c ∈ U(𝔽_q)} χ_q(f(c)) = Σ_i (−1)ⁱ Tr(Fr | Hⁱ_c(U_k̄, ℒ))`.
4. Lemma 1: `dim Hⁱ(U_k̄, 𝔽₂) ≤ C(M, i)`, spanned by products of Kummer classes (Gysin sequences for the arrangement, by deletion–restriction).
5. Poincaré duality on the smooth `U` of dimension `t`, integral vanishing (Nakayama), restriction from the product of punctured lines.
6. Weil II on the degrees left, and the assembly into `ShortComplete`.

(I), in order: the bridge `S_a(1) = #{x ∈ 𝔽_{qⁿ} : Π_{i<n}(T − x^{qⁱ}) ≡ a (mod g)}`, fixed points of `σ Fr` on the ordered-root cover `X_a`
(no port); `X_a`, the family `a(t) = (1 − t)a + tb` and its compactification in `(ℙ¹)ⁿ × C`; Artin vanishing and generic base change in
degrees `> D + 1` (in the repo, found 2027-01-01 at Tom's word "we have it in the repo": **Artin vanishing** is Stacks 0F0V, `Stacks.EtaleCohomology.etaleCohomologicalDimension_le_topologicalKrullDim_add`, `cd(X) ≤ dim X + cd(K)` for `X` affine of finite type over `K` (`CohomologicalDimension/AffineFiniteType.lean`, with 0F0X for higher direct images, `AffineHigherDirectImageSupport.lean`, and the reduction to affine space by Noether normalization); for **generic base change** the port has the finiteness theorem, `R^q f_*` constructible (Stacks 0GKW, `ConstructibleSheaves/HigherDirectImage*.lean`) and generic trivialisation (`Constructible/GenericTrivialization.lean`, a constructible sheaf is finite locally constant on a dense open); **weak Lefschetz** is in OpenAI's BSD (`OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.QP.weak_generic`, `affine_vanishing`: Betti cohomology of smooth affine varieties over `ℂ`, generic hyperplane cuts concentrated in degree `d`), in characteristic 0; Künneth for mod-`ℓ` étale cohomology in Leray–Hirsch form is grh-compact's named statement `exists_lerayHirsch_basis` (`Ports/GrhCompact/Lib/Cohomology/Kunneth/LerayHirschBasis.lean`)); Weil II below; Lemma 2 (`b_c(V) ≤ 2^r C(N + 1, r + 1)` for `r`
quadrics: Katz's affine weak Lefschetz, a pencil to diagonal quadrics, squaring maps, Lemma 1); the Leray degeneration and Bézout's
presentation of `G_a`; `pole_argument_bound`. (II) first: it needs only Lemma 1 on top of what the port has.

**Lemma 1 on the port's theorems** (route fixed 2027-01-01, after Tom's "we have it in the repo"). `U_M = 𝔸ᵗ − (H₁ ∪ … ∪ H_M)` over `k̄`,
`Λ = ℤ/2`. Deletion: `U_M = U_{M−1} − D`, `D = H_M ∩ U_{M−1}` the zero locus of the linear form `ℓ_M`, a principal smooth divisor, itself an
arrangement complement of at most `M − 1` hyperplanes in `H_M ≅ 𝔸^{t−1}`.
1. The sequence `0 → j_!Λ_U → Λ_X → i_*Λ_D → 0` and the long exact sequence of `Ext(−, Λ_X)` (Mathlib's `Abelian.Ext` sequences), with
   `Ext^q_X(j_!Λ_U, Λ_X) = Hᵠ(U)` and `Ext^q_X(Λ_X, Λ_X) = Hᵠ(X)`.
2. Purity: `Ext^q_D(G, Λ_D) ≅ Ext^{q+2}_X(i_*G, Λ_X)`, `Ext^{<2} = 0`: **`Stacks.EtaleCohomology.exists_ext_purity_principalDivisor`**
   (`Purity/PrincipalDivisor.lean`, SGA 4 XVI 3.7), through `ExtOfComplementDirectImage.lean`.
3. The Gysin sequence `H^{q−2}(D) → Hᵠ(U_{M−1}) → Hᵠ(U_M) → H^{q−1}(D) → …`, so `dim Hᵠ(U_M) ≤ dim Hᵠ(U_{M−1}) + dim H^{q−1}(D)` and, by
   induction and Pascal, `dim Hᵠ(U_M) ≤ C(M, q)`.
4. Base `M = 0`: `Hᵠ(𝔸ᵗ_{k̄}, ℤ/2) = 0` for `q ≥ 1`. In the port: `H¹(𝔸ⁿ, μ_ℓ) = 0` (`subsingleton_sheafH_one_rootsOfUnity_affineSpace`,
   `Duality/KummerAffineSpaceClass.lean`), `Hⁱ_c(𝔸¹)` (`FourierDeligne/AffineLineUnitCompactSupport.lean`), Leray as a vanishing criterion
   (`CohomologicalDimension/LerayVanishing.lean`, `subsingleton_sheafH_of_forall_rightDerived_etaleAbelianDirectImage`) along
   `𝔸ᵗ → 𝔸^{t−1}`; Artin vanishing (0F0V) bounds the degrees by `t`.
5. Spanning by Kummer classes (`KummerTheory/`, `Duality/KummerFlagClass.lean`): the connecting map sends the Kummer class of `ℓ_M` to `1`.
Then the twisted sheaf mod 2 is the constant sheaf, Nakayama to `ℤ₂`, Poincaré duality (`Duality/PoincareDuality*`), Weil II (`weightBound`)
and the trace formula on `U` and `V` (`AffinePoints.sum_quadraticChar_eq_card_sub_card`) give Lemma 3.

**Lemma 1, the Gysin step: proved in the port** (2027-01-02, `Vendor/Whole/Jan02/ArrangementLemma1/Gysin.lean`, `RH.ArrangementLemma1`,
standard axioms, built in the AxiomWeil cone, not in `Vendor.lean`). For `k` algebraically closed, `ℓ` invertible, `φ : X ⟶ 𝔸¹_k` smooth,
`T = φ⁻¹(0)`, `U = φ⁻¹(𝔾_m)`, `Hᵠ(Y) = Extᵠ(Λ_Y, Λ_Y)` with `Λ = ℤ/ℓ`: **`card_H_complement_le_succ`** `#H^{q+1}(U) ≤ #H^{q+1}(X) · #Hᵠ(T)`,
**`card_H_complement_le_zero`** `#H⁰(U) ≤ #H⁰(X)`, finiteness carried along. The long exact sequence of `Ext(−, Λ_X)` along
`0 → j_! j⁻¹ Λ_X → Λ_X → i_* i⁻¹ Λ_X → 0` (`KummerFlag.divisorShortComplex_shortExact`, Mathlib's `Ext.contravariant_sequence_exact₁`),
`extOpenEquiv` (extension by zero, `Stacks.ExtAdjunction.extMap_bijective`), `extClosedEquiv` and `subsingleton_extClosed_one` (purity,
`exists_ext_purity_principalDivisor`), `card_le_of_exact`. Left for Lemma 1: `Hᵠ(𝔸ᵗ_{k̄}, Λ) = 0` for `q ≥ 1` (and `H⁰ = Λ`), each
hyperplane section of an arrangement complement is again one (as `φ⁻¹(0)` for the linear form `ℓ_M`), and the induction to
`#Hᵠ(U_M) ≤ ℓ^{C(M, q)}`.

**Lemma 1, the base `Hᵠ(𝔸ᵗ_{k̄}, ℤ/ℓ) = 0` for `q ≥ 1`: the route on the port's theorems** (2027-01-02; the port has only `H¹(𝔸ⁿ)`):
1. `𝔸¹`: `H¹(𝐀¹, μ_ℓ) = H²(𝐀¹, μ_ℓ) = 0` (`Purity/AffineLineCohomology.lean`, `subsingleton_sheafH_one_rootsOfUnity_affineLine`,
   `subsingleton_sheafH_two_rootsOfUnity_affineLine`), `μ_ℓ ≅ ℤ/ℓ` (`Stacks.Kummer.etaleModuleConstantUnderlyingIso`), and `cd ≤ 1` for affine
   curves over a separably closed field (`etaleCohomologicalDimension_le_one_of_isSepClosed`, `CohomologicalDimension/AffineCurve.lean`).
2. The projection `π : 𝔸ᵗ = 𝔸^{t−1} ×_k 𝔸¹ → 𝔸^{t−1}`: smooth base change along the smooth `𝔸^{t−1} → Spec k`
   (`Stacks.EtaleCohomology.SmoothBaseChange.isIso_higherBaseChangeMapAb_app_of_smooth`, Stacks 0EYU, unconditional) gives
   `R^q π_* Λ ≅ f⁻¹ R^q g_* Λ`, `g : 𝔸¹_k → Spec k`; on `Spec k`, `k` separably closed, `R^q g_* Λ` is `Hᵠ(𝔸¹_k, Λ)`, `0` for `q ≥ 1`;
   and `π_* Λ = Λ`.
3. Leray as a vanishing criterion (`subsingleton_sheafH_of_forall_subsingleton_sheafH_rightDerived`, `CohomologicalDimension/LerayVanishing.lean`)
   and induction on `t`.
4. `Ext` against `Sheaf.H`: `extForgetSheafHAddEquiv` (`EtaleModuleExtForgetPullback.lean`), `Extⁱ_Λ(Λ_X, M) ≃+ Hⁱ(X, U M)`.
- Done (2027-01-02, `ArrangementLemma1/AffineLine.lean`, standard axioms, type-checked): **`subsingleton_H_affineLine_one`**,
  **`subsingleton_H_affineLine_two`**: `H¹(𝔸¹_k, ℤ/ℓ) = H²(𝔸¹_k, ℤ/ℓ) = 0` (through `Stacks.Picard.extRootsOfUnityAddEquiv`). Next: `q ≥ 3` on `𝔸¹`
  from `cd ≤ 1` (`etaleCohomologicalDimension_le_one_of_isSepClosed`, `isEtaleCohomologyBound_etaleCohomologicalDimension`), then step 2 above.
- Done (2027-01-02, `AffineLine.lean`, standard axioms, built): **`subsingleton_H_affineLine`**: `Hᵠ(𝔸¹_k, ℤ/ℓ) = 0` for every `q ≥ 1`
  (`q ≥ 2` from `cd(𝔸¹_k) ≤ 1`, `AlgebraicGeometry.Scheme.etaleCohomologicalDimension_le_one_of_isSepClosed`, the torsion of the underlying
  sheaf `torsionSheafProperty_etaleModuleForget_obj`, and `extForgetSheafHAddEquiv`).
- Next, for `𝔸ᵗ`: the stalks of `R^q π_* Λ`, `π : 𝔸ᵗ → 𝔸^{t−1}`, at geometric points are the cohomology of the geometric fibres, `𝔸¹`
  over a separably closed field. The port's tools: `isZero_of_forall_isZero_sheafFiber_residueGeometricPoint` and
  `isZero_rightDerived_etaleAbelianDirectImage_of_geometricFibres` (`ProperCohomologicalDimension/GeometricFibres.lean`, a vanishing criterion
  from fibrewise vanishing given base change for the morphism), smooth base change (`SmoothBaseChange/Unconditional.lean`) and local
  acyclicity (`SmoothBaseChange/LocalAcyclicity*`) for the base change hypothesis, `nonempty_stalk_iso_sections_of_isSepClosed`
  (`Purity/AffineLineStalkCount.lean`). Then Leray (`subsingleton_sheafH_of_forall_subsingleton_sheafH_rightDerived`) and induction on `t`.
- The route for `Hᵠ(𝔸ᵗ) = 0`, fixed 2027-01-02 on the port's statements (the fibre criterion `isZero_rightDerived_…_of_geometricFibres`
  needs `CohomologyCommutesWithBaseChange`, which is proper base change and fails for `𝔸¹_S → S`, so smooth base change it is):
  (a) `g : 𝔸¹_k → Spec k`, `k` algebraically closed: `R^q g_* Λ = 0` for `q ≥ 1`. On `Spec k` a map of sheaves is an isomorphism when it is
      on global sections (`Stacks.EtaleCohomology.isIso_of_isIso_Γ_map_of_isSepClosed`, `ProperBaseChange/ProperPushforwardBaseChange.lean`),
      so it is enough that `Γ(R^q g_* Λ) = 0`; `Γ` over a strictly henselian local ring is exact
      (`globalSections_preservesFiniteColimits`, Stacks 03QO, `StrictlyHenselianVanishing.lean`, stated on `SmallEtale.topology B`), so
      `Γ ∘ R^q g_* ≅ R^q(Γ ∘ g_*) = R^q Γ_{𝔸¹}` (`rightDerivedCompIso`, `Topology/Sheaves/Cohomology/ModuleComparison/SectionsOverAnOpen.lean`;
      `etaleAbelianDirectImageCompΓIso`), which is `Hᵠ(𝔸¹, Λ) = 0` (`subsingleton_H_affineLine`, through `extForgetSheafHAddEquiv`).
  (b) the square `𝔸ᵗ → 𝔸¹`, `𝔸ᵗ → 𝔸^{t−1}` over `Spec k`, and smooth base change along the smooth `𝔸^{t−1} → Spec k`
      (`isIso_higherBaseChangeMapAb_app_of_smooth`): `R^q π_* Λ ≅ f⁻¹ R^q g_* Λ = 0`; degree 0 by `isIso_higherBaseChangeMapAb_zero_of_flat`.
  (c) Leray (`subsingleton_sheafH_of_forall_subsingleton_sheafH_rightDerived`) and induction on `t`.
  The work left there is matching the two site formalisms (`Scheme.smallEtaleTopology` and `SmallEtale.topology B`) and the universes.
- Step (a) done (2027-01-02, `RelativeLine.lean`, standard axioms, built): **`isZero_rightDerived_lineMap`**: `R^q g_* ℤ/ℓ = 0` for every
  `q ≥ 1`, `g : 𝔸¹_k → Spec k`. `q ≥ 2` from `Purity.isZero_rightDerived_pushforward_of_isSepClosed`; `q = 1` from the five-term sequence
  (`RightDerivedCoEdge.epi_secondEdge_app_one_of_isZero`) with `H¹(𝔸¹) = 0`, `cd(Spec k) = 0`, and `isIso_of_isIso_Γ_map_of_isSepClosed`.
  Next: step (b), smooth base change to `π : 𝔸ᵗ → 𝔸^{t−1}`.
- Step (b) done (2027-01-02, `LineBundleBase.lean`, standard axioms): **`isZero_rightDerived_fst`**: for `f : X → Spec k` smooth, the
  projection `h : X ×_k 𝔸¹ → X` has `R^q h_*(e⁻¹ ℤ/ℓ) = 0` for `q ≥ 1` (smooth base change, `isIso_higherBaseChangeMapAb_app_of_smooth`, from
  `isZero_rightDerived_lineMap`). Next, step (c): `h_*(e⁻¹ Λ) ≅ Λ_X` in degree 0 (the unit `Λ_{Spec k} → g_* Λ` is bijective on global
  sections, `𝔸¹` connected, then `isIso_of_isIso_Γ_map_of_isSepClosed` and degree-0 base change), `e⁻¹ Λ ≅ Λ`, Leray, so that
  `Hⁿ(X, Λ) = 0 ⇒ Hⁿ(X ×_k 𝔸¹, Λ) = 0` for `n ≥ 1`; then induction from `Spec k` to `𝔸ᵗ`.
- Step (c), degree 0 done (2027-01-02, `LineBundleBase.lean`, standard axioms): **`isIso_unit_lineMap`**: every abelian sheaf `G` on `Spec k`
  has `G ≅ g_* g⁻¹ G` (`isIso_Γ_map_etaleAbelianUnit_of_flat`, Stacks 0A3I, with `geometricallyConnected_of_geometricallyIrreducible` from
  Mathlib's `GeometricallyIrreducible (𝔸(n; S) ↘ S)`, and `isIso_of_isIso_Γ_map_of_isSepClosed`). Left for step (c): the identifications of
  the constant sheaves (`lineΛ ≅ g⁻¹ Λ_S`, `f⁻¹ Λ_S ≅ Λ_X`, `e⁻¹ lineΛ ≅ Λ_{X ×_k 𝔸¹}`, through `etaleModuleUnderlyingAbelianInverseImageIso`
  and `inverseImageUnitIso`), the Leray step (`subsingleton_sheafH_of_forall_subsingleton_sheafH_rightDerived` along `h`, the `q = 0` term
  through the degree-0 smooth base change and `isIso_unit_lineMap`), and the induction from `Spec k`. All pushforwards here are
  `(smallEtaleBaseChange f).sheafPushforwardContinuous Ab` and all pullbacks `sheafPullback`, under several names.
- Step (c) done, and the base (2027-01-02, `LerayStep.lean`, standard axioms, built): **`subsingleton_sheafH_pullback`**: for `f : X → Spec k`
  smooth, `Hⁿ(X, ℤ/ℓ) = 0` for all `n ≥ 1` gives the same on `X ×_k 𝔸¹` (Leray along `h : X ×_k 𝔸¹ → X`, `R^q h_* = 0` for `q ≥ 1`, and
  `R⁰h_*(e⁻¹Λ) ≅ f⁻¹ g_* Λ ≅ f⁻¹ Λ ≅ Λ_X` from degree-0 base change and `isIso_unit_lineMap`). **`subsingleton_H_affT`**: `Hⁿ(𝔸ᵗ_k, ℤ/ℓ) = 0`
  for every `n ≥ 1` and every `t`, with `𝔸ᵗ = affT k t` the iterated fibre product `Spec k ×_k 𝔸¹ ×_k ⋯ ×_k 𝔸¹` (smooth over `k`). Next:
  `#H⁰(𝔸ᵗ_k, ℤ/ℓ) = ℓ` (the same Leray iso in degree zero, `natCard_sheafH_zero_directImage`, and `H⁰(Spec k, μ_ℓ)`), then the induction
  over arrangements, `#Hᵠ(U_M) ≤ ℓ^{C(M, q)}`, from the Gysin step.


## (I), carried out (session "Twin primes with wave interference", from 2027-01-02; Tom: "Close (I) and (II)", "Start (I) here")

(II) stays with the session on `Jan02/ArrangementLemma1/`; (I) is done here, in `Vendor/Whole/Jan02/ClassComparison/`, one module at a time.

**Done** (standard axioms, built, in `Vendor.lean`):
- I.1 `OrbitPoly.lean`: `prod_galois_eq` (`Π_{τ ∈ Gal(L/F)} (T − τx) = (minpoly x)^{|Stab x|}`, the fibres of `τ ↦ τx` are cosets of the stabilizer and the image is the conjugacy class, Mathlib's `ConjRootClass.minpoly.map_eq_prod`), **`orbitPoly_eq`**: `Π_{i < n} (T − x^{q^i}) = (minpoly x)^{n/deg}`, `n = [L : F]`.
- I.2 `FixedPoints.lean`: `TwistFixed` (`y_{i+1} = yᵢ^q` cyclically: `σ ∘ Fr` fixes `y`), `CoverCond` (`Π (T − yᵢ) ≡ a (mod g)`), **`twistFixed_iff`** (the fixed points are the Frobenius orbits), **`card_twistFixed`**: for `g` monic, `#{y ∈ L^{n+1} : σ ∘ Fr fixes y, y on X_a} = S_a(1) = progSum F (n + 1) g a`. So `S_a(1)` is the Lefschetz number of `σ ∘ Fr` on the ordered-root cover.

**Left, in order** (every one in the AxiomWeil port unless marked):
- I.3 `X_a` as a scheme of the port: `Spec F[y₀, …, y_n]/(the coefficients of (Π (T − yᵢ) − a) mod g)`, its `K`-points the `y` with `CoverCond` (the `(II)` side's `AffinePoints.specPointsEquiv`, `quotPointsEquiv`), `σ` permuting the coordinates; with I.2 the fixed points of `σ ∘ Fr` on `X_a(F̄)` number `S_a(1)`.
- I.4 The twisted trace formula: `#Fix(σ ∘ Fr | X_a(F̄)) = Σ_i (−1)^i Tr(σ ∘ Fr | Hⁱ_c(X_a))` (the port's `Trace/Coefficient*TwistedTraceFormula*`, 03V2).
- I.5 The comparison above `D + 1` (the geometric core): the family `a(t) = (1 − t)a + tb` over `𝔸¹`, its compactification in `(ℙ¹)ⁿ × C`, lisse cohomology sheaves, Artin vanishing (0F0V) and generic base change (0GKW and `GenericTrivialization`), so that `Hⁱ_c(X_a) ≅ Hⁱ_c(X_b)` compatibly with `σ ∘ Fr` for `i > D + 1`.
- I.6 Weil II in degrees `≤ D + 1` (`LAdicSheaf.weightBound`, 03VH), with the weight `j ≤ n` of the Leray decomposition.
- I.7 Lemma 2, the Betti bound `Σ dim Hⁱ_c ≤ 2^{D+5n+1}`: the Leray degeneration over `B_a`, Bézout's presentation of `G_a` by `2n` quadrics in `D + 3n` variables, Katz's affine weak Lefschetz, a pencil to diagonal quadrics, squaring maps, Lemma 1 (from the `(II)` side). Not in the port.
- I.8 The assembly into `RH.TwinEveryDegree.ClassCohomology`.
I.5 and I.7 are the large parts; I.3, I.4, I.6 use the port's theorems as they stand.
- **I.3 done** (`CoverScheme.lean`, standard axioms, built, Mathlib-only): `coverRem`, `coverIdeal`, `coverRing` (`X_a = Spec F[y]/I_a`, `I_a` the coefficients of `(Π (T − yᵢ) − a) mod g`), `kills_coverIdeal_iff`, **`coverPointsEquiv`** (the `K`-points `Spec K ⟶ X_a` over `Spec F`, in the port's form, are the `y ∈ K^{n+1}` with `Π (T − yᵢ) ≡ a (mod g)`), **`card_fixed_coverPoints`** (over `L` of degree `n + 1`, the fixed points of `σ ∘ Fr` number `S_a(1)`). Next: I.4, the twisted trace formula in the port.
- **Lemma 1, in the deletion form: proved** (2027-01-02, `Induction.lean`, standard axioms, built). **`natCard_H_affT_zero`**:
  `#H⁰(𝔸ᵗ_k, ℤ/ℓ) = ℓ` (the degree-zero Leray isomorphism `rightDerivedZeroFstIso`, `natCard_sheafH_zero_directImage`, down to
  `H⁰(Spec k, μ_ℓ) = μ_ℓ(k)`, `natCard_sheafH_zero_rootsOfUnity`). **`hIsoEquiv`**: `Hᵠ` is unchanged under an isomorphism of schemes
  (`bijective_etaleCohomologyRestrictionMap_of_isIso`). **`IsArrangement k M X`**: `X` comes from some `𝔸ᵗ_k` by at most `M` cuts, each removing
  from `X'` the zero fibre `T` of a smooth `φ : X' → 𝔸¹_k`, with `T` itself at most `M − 1` cuts (up to isomorphism).
  **`card_H_le_of_isArrangement`**: `Hᵠ(X, ℤ/ℓ)` is finite with `#Hᵠ(X, ℤ/ℓ) ≤ ℓ^{C(M, q)}`, so `dim_{𝔽_ℓ} Hᵠ ≤ C(M, q)` (Gysin step and Pascal).
  Left for Lemma 1 as Lemma 3 uses it: the complement `Spec k[x₁,…,x_t][1/∏ L_j]` of `M` affine hyperplanes is an `IsArrangement k M`
  (cut along `L_M` after an affine change of coordinates making it `x₁`; the zero fibre is `Spec k[x₂,…,x_t][1/∏ L̄_j]`).
- **I.4a, I.4b done** (standard axioms, built, Mathlib-only). `Charpoly.lean`: `charpoly_blockDiagonal_const`, **`charpoly_leftMulMatrix_eq`** (`charpoly(x) = (minpoly x)^{[L : F]/deg}` in any basis; Mathlib lacked it). `TwistedForm.lean`: the twisted form `Y_a = Spec F[c₀, …, c_n]/J_a`, `J_a` the coefficients of `(charpoly M(c) − a) mod g`, `M(c) = Σ c_j M(b_j)` (`twMat`, `twRem`, `twIdeal`, `twRing`; the Weil restriction of `𝔸¹` from `L` cut by the cover, whose Frobenius is `σ ∘ Fr` on `X_a`), `map_twMat`, `kills_twIdeal_iff`, **`twPointsEquiv`** (its `F`-points in the port's form), **`card_twPoints`** (`#Y_a(F) = S_a(1)`). So I.4 needs only the untwisted trace formula 03V2 on `Y_a`. Next, I.4c: 03V2 for the constant sheaf on `Y_a` (through `BigEtaleSite.containing`, `hasCompactification_of_isAffine_of_field`, as in the port's `exists_mul_zetaSeries_eq_of_hasCompactification`), giving `S_a(1) = Σ_i (−1)^i Tr(Fr | Hⁱ_c(Y_a ⊗ F̄, ℚ_ℓ))`. For I.5 the same `Y_{a(t)}` family serves, with `Y_a ⊗ F̄ ≅ X_a ⊗ F̄` (the Moore matrix `(b_j^{q^i})` is invertible).
- **The cut along a coordinate, in rings: proved** (2027-01-02, `Cut.lean`, standard axioms, built). `R = k[t]`, `h ∈ R[σ]`, `σ` finite:
  `cutMap h : Spec R[σ]_h → 𝔸¹_k` is smooth (`smooth_Spec_map_algebraMap_of_isLocalization_away_mvPolynomial`); its zero fibre is
  `Spec k[σ]_{h(0)}` (**`isPullback_fibre`**, from the pushout `k ⊗_R R[σ]_h = k[σ]_{h(0)}`: `CommRingCat.isPushout_of_isPushout` for the
  polynomials, `isPushout_of_isLocalization`, pasted); the complement `φ⁻¹(𝔾_m)` is `Spec R[σ]_{h t}` (**`complementIso`**,
  `preimage_basicOpen_top`, `basicOpenIsoSpecAway`, `R_{h t} = (R_h)_t`). **`isArrangement_cut`**: `Spec R[σ]_h` and `Spec k[σ]_{h(0)}` at
  most `M` cuts ⇒ `Spec R[σ]_{h t}` at most `M + 1`. Left for Lemma 1 as Lemma 3 uses it: for affine forms `L_1, …, L_M` over `k`,
  `Spec k[x₁,…,x_t][1/(c ∏ L_j)]` is an `IsArrangement k M` (the base `k[x]_c ≅ k[x]`, `Spec k[x₁,…,x_t] ≅ affT k t`; the step: an affine
  change of coordinates and `k[x₁,…,x_{s+1}] ≅ R[x₂,…,x_{s+1}]` with `L_M ↦ t`, then `isArrangement_cut`, the restricted forms `L̄_j` being
  constants, zero (empty fibre) or again affine forms).
- **I.4c done, so I.4 is done** (standard axioms, built in the AxiomWeil cone in 47–71 s at about 12 GB; only `Weil.…ConstantSystemLocalFactor` had to be recompiled; not in `Vendor.lean`, like `Jan02/ArrangementLemma1`). `TraceFormula.lean`: `trace_stalkFrobenius_constantSystem` (trace `1` on each rank-one stalk), **`pointCount_eq_alternating_trace`**: for `X` separated of finite type over a finite field with a compactification and `ℓ ≠ p`, `#X(k) = Σᵢ (−1)ⁱ Tr(Fr | Hⁱ_c(X_k̄, ℚ_ℓ))` (the port's 03V2 for the constant sheaf; closed points of degree one are the `k`-points, `natCard_fieldValuedPoints`). `TraceFormulaCover.lean`: `twStruct`, `natCard_twPoints` (the port's `#Y_a(F)` is `S_a(1)`), **`progSum_eq_alternating_trace`**: `S_a(1) = Σᵢ (−1)ⁱ Tr(Fr | Hⁱ_c(Y_a ⊗ F̄, ℚ_ℓ))` on every big étale site containing `Y_a` with the port's standard site hypotheses, the compactification by Nagata (`hasCompactification_of_isAffine_of_field`). Naming `BigEtaleSite.containing` in a statement times out; it is used inside proofs only, as the port does. Next: I.5, the comparison of `Hⁱ_c(Y_a)` and `Hⁱ_c(Y_b)` above `D + 1` along the family `Y_{a(t)}`.
- **Lemma 1 for the complement of `M` affine hyperplanes: proved** (2027-01-02, standard axioms, built). `AffineForms.lean` (Mathlib only):
  affine forms as the span of `1` and the variables (`affineSub`), substitution keeps them (`aeval_mem_affineSub`, `algHom_mem_affineSub`), the
  pivot `pivotEquiv` with `p ↦ x_{i₀}`, `theta : k[x₀,…,x_s] ≃ₐ[k] k[t][x₁,…,x_s]` with `Θ p = t` (`theta_form`), restriction to `t = 0`
  keeps forms affine (`restrict_theta_mem`). `Induction.lean`: the base on `Spec k[x₁,…,x_s]` itself (**`subsingleton_H_mv`**,
  **`natCard_H_mv_zero`**, through `mvSuccIso : 𝔸^{s+1} ≅ 𝔸ˢ ×_k 𝔸¹` from the polynomial pushout and the Leray step), and the constructors
  `affineSpec`, `empty`. `Hyperplanes.lean`: **`isArrangement_hyperplanes`** (induction on `M`: constant forms are units, otherwise `Θ` and
  `isArrangement_cut`, the fibre empty when a restricted form is `0`) and **`card_H_hyperplanes`**: `Hᵠ(Spec k[x₁,…,x_t][1/∏ p_j], ℤ/ℓ)` is finite
  with at most `ℓ^{C(M, q)}` elements. Left for (II) (`ArrangementCohomology`): the quadratic Kummer sheaf on `U` (mod 2 it is `ℤ/2`, so
  Lemma 1 bounds it), Nakayama to `ℤ₂`, Poincaré duality to `H_c`, Weil II and the trace formula on `U` and on the punctured lines `W`, and
  the identification of `U` over `F̄_q` with the arrangement of `shortSum_eq_arrangement` (the norm forms split into linear forms over `F̄_q`).
- **I.5, fixed against the paper (p. 3, reread 2027-01-02) and the port.** The comparison above `D + 1` has five steps; each with what the port has (searched by statement in `Ports/AxiomWeil`):
  - I.5a **the family**: `a(t) = (1 − t)a + tb`, `C = 𝔸¹ − {t : a(t) not a unit mod g}` (geometrically connected, contains 0, 1), the total space `Y → C` (the twisted form of `f : X → C`, finite over `𝔸^D × C`), affine of dimension `D + 1`. Mathlib-level algebra; the dimension from finiteness over `𝔸^D × C`.
  - I.5b **Artin vanishing**: `R^i f_* Λ = 0` for `i > D + 1` (`X_V` affine of dimension `≤ D + 1` for `V → C` affine étale). In the port: `etaleCohomologicalDimension_le_topologicalKrullDim_add` (0F0V, `CohomologicalDimension/AffineFiniteType.lean`), 0F0X for higher direct images (`AffineHigherDirectImageSupport.lean`).
  - I.5c **the compactification and its boundary**: `X̄ ⊂ (ℙ¹)ⁿ × C` by `Π_i (α_j z_i − x_i) = a(t)(α_j) Π_i z_i`, the strata `I_∞, I_j`, the étale-local product structure over `C`, so that `K = R f̄_* z^* Ru_* ℚ₂` has cohomology sheaves filtered with geometrically constant quotients (Künneth, étale and smooth base change, localization triangles). In the port: smooth base change (0EYU), localization/Mayer–Vietoris triangles, Künneth maps for topological sheaves only; **no notion of a geometrically constant sheaf, and no lisse ℓ-adic sheaves in this sense** (the port's "lisse" is the lisse-étale site of stacks). The largest step.
  - I.5d **generic base change**: `R^{D+1} f_* ℚ₂` punctual (affine vanishing on the `D`-dimensional generic fibre), so `R^i f_! ≅ H^{i−1}(K)` for `i > D + 1` from `Rf_! → Rf_* → K`. In the port: constructibility of higher direct images (0GKW, `ConstructibleSheaves/HigherDirectImage*`), generic trivialisation (`Constructible/GenericTrivialization.lean`).
  - I.5e **equal traces**: on a sheaf over the geometrically connected `C` with a filtration by geometrically constant quotients, Frobenius at the rational points `0` and `1` has the same trace in each degree (with proper base change to the fibres). Needs the notion of I.5c.
  Order: I.5a, I.5b (both reachable now), then I.5c–I.5e, which need the port extended by the notions it lacks.

## (II), the rest: `ArrangementCohomology` on the port (route fixed 2027-01-02, Tom: "Finish (II) first")

Lichtman's proof of Lemma 3 (p. 5), with `F = 𝔽_q` (`q` odd), `ℓ = 2`, `U = Spec F[x₁,…,x_t][1/g]`,
`g = ∏_P ∏_{a ∈ C_P} N_{k_P/F}(lowPoly − a)`, `f = ∏_P ∏_{a ∈ S_P} N(lowPoly − a)` (`shortSum_eq_arrangement`: the short sum is
`Σ_{c ∈ U(F)} η(f(c))`), and `X = ∏_P Res_{k_P/F}(𝔸¹ − C_P)` (dimension `N' = Σ_{C_P ≠ ∅} deg P`; over `F̄` it is `𝔸^{N'}` minus the `M`
hyperplanes `x_α = a(α)`, so Lemma 1 applies to it as it stands). The ℓ-adic statements of the port (`LAdicSheaf.traceFormula`, 03V2,
`LAdicSheaf.weightBound`, 03VH, unconditional) live on `BigEtaleSite` (`SmallEtale.topology B X`); its finite-level duality and purity
(`Purity.localPurity`, `DenseOpenSmoothDuality`, `LevelPoincareDuality`) and Lemma 1 live on `Scheme.smallEtaleTopology`
(`unitSheaf`, `Ext`); `SmallEtaleToposIndependence` (`smallEtaleToCommonToposEquiv`, Stacks 0958) is the bridge.

- II.1 **The quadratic Kummer sheaf.** For an `F`-algebra `A` with `g ∈ Aˣ`: the cover `Spec A[T]/(T² − g)` is a `ℤ/2`-torsor (finite étale
  as `2` is invertible); its character `π₁(Spec A, x̄) → ℤ/2`; the arithmetic Frobenius at a closed point `y` moves the fibre by
  `η_{κ(y)}(g(y))` (Euler's criterion `t₀^{#κ} = g(y)^{(#κ−1)/2} t₀`); `ρ_g : π₁ → GL₁(ℚ₂)`, `±1`-valued, continuous; Deligne's conclusions
  hold (charpoly over `ℚ`, eigenvalues `±1`); `ℒ_g = LAdicSheaf.representationSheaf ρ_g`, the geometric Frobenius at `y` acting on the stalk
  by `η(g(y))`. Template: the port's `ArtinSchreierSheaf/` (`Cover`, `Frobenius`, `Sheaf`, `CharacterSheaf`), the same steps for `T² = g`.
- II.2 **The two trace formulas** (`LAdicSheaf.traceFormula`): on `U`, `Σ_{y ∈ U(F)} η(f(y)) = Σᵢ (−1)ⁱ Tr(Fr | Hⁱ_c(U_F̄, ℒ_f))`, the
  degree-one closed points being `U(F)` (`AffinePoints.awayPointsEquiv`); on `X`, the same with `X(F) = ∏_P (k_P − C_P)` and the character
  a product, giving `q^N ∏_P ⟨u_P⟩`. `A i`, `B i` := the roots in `ℂ` of the Frobenius charpolys on `H^{2t−i}_c`, `H^{2N−i}_c` along an
  embedding `ι : ℚ₂ → ℂ`; the trace is their sum; the vanishing above `2 dim` is the trace formula's degree clause (`dim U ≤ t`).
- II.3 **Weil II** (`LAdicSheaf.weightBound`): `U`, `X` connected, compactified inside `ℙ` (`nonempty_compactificationOf_comp_immersion`);
  `|α| ≤ q^{(2t−i)/2}` on `A i`, and the same on `B i`.
- II.4 **The Betti bound** `|A i|, |B i| ≤ C(M, i)`: Poincaré duality on the smooth `U_F̄` at level `ℤ/2ⁿ` (`DenseOpenSmoothDuality` with
  `localPurity`), the multiplication-by-2 sequence (`dim_{ℚ₂} ≤ dim_{𝔽₂}` of level `0`), `ℒ_f mod 2 = ℤ/2` (a `±1` character is trivial
  mod 2), and Lemma 1 with `ℓ = 2` on `U_F̄` and `X_F̄` (`card_H_hyperplanes`; over `F̄` each norm form splits into `deg P` linear forms,
  `norm_eq_prod_hyperplane`).
- II.5 **The low degrees** `A i = q^{t−N} B i` for `i + 1 < t`: restriction `Hⁱ(X_F̄, 𝔽₂) → Hⁱ(U_F̄, 𝔽₂)` is an isomorphism for `i < t`
  (Künneth basis of Kummer products on `X`; the spanning half of Lemma 1 on `U`, by the connecting map sending the Kummer class of the
  cut form to `1`, `Duality/KummerFlagClass`; interpolation and iterated residues for injectivity); the cone vanishes below `t`; Nakayama
  gives the integral isomorphism for `i < t − 1` with coefficients in `ℒ`; Frobenius-equivariance and duality with the Tate twists turn it
  into `A i = q^{t−N} B i`.
- II.6 Assembly into `RH.TwinEveryDegree.ArrangementCohomology`.
II.1–II.4 use the port's theorems as they stand; II.5 is the geometric core.
- **I.5a, the fibre: done** (`CoverDimension.lean`, standard axioms, built in 6 s; imports the port's `StacksFrontier.RingTheory.KrullDimension.IntegralExtension`, so not in `Vendor.lean`). `cover_relation` (`(Π (T − yᵢ) − a) mod g = 0` in the cover's ring), **`coeff_mem_adjoin`** (the coefficients `c_i`, `i < N`, of `Π (T − yᵢ)` lie in the subalgebra `A` generated by `c_m, …, c_{N−1}`: at `Tⁱ`, `i < m`, the relation gives `c_i = s_i − r_{N,i} − Σ_{j ≠ i} c_j r_{j,i}` with `r_{j,i} = 0` for `j < m`, `j ≠ i`), **`isIntegral_cover`** (the cover's ring is integral over `A`: each `yᵢ` is a root of `Π (T − y_k)`), **`ringKrullDim_cover_le`**: `dim X_a ≤ N − deg g = D` (Stacks 00OK in the port, `Algebra.IsIntegral.ringKrullDim_eq`; `dim F[x₁, …, x_{N−m}] = N − m`). Left of I.5a: the same for the family over `C` (`dim ≤ D + 1`, one more variable `t`, localised at the units); then I.5b, Artin vanishing from these bounds.
- **II.1 done** (2027-01-02, `Vendor/Whole/Jan02/KummerSheaf/`, standard axioms, built in the AxiomWeil cone, largest Lean process 6.9 GB).
  `Algebra.lean` (Mathlib only): `A[T]/(T² − c)` étale and finite for `2`, `c` units (`standardEtalePair`, `2T · T/(2c) − (T² − c)/c = 1`),
  `ℤ/2` acting by `T ↦ ±T` (`negate`). `Cover.lean`: **`torsorCover`**, the Kummer cover as a `ℤ/2` torsor cover (the square roots of
  `c(s̄) ≠ 0` differ by a sign). `Frobenius.lean`: **`smul_eq_of_arithmeticFrobenius`**, **`character_localElement`**: the arithmetic
  Frobenius at `y` moves the fibre by `kummerValue c y` (`0` when `c(y)` is a square in `κ(y)`, `1` otherwise; Euler's criterion
  `pow_half_eq_sign`). `Sheaf.lean`: `kummerRep = sign ∘ χ : π₁ → GL₁(ℚ₂)`, continuous; **`kummerSheaf`** `= LAdicSheaf.representationSheaf`;
  **`trace_stalkFrobenius_kummerSheaf`**: the geometric Frobenius at a closed point `y` has trace `(−1)^{kummerValue c y}` on the stalk
  (the port's `trace_rationalStalkFrobenius_representationSheaf_pow`). Next: II.2, the trace formula on `U = Spec F[x][1/g]` with `ℒ_f`.
- **I.5a, the family, and I.5b: done** (standard axioms, built; `RelCover.lean` and `FamilyDimension.lean` import the port's `IntegralExtension`, `FamilyVanishing.lean` its Artin vanishing; none in `Vendor.lean`). `RelCover.lean`: the cover over a Noetherian base ring `k` (`relCoverRem`, `relCoverIdeal`, `relCoverRing`), **`rel_ringKrullDim_cover_le`**: `dim ≤ dim k + (N − deg g)`. `FamilyDimension.lean`: `familyA` (`a(t) = (1 − t)a + tb` in `F[t][T]`), `familyRing` (the family over `𝔸¹ = Spec F[t]`), **`ringKrullDim_family_le`**: `dim ≤ D + 1`. `FamilyVanishing.lean`: `familyMap` (`f : X → 𝔸¹_F`), `topologicalKrullDim_family_le`, **`isZero_rightDerived_family`**: `R^q f_* 𝓕 = 0` for every torsion abelian sheaf `𝓕` on `X_ét` and `q > D + 1` (the port's Stacks 0F0X, `isZero_rightDerived_etaleAbelianDirectImage_of_lt`, with `Scheme.trdegLESet_eq_univ_of_topologicalKrullDim_le`). The family is taken over the whole line; restricting to `C` (the units) is an open immersion and only matters for I.5c. Left of I.5: I.5c–I.5e.
- **II.2 done for any affine `Spec A`** (2027-01-02, `KummerSheaf/TraceFormula.lean`, standard axioms, built, 80 s at 13 GB).
  **`sum_quadraticChar_eq_alternating_trace`**: for `A` over a finite field `k`, `Spec A` connected, Noetherian, separated of finite type and
  compactified, `2`, `c` units, `2 ≠ char k`: `Σ_{σ : A →ₐ[k] k} η(σ c) = Σᵢ (−1)ⁱ Tr(Fr | Hⁱ_c(Spec A_k̄, ℒ_c))`. The port's
  `LAdicSheaf.traceFormula` for `kummerSheaf`; `finsum_residueDegree_eq_one_eq_sum`; **`rationalPointsAlgEquiv`** (`X(k) ≃ (A →ₐ[k] k)`,
  through `AffinePoints.specPointsEquiv`); **`rationalPointsAlgEquiv_apply`** (`σ = τ ∘ (evaluation at x)`, `τ : κ(x) → k`);
  **`isSquare_residue_iff`** (`τ` bijective, `#κ(x) = #k`); **`trace_kummerSheaf_rationalPoint`**. `B`, its instances and the
  compactification are parameters, as in the (I) files. Next: the same for `X` (the punctured lines, a product over `F`), the
  specialisation `A = F[x][1/g]`, `c = f` (`awayPointsEquiv`, `shortSum_eq_arrangement`), then II.3 (Weil II for `ℒ_c`: Deligne's
  conclusions for a `±1` character).
