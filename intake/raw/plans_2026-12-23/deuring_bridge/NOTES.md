# deuring_bridge: Deuring both ways from the Fermat tree's statements

Tom, 2026-12-23: "Start item 9, the Deuring bridge" (item 9 of `dag/plans/2026-12-23_priorities.md`).

Lean in the tree, namespace `RH.OggShtuka`, standard axioms (`Axioms.lean`, `axioms.out`):
`Vendor/Whole/Dec23/DeuringBridge/DeuringEnd.lean` (9 theorems), `DeuringFrobenius.lean` (43 theorems, Tom: "Build it", "Build p = 2", "speculate and extend hartnolds ideas",
"Build the flux corner as (−3, −p)") `EpochSupersingular.lean` (13 theorems, Tom: "Prove supersingularity over the
algebraic closure"), `PizerRamified.lean` (8 theorems, Tom: "Pizer ramification"), `CMReduction.lean` (24 theorems,
Tom: "CM reduction criterion"), `CMReductionSeven.lean` (35 theorems, Tom: "Build j = 16581375"), `HasseForms.lean`
(12 theorems, Tom: "Hasse forms") and `CMSplit.lean` (17 theorems, Tom: "Build the split direction").

## What it proves

- `exists_isMaximalOrder`: every `ℍ[ℚ, a, b]` with `a, b ≠ 0` has a maximal order. `Λ₀ = ℤ⟨1, ui, wj, uwk⟩`
  (`u, w` the denominators of `a, b`) is an order (`isOrder_baseOrder`). An order `Λ ⊇ Λ₀` has integral traces
  (`RH.CdBalance.trd_nrd_int_gen` with `RH.MaximalLam1.isIntegral_of_isOrder_vendored`), and the traces of `y`, `y·ui`,
  `y·wj`, `y·uwk` give `(2AB)² y ∈ Λ₀` with `A = au²`, `B = bw²` (`smul_mem_baseOrder`). The lattices between `Λ₀` and
  `K⁻¹Λ₀` are finitely many (`RH.CdData.finite_overlattices`), so a maximal one among the orders containing `Λ₀` is a
  maximal order.
- `mem_ssJSet_of_supersingular`: a supersingular curve's `j` is in the Fermat tree's `ssJSet` (every curve with that `j`
  is a change of variables of it).
- `deuringEnd_of_flt`: `RH.OggShtuka.DeuringEnd` (every supersingular curve's endomorphism ring is a maximal order of the
  definite algebra ramified exactly at `p`) from `DeuringEvery`, the Čerednik–Drinfeld matching at level one
  (`RHIntake.FLTInputs.CerednikDrinfeld_exists_classSet_equiv_ssPlaces_one_kernelIdealSet_of_rationalEndSubring`) and
  `RHIntake.FLTInputs.ModularCurve_ssPlaces_finite`. The class set is finite by `RH.CdData.finite_classSet_of_isOrder`;
  the level-one moduli place of `X` is a supersingular place with `V(j) = j(X)` (`RH.CdData.exists_ssPlace_of_moduliPlace_one`);
  `V = Φ₁(x)` and the matching gives `End(X) ≅ x Λ x⁻¹`, maximal by the Fermat tree's `IsMaximalOrder.conjByFiniteIdele`.
- `oggRings_of_flt`: `OggRings` from `OggCurves`, `DeuringFrobenius` and the Fermat tree's statements (the door
  `oggRings_of_deuring` with `DeuringEnd` discharged).
- `deuring_both_ways`: the capstone (maximal orders exist, `DeuringEvery`, `DeuringEnd`).

## Deuring's Frobenius criterion (`DeuringFrobenius.lean`)

Over `κ` algebraically closed and algebraic over `𝔽_p`, for a supersingular `X`: `j(X)^p = j(X)` iff `End(X)` contains
`√−p`, at every odd `p` with a definite algebra ramified exactly at `p` (`deuringFrobenius_of_flt`), so at every
`p ≡ 3 mod 4` and every odd `p ≡ 2 mod 3` (`deuringFrobenius_three_mod_four`, `deuringFrobenius_two_mod_three`); the
converse `√−p ⇒ j^p = j` at every such `p` including `2` (`j_frob_of_sqrtNeg`). The inputs are the Fermat tree's
theorems in the record, not new isogeny theory:

- `[p] = ε ∘ Frob ∘ Frob` for a supersingular curve, `ε` a rational isomorphism;
- the kernel ideal of Frobenius is `P = {h ∈ Λ : p ∣ nrd h}`;
- `β² + q = tβ` with `p ∣ q`, `p ∤ t` gives a point of order `p`;
- Frobenius is rational, rational maps compose, points are divisible;
- with `DeuringEnd` for the matching with a maximal order, and the Čerednik–Drinfeld matching for the converse.

Forward: `j^p = j` gives a change of variables `μ : X^{(p)} ≅ X` (rational, inverse rational:
`exists_rational_iso_of_j_eq`); `φ = μ ∘ Frob` lies in `P`; `ψ = ε ∘ Frob ∘ μ⁻¹` has `ψφ = p`, so `nrd θ(φ) ∣ p²`; an
element of `P` of norm exactly `p` rules out `p²`; the trace `t` of `θ(φ)` is divisible by `p` (else a point of order
`p`) and `t² < 4p` (definite), so `t = 0` for `p ≥ 5`; at `p = 3`, `t = ±3` and `(2φ − t)² = −3`.
Converse: `φ² = −p` puts `θ(φ)` in `P`, so `φ = β ∘ Frob` (`frob_factor_of_sq`); `τ = Frob ∘ β` on `X^{(p)}` has
`τ² = −p`, so `τ = β₁ ∘ Frob`; with `Frob ∘ Frob = ε' ∘ [p]`, `β₁ ∘ ε'` and `−β` are inverse rational maps; the
matching's classes (`RH.CdData.classSet_eq_of_kernelIdealSet`) then put `X^{(p)}` and `X` at one place, so
`j(X)^p = j(X)`.
At `2` (`sqrtNeg_two`, `deuringFrobenius_two`): the Hurwitz order of `(−1, −1)` has one class
(`RH.CdBalance.classNumberOne_two`), so the matching has one supersingular place and every supersingular curve has the
`j` of `DeuringEvery`'s curve `X₀`, whose endomorphism ring is the Hurwitz order; `i + j` there squares to `−2`
(`iAddJ_mem_sq`), and conjugating it along the change of variables `X ≅ X₀` (`conj_mem_rationalEndSubring`) gives `√−2`
in `End(X)`. So the criterion holds at `2`, both sides true.

## Frobenius as a quarter turn, and the Schwarzschild epoch (Tom: "can we spectulalte and extend hartnolds ideas")

- `frob_iso_char`, `frob_iso_sq`: for any rational `μ : X^{(p)} ≅ X` with rational inverse, `μ ∘ Frob` has norm `p` and
  trace `p s`, `s² ≤ 1`, `s ≠ 0` only at `p = 3`; so at `p ≥ 5` it squares to `−p`. The forward direction above is now read
  off this lemma.
- `schwarzschild_quaternion`, `schwarzschild_quaternion_of_flt`: on `y² = x³ − x` (`schCurve`) at `p ≡ 3 mod 4`, `p ≥ 7`,
  supersingular over `κ`, the quarter turn `ι : (x, y) ↦ (−x, iy)` (a change of variables, `exists_sch_iota`) and Frobenius
  `π` (an endomorphism, since the coefficients are in `𝔽_p`, `schCurve_map_frobenius`) have `ι² = −1`, `π² = −p`,
  `πι = −ιπ`: the relations of `i`, `j` in the record's `(−1, −p)`. The hypothesis supersingular over `κ` is discharged
  below (`schwarzschild_quaternion_algClosed`).
- `flux_quaternion`, `flux_quaternion_of_flt`: on `y² = x³ + 1` (`fluxE`) at `p ≡ 2 mod 3`, `p ≥ 5`, supersingular over
  `κ`, the third turn `ρ : (x, y) ↦ (ζx, y)` (`exists_flux_rho`) and Frobenius have `ρ³ = 1`, `πρ = ρ²π`, `π² = −p`; `ρ ≠ 1`
  (it moves `(2, 3)`) and a definite order has no zero divisors (`eq_zero_or_eq_zero_of_mul`), so `ρ² + ρ + 1 = 0`, and
  `I = 2ρ + 1` has `I² = −3`, `πI = −Iπ`: the relations of the record's `(−3, −p)`.
- The speculative reading against Hartnoll's papers is §5 of `plans_2026-12-22/hartnoll_adelic/BKL_ARITHMETIC.md`.

## Supersingular over the algebraic closure (Tom: "Prove supersingularity over the algebraic closure")

`EpochSupersingular.lean` removes the hypothesis `hss` of the two structures above: `schwarzschild_quaternion_algClosed`
and `flux_quaternion_algClosed` need only the FLT inputs.
- Hasse invariant zero at every `q = pⁿ`, `n ≥ 1` (`sch_hasse_pow`, `flux_hasse_pow`). The record's
  `hasse_schwarzschild` and `hasse_flux` give `H(2m + 1)` as `4ᵐ` times a binomial `C(m, m/2)` or `C(m, 2m/3)`. With
  `2m + 1 = pⁿ` and `p = 2r + 1`, the lowest base-`p` digit of `m` is `r` (`half_mod_prime`). At `p ≡ 3 mod 4` the lowest
  digit `s` of `m/2` has `2s ≡ r mod p`; `2s = r` would make `p ≡ 1 mod 4`, so `2s = p + r` and `s > r` (`sch_digit`). At
  `p ≡ 2 mod 3` the lowest digit of `2m/3` has `3s ≡ 2r mod p`; `3s = 2r` and `3s = 2r + 2p` contradict `p ≡ 2 mod 3`, so
  `3s = 2r + p` and `s > r` (`flux_digit`). Lucas at the lowest digit (`prime_dvd_choose_of_mod_lt`, Mathlib's
  `Choose.choose_modEq_choose_mod_mul_choose_div_nat`) then gives `p ∣` the binomial.
- No `p`-torsion over a finite field of characteristic `p` (`sch_noTorsion_of_finite`, `flux_noTorsion_of_finite`): its
  size is `pⁿ` (`FiniteField.card`), and `RH.FreyStitch.noTorsion_of_hasse_eq_zero`.
- Descent (`noTorsion_of_finiteSubfields`, any curve over `𝔽_p`, any `κ` algebraic over `𝔽_p`): a point `(x, y)` of
  order `p` over `κ` is the image of `(x, y)` over the finite field `𝔽_p(x, y)` under the injective group map
  `ratPointHom` (with `pointAddEquivOfEq` for `(W ⊗ K) ⊗ κ = W ⊗ κ`), so it has order `p` there.
- `schCurve_supersingular` (`p ≡ 3 mod 4`), `fluxE_supersingular` (`p ≡ 2 mod 3`, `p ≠ 2`).

## Pizer's algebra is ramified exactly at `p` (Tom: "Pizer ramification")

`PizerRamified.lean`. For Pizer's data at `p` (`RH.PizerOrder.Data`: `q + 1 = 4s`, `qt = pc² + 1`, `−q` not a square mod
`p`), `ℍ[ℚ, −p, −q]`, the algebra of Pizer's maximal order `RH.PizerOrder.O2`, is definite and ramified exactly at `p`
(`isDefiniteRamifiedExactlyAt_pizer`), through the record's door `RH.CdData.isDefiniteRamifiedExactlyAt_of_aniso_iff`:
- at `p`: `s² + qt² = 0` mod `p` only at `0` (`pizer_nonresidue`), so `ℍ[ℚ_p, −q, −p]` is anisotropic
  (`RH.CdData.aniso_of_nonresidue`), and swapping the generators keeps it (`aniso_comm`);
- at `2`: `q ≡ 3 mod 4`, so `−q ≡ 1 mod 8` (`q ≡ 7`) or `−4p − q ≡ 1 mod 8` (`q ≡ 3`) is a square in `ℤ_2`
  (`RH.CdData.exists_sq_two`), a zero of the norm form;
- at odd `ℓ ∣ q`: `−pc² = 1 − qt ≡ 1 mod ℓ` is a square in `ℤ_ℓ` (`RH.CdData.exists_sq_of_odd`);
- at odd `ℓ ∤ pq`: `RH.CdData.not_aniso_odd`.
`q` need not be prime. Then `exists_isDefiniteRamifiedExactlyAt`: every prime has a definite algebra ramified exactly
there (`(−1, −1)` at `2`, `(−1, −p)` at `p ≡ 3 mod 4`, Pizer's at `p ≡ 1 mod 4` by `RH.PizerOrder.exists_data`); so
`deuringFrobenius_one_mod_four`, `deuringFrobenius_every_prime` and `deuringEnd_every_prime` (every supersingular curve
over `κ` algebraic over `𝔽_p` has endomorphism ring a maximal order of a definite algebra ramified exactly at `p`).

## Deuring's reduction criterion at the inert primes (Tom: "CM reduction criterion")

`CMReduction.lean`. The mechanism (`noTorsion_of_frobenius_conj`): over a field of characteristic `p`, the `p`-torsion
is cyclic (the Fermat tree's `WeierstrassCurve.exists_forall_mem_zmultiples_of_char_nsmul_eq_zero`), so every endomorphism
acts on it by a scalar. If Frobenius `π` (injective) carries `α` to `β`, `π α = β π`, then `c(a − b) ≡ 0` with `c ≢ 0`,
so `α − β` kills the `p`-torsion; if some `γ` has `γ(α − β) = [n]`, `p ∤ n`, there is none. Applied:
- `j = 8000`, `y² = x³ + 4x² + 2x` (`cm8_supersingular`, `p ≡ 5, 7 mod 8`, any algebraically closed `κ`): the Fermat
  tree's 2-isogeny at `(0, 0)` (`exists_coe_eq_veluPointMap2_and_mem_rationalHomSet_and_comp_eq_two_smul`, with its dual,
  composite `[2]`) lands on `y² = x³ + 4x² − 8x − 32`; `x ↦ u⁻²(x + 4)`, `y ↦ u⁻³y`, `u² = −2`, carries it back, so
  `α` is an endomorphism of degree 2. Vélu's formulas have coefficients in `𝔽_p`, so Frobenius passes through them, and
  `uᵖ = −u` (`frobenius_sqrt_neg_two`, Euler's criterion: `−2` is not a square) gives `π α = −α π`; `γ = dual ∘ (twist)⁻¹`
  has `γ(2α) = [4]`.
- `j = 287496`, `y² = x³ − 11x + 14` (`cm16_supersingular`, `p ≡ 3 mod 4`) and `j = 54000`, `y² = x³ − 15x + 22`
  (`cm12_supersingular`, `p ≡ 2 mod 3`): the 2-isogeny at `(2, 0)` lands on `y² = x³ − 16x` and `y² = x³ + 64`, which `u = 2`
  carries to `y² = x³ − x` and `y² = x³ + 1`; supersingularity comes back along the isogeny (`noTorsion_of_isogeny`) from
  `schCurve_supersingular`, `fluxE_supersingular`.
- `cmEpoch_supersingular`: every curve with one of those `j` at its inert primes, through `exists_rational_iso_of_j_eq`
  (`noTorsion_of_j_eq`); `cmEpoch_end`: with the FLT inputs, its endomorphism ring is a maximal order of a definite algebra
  ramified exactly at `p` (`deuringEnd_every_prime`).

What the sweep found before this was built (every `.lean` in the repository outside `.lake/packages`, the Alpöge download
`.lake/alpoge_dl`, the thesis framework, and the notes, for CM / complex multiplication / supersingular / inert / twist /
isogeny / Deuring / the four `j`): no proof of the inert direction. `Ports/GrhCompact/Lib/CM/FormalGroup/FormalHeight.lean`
proves the other direction for CM lattices over `ℂ_p` of prime discriminant `≡ 7 mod 8` (`one_le_norm_coeff_translatedWp_nonsplit`:
a vanishing Hasse invariant forces a non-split prime). `Vendor/Whole/Nov21/ClosedPolynomial/ClosedPolynomial.lean`
states the criterion for `j = 8000` and `j = −3375` over `𝔽_q` as Hasse invariants, `hasse_8000` and `hasse_3375`, with
`sorry` (kernel-checked at the 58 levels). `Vendor/Oct31/PendantDisc.lean` lists the discriminants of a degree-2
endomorphism; `Vendor/Oct31/BornHeight.lean` cites the inert case in prose.

### `j = −3375` and `j = 16581375` (Tom: "Build j = 16581375"; `CMReductionSeven.lean`)

The degree-2 endomorphism of `j = −3375` has its kernel at a 2-torsion point that Frobenius moves at the inert primes, so
the 2-isogeny route would need `α − β` identified (the Fermat tree's `DualEndData` gives every rational endomorphism an
integer trace and norm, but nothing fixes them for this one, and it has no theorem that the endomorphism ring is a domain
or that duals add). Instead, `√−7` itself: on `y² = x³ − 35x − 98` (`cm7`) Vélu's 7-isogeny with a Frobenius-stable kernel
lands on the twist by `−7`, as at `j = 8000`.
- The kernel (`seven_*`, every certificate written into the Lean lemma it proves):
  `t` a root of `h = x³ + 7x² − 21x − 91` (Sage's kernel polynomial), `y² = t³ − 35t − 98`, `Q = (t, y)`;
  `2Q = ((−t² − 6t + 7)/4, y(t² + 2t − 47)/16)`, `3Q = ((t² + 2t − 35)/4, y(t² + 4t − 29)/8)`, `6Q = −Q`, so `Q` has
  order 7 (Mathlib's group law; each coordinate identity a `linear_combination` certificate, multipliers powers of 2 and
  nonzero coordinates; the resultants and discriminant are `±2^a 7^b`, so everything holds for `p ≠ 2, 7`).
- Vélu (the Fermat tree's `exists_veluPointHom_oddOrderSummingSet_of_isAlgClosed`, kernel `⟨Q⟩`): the sums over
  `{Q, 2Q, 3Q}` are `336` and `−4816`, so the quotient is `y² = x³ − 1715x + 33614`, the twist of `cm7` by `−7`; the maps
  are `N(x)/h(x)²` and `y M(x)/h(x)³` with `N, M ∈ ℤ[x]` (`seven_veluX_num`, `seven_veluY_num`, `frac3_x`, `frac3_y`), so
  Frobenius passes through them; `⟨Q⟩` is the set of points with `h(x) = 0`, which Frobenius preserves.
- `u² = −7`, `uᵖ = −u` when `−7` is not a square (`frobenius_sqrt_of_not_isSquare`), so the endomorphism
  `α = (u-twist) ∘ φ` has `π α = −α π`, and its kernel is `⟨Q⟩`, of order 7 (`noTorsion_of_frobenius_anticomm`, the kernel
  form of the mechanism): `cm7_supersingular`, over any algebraically closed `κ`, at every `p` with `−7` not a square.
- `cm28_supersingular`: `y² = x³ − 595x + 5586`'s 2-isogeny at `(14, 0)` lands on `y² = x³ − 560x + 6272`, which `u² = −4`
  carries to `cm7`. `jNeg3375_supersingular`, `cm28Epoch_supersingular`, `cm28Epoch_end` (maximal order, FLT inputs).
- Lean cost: the module compiles in about a minute at about 9.7 GB (the two Vélu certificates are the largest).

### Hasse forms (Tom: "Hasse forms"; `HasseForms.lean`)

For a curve `W` over `𝔽_p`, `p` odd, supersingular exactly when the Hasse invariant vanishes
(`hasse_eq_zero_iff_noTorsion`), joining `RH.FreyStitch`'s Hasse invariant to supersingularity both ways:
- `hasseInvariant_pow`: `H_{pⁿ} = H_pⁿ`. `f^{(p^{n+1}−1)/2} = g · (f^{(pⁿ−1)/2})ᵖ`, `g = f^{(p−1)/2}`; over `𝔽_p` the `p`-th
  power is `expand p` (Mathlib's `ZMod.expand_card`), and in the coefficient of `x^{p^{n+1}−1}` only `g`'s coefficient at
  `p − 1` meets a multiple of `p`, since `deg g ≤ 3(p−1)/2 < 2p − 1`.
- `hasse_eq_zero_of_noTorsion`: if `H_p ≠ 0` then `H_{p^{p−1}} = H_p^{p−1} = 1`, so `#W(𝔽_{p^{p−1}}) ≡ 0` mod `p`
  (`RH.FreyStitch.natCard_points` over `GaloisField p (p − 1)`) and Cauchy gives a point of order `p`. The other way is
  `RH.FreyStitch.noTorsion_of_hasse_eq_zero` with `H_{pⁿ} = 0`.
- `hasse_cm8`, `hasse_cm7` (finite fields embed in their algebraic closures, `noTorsion_of_ratPointHom`, so
  `cm8_supersingular`, `cm7_supersingular` apply), and in the record's polynomial form `hasse_f8000`:
  `[x^{q−1}] (x³ + 4x² + 2x)^{(q−1)/2} = 0` at `q ≡ 5, 7 mod 8`, and `hasse_f3375`: `[x^{q−1}] (x³ − 35x − 98)^{(q−1)/2} = 0`
  where `−7` is not a square mod `q`. These are the inert halves of `RH.ClosedPolynomial.hasse_8000` and `hasse_3375`
  (`Vendor/Whole/Nov21/ClosedPolynomial/ClosedPolynomial.lean`).

### The split direction (Tom: "Build the split direction"; `CMSplit.lean`)

Ordinary means a nonzero point of order `p` over an algebraically closed `κ` of characteristic `p`.
- `ordinary_of_hasse_ne_zero`: for `W` over `𝔽_p`, `H_p ≠ 0` gives a point of order `p` over every algebraically closed
  `κ` over `𝔽_p`: `hasse_eq_zero_iff_noTorsion` gives one over a finite field, and `IsAlgClosed.lift` embeds that field in
  `κ`. `ordinary_of_map` (along `ψ` with `φ ψ = [n]`, `p ∤ n`), `ordinary_of_j_eq` (it depends only on `j`).
- `schCurve_ordinary` (`j = 1728`, `p ≡ 1 mod 4`), `fluxE_ordinary` (`j = 0`, `p ≡ 1 mod 3`): from the record's
  `RH.BilliardBound.schwarzschild_hasse_eq_zero_iff`, `flux_hasse_eq_zero_iff`.
- `j = 8000`: `cm8_alpha`, the 2-isogeny of `y² = x³ + 4x² + 2x` at `(0, 0)` followed by the twist `u² = −2`, a rational
  endomorphism `α(x, y) = (u⁻²(x + 2/x + 4), u⁻³(y − 2y/x²))`; `cm8_alpha_sq`, `α ∘ α = [−2]` (Mathlib's doubling and
  `linear_combination` certificates, multipliers `2⁵X₁y²x²` and `2⁹X₁³yx⁶`). `cm8_ordinary`: at `p ≡ 1, 3 mod 8` pick
  `a² ≡ −2`; `β = a + α` satisfies `β² − 2aβ + (a² + 2) = 0` with `p ∣ a² + 2`, `p ∤ 2a`, so the Fermat tree's
  `exists_ne_zero_and_char_nsmul_eq_zero_of_comp_self_add_smul_eq_smul_of_dvd_of_not_dvd` gives a point of order `p`.
- `cm16_ordinary` (`j = 287496`, `p ≡ 1 mod 4`), `cm12_ordinary` (`j = 54000`, `p ≡ 1 mod 3`): along the Fermat tree's
  2-isogenies (`φ ∘ φ' = [2]`) to `y² = x³ − x` and `y² = x³ + 1`.
- With the inert side, Deuring's criterion is an iff over every `κ` algebraic over `𝔽_p`: `deuring_criterion_8000`
  (`p ≠ 2`: no `p`-torsion iff `p ≡ 5, 7 mod 8`), `deuring_criterion_287496` (iff `p ≡ 3 mod 4`), `deuring_criterion_54000`
  (`p ≥ 5`: iff `p ≡ 2 mod 3`).
- `hasse_cm8_iff`, `hasse_f8000_iff`: at every odd prime `q`, `[x^{q−1}] (x³ + 4x² + 2x)^{(q−1)/2} = 0` iff `q ≡ 5, 7 mod 8`.
  `RH.ClosedPolynomial.hasse_8000` now has this as its proof (standard axioms); `ClosedPolynomial.lean` imports
  `CMSplit`.
- Lean cost: 21 s, about 7.8 GB.

## What item 9 still needs

- `RH.OggShtuka.DeuringFrobenius` as stated quantifies over every algebraically closed `κ` of characteristic `p`; the
  theorem here takes `κ` algebraic over `𝔽_p` (where `DeuringEnd` and the matching live). The Ogg doors use it at
  `AlgebraicClosure (ZMod p)`.
- The split direction for `D = −7` (`j = −3375`, `16581375`), the missing half of `RH.ClosedPolynomial.hasse_3375` (and
  so of `ssRootsTwo_eq_coins`). It needs a rational endomorphism with a quadratic relation over the split primes: the
  2-isogeny `ω` with `ω² − ω + 2 = 0` (its kernel is a 2-torsion point that is rational exactly at the split primes),
  or `α₇ = (u-twist) ∘ φ₇` from `CMReductionSeven` with `α₇ ∘ α₇ = [−7]`. Both are group-law certificates like
  `cm8_alpha_sq`.
- Eichler–Shimura and Jacquet–Langlands at level `N` (Hartnoll–Yang at level `N`, Gross's CM states) are not touched.

No route of its own: `deuringEnd_of_flt` feeds `RH.OggShtuka.oggRings_of_deuring`.
