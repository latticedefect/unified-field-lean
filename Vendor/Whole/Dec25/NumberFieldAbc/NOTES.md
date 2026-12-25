# NumberFieldAbc: abc over number fields, uniform in the discriminant, from OpenAI's obstruction

Target: `Alpoge.AbcStatement.UniformImpl` (`Vendor/Whole/Dec19/MordellWeil/NaturalAndRelativeAbc.lean`), namespace
`RH.NumberFieldAbc`. Route asked for (2026-12-25): from OpenAI's finite obstruction, in parallel with the port of
Alpöge's project 05 (`Ports/AlpogeP05`, `iocLeB : UniformImpl`).

Status: `UniformImpl` and the `d ≤ 6` form are proved from one open step, `NFProbes`, and nothing else
(`uniformImpl_of_probes`, `relativeAbc_le_six_of_probes`). The open step holds at the field `ℚ`, by OpenAI's own
construction (`rat_probes`). Through the whole new pipeline that gives Alpöge's relative inequality at `F = ℚ`
(`relativeAbc_rat`). Standard axioms throughout. No `sorry`, `axiom` or `native_decide`.

Committed as 95d27a895. The imaginary quadratic round (below) added `ImagQuadratic.lean` and generalized
`relativeInequality_at_point` in `Deduction.lean` to an exponent `θ ≥ 1` (`relativeInequality_at_point_pow`,
`NoCaseAtPow`; the old theorem is the case `θ = 1`). The modules are not in `Vendor.lean`. The import lines to add
are `import Vendor.Whole.Dec25.NumberFieldAbc.RationalCase` and `import Vendor.Whole.Dec25.NumberFieldAbc.ImagQuadratic`.

## Route: OpenAI's one-target criterion, not the list reduction

OpenAI's list reduction (`Rational/`, `Rational.reduction`: `Forbidden` → `Conjecture`) needs a list of `σ.N`
well-spaced bad points over **one** field `K`. Uniformity over all fields of degree `d` breaks it:
- bad points of unbounded height can sit in fields of unbounded discriminant;
- the compositum of the list has a discriminant that the first, lowest point cannot pay for;
- `of_forbidden` gives a bound that is not uniform in the field.

OpenAI's effective route has no list. `Effective.Criterion` is proved as `Effective.one_target`. It rules out one target
and its cheap congruent replacements over **any** number field `K` (in its docstring: "allows general number fields
without a separate unramifiedness or rank hypothesis"). So the reduction here works point by point, with `K = F` the
point's own field.

## Files and what is proved

- `FormR.lean`: OpenAI's `Form` over a ring `R` (`FormR`); probes `FormR.S`; entries `FormR.val`; `FormR.IsLabel`.
  Integer shadows `FormR.shadow lift` keep the same degree data. Under a ring hom `χ` with `(lift c : B) = χ c` they
  reduce to `χ` of `G`'s probes and entries (`S_shadow_apply`, `S_map_shadow`, `val_shadow`). Probes at congruent
  integer points are congruent (`FormR.S_sub_dvd`).
- `Certificates.lean`:
  - `residualW`: OpenAI's `residual_of_stability`, with the sum relation assumed only modulo `p ^ s`.
  - `HasCert.diagonal`: certificates survive scaling rows by nonzero constants.
  - `zmodEquivW`: `ZMod (p^s) ≃+* W p s (ZMod p)`.
  - `certificatesR`: OpenAI's `certificates` for forms over any `R`, at every prime with `ψ : R →+* W p s (ZMod p)`
    that keeps the entries nonzero mod `p`. It goes through `Line.nonvanishing`, `residualW` and `splitLemma`, applied
    to the shadow at `p`.
- `WittLift.lean`: `witt_lift_primes : WittLiftPrimes`. For a number field `F`, `s`, and a finite set of nonzero integers
  of `F`, there are infinitely many primes `p` with `𝓞 F →+* ZMod (p^s)` under which the set consists of units. The
  steps:
  - `schur`: Schur's theorem;
  - `exists_bezout`: `A f + B f' = D ≠ 0`;
  - `exists_padic_root`: Hensel;
  - `exists_padic_hom`: `F →+* ℚ_p`;
  - `toPadicInt`: restriction to `𝓞 F →+* ℤ_p`;
  - `isUnit_toPadicInt`;
  - `exists_integral_primitive`.
- `Data.lean`:
  - `NFData P ε F`: OpenAI's `Effective.Example` minus certificates, with probes from a form over `𝓞 F`, row-scaled.
  - `exampleOfData`: `NFData` and `WittLiftPrimes` give `Example P F`.
  - Parameter facts `k_cube_le_T`, `Q_le_T`, `length_le_T`, `three_le_s`.
- `Deduction.lean`:
  - `IsBad ε s k F x`, the bad-point hypotheses.
  - `NoCaseAt x`.
  - `relativeInequality_at_point`: for `ε₀ > 0` and `d`, the constant `A = exp(1000 k^10000) + s^4 + exp(k^3)` works
    for every point with `NoCaseAt` (here `η = ε₀/(1+ε₀)`, `s = 2^(⌈8000/η⌉+2d+34)`, `k = 2^(s^301)`).
  - `relativeInequality_of_noCase`.
- `Saving.lean`: `saves_of_divisors`, OpenAI's `Saving.place` over a number field. Pairwise coprime divisors `δ l` of
  the three blocks, plus a bound `exp (a w)` on a chosen block at each archimedean place, give OpenAI's gauge saving
  as soon as `∑_w (mult w/[F:ℚ]) (a w − ∑_l log |δ l|_w) ≤ −saving`.
- `Divisors.lean`: `NFDataD`, the open step's data in elementary terms (archimedean bounds, divisors, balance).
  `NFDataD.toNFData` converts.
- `NumberFieldAbc.lean`:
  - `NFProbes`, `NFProbesD`.
  - `uniformImpl_of_probes`, `relativeAbc_le_six_of_probes`.
  - `uniformImpl_of_divisors`, `relativeAbc_le_six_of_divisors`.
  - `probes_of_divisors : NFProbesD Dg → NFProbes Dg`.
- `RationalCase.lean`:
  - `FormR.ofForm` (an integer form over a ring);
  - `rat_probes`: the open step at `ℚ`, from OpenAI's `exists_record`, `digitForm`, `Case.labels`, `Record.good`,
    `Case.cheap_probe`, `Saving.place`, with target height `log c` from `RH.AbcRow.exists_triple`;
  - `noCaseAt_rat`;
  - `relativeAbc_rat`.

## Open

`NFProbes Dg` (exact statement in `NumberFieldAbc.lean`):

```lean
def NFProbes (Dg : ℕ → Prop) : Prop :=
  ∀ (ε : ℝ) (s k : ℕ) (F : Type) [Field F] [NumberField F] (x : F),
    Dg (finrank ℚ F) → IsBad ε s k F x →
      ∃ H, ht x ≤ H ∧ ∀ P : Params, P.s = s → P.k = k → P.H = H → Nonempty (NFData P ε F)
```

and its elementary form `NFProbesD` (the same with `NFDataD`). It is the number-field form of OpenAI's private `build`
(`Effective/Rational/Deduction.lean`). Over `ℚ` it is `rat_probes`. Its content:
- a form over `𝓞 F` with integer labels: the target `none` and cheap replacements `some ℓ` at the primes
  `ℓ ∈ [H^50, H^100]`;
- the size bounds `exp(3 T H)` at the target and `exp(3 T X^995)` at the replacements;
- the target saving.

### Where the number-field step is hard (found while testing the open step for triviality)

- **Units cannot pay.** A unit scaling of one block (`rs`) changes archimedean sizes place by place. It would give
  saving for free, but the cheap replacements share the scaling and their allowance is only `exp(3 T X^995)`, with
  `X^995 = H / X^5`. So every scaling, and every coefficient of the form, is at most `exp(O(T X^995))`, which is
  negligible against the saving `ζ T H = T H / s`. Without that cap, `one_target` would refute data built from any
  triple.
- **Per-place structure.** OpenAI's gain comes from one improved block: block 0, through `Form.mu`, with cost
  `≈ T (H + log a)/2` for the smaller summand `a`. Over `ℚ` there is one archimedean place. Over `F` with two or more
  archimedean places, an entry can be small at one place and large at another; the unit equation `x = ε^n` is the
  example. The probes are polynomials in integer digits, and the bullet above caps their coefficients, so their size
  is the same at every place. One improved block then does not give the per-place gain the ℚ estimate needs.

For `ℚ` and imaginary quadratic fields (one archimedean place) the second point does not arise. The general step needs
an idea that OpenAI's `Rational/` folder does not contain. Alpöge's project 05 proves `UniformImpl` with its own Witt
polynomial method (`P/AbcPolynomialMethod`, `P/EffectiveVojtaInequality/RestrictionOfScalars`, 2,254 modules).

## Imaginary quadratic fields (Tom 2026-12-25: "try imaginary quadratic fields next")

`ImagQuadratic.lean`. A field has one infinite place iff it has degree 1 or is imaginary quadratic
(`finrank_of_card_eq_one`, `card_eq_one_of_imagQuadratic`). Proved, standard axioms:

- `relativeAbc_onePlace_pow_of_probes (θ) (hθ : 1 ≤ θ) (h : NFProbesOnePlace θ)`: uniformly over all fields with one
  infinite place, `ht x ≤ (1 + ε) logarithmicRadical x + A (1 + log |disc F|)^θ`.
- `relativeAbc_imagQuadratic_pow_of_probes`: the same over imaginary quadratic fields.
- `relativeAbc_imagQuadratic_of_probes (h : NFProbesOnePlace 1)`: the coordinator's statement word for word.
- `relativeAbc_onePlace_of_probes (h : NFProbesOnePlace 1)`.
- `probesOnePlace_of_probes : NFProbes (· ≤ 2) → NFProbesOnePlace θ`.

Open: `NFProbesOnePlace θ`, the open step at one infinite place, at the bad points with
`exp(k³) (1 + log |disc F|)^θ ≤ ht x`:

```lean
def NFProbesOnePlace (θ : ℝ) : Prop :=
  ∀ (ε : ℝ) (s k : ℕ) (F : Type) [Field F] [NumberField F] (x : F),
    Fintype.card (InfinitePlace F) = 1 → IsBad ε s k F x →
    Real.exp ((k : ℝ) ^ 3) * (1 + Real.log |(discr F : ℝ)|) ^ θ ≤ ht x →
      ∃ H, ht x ≤ H ∧ ∀ P : Params, P.s = s → P.k = k → P.H = H → Nonempty (NFData P ε F)
```

**Finding: the linear statement is out of reach of `one_target` with probes from forms.** OpenAI's
`Effective.Params` fix the cheap replacement scales, with `H = X^1000`: coordinates `≤ exp(X^5)` and probes
`≤ exp(3 T X^995)`. In an imaginary quadratic field every integer outside `ℤ` has `|·| ≥ √|D|/2`
(`𝓞 F = ℤ + ℤω`, `Im ω = √|D|/2`), and a factor outside `ℤ + ℓ𝓞F` at the target stays outside `ℤ` at every
replacement `y ≡ z (mod ℓ^s)`. Two constraints follow:

- **Probe sizes (any form at integer labels).** The entry `h_ℓ(y)` (row `(ℓ,0)`, column `0`) of a replacement probe is
  at least `(√|D|/2)^{T/2}`, so `log|D| ≲ H^{0.995}`: `θ ≥ 1000/995`.
- **OpenAI's `replace_label`.** Its multipliers `u_i ≡ 1 (mod ℓ^s)` with `u₀A₀ + u₁A₁ = u₂A₂` have size at least about
  `ℓ^s |A|^{1/2}`, and `|A_i(y)| ≥ (√|D|/2)^{Ω(1)}`, so `log|D| ≲ X^5 = H^{1/200}`: `θ > 200`.

So the step OpenAI's construction can meet is `NFProbesOnePlace 201`. Exponents in `[1000/995, 200]` would need cheap
replacements built another way. `θ = 1` would need a probe design other than OpenAI's forms, or other
`Effective.Params` scales. These are arguments, not Lean theorems. The key fact `|D| ≤ 4 N(β)` for `β ∈ 𝓞 F \ ℤ`
(from `disc(1, β) = det(P)² D` and `disc(1, β) = −4 (Im β)²`) is not formalized.

### Building `NFProbesOnePlace 201` at imaginary quadratic fields: the plan

The number-field form of OpenAI's `build`, with `|·|` the complex absolute value at the one place (mult 2, so
`saves_of_divisors` reads `a − ∑_l log|δ_l| ≤ −ζ T H`):

1. Triple: `x = α₀/α₂`, `α₀ + α₁ = α₂`, `(α_ℓ) = 𝔡 𝔞_ℓ` with `𝔞₀, 𝔞₁, 𝔞₂` pairwise coprime and `N𝔡` at most the
   Minkowski bound (choose `𝔡` in the class of the denominator's inverse: `exists_ideal_in_class_of_norm_le`).
   Relabel with signs so that entry 0 is smallest in absolute value; then `|α₂| ≤ 2|α₁|`.
2. Factors: OpenAI's `group_powers` on ideals, `𝔞_ℓ = ∏ₓ 𝔤_{ℓ,x}^{x+1}`. Representatives `γ ∈ 𝔤` with
   `|γ|² ≤ C √|D| N𝔤`; the cofactor goes into the exponent-1 factor, which `h_ℓ` does not use (`quota' = 0` there).
3. Digits: coordinates in a reduced basis `1, ω`, each in base `B`. The factor polynomial is
   `D(z_a) + ω D(z_b)` with OpenAI's digit polynomial `D`.
4. Probe bounds at the complex place: OpenAI's 1-norm machinery (`Transcendence/Shared/MvPolynomial/Norm.lean`) is
   generic over seminormed rings. Copy `abs_S_le` with coefficients mapped to `ℂ`; the cost is
   `T K log(1 + |ω|) ≪ ζ T H`.
5. Saving: ideals in place of elements (cofactors break coprimality of element divisors). This needs
   `saves_of_divisors` with the blocks' entries in pairwise coprime ideals `𝔍_l` and `∑ log N𝔍_l` in the balance.
6. Replacements: OpenAI's `replace_label` over `𝓞 F` (lifts mod `ℓ^s` in coordinates; Bézout modulo `ℓ^s` in
   `𝓞 F/ℓ^s`). This is where `θ > 200` enters.
7. Dimensions: crude bounds `card (Mon σ L) ≤ (L+1)^{card σ}` suffice (`aspect` needs `log(card Row / card Col) ≤ k⁶`).

## How to resume

1. Imaginary quadratic fields at `θ = 201`: the seven steps above, in a new module beside `ImagQuadratic.lean`.
   Step 1 holds over every number field.
2. `θ` below 200 at imaginary quadratic fields: cheap replacements of size `exp(X^5)` built without OpenAI's
   multipliers.
3. Several archimedean places: the per-place gain (see "Where the number-field step is hard").

## Building `NFProbesOnePlace 201`: modules (2026-12-25, in progress)

- `TripleNF.lean` (compiles, standard axioms): one infinite place (`mult_eq_finrank`, `abs_norm_eq_pow`, `absNorm_span_eq_pow`, `one_le_place`); `exists_mem_mul_absNorm_le` (Minkowski in an ideal with cofactor, `N 𝔠 ≤ √|disc F|`); `NFTriple x` and `exists_triple_small` (`a₀ + a₁ = a₂`, `(a ℓ) = 𝔡 𝔞 ℓ`, `𝔞` pairwise coprime, `N 𝔡 ≤ √|D|`, `ht x ≤ log w(a i)`, radical bound, `w(a₀)` smallest).
- `IdealFactors.lean` (compiles, standard axioms): `exists_factors_ideal` (OpenAI's `group_powers` on ideals: `𝔞 = ∏ 𝔤ₓ^{x+1}`, `E ∑ log N 𝔤 ≤ E ∑_{𝔭∣𝔞} log N 𝔭 + log N 𝔞`); `NFFactors t E` and `exists_factors` (representatives `ρ ∈ 𝔤`, `N(ρ) ≤ √|D| N 𝔤`, scaling integer `λ ≤ √|D|^{3∑(x+1)}`, `∏ₓ ρ^{x+1} = λ a ℓ`); divisor ideals `NFFactors.J` with `J_coprime`, `span_prod_le_J`, `log_J_lb`, `log_lam_le`.
- `QuadCoords.lean` (compiles, standard axioms): `Frame F` (integral basis `1, ω`, `ω² = tω − n`, coordinates `≤ C w(z)`, `log C ≤ 20(1 + log|D|)`); `frameOne`, `exists_frameTwo` (ω of smallest `|disc(1, ω)|`: `𝓞 F = ℤ + ℤω` by `basis_rep`; sizes from Hermite's primitive element), `exists_frame`; `frameForm fr c` (OpenAI's `digitForm` with two digit strings per factor), `eval_fpoly`, `FRecord` and `exists_frameRecord` (signed digits, cost `len·h ≤ log(C w(ρ) + 1) + h`).
- `ArchNF.lean` (compiles, standard axioms): `ψ w : 𝓞 F →+* ℂ`, `place_eq_norm`; `FormR.place_S_le` (OpenAI's `abs_S_le` for forms over `𝓞 F` at an infinite place: `w(S) ≤ exp((a + 2 + c)(μ + 2)T)` when `|zᵢ| ≤ eᵃ + 1`, `‖ψ g‖ ≤ exp(c n)`); `norm_map_fpoly` (`c = 1 + log(1 + C)` for `frameForm`); copies of OpenAI's private `cost_global`, `cost_first`, `pay_errors` (`frame_cost_global`, `frame_cost_first`, `frame_pay_errors`).
- `SavingIdeal.lean` (compiles, standard axioms): `exists_pow_eq_span` (`𝔍^h = (δ)`, `h` the class number); `saves_of_idealDivisors` (pairwise coprime ideals `𝔍 l` containing the blocks, balance `∑_w (mult/d) a_w − (1/d)∑ log N 𝔍 l ≤ −saving`; the gauge at a finite place is `(1/h) log|δ l|_v`); `NFDataI` (`NFDataD` with divisor ideals) and `NFDataI.toNFData`.
- `ReplacementNF.lean` (compiles, standard axioms): `exists_lift`, `Frame.exists_red` (reduction mod `M` with `w ≤ M(1 + C)`), `exists_bezout_mod` (`a′α₀ + b′α₁ = p^v + p^{s+v} q`, `v = v_p(N)`), `scalePt`/`val_scalePt` (multiplication by `μ₀ + μ₁ω` on the two digit strings of the exponent-one factor), `place_val_le`, and **`exists_replacement`**: for a label `z` of `frameForm` and `N ∈ (val z 0, val z 1)`, `N ≠ 0`, a label `y′ ≡ z (mod p^s)` with `|y′ⱼ| ≤ 32 C³ M^{K+2} exp((1 + log(1 + C))K)`, `M = p^{s + v_p(N)}` (the plan fix: lift mod `p^{s+v}`, divide the multipliers by `p^v`).
- `DimensionsNF.lean` (compiles, standard axioms): `fcard_axis_le` (`card (FAxis E k) ≤ k²`), `frame_K_rough` (`K + 3 ≤ k²`), copies of OpenAI's private `J_lo`, `J_hi`, `L_hi`, `ratio`, and `frame_fits` (OpenAI's `fits` for `frameForm`); `params_log_dimension_bound` (OpenAI's `Case.log_dimension_bound` for `Params`).
- `OnePlaceProbes.lean` (compiles, standard axioms): `FormR.prod_dvd_S` (OpenAI's `divisor_dvd_probe` over a ring), `gain_balance` (OpenAI's `gain` with the gcd/scaling cost `Λ`), `J_lb` (OpenAI's `per_entry` with divisor ideals), `record_cost`, `entry_sizes`, `theta_bound` (`e^{k³}(1+L)^201 ≤ X^{1000}` ⇒ `200k⁴(1+L) ≤ X⁵`), `exists_dataI`, and **`probesOnePlace_201 : NFProbesOnePlace 201`**, **`relativeAbc_imagQuadratic_201`** (`ht x ≤ (1+ε) logarithmicRadical x + A (1 + log|disc F|)^201` over imaginary quadratic `F`), `relativeAbc_onePlace_201` (every field with one infinite place). Not in `Vendor.lean`; import line `import Vendor.Whole.Dec25.NumberFieldAbc.OnePlaceProbes`.
  What it teaches: the discriminant enters only through the gcd `𝔡`, the cofactors of non-principal factors (paid by the integer `λ`) and the frame `1, ω`, each costing `O(s²(1 + log|D|))` in the height, which `IsBad.disc` pays; the exponent enters only at the replacements, whose coordinates carry `k²·(s log H + s²(1 + log|D|))` against OpenAI's fixed `X⁵ = H^{1/200}`, so `(1 + log|D|)^{θ} ≲ H` with `5θ ≥ 1000`.
