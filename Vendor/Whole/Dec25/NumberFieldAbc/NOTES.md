# NumberFieldAbc: abc over number fields, uniform in the discriminant, from OpenAI's obstruction

Target: `Alpoge.AbcStatement.UniformImpl` (`Vendor/Whole/Dec19/MordellWeil/NaturalAndRelativeAbc.lean`), namespace
`RH.NumberFieldAbc`. Route asked for (2026-12-25): from OpenAI's finite obstruction, in parallel with the port of
Alpöge's project 05 (`Ports/AlpogeP05`, `iocLeB : UniformImpl`).

Status: `UniformImpl` and the `d ≤ 6` form are proved from one open step, `NFProbes`, and nothing else
(`uniformImpl_of_probes`, `relativeAbc_le_six_of_probes`). The open step holds at the field `ℚ`, by OpenAI's own
construction (`rat_probes`). Through the whole new pipeline that gives Alpöge's relative inequality at `F = ℚ`
(`relativeAbc_rat`). Standard axioms throughout. No `sorry`, `axiom` or `native_decide`.

The modules are not in `Vendor.lean` (the brief limited writes to this folder). The import line to add is
`import Vendor.Whole.Dec25.NumberFieldAbc.RationalCase` (it imports the rest). Both
`lake build Vendor.Whole.Dec25.NumberFieldAbc.NumberFieldAbc` and `…RationalCase` succeed through the queue.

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

## How to resume

1. Imaginary quadratic fields first. There `NFProbesD` should follow from the ℚ construction (`rat_probes`) with an
   integral basis `{1, ω}`. The data are the digits of the two coordinates, the class group handled by
   `exists_ideal_in_class_of_norm_le`-type cofactors, and the archimedean bound at the single place. OpenAI's
   `group_powers` (`Rational/ProbesGrouping.lean`) is already stated for any commutative monoid, so it applies to
   ideals.
2. Several archimedean places: the per-place gain above.
