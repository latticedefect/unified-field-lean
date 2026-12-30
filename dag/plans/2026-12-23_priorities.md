# Priorities after the BKL, Mayer and Gauss-measure work (2026-12-23)

Tom, 2026-12-23: "do you see common missing links", "can we prioritize the work you think", "no specific 167".

**Sources.**
- The open inputs named in the 114 folder rows of `dag/STATE.md`, and the `open:` clauses of `dag/backlog.tsv`.
- Counts of each idea by its other names, over the Lean folders and the notes.
- The touch, dilation and ergosphere modules: `Vendor/Nov22/ErgoBand.lean`, `ErgoTemp.lean`, `Vendor/Whole/Nov16/TouchStep.lean`,
  `Vendor/Nov02/BKModular.lean`.
- `RH.FreyStitch` (`hasse_bound`, `hasse_legendre`), `RH.SupersingularJ`, `Ports/GrhCompact/Lib/Shimura/TraceFormula`.

**Order.**
- **Tier 1:** small Lean joins at every prime that put today's dynamics into the existing touch, dilation and ergosphere
  picture. The first is also the first piece of the most common missing link.
- **Tier 2:** new content of medium size.
- **Tier 3:** where the record's routes actually stop. Known mathematics, large; plan each one before starting it.

## Tier 1: small joins, every prime

1. **The Schwarzschild epoch is supersingular at every `p ≡ 3 mod 4`.** Built 2026-12-23:
   `Vendor/Whole/Dec22/HartnollAdelic/SchwarzschildSupersingular.lean` (exactly at `ℓ ≡ 3 mod 4`; `a_ℓ = 0` for `ℓ ≥ 5`).
   - `hasse_legendre` at `t = −1` is `(−4)^m ∑_i C(m, i)² (−1)^i`, `m = (p − 1)/2`. For odd `m` the terms `i` and `m − i` cancel, so it is 0.
   - This joins `CMEpochs.schwarzschild_next` (`j = 1728`, `y² = x³ − x`) to `RH.FreyStitch`, to `ErgoTemp` (`a_p = 0` puts the
     ergosurface on the equator, `c = 0`), and to `RH.SupersingularJ` at every such prime.
   - It is the first piece of the quaternion–modular bridge (item 9).
   - Check first whether the record has "Hasse invariant 0 ⇒ `a_p ≡ 0 mod p`". With `hasse_bound` that would give `a_p = 0` for
     `p ≥ 5`.
2. **The touch.** Built 2026-12-23: `TouchStrip.lean`. Four pieces:
   - the cycle matrix's trace `a + 2 = μ + 1/μ = 2 cosh(touch(μ² + 1))`;
   - `ErgoBand` stated for real `q > 1`;
   - on the bounce operator's strip, `s = 1` (the Gauss density, `mayer_one_gauss`) at the touch and the waves at the real angles;
   - the Riemann zeros at `Re s = ¼`, half the touch, by `RH.riemann_hypothesis`.
3. **The dilation.** Built 2026-12-23: `CycleDilation.lean`. `cycleMatrix a` is conjugate in `SL(2, ℝ)` to `diagMat (2 log μ)`, so each periodic universe is a geodesic
   translation by `2 log μ` (`dilation_is_geodesic_translation_vendored`).
4. **The ergosphere.** Built 2026-12-23 for integer `u`: `EpochErgo.lean`. Every epoch with rational `u` is `y² = x(x − 1)(x + u)`. At every prime of good reduction its matter lies in
   that prime's ergoregion (`hasse_bound`, `ergo_outside_iff_ramanujan_vendored`).

## Tier 2: medium, new content

5. **Lévy's mean dilation.** Built 2026-12-23: `LevyDilation.lean`. The mean of `log |G′|` under the Gauss measure is `π²/(6 log 2) = ζ(2)/log 2`, the mean dilation of
   one era. It needs `∫₀¹ log x/(1 + x) dx = −π²/12`.
6. **Hartnoll–Yang at any prime level `N`.** Built 2026-12-23 for the `ℓ = 0` sector: `HYLevel.lean` (photon dominance by the
   touch gap, the free energy limit); the gauge reduction itself is not built.
   - Their gauging reduces to the class set of the maximal order of `B(N, ∞)` (`RH.CdData.finite_classSet` is proved), and the
     transfer matrix is the Brandt matrix's Dirichlet series.
   - Jacquet–Langlands is a named hypothesis.
7. **The other CM epochs at their inert primes** (`j = 8000, 54000, 287496, 16581375`). Not medium, as first written: checked
   2026-12-23. The Schwarzschild proof (`hasse_schwarzschild`) works because `λ = −1` is fixed by `λ ↦ 1/λ`, which forces
   the Deuring polynomial to vanish for odd `m`; no element of `S₃` fixes the other four epochs' `λ`, so nothing forces it
   there. The statement holds (quick test `intake/raw/plans_2026-12-22/hartnoll_adelic/scratch/cm_epochs_inert.out`: each
   curve is supersingular exactly at its inert primes `5 ≤ p < 400`, and each epoch's quadratic divides `H_m` mod every inert
   `p < 200`), but a proof needs Deuring's criterion, through the CM endomorphism commuting with Frobenius (item 9), or
   Brillhart–Morton's identities for the Deuring polynomial. Elementary and available now: `j = 0`, `y² = x³ + 1`,
   supersingular exactly at `p ≡ 2 mod 3` (cubing is a bijection of `𝔽_p`). That is the flux corner of
   `RH.FluxQuaternion.flux_corner`. Built 2026-12-23: `FluxCornerSupersingular.lean`.
   Built 2026-12-23 (`Vendor/Whole/Dec23/DeuringBridge/CMReduction.lean`): the inert direction for `j = 8000` (`p ≡ 5, 7 mod 8`),
   `54000` (`p ≡ 2 mod 3`) and `287496` (`p ≡ 3 mod 4`), through the CM endomorphism against Frobenius
   (`RH.OggShtuka.cmEpoch_supersingular`, `cmEpoch_end`), and for `j = 16581375` at the primes inert in `ℚ(√−7)`
   (`CMReductionSeven.lean`: Vélu's 7-isogeny `√−7` of `j = −3375` to its `−7` twist, then a 2-isogeny;
   `RH.OggShtuka.cm28Epoch_supersingular`, `cm28Epoch_end`). In Hasse form (`HasseForms.lean`): supersingular exactly when
   the Hasse invariant vanishes, so the inert halves of `RH.ClosedPolynomial.hasse_8000` and `hasse_3375` hold
   (`RH.OggShtuka.hasse_f8000`, `hasse_f3375`). Built 2026-12-24 (`CMSplit.lean`, Tom: "Build the split direction"): the
   split direction for `j = 1728, 0, 8000, 287496, 54000` (`RH.OggShtuka.cm8_ordinary`: `a + α` with `α ∘ α = [−2]`, `a² ≡ −2`,
   and the Fermat tree's ordinarity criterion), so Deuring's criterion is an iff for those epochs
   (`RH.OggShtuka.deuring_criterion_8000`, `deuring_criterion_287496`, `deuring_criterion_54000`) and
   `RH.ClosedPolynomial.hasse_8000` is proved (`RH.OggShtuka.hasse_f8000_iff`). Built 2026-12-28
   (`Vendor/Whole/Dec28/SqrtNegSeven/`): the split direction for `D = −7` (`j = −3375`, `16581375`) and `hasse_3375`.
8. **The one-class data in `RH.GaussianShtuka` and `RH.HurwitzShtuka`.** Check whether `GaussianInt` (Euclidean in Mathlib) and
   `RH.DLadder.Four.exists_divide`/`bezout` discharge it, and wire them if they do. One ideal class and one lattice class are
   different statements; that difference is the check.
   Built 2026-12-23: `ShtukaOneClass.lean`. Both discharge it: ideals principal on both sides, and the lattice side by
   Gauss's reduction (all of the genus of `ℤ²`) and by `cover` (every Kneser neighbour of `D₄`); the genus of `D₄` is not built.

## Tier 3: large known mathematics, where the routes stop

The counts are Lean folders / notes that name the idea.

9. **The quaternion–modular bridge: Deuring, Eichler, Jacquet–Langlands.**
   - It recurs as `DeuringEnd`, `DeuringFrobenius`, `DeuringEvery`, the glued genus's (G), `JZeroReduction`, `PlaceCongruence`, and
     "the moduli and Frobenius equation of the quaternion class set".
   - Today it is needed by the CM epochs, by Hartnoll–Yang at level `N`, and by Gross's CM states.
   - First read `Ports/GrhCompact/Lib/Shimura` (a simple trace formula, `MarkedEqDefinite`, and `CongruenceRelation`, for unitary
     groups over CM fields) for pieces that carry over.
   - Its Deuring, Eichler–Shimura, toric-part and Weil pieces are already stated here as the Fermat tree's theorems,
     `RHIntake.FLTInputs.*`, proved upstream at our pin. `DeuringEvery` is one of them. Their proofs are not in the tree, by
     Tom's "Statements only" of 2026-11-19 (`2026-12-23_missing_joins.md` §1).
   - Started 2026-12-23 (`plans_2026-12-23/deuring_bridge/`): `DeuringEnd` from the Fermat tree's statements
     (`RH.OggShtuka.deuringEnd_of_flt`), with a maximal order in every `ℍ[ℚ, a, b]`; and Deuring's Frobenius criterion at
     every odd prime with a definite algebra ramified exactly at it, the converse at every such prime
     (`RH.OggShtuka.deuringFrobenius_of_flt`), and at `2` by the Hurwitz order's one class
     (`RH.OggShtuka.deuringFrobenius_two`). Pizer's algebra is ramified exactly at `p`
     (`RH.OggShtuka.isDefiniteRamifiedExactlyAt_pizer`), so the criterion holds at every prime
     (`RH.OggShtuka.deuringFrobenius_every_prime`). Deuring's reduction criterion at the inert primes of three CM epochs
     (`RH.OggShtuka.cmEpoch_supersingular`, item 7), and at the split primes (`RH.OggShtuka.deuring_criterion_8000`,
     item 7). The split direction for `D = −7` too (2026-12-28, item 7). Still open here:
     Eichler–Shimura and Jacquet–Langlands at level `N`.
   - 2026-12-29 (`Vendor/Whole/Dec29/RHPhysics/`, joins 396, 399, 402), Jacquet–Langlands at every prime level `p`, Brandt to forms, with no
     hypothesis: every cusp eigenvalue of the supersingular Hecke matrix `B(ℓ)` is `α + ᾱ` for a root of the Weil polynomial of `X₀(p)` mod
     `ℓ` (`RH.Physics.frobenius_trace_every_level`), and `minpoly ℤ (T_ℓ | S₂(Γ₀(p)))` kills `B(ℓ)` on degree-zero vectors, so each such
     eigenvalue is a Galois conjugate of an eigenvalue of `T_ℓ` on `S₂(Γ₀(p))` (`brandt_hecke_every_level`, `brandt_galois_every_level`, on
     FLT's `freeAlgebra_lift_heckeOperatorBar_eq_zero_of_lift_cuspForm_eq_zero` and `moduleFinite_heckeAlgebra_two`). Every such eigenvalue is
     carried by an eigenform in constantterm/gln's sense (`isEigenform_of_eigenvalue`), so on `EigenformSource` its newform's completed
     `L`-function is on the line (`brandt_adelic_every_level`). This replaces one half of the thesis's axiom
     `JacquetLanglandsB2.brandt_eq_newform_hecke`. Still open: the converse (forms to Brandt), multiplicities, composite level, and the Galois
     stability of the `T_ℓ` spectrum.
     2026-12-29, later (join 405): exactly, not up to Galois conjugation (`brandt_hecke_exact_every_level`, `brandt_adelic_exact`), from
     `T_ℓ`'s integer characteristic polynomial on FLT's period lattice (`hecke_lattice_charpoly`) and the reality of the Brandt spectrum.
10. **Siegel–Weil and Eichler's commutation relation**, giving `CountCL`, then `CLSpectrum`, then the rank-16 holonomy (13/19). This
    is the `eichler_relation` folder.
11. **Spectral theory of `SL(2, ℤ)\ℍ`** (trace formula 24/43, Eisenstein series 23/16):
    - the Fourier expansion of `E(z, s)`;
    - Selberg's trace formula, now `TraceData` hypotheses;
    - Fredholm determinants for Mayer's identity `det(1 − L_s²) = Z(s)`.
12. **Finish the `WeakBSD` port.** Done 2026-12-25: all 14,697 modules built, and BSD's rank statement is a theorem in the tree
    (`RH.DensityFunctional.weakBSD_rat`, `Vendor/Whole/Dec24/DensityFunctional/WeakBSDProof.lean`).
13. **The Gauss–Kuzmin contraction of `L₁`**, the bounce chain's mass gap. Find a constant with a short proof in the literature
    before starting.
14. **The CM multipliers as fundamental units** (Mathlib's `Pell.IsFundamental`). Small, but of low value.

## Not to start

- **Ramanujan–Petersson for Maass waves** (`RH.Glue.wave_adelic`'s hypothesis, the `Sym^k` door). It is open mathematics; the
  best known is Kim–Sarnak's `7/64`.
- **A group law for the octavians.** It is research, the step Hartnoll–Yang name as their next.
- **Deligne for `Δ`** (`DeligneDelta`, 14/19, with `TowerLefschetz` and `WeilOne`). It is known mathematics resting on the Weil
  conjectures. Take it only from a port, after searching the outside trees for `ρ_Δ`.
