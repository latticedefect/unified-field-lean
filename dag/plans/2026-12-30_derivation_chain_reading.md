# The derivation chain, read whole

`docs/DERIVATION_CHAIN_CLEAN.md`, 36,514 lines, January 2026. Read to the end without a cut-off, finished 2026-12-30, after Tom: "you only skimmed and ignored a tone". This is the record of
what each part says, what stands, and what does not. "Stands" names a theorem in the tree or a check run here. Numbers marked *check* were computed in this session in plain Python and are not Lean.
Nothing here is a new theorem.

## The argument in one piece

Light moves by steps on a close-packed crystal. The diagonal `[111]` is time, and the layers along it repeat A, B, C. A step has one of three colours. Light that keeps one colour has no mass; a body is
light that turns among the three, and at rest it has used them equally. How fast the colours are carried round is the mass. The size of things goes by the golden ratio, because fivefold order does not
fit the crystal.

What the tree makes exact of this: the crystal and its colours (`RH.ColourStack`), the mass of a path (`RH.MassRule`), the three waves and the pair that obeys Dirac's equation (`RH.TurnCost`), the rate as the
mass (`RH.TurnHand`), and the golden ladder (`RH.GoldenLadder`). What it does not give is a length: no part of the document, and nothing in the tree, fixes how many golden steps lie between the Planck mass
and the electron.

## Four things the whole reading adds

**1. Three generations, and Koide's 2/3.** §8.1.2 has the reason: "resonant modes corresponding to the 3-layer depth". Three positions, so three waves and no fourth (`RH.TurnCost.wave_step`, `rest_energies`).
The twelve contacts are 6 in the layer, 3 up, 3 down (`RH.ColourStack.twelve_neighbours`). Put in: the chance of a step is its share of the contacts, and a wave's value is the square root of a mass. Then for every
phase

    (sum of masses) / (sum of roots)² = 12 / (3 · 6) = Z_A / (F₄ · Z_B) = 2/3.

Measured for e, μ, τ: 0.6666645 ± 0.0000051 (*check*, PDG masses). From e and μ alone the tau is 1776.969 MeV; measured 1776.93 ± 0.09. The document has the same 2/3 as 8 of 12 neighbours and as cos² of
`[111]` against `[110]`, without a road from either to the masses. In Lean since 2026-12-31: `RH.FamilyCoupling.koide_of_contacts`. Left over: one phase, 0.66667 for a round; exactly 2/3 misses `m_μ/m_e` by 1 part in 100,000. Quarks do not fit: 0.731 down, 0.849 up.

**2. A golden step is forced; the number of steps is not.** §7.10.3 takes the pentagon's hop "at k = 1/2". That is a five-ring whose wave changes sign after one round, a spinor's boundary condition, and its hop `T + T†` has the
values `φ, 1 − φ, −2` (*check*). So `n` hops of the top wave multiply it by exactly `φⁿ`. On the ring without the sign the values are `2, φ − 1, −φ`, and the last two are `T₂` on the golden plane at 167
(`RH.InversionPath.golden_trace_poly` states the quadratic). The document's mass step is therefore minus the Hecke step at 2. Its number of steps, 107, 96, 90, stays an input.

**3. Most of the whole exponents it counts from the electron are odd.** 3, 5, 11, 17, 19, 25, 27, −9, −11, −13, −19, −23, −33, −47, 107. The even ones are charm (16), the Higgs (26), the QCD scale (14), the first neutrino (−26), and `ν₃` where §8.5.5 writes −20. The golden ladder's lengths are the odd powers
`φ^(2m+1)` (`RH.GoldenLadder.ladder_length`), so the odd ones lie on the ladder: μ on rung 5, τ on rung 8, `v` on rung 13, the Planck mass on rung 53. The measured masses lean the same way. For u, d, s, c, b, t, μ, τ, W, Z, H the mean distance to
the nearest odd exponent is 0.302, where chance gives 0.5: about 1 in 100, and about 1 step size in 70 does as well (*check*). That is before counting the ways one could have looked, and W, Z, H, t are near one scale, so it is weak evidence.
Counted from the Planck mass the parity flips, and 96 and 90 are on no rung.

**4. Degree 25 answers §17.4.2.** The document says an Euler product ties the zeros to the line: "Cut it, and zeros drift". Henriksson's function of degree 25 has an Euler product at every prime, every local number on the circle, a functional
equation, and zeros off the line (`SelbergZeros.Paper.degree25_counterexample`). So the product is not what holds them. The document's phase closes when `n · 72°` is a whole number of turns, which is `5 ∣ n`: 0, 5, 10, 15, 20, 25
(`RH.InversionPath.golden_root_pow`, `golden_divides_iff`). It is the same divisibility, so 25 is the sixth closing and not the end of the phases.

## Section by section

| part | what it says | what stands | what does not |
|---|---|---|---|
| §0.1–0.2 | golden angle = 137 + ½; twin primes about 6 and 12 | 143 = 11 · 13 is the twin link (`RH.TwinLink.wave_twin_link`) | 137.5078 is not 137.5; §0.2.5 gives the five-tetrahedra gap as `7π/72` = 17.5°, it is 7.356° |
| §0.2A | the formulas | the muon's long formula gives 206.76828254, measured 206.7682827(46) (*check*) | it has four added terms with chosen coefficients; §F.5.2 says of the same method for α, "PARTIALLY POSTDICTED" |
| §1.1–1.3 | six neighbours, three channels, 5-6-7 triangles, twelve corners close | six and three are the crystal's own numbers | |
| §1.4, §2.9.5, §T.9b | `k² = F(k)` only at 12, so space has three dimensions | the squares are proved: `RH.FibSquares.fib_isSquare_iff`, `square_closure`. In the family of layered crystals `A_d`, with `d(d+1)` contacts, only `d = 3` closes (*check* to 60) | why space should have to close |
| §2.1–2.2 | 12 = 1 + 4 + 7: partner, shared, own | true on the crystal (*check*) | "9/8" is named as a law in every sector and derived in none |
| §2.3 | a node is an extremal hole with one unit of spin | `J = M²`, rate `1/2M` (`RH.TurnHand.node_rate`) | §2.3.8's rate is twice too big |
| §2.4 | ℏ/2 from flipping one of a pair; `E² = p² + m²` as an angle | on the crystal: `RH.MassRule.energy_momentum` | §2.4.2 puts its period in by hand |
| §2.5 | time's arrow is the common spin | the handed turn exists and is a rate (`RH.TurnHand.every_turn`) | that all nodes turn alike is put in |
| §2.9.1–4 | bulk 12 against interface 6, everywhere ½ | the ratio of contacts | the link from that ½ to the critical line |
| §3.0–3.3 | the phase closes at 429, not at 428 | "mass is the round that does not close": `RH.TurnCost.closes_iff`, `mass_of_phase` | on its own crystal photon and mass are the wrong way round: 143 + 143 + 143 is a body at rest (`RH.MassRule.balanced_is_rest`), light is one colour repeated (`one_colour_is_light`) |
| §2.9.6–7, §3.1.6.1 | the horizon as a sheet; red, green and blue braided | the braid gives −1 after one round and +1 after two in `SL₂(ℤ)`, a spinor's sign (*check*, no Lean) | 74 to 26 colour contacts: six of the twelve share the colour, so it is even |
| §3.1.8 | shutters; mass as mismatch | a sum of `1 − cos` over the twelve steps is Wilson's term | its size is that of the lattice, not the electron's |
| §4.3.4 | `a_n = 2ℓ_P φⁿ`, `t_n = 2t_P φⁿ` | rate = 1/(2 · radius), the extremal hole's own law, at every size | it holds at every size, so it picks none |
| §3.1.9–12 | 5, 7, 13, 137 from 2 and 3 | | §3.1.9A: at `T = F(15)/2π` it has 21 zeros; there are 28, and the two counts part from there on |
| §3.4, §7.1 | colour is a face diagonal; red + green + blue = `[111]` | `RH.ColourStack.baryon_steps`, `up_states`: the three steps up are SU(3)'s three | the electron has no colour, so it cannot be a colour defect |
| §4.1–4.5 | electron 428 cells, proton 857, `6π⁵` | | §4.3.6: a photon on a lattice of 0.131 fm cannot pass 4.7 GeV, and photons of TeV energies are seen |
| §5.0 | all masses as `φⁿ`; three bands, end at 25 | the odd exponents, item 3 | the top is at 26.45, not 25.0; W 24.87, Z 25.13, H 25.79 |
| §5.1–5.2 | `n = (B² − B − k)/B` | μ and τ to 0.13% and 0.01%; with both exponents Koide gives 0.66676 | §5.2.3A: 1 + 12 + 6 is 19, not 18, and 19 puts the tau at 2,879 MeV; §5.2.2 has `φ¹¹` = 136.475, it is 199.005 |
| §5.3 | quarks | charm = 12 μ to 0.4% | each quark has its own rule |
| §5.4, §A.2 | Koide's 2/3 | item 1 | 16 mesons are predicted three ways: the pion is 140.6, 144.7 and 139.6 MeV, and the formula as written gives 146.6 |
| §6.1, §6.5 | 137 = 3 · 46 − 1 | the count is true: 46 points on each colour plane within `r² ≤ 44`, 7 on two or more (*check*) | the radius is chosen: 38 at `r² ≤ 36`, 48 at 50. All α work is speculative |
| §6.2–6.4 | Maxwell from the hexagonal layer; loops as shells | | the loop map is a list, not a derivation |
| §7.2, §7.4 | `11 − (2/3) n_f` | 11 and 2/3 are QCD's | §7.4.3 multiplies the 11 by three again and allows 49 flavours; the limit is 16 |
| §7.5 | photon flow, thermal times | | two formulas for the same flow |
| §7.6 | glueballs at 8, 11, 12 × 217 MeV; the gap at `n = 17` | | 1728 MeV is at 16.89, and `φ¹⁷ m_e` is 1825 MeV, not 1720 |
| §7.7 | no strong CP because the crystal has its mirrors | `RH.TurnHand.crystal_is_fair` | the same theorem is against §8.1.2's "nut and bolt": stacking alone gives no hand (`crystal_no_mass`) |
| §7.8 | proton radius 147/141 | | it explains a difference that later electron measurements no longer show |
| §7.10 | the four axioms and a gap | reflection positivity is proved in the tree for Wilson's weight | "the square is positive" is not a proof of it; the gap is asserted |
| §8.2–8.3 | W, Z, Higgs, top | `v` at 27.19 | several rival formulas for each mass |
| §8.4–8.5 | mixing angles; CP from the pentagon's hand | three waves are what a CP phase needs: `RH.TurnCost.loop_product` | a regular pentagon has mirrors, so no hand; its own estimate of the invariant is 0.0088 against 0.00003 |
| §8.6–8.8 | four forces from one crystal; 12 = 8 + 3 + 1 | the contacts split 6 + 3 + 3 | the 12 contacts are not the 12 bosons: six of the eight gluons are contacts, two are not |
| §9.1, §N | `G` from `φ⁻²¹⁴` | with its correction, `G` to 0.020% (*check*) | that is 9 times the error of `G`, not 2; §N uses 194 and is 15% off |
| §9.1.4 | a one-way valve of 6 against 1, 47 deep | | `(5/7)⁴⁷` is about 900 times `φ⁻⁴⁷`; the two are offered as one number |
| §9.2–9.4 | the metric from windows | the horizon's formula | the bias `GM/r` is put in, so Schwarzschild is put in |
| §10.1–10.5 | dark energy 13/19, Hubble 13/12, `η_B` and `k_B` with 47 | | the dark-energy share changes with time, so a fixed ratio holds at one moment; `k_B` in eV per kelvin depends on what a kelvin is |
| §10.6 | dark matter as turned hydrogen | | rests on Mills's claims, as the document says |
| App. D–F | its own gaps | D.5.2 names the circle in "time is rotation"; F.5 says which shells were chosen by the data | |
| App. G–M | simulations | | a run is not a proof; the code is in `~/Downloads/geometric-lepton-framework` and was not rerun here |
| App. O–S | a null at 29/8, faster than light | `29/8 ≈ 2 + φ` is two rungs side by side | faster than light contradicts its own §H, where the crystal's step is the limit |
| Ch. 16 | the vacuum's angles 118°, 298° | | layer ratio 1.125 in proof 19 and 1.014 for the same angles in proof 21 |
| Ch. 17 | the zeros on the line | `RH.riemann_hypothesis` is in the tree by another road | §17.4.2: item 4. §17.4.3's `ξ(1−s)/ξ(s)` is 1 everywhere, so it sees nothing. §17.5.7: four simple zeros need not collapse to two. §17.9B's constant is fitted to the first zero; the true one is 7/8 |
| Ch. 18 | Navier–Stokes from 7/144 | | the bound `137/144` per octave is asserted |
| App. T | `φ = 2 cos(π/5)` as one hop | item 2 | `Mass = φⁿ` for a chosen `n` |

## What could be proved next

1. The three waves and 2/3 from `twelve_neighbours`, with the two inputs named in the statement.
2. In the family of layered crystals the square closes only at three dimensions, so three colours and three waves.
3. The spinor's hop on five points: values `φ, 1 − φ, −2`, `n` hops give `φⁿ`, and it is minus `T₂` on the golden plane.
4. The slow clock: extremal holes merge with their areas adding, the clock goes as `1/(2√J)`, and one golden step slows it by `φ`.

## Quarks and the vacuum corrections, read again (evening, 12-30)

Tom: "read the derivation chain as well maybe the quarks please and the vac corrections or maybe ... the thesis for the phi stuff". Read whole this pass:
§4.4 (quark shells), §5.3 (quark masses), §6.3 (QED loops), §6.5 (boundary corrections), Level 7 (lines 17830–20615), and the old thesis
(`latticedefect/new-physics`, `thesis/chapters/ch2_spectrum.md` §2.9, "Quarks: 1D Confined Defects with Backbones and Vacuum Corrections"). Numbers to
stdout (Sage's mpmath); all α work is speculative.

- **The two documents' quark masses are one formula.** The old thesis writes `m_q/m_e = backbone + Σ c_k/240^k` with eight digits. Its up quark,
  `50/13 + [94, −101, 13, −12, 99, 105, −73, 39]`, is `φ³` to `7·10⁻²¹`; its down quark, `9 + [33, 75, 7, 106, 14, 62, −72, 41]`, is `(4/3)φ⁴` to
  `2·10⁻²⁰` (`240⁻⁸ = 9·10⁻²⁰`). These are the chain's §5.3.3 formulas written in base 240 about a chosen backbone, so the digits hold the formula and add
  nothing to it.
- **The chain's vacuum corrections to α are a fit, not a prediction.** `α⁻¹ = 138 − (φ − 2/3) − (9/8)φ/12² + (9/8)φ/12⁵ + φ²/12⁷ + (φ − 7/6)/12⁸ +
  (11/12)/12⁹ = 137.035999177002` is CODATA 2022 to `2·10⁻¹²`, about `10⁻⁴` of its error, and 4.4σ from CODATA 2018. From the same menu of 20
  coefficients and signs at the same powers of 12 (1.2·10⁸ choices), 5 sums hit CODATA 2022 within `10⁻¹¹`, 6 hit CODATA 2018, and a made-up α within
  `±10⁻⁶` of the true one is hit in 34% of tries (mean 2.2). The terms past `12⁻⁷` are below the measurement's error.
- **§6.3.2 (electron g − 2):** as written, `α/2π · [1 + (9/8)φ/12² + …]` is `0.0011761`; the measured `0.00115965218` needs the factor `0.998487`, so
  the stated correction has the wrong sign and eight times the size. **§6.3.4 (hydrogen 21 cm):** the one term `−(11/12)/12³ = −530.48 ppm` stands in for
  the known sum, `a_e` (+1159.65 ppm), the reduced mass (−1633.85 ppm) and the recoil and structure terms; the needed total is −530.39 ppm.
- **§5.3, against PDG 2024:** `u = m_e φ³` (2.165) and `s = m_μ φ^(−1/4)` (93.68) and `t = m_H φ^(2/3)` (172.56 GeV) sit inside their errors; `c = 12 m_μ`
  = 1267.9 against 1273.0 ± 4.6 and `b` = 4169.4 against 4183 ± 7 miss by about 1σ and 2σ; the document gives three different down-quark formulas (4.716,
  4.670, 4.629 MeV) and lists the top at `n = 18.67`, where `ln(m_t/m_e)/ln φ = 26.45`.
- **Level 7, beyond the table above:** the neutral pion's formula as written, `Λ (2/3)(1/φ)(1 − 2/144)`, gives 87.5 MeV, not 134.96. `α · 28/√3 = 0.11797`
  meets `α_s(M_Z) = 0.1180` only by taking `α` at zero momentum against `α_s` at `M_Z`; at `M_Z` the ratio is 15.1 (the document's own §6.4.1), and
  §7.2.1's extra factor `φ − 7/6` gives 0.053. The running's `K = 9/5` stands where the standard one-loop formula `4π/(β₀ ln(Q²/Λ²))` has 2 (the document
  writes `2π`); with the standard 2 and `Λ = 205 MeV` it gives 0.134, and one loop needs `Λ ≈ 88 MeV`. `a = 2ℓ_P φ⁸⁹ = 0.12866 fm` gives `ħc/a = 1533.7 MeV`
  (the document uses 1529 and 1518) and the gap 1733 MeV, against a lattice glueball of 1730 ± 50 ± 80. `φ⁻²¹⁴ = 1.891·10⁻⁴⁵` against
  `(m_e/M_P)² = 1.752·10⁻⁴⁵`, 8% apart. The planes (110) and (101) meet along `[1, −1, −1]`, not `[1, −1, 1]` (§7.1.1 swaps two lines).
- **What stands, in Lean:** the colour directions (60° apart, sum `2·[111]`, `cos² = 2/3`, 120° seen along time) are
  `intake/raw/thesis_lean_framework/Framework/Substrate/SpinAxisTimeGeometry.lean` (`color_sum_eq_two_time`, `color_time_cos_sq_two_thirds`,
  `color_pairwise_cos_half`, `projected_color_cos_neg_half`); six of twelve contacts share the layer's colour, `RH.ColourStack.twelve_neighbours`;
  `429 = 3 · 143`, `photon_closure_vendored`; the five-ring hop `2cos(π/5) = φ` of §7.10.3, `RH.OpenEnd.Pentagon` (`plain_spectrum`, `twisted_spectrum`) and
  `RH.OpenEnd.Shells.phase_rounds`; mass as turning between coloured steps, `RH.MassRule`, `RH.TurnCost`, `RH.TurnHand`.

## The old thesis's φ chapters (12-30 evening)

Tom: "The thesis's φ chapters: read ch. 3's C₄/C₃ = −φ and loop-shell mapping, ch. 5's ℚ(φ) prime splitting". Read whole: `thesis/chapters/ch3_forces.md`
§3.2 and §3.2b (lines 328–716), `ch5_predictions.md` §5.1 (7–96) and §5.4 (189–277). Numbers to stdout (mpmath, Sage).

- **The φ number theory of §5.4 is true, and most of it is already in Lean.** Frobenius on a root of `x² = x + 1` is the identity at the primes `±1 (mod 5)`
  and the fold `x ↦ 1 − x` at `±2` (`frob_golden_vendored`, `Vendor/Dec12/Chirality.lean`; `five_isSquare_iff_vendored`;
  `frobenius_golden`, `Vendor/Whole/Dec27/SeedShell/WickFold.lean`). The golden field's ideal counts by splitting type (`RH.GoldenResidue.c_split`,
  `c_inert`, `c_ram`), `ζ_ℚ(√5) = ζ · L(χ₅)` (`dedekindZeta_eq`), and the residue `2 log φ/√5` with `L(1, χ₅) = 2 log φ/√5` (`residue`,
  `LFunction_chi5_one`, `Vendor/Whole/Nov08/GoldenResidue.lean`); the icosian counts from it (`Vendor/Whole/Dec30/GoldenLadder/DedekindWire.lean`). What "split primes see the golden ratio" means as a theorem is `p ∣ F(p − 1)` at `±1 (mod 5)` and `p ∣ F(p + 1)` at `±2`, `fib_frob` (`Vendor/Whole/Dec25/PositiveGeometry/LensFrobenius.lean`). The
  thesis's open question, GRH for `L(s, χ₅)`, is `RH.generalized_riemann_hypothesis` in the tree. The orbit-a pair `{1/φ, −φ}` is a 2-cycle of
  `x ↦ x² − 2` because those are `2cos(2π/5)`, `2cos(4π/5)` and the map doubles the angle; Frobenius at 2 swaps them (`Vendor/Nov03/GoldenDigamma.lean`).
  The split/inert sums of the E₈ exponents, 59 and 60, are in the thesis's own Lean (`OggPrimesAndSplitting.lean`); `60 + 59 = 119 = 120 − 1`, `120`
  the sum of the exponents. `E_{197}` (Sage, `197a1`): `a₁₁ = 4`, `a₁₉ = −3`, `a₂₉ = 7`, `a₅₉ = 0`, modular degree 10, as the thesis says.
- **Slips in §5.4:** the doubling orbit from the vacuum's 3 is `3, 7, 47, 2207 = L₂, L₄, L₈, L₁₆` (`cheb3_values_vendored`), not the Mersenne numbers
  `2^{k+1} − 1`; those (3, 7, 15, 31) are the Eisenstein eigenvalues of `T_{2^k}`, a different recursion that agrees for two steps. §3.2's Bernoulli
  claim fails from `B₁₀` (denominator `66 = 2·3·11`; `B₁₂`: `2730`, with 13), and `ζ(−3)⁻¹ = +120`, not `−Σmᵢ/σ₁⁽ᵇ⁾ = −60`. `ζ(−7)⁻¹ = 240` is true:
  `E₄² = E₈` gives `ζ(−7) = ζ(−3)/2`, so E₈'s 240 is `2/ζ(−3)`, Euler's, through `E₄`.
- **`C₄/C₃ = −φ`:** `C₄/C₃ = −1.618844`, 0.050% from `−φ` (Laporta's `C₄`, Laporta–Remiddi's `C₃ = 1.181241456587`). One ratio among the few the thesis
  forms (`C₃/C₂ = −3.596`). The blind tests attached to `C₄` (only 2, 3, 5 in denominators; 263 in a numerator) are already decided by Laporta 2017's
  semi-analytic `C₄`: its rational term `1243127611/130636800` has denominator `2¹⁰·3⁶·5²·7`, and 263 is in no numerator (old-thesis read, 12-25).
  The thesis's compact `C₃` drops `−π² ln² 2/24` from the `100/3` bracket and evaluates to 7.767; its table of numerators is Laporta–Remiddi's and correct.
  `C₅ = −3C₄ = 5.7367` is set against Aoyama 2012's 9.16; their 2019 value is 6.737(159).
- **The loop–shell mapping is a change of base.** "Loop `n` probes shell `k ≈ 2.44 n`": `log₁₂(π/α) = 2.44072`, so writing `(α/π)ⁿ = 12^{−k}` gives
  `k = 2.44 n` by definition, and `{2.4, 4.9, 7.3, 9.8}` against `{2, 5, 7, 9}` is rounding. `12672 = 2⁷·3²·11` is one of its factorings.

## The same topics in thesis_final, and how they map to the Lean (12-30 evening)

Tom: "look at the thesis final for this and see how it maps to the lean". Read whole: `thesis_final/09_strong_yangmills_qed_precision/chapter.md`
§9.5 (lines 1098–3898) and §9.1.2c–d (138–250); `07_mass_spectrum` lines 112–150 and 866–915; `14_number_theory` lines 845–880 and 1080–1105.

- **thesis_final already demotes most of the old thesis's QED φ claims, in its own text.** §9.5.1: the level-197 root's Taylor series gives
  `C₂ = C₁/288 > 0`, not −0.3285, so the root does not generate the loop coefficients. §9.5.2: the loop-to-lepton table is withdrawn
  (Tom, 2026-10-05). §9.5.1: the `C₂` motive is `√−3` CM at level 27, not the golden `√5` sector. §9.5.6d: through four loops QED's periods
  use only the orders `{2, 3, 4, 6}`; `π/5` and `√5` never occur; φ enters `C₄` only through the near-cancellation `C₄ + φC₃ = −0.000957`
  between the open-line (−0.7126) and closed-loop (+0.7116) classes; 167, 197, 263, 349 occur in `C₄`'s 95 numerators at chance rates and no
  level-167 or level-197 object enters its 22 elliptic constants. §9.5.8: the `{2, 3, 5}` denominator rule fails at four loops
  (`1243127611/130636800`, 21, 63). §9.5.9: the von Staudt–Clausen claim is withdrawn (`B₁₀`, `B₁₂`). §9.5.7: the Aoyama-2012 comparison is
  withdrawn (their 2025 Set V is 6.800(128)). §9.5.6 is real QED work, independent of the framework: `C₂`, `C₃` from the 72 graphs with derived
  masters, `C₃` to 156 held-out digits; `C₄`'s reference blocks to 35 digits; the triple vacuum-polarization chain to all 36 printed digits.
- **Still in thesis_final, and empty:** the loop–shell mapping (§9.5.9, "[identification]"): `2.44 = log₁₂(π/α)`, a change of base.
- **Its Lean for §9.5 is Sage plus `sorry`.** `thesis_final/lean/LeanSage/Tactic.lean`: for a statement the tactic `sage` asks Sage, and on
  "True" closes the goal with `sorry`. `QEDLoopCoefficients.lean` closes 29 of 31 theorems that way, `QEDPrecisionApplications.lean` 11 of 11,
  `C5Mechanism.lean` 3 of 7; all are integer identities (`17101 = 7²·349`), none states a QED coefficient.
- **What the tree proves (kernel) for these sections:** `RH.ThesisCh9` (`Vendor/Whole/Dec30/ThesisCh9/Checks.lean`): the empty FCC shells by
  the easy half of Legendre (`not_sum_three_sq`, `fcc_empty`), the fifteen shell counts and the 248 (`fcc_shells`, `fcc_cumulative`), the
  composite Hecke degrees as divisor sums (`sigma_degrees`), the "cross-loop prime pattern" forced by the degree for every `n`
  (`primeFactors_window`, `primes_seven`), and the `2/13` as one of 17 small fractions in Volkov's window (`fractions_within`). The orders
  `{1, 2, 3, 4, 6}` are `RH.ThesisCh9.crystallographic_restriction` (`Tiling.lean`). `ζ(−1), ζ(−3), ζ(−5), ζ(−7)` are Mathlib's
  `riemannZeta_neg_nat_eq_bernoulli`.
- **The golden field (ch. 14 (H), ch. 9 §9.1.2c–d, ch. 7).** thesis_final states `ζ_ℚ(√5) = ζ · L(χ₅)` and that Deligne's local bound does
  not prove the global RH of either factor. In the tree: `RH.GoldenResidue.dedekindZeta_eq`, `residue`, `LFunction_chi5_one`; GRH for
  `L(s, χ₅)` is `RH.generalized_riemann_hypothesis`, and the critical line for `ζ_ℚ(√5)` is `RH.OpenAIERH.dedekindZeta_criticalLine`. ch. 14
  withdraws "split primes annihilate the cuspidal trace". ch. 7 corrects the doubling tower to `L₂, L₄, L₈, L₁₆` (`cheb3_values_vendored`)
  and the Heegner split to `(D/167)`.
- **One conflation left in thesis_final (§9.1.2d):** "5 ramifies, so the golden pair collapses; 7 is inert, so it survives, shifted". The
  golden newform at 167 (Sage: field `x² + x − 1`) has `a₂ = a₀`, `a₃ = −a₀ − 1`, `a₅ = −1`, `a₇ = a₀ − 2` (minimal polynomials
  `x² + x − 1`, `x² + x − 1`, `x + 1`, `x² + 5x + 5`), as the chapter says; but `a_p` is rational below 1100 at
  `5, 11, 47, 109, 167, 271, 283, 293, 487, 733, 911, 1021`: 5 split primes of 88 and 6 inert of 94. Whether `a_p` lies in ℚ is a fact about
  the coefficient field, the conjugation `φ ↦ 1 − φ` between two forms; whether `p` splits in ℚ(√5) is Frobenius in the field's own Galois
  group. They are independent. In Lean: on the golden plane every operator commuting with `B₂(167)` is `m + nφ` (`RH.OneRule.golden_commutant`,
  `golden_traces`), with `a₂`, `a₃` checked (`two_and_three`); `a₅ = −1` and `a₇ = a₂ − 2` (so `−φ − 2` on the wave where `a₂ = −φ`) are not yet, though `B5_167`, `B7_167` and
  the Hecke products are in the thesis framework (`HeckeMultiplicativity167.lean`, by `native_decide`).

## Speculation: where φ is exact — the golden abelian surface at 167 (12-30 evening)

Tom: "I need you to speculate this is close but almost.. we have frontier math in this repo.. you want to try to connect and massage it in?"
Numbers to stdout (Sage 10.9: `Newforms(167)`, Dokchitser L-values, functional equations checked to 1e-15). Hypotheses are named; the
physics readings are speculative.

**The picture.** Every φ in this work is the real multiplication of one object: the golden abelian surface `A` at level 167, the
two-dimensional piece of `J₀(167)` cut out by the golden plane, on which the Hecke algebra is `ℤ[φ]` (`RH.OneRule.golden_traces`;
`T₂² + T₂ − 1 = 0` there, so `T₂` is a unit, `T₂(T₂ + 1) = 1`). The thesis's near-golden numbers are attempts to read invariants of `A`.
The frontier theorems decide which readings are exact.

1. **Its Frobenius (Weil/Deligne, joint Sato–Tate).** Atkin–Lehner sign `+1` at 167. For 3,243 primes below 30,000, with `x, y` the two
   normalized traces `a_p/√p` in the two embeddings: `E[x²] = 0.977`, `E[x⁴] = 1.935` (semicircle 1, 2), `E[xy] = −0.017`, `E[x²y²] = 0.991`
   (independent: 0, 1). So the two Satake angles are independent semicircles, as joint Sato–Tate says for two non-twist newforms. The
   thesis's "collapse" (`a_p ∈ ℚ`) is the diagonal `θ_p = θ_p^σ`, density zero: 42 primes below 30,000, `≈ 2.5 √x/log x` at
   `x = 10³, 3·10³, 10⁴, 3·10⁴` (2.18, 2.49, 2.86, 2.50), the Lang–Trotter shape. **Massaged §9.1.2d:** collapse is the Lang–Trotter
   diagonal of joint Sato–Tate, not ramification or inertia in ℚ(√5).
2. **Its rank (Gross–Zagier, Kolyvagin–Logachev, BSD).** `L(f, 1) = 0` and `L′(f, 1) = 0.81964, 1.11670` in the two embeddings: analytic rank
   one over `ℤ[φ]`, so `A(ℚ)` has rank 2 and finite Sha (GL₂-type theorems; the tree has the rank statement for elliptic curves over ℚ,
   `weakBSD`, and Waldspurger's template in `RH.CongruentNumber`). The class-number-one discriminants with 167 split are exactly
   `−43, −67, −163`: their Heegner points live on `A(ℚ)`.
3. **The golden units are exact (Kohnen–Zagier, Gross–Kohnen–Zagier).** `√D · L(f ⊗ χ_{−D}, 1)`, proportional to `c(D)²`, is
   `28.90446, 1.61079, 44.16208` (embedding `a₂ = −φ`) and `1.59882, 28.68962, 16.74304` (embedding `a₂ = φ − 1`) at `D = 43, 67, 163`.
   The ratios are `φ⁻⁶ = 0.0557281` and `4/φ² = 1.5278640`, and `φ⁶ = 17.9442719` and `4φ² = 10.4721360`, to every printed digit: exactly
   `c(43) : c(67) : c(163) = −1/φ : φ² : 2` (up to signs), thesis_final ch. 7's values. By Gross–Kohnen–Zagier the Heegner points of these
   discriminants lie on one `ℤ[φ]`-line of `A(ℚ) ⊗ ℝ` at positions `c(D)`.
   - **Hypothesis H-ladder (exact, signs open):** `y₋₆₇ = ±T₂⁻³ y₋₄₃` and `y₋₁₆₃ = ±2 T₂⁻¹ y₋₄₃` in `A(ℚ) ⊗ ℚ`, since `c(67)/c(43) = −φ³ = −T₂⁻³`
     and `c(163)/c(43) = −2φ = −2T₂⁻¹` on the embedding `a₂ = φ − 1`. A rung of the golden ladder is one Hecke step at 2, and the units
     `±φⁿ` of `ℤ[φ]` are the whole ladder (Dirichlet). The squares are confirmed; the signs need the points themselves.
   - **Hypothesis H-index:** the Heegner points of `−43` and `−67` generate `A(ℚ)` over `ℤ[φ]` up to torsion (their `c` are units); that of
     `−163` has index `N(2) = 4`. In BSD over `K = ℚ(√−D)` the 4 should be a Sha, Tamagawa or Manin factor of the twist. **Massaged
     "three rungs of the lepton ladder":** two of the three are rungs, the third is twice a rung.
4. **Why QED cannot be massaged.** Through four loops QED's periods are level-6 motives with orders `{2, 3, 4, 6}`
   (`RH.ThesisCh9.crystallographic_restriction` is the matching lattice theorem); `√5` is not among them, so under the period conjecture
   `C₄ + φC₃ ≠ 0`, and the 0.05% is a cancellation between classes. **Speculation H-icosian:** φ would enter loop periods exactly only on a
   five-fold vacuum, the icosians (H₄), whose counts are `120 ζ_ℚ(√5)(s − 1)·Σσ*₂(n)n^{−s}` (`lseries_icosians_zeta`), with residue
   `2 log φ/√5` (`RH.GoldenResidue.residue`): the FCC vacuum gives crystallographic periods, the icosian vacuum golden ones.

**What it teaches.** φ is exact where it is the real multiplication of `A`: in its Hecke algebra, in its Mordell–Weil lattice (Heegner points
at units), and in the central values of its twists. It is a near-miss wherever the thesis puts it into a crystallographic object (QED on
FCC, the splitting of primes). The next exact targets: the signs in H-ladder (Heegner points on `A`, or the weight-3/2 form itself),
and the factor 4 at `−163`.

### The 4 at −163, chased (12-30 evening)

Tom: "Chase the 4 at −163: find whether Sha, Tamagawa or Manin factors give the index 4". Sage throughout; BSD-conditional where marked.

- **What cancels.** The Heegner index ratio 4 is the square root of `BSD(A⁻¹⁶³)/BSD(A⁻⁴³) = 16` (the products `∏σ √D L(f^σ ⊗ χ₋D, 1)`
  are 46.2130, 46.2130, 739.408). The D-independent factors cancel in it: the Manin constant; `c₁₆₇ = 1` (Sage), the same for every twist since
  `χ₋D(167) = +1`; rational torsion trivial (`A(ℚ)_tors = 1`, and `A^D[2] = A[2]`); the real components; the 2-adic factors (all three
  `D ≡ 3 mod 8`). The uniform scaling of `√D·L` against BSD was checked on the rank-one curve 83a (same three split discriminants): ratios
  `1 : 1 : 2.25` against `L/Ω = 8, 8, 18 = Sha·c = 4·2, 4·2, 9·2`, with `c_D = #E(𝔽_D)[2] = 2` each time.
- **Tamagawa: half of the 4.** At the twisting prime the twist has component group `A[2]` with Frobenius, so `c_D(A^{−D}) = #A(𝔽_D)[2]`.
  `a₄₃ = −8a₀ − 7`, `a₆₇ = 2a₀ − 1` are odd, `#A(𝔽₄₃) = 2129`, `#A(𝔽₆₇) = 4895 = 5·11·89`: `c = 1`. `a₁₆₃ = 1 ± √5 = 2φ`-type is even,
  `#A(𝔽₁₆₃) = 163² − 5 = 26564 = 2²·29·229`: Frobenius is unipotent on `A[2] ≅ 𝔽₄²` but not 1, so `c₁₆₃ = 4`. This gives a factor 2 of the index.
  **Why, golden:** `A[2]` is a plane over `𝔽₄ = ℤ[φ]/2` and the 2-torsion field is icosahedral: the mod-2 traces of 3,243 Frobenii fall in
  the classes `0, 1, w, w + 1` at `0.263, 0.345, 0.194, 0.199`, against `A₅ = SL₂(𝔽₄)`'s `4/15, 1/3, 1/5, 1/5`. Frobenius at 43 and 67 is a
  120° turn of the icosahedron (trace 1, no fixed 2-torsion); at 163 it is a half-turn (trace 0, an involution fixing one `𝔽₄`-line).
- **Manin: none of it.** It is the same for every `D`. The golden surface is principally polarized: modular degree 4, `A ∩ B = (ℤ/2)⁴ = A[2]`,
  so the modular polarization is twice a principal one, and `A[2]` is shared with the 12-dimensional factor (a congruence mod 2).
- **Sha: the other half (BSD-conditional).** `|Sha(A⁻¹⁶³)| = 4·|Sha(A⁻⁴³)| = 4·|Sha(A⁻⁶⁷)|`. On a principally polarized surface with `ℤ[φ]`
  acting self-adjointly, an alternating Cassels–Tate pairing makes the 2-part of Sha symplectic over `ℤ[φ] ⊗ ℤ₂`, of order `16ᵏ`; a ratio
  4 needs a **non-alternating** pairing on one of the two (possible on an `𝔽₄`-line, `⟨x, y⟩ = Tr(xy)`), the Poonen–Stoll case, where the
  principal polarization does not come from a rational divisor. **Hypothesis H-PS:** exactly one of `A⁻⁴³` (with `A⁻⁶⁷`) and `A⁻¹⁶³` has a
  non-alternating Cassels–Tate pairing. Test: a 2-descent on both twists, or Poonen–Stoll's class directly.
- **So the 4 = 2 × 2:** a Tamagawa 2 from an icosahedral half-turn at 163, and a Sha 2 that forces a Poonen–Stoll pairing. The thesis's
  third "rung", `c(163) = 2`, is a rung times the norm-4 defect these two make.

### The golden surface as a genus-2 Jacobian, and the absolute Sha of its twists (12-30 evening)

Tom: "Find the golden surface as a genus-2 Jacobian in LMFDB and check its BSD data".

- **Already in the tree (2026-11-17):** the golden plane is the Jacobian of `C: y² + (x³ + x + 1)y = x⁵ − x² − x − 1`, LMFDB `27889.a.27889.1`
  (conductor `167²`, the newform `167.2.a.a`): point counts and Euler factors at 2, 3 (`.lake/ym_gap/YMGap/GoldenCurve.lean`), at 5, 7, 11, 13,
  and the reduction at 167, two non-split nodes matching the flip's two exchanged pairs (`GoldenJacobian.lean`). The BSD data and the twists
  were not there.
- **LMFDB's BSD data for `J(C)`** (read 12-30): root number `+1`, Mordell–Weil rank 2 (proved), 2-Selmer rank 2, torsion trivial, Tamagawa
  product 1, **Sha = 1 (proved)**, real period `7.33267199028674`, regulator `0.124824235`, leading coefficient `0.9152951717 = Ω·Reg`;
  endomorphisms RM, Sato–Tate group `SU(2) × SU(2)`; 2-torsion field the quintic `5.1.1784896.1` (`1784896 = 2⁶·167²`) with Galois
  group `5T4 = A₅`, mod-2 image `2.12.2`. This confirms every number used above: principal polarization, trivial torsion, `c₁₆₇ = 1`,
  the product Sato–Tate group, and the icosahedral 2-torsion.
- **The twists' periods, computed:** Sage's period matrix of `Y² = P(x)`, `P = 4f + h² = x⁶ + 4x⁵ + 2x⁴ + 2x³ − 3x² − 2x − 3`, gives the
  real period `7.33267199028673986`, LMFDB's to every digit. The same for `Y² = −D·P(x)` (a model with good reduction at 2 since
  `−D ≡ 1 mod 4`, minimal at `D`) gives `0.268680, 0.172436, 0.0708788` and **`L(A⁻ᴰ, 1)/Ω = 4.0000, 4.0000, 64.000`** at `D = 43, 67, 163`.
  Torsion of all three twists is trivial (point counts below 200). So, BSD-conditional: **`|Sha(A⁻⁴³)| = |Sha(A⁻⁶⁷)| = 4`,
  `|Sha(A⁻¹⁶³)| = 64/4 = 16`.**
- **The pairing type.** A Sha of order 4 with `ℤ[φ]` acting is the line `𝔽₄`, which carries no alternating `ℤ[φ]`-compatible pairing,
  so on `A⁻⁴³` and `A⁻⁶⁷` the Cassels–Tate pairing is **non-alternating** (Poonen–Stoll class `c ≠ 0` with `⟨c, c⟩ = 0`, so `#Sha`
  still a square). The curves agree: `P mod 43` and `P mod 67` are products of two cubics, so `C⁽⁻ᴰ⁾(ℚ_D) = ∅` and `C⁽⁻ᴰ⁾(ℚ) = ∅`, while
  cubic points give degree-1 divisors locally at `D`; points exist at ∞, 2 and 167. No rational points on any twist to height 3000 (PARI).
  `C⁽⁻¹⁶³⁾` has points over `ℚ₁₆₃` (`P mod 163` has two linear factors). **H-PS, sharpened:** the non-alternating pairing sits on the
  two "unit" twists `−43, −67`, with `Sha ≅ 𝔽₄` and `c` the class of `Pic¹`; the `−163` twist has `|Sha| = 16`.
- **The 4 at −163 restated with absolute numbers:** `BSD(A⁻ᴰ) = |Sha|·c_D = 4·1, 4·1, 16·4`. The ratio 16 is Sha's 4 (16 against 4) times the
  Tamagawa 4 (the icosahedral half-turn at 163). The unit `c(43)` is not "trivial Sha": it is the smallest Sha these twists allow, an `𝔽₄`-line.
- **In Lean (join 572, `RH.GoldenTwists`):** the twists by −43 and −67 have no rational points (`no_rat_point_43`, `no_rat_point_67`), and an `𝔽₄`-line carries no alternating `φ`-self-adjoint pairing while the trace form is a non-alternating one (`alternating_degenerate`, `trace_form`).

### Treating the twist Sha as true: the icosahedron runs the golden twists (12-30 evening)

Tom: "so treat it like its true what does that open up". BSD taken as true for the twists; Sage numbers; the mechanism named is Kramer's and
Mazur–Rubin's (2-Selmer groups of quadratic twists change only through local conditions).

- **The Galois group is the icosahedron.** The sextic `P` has Galois group `A₅` (Sage), so `ℚ(J[2])/ℚ` is icosahedral, and `A₅ ≅ PSL₂(𝔽₅)` acts
  on the six roots as on the projective line over `𝔽₅`: `P mod q` factors as `(3, 3)` for a 120° turn, `(1, 5)` for a 72° turn,
  `(1, 1, 2, 2)` for a half-turn, six roots for the identity.
- **The control law, tested on every eligible prime below 300** (`q ≡ 3 mod 8`, `(−q/167) = 1`: 43, 59, 67, 83, 131, 139, 163, 227):
  - 120° or 72° turn (`J(𝔽_q)[2] = 0`): **`L(A⁻ᵠ, 1)/Ω = 4.0` exactly at all six** (43, 67, 83, 131, 227; 139): rank 0, `c_q = 1`, `|Ш| = 4`, an
    `𝔽₄`-line with non-alternating pairing; and the Kohnen coefficient is a golden unit: `c(q)/c(43) = φⁿ` with `n = 0, 3, 0, 0, 2, 0` to every
    printed digit. The 2-Selmer group does not change at such `q`, so the two generators of `J(ℚ)` modulo 2 reappear as the Sha of the twist.
  - half-turn (`J(𝔽_q)[2] = 𝔽₄`): `c_q = 4`, and the ladder breaks: at 59 `L(A⁻⁵⁹, 1) = 0` (the twist's rank jumps), at 163 `|Ш| = 16`
    and `c(163) = 2`.
  - identity: `c_q = 16` predicted; none below 300.
  By Chebotarev, rung twists are `11/15` of the eligible primes.
- **Hasse principle failures.** At a 72° turn `P` has one simple root mod `q`, so `y² = −q·P(x)` has points over `ℚ_q`; for `q = 139` it has
  points over ℝ, `ℚ₂` (`x = 0`), `ℚ₁₃₉`, `ℚ₁₆₇` and modulo every good prime below 60 (Weil beyond), and none rational to height 20,000. With
  `|Ш| = 4` and `alternating_degenerate` (join 572) its Cassels–Tate pairing is non-alternating, so the Poonen–Stoll class, the class of
  `Pic¹`, is not zero, and the curve has no rational point at all. **Hypothesis H-Hasse:** every 72° twist (density `2/5` of eligible `q`)
  violates the Hasse principle, its obstruction being the golden ring's `𝔽₄` in Sha. The 120° twists have no `ℚ_q`-point (join 572's pattern).
- **Where φ sits in the Galois group.** `SL₂(𝔽₄) ≅ A₅ ≅ PSL₂(𝔽₅)` is the golden field's two special primes meeting: `ℤ[φ]/2 = 𝔽₄` (2 inert) and
  `ℤ[φ]/√5 = 𝔽₅` (5 ramified). The 72° Frobenii have trace `w`, a root of the golden polynomial modulo 2: the tree's
  `golden_trace_of_order_five_vendored` (`Vendor/Nov01/GoldenFive.lean`, an order-5 element of `SL₂` has golden trace). Those are the Hasse twists.
- **What it teaches.** The arithmetic of the golden twists is read off a rotation of the icosahedron: 120° and 72° turns put the twist on the
  golden ladder with an `𝔽₄` of Sha, half-turns break the ladder. *Speculative reading:* the three nonzero elements of that `𝔽₄` form one orbit
  of the order-3 rotation `w`, a triplet the golden ring rotates.
- **In Lean (join 578):** the 120° twists at 83, 131, 227 have no rational points (`no_rat_point_83`, `_131`, `_227`); at 139 one simple root and a
  139-adic point (`one_root_139`, `simple_root_139`, `local_point_139`). As named statements still: BSD for GL₂-type surfaces and the Kramer/Mazur–Rubin
  local conditions, which turn the control law into a theorem.

## 2, 3, 5 and the split (2026-12-31)

§2.7.6's triangle `2² + (√5)² = 3²` is `t² − 4q` for the pair `φ²`, `φ⁻²`: `RH.RootTriangle.triangle`, join 648. Its powers give the document's `3, 7, 11, 18, 47` (sums) and `5, 13, 55, 89, 144` (gaps over `√5`).
"Everything reduces to 2, 3, 5" is no evidence by itself: as products only `12, 144, 54, 72` and the like do, and with one addition or subtraction every whole number up to 430 does.
`a₂ + a₃ = a₅` on the golden plane at 167 is true (`two_and_three`, `golden_five`) but holds for 106 of 925 elliptic curves of conductor below 5000 prime to 30, so it is no law.
The chain's `Z_B + 1 = 7`, `Z_A + 1 = 13` and its twin pairs `(5, 7)`, `(11, 13)` are the silent levels and the first wave: `RH.RootTriangle.silent_above_five`, `twins_round_twelve`, join 668. Its `12` there is the `12` of `ζ(−1) = −1/12` (`mass_is_zeta`).
§4.1.6's Casimir `240 = 2⁴ × 3 × 5` is `2/ζ(−3)`, the 240 roots of E₈ and the coefficient of `E₄`, and the largest number dividing `p⁴ − 1` for `p ∉ {2, 3, 5}`: `RH.RootTriangle.casimir_is_zeta`, `casimir_is_e8`, `casimir_is_two_three_five`, join 708. Its `(5/3) · 144` is a fit.
