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
`[111]` against `[110]`, without a road from either to the masses. Left over: one phase, 0.66667 for a round; exactly 2/3 misses `m_μ/m_e` by 1 part in 100,000. Quarks do not fit: 0.731 down, 0.849 up.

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
