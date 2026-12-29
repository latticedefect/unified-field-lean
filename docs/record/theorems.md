# The theorems, with their Lean names

Each prints only `propext`, `Classical.choice` and `Quot.sound`. The last column says whose proof it is.

[The record](README.md) · [The front page](../../README.md)

Drawn on the site: [Overview](https://latticedefect.github.io/unified-field-lean/overview.html).

## What is proved

| Statement | Lean name | Where the proof comes from |
|---|---|---|
| Riemann hypothesis (Mathlib's `RiemannHypothesis`) | `RH.riemann_hypothesis` | OpenAI's proof of the extended Riemann hypothesis, ported |
| Generalised Riemann hypothesis: no zeros of Dirichlet `L`-functions with real part above ½ | `RH.generalized_riemann_hypothesis` | grh-compact, a rewriting of Levent Alpöge's proof, ported |
| Extended Riemann hypothesis for number fields | `RH.AlpogePortErh.erh` | Alpöge's proof, ported and matched to this project's statements |
| Primes as even as the square root allows, in every number field: `\|ψ_K(x) − x\| ≤ C √x log² x` | `RH.NFExplicit.psiBoundK_all` | this project, on Alpöge's ERH |
| In every arithmetic progression mod `Q`: `\|ψ(x; Q, a) − x/φ(Q)\| ≤ C (1 + log(Q + 1))² √x log² x`, one `C` for every modulus; and the least prime in one at `K (φ(Q) log Q)²` | `RH.PrimesInAP.psiAP_bound_uniform`, `least_prime_AP_sharp` | this project, on the GRH above |
| Square-root cancellation in the point counts of every elliptic curve over ℚ | `RH.CurveExplicit.curve_trace_sum_bound` | this project, on the Riemann hypothesis for `L(E, s)` |
| Ramanujan's bound for the supersingular Hecke family at every prime level, with no hypothesis | `RH.PastExtremal.every_level_root`, from `RH.FltInputs.ramanujan_every_level` | this project, on Anthropic's Fermat's Last Theorem library |
| The Kerr metric solves Einstein's vacuum equations | `RH.GravityLaw.KerrVacuum.kerr_isVacuum` | this project |
| Hawking's radiation from the Kerr metric: the Planck law at `T = κ₊/2π`, neither of its two relations assumed | `RH.GravityLaw.Bogoliubov.hawking_metric` | this project |
| The Laplacian on the modular billiard table has a complete basis of Hecke waves with `Re s = ½` | `RH.GravityLaw.WaveBasis.exists_waveBasis` | this project |
| The 4D lattice gauge theory used here is OpenAI's Wilson lattice theory | `RH.OpenaiLawBridge` | this project, on OpenAI's Yang–Mills submission |
| The completed symmetric-square `L`-function of every odd Hecke wave of the modular table is entire | `RH.GravityLaw.SymSqEntireProof.Shimura.symSqEntire` | this project, on OpenAI's ERH port and Alpöge's Dedekind functional equation |
| Gibbs's inequality for the quantised lattice at every number of points, with the partition function the gap is read from | `flipEntropy_le`, `thermZ_eq` | this project |
| The other side of each of the 86 equivalents of the Riemann hypothesis counted in the tree on 25 December: Ramanujan's bound for the zeros, Weil's form a Hodge form, the zeros of the lattices' spectra on their lines at ranks 2, 4, 8, 24 and 32 | `RH.RootFill`, `RH.TieOutFill` | this project, on the two proofs |
| Birch and Swinnerton-Dyer, the rank statement: for every elliptic curve `E` over ℚ, the order of `L(E, s)` at `s = 1` is the rank of `E(ℚ)` | `RH.DensityFunctional.weakBSD_rat` | OpenAI's proof (`WeierstrassCurve.Affine.Rat.weakBSD`), ported: its whole import cone, 14,697 modules, compiled here |
| `L(E, 1) ≠ 0` exactly when `E(ℚ)` is finite, for every elliptic curve over ℚ | `RH.DensityFunctional.curveL_one_ne_zero_iff_finite` | this project, on OpenAI's proof and Michael Stoll's Mordell–Weil theorem |
| Riemann hypothesis for elliptic curves over ℚ: every zero of `L(E, s)` with `Re s > 0` is on `Re s = 1` | `RH.DensityFunctional.curveL_zero_re_eq_one` | OpenAI's `EllipticRank.arithmetic`, ported |
| The zeta function of every elliptic curve over ℚ, from its point counts over every `𝔽_{pⁿ}`, is `ζ(s) ζ(s − 1) / L(E, s)`; right of `0` its zeros are on `Re s = ½` and `3/2`, its poles on `Re s = 1` (of order `rank E(ℚ) + 1` at `s = 1`) and at `s = 2` | `RH.CurveZeta.hasProd_zetaFactor`, `zeros_on_lines`, `poles_on_line`, `pole_one`, `pole_two` | this project, on the Fermat tree's Tate module, Alpöge's Riemann hypothesis, and OpenAI's Riemann hypothesis for `L(E, s)` and rank statement |
| Parity of the rank: the sign of the functional equation of `L(E, s)` is `(−1)^rank E(ℚ)` | `RH.DensityFunctional.sign_eq_neg_one_pow_rank` | this project, on OpenAI's proof and modularity |
| Every squarefree `n ≡ 5`, `6` or `7 mod 8` is a congruent number: the area of a right triangle with rational sides | `RH.CongruentNumber.isCongruent_of_mod_eight` (from `isCongruent_of_mod_eight_eq_five`, `_six`, `_seven`) | this project, on the rows above, OpenAI's modularity, and Fermat's and Genocchi's descents (`1`, `2`, `3` and `10` are not congruent) |
| In each class `1, 2, 3 mod 8`, an infinite family is not congruent: every prime `p ≡ 3 mod 8`, every `2p` with `p ≡ 5 mod 8` prime, every `pq` with `p ≠ q` primes `≡ 3 mod 8` | `RH.CongruentNumber.not_isCongruent_prime`, `not_isCongruent_two_mul_prime`, `not_isCongruent_mul_primes` | this project, Genocchi's descents at every prime of the class |
| A positive integer `n` is congruent exactly when `L(y² = x³ − n²x, 1) = 0`; Tunnell's criterion for squarefree `n ≡ 5, 6, 7 mod 8` and for primes `p ≡ 3 mod 8` | `RH.CongruentNumber.isCongruent_iff_curveL_eq_zero`, `isCongruent_iff_tunnellCondition_of_mod_eight`, `isCongruent_iff_tunnellCondition_of_prime` (in the first classes both sides always hold, in the second neither ever does) | this project, on the rank statement and the two rows above |

The theorems that took the rank statement as a hypothesis are restated without it in
[WeakBSDApplied.lean](../../Vendor/Whole/Dec24/DensityFunctional/WeakBSDApplied.lean).

Further results, by subject:

| Statement | Lean name | Where the proof comes from |
|---|---|---|
| Artin's conjecture: every nontrivial irreducible Artin `L`-function is entire; and its zeros in the strip are on the line | `RH.AlpogePortTargets.artinHolomorphy`, `artinL_entire_zeros_on_line` | Alpöge's proof, ported |
| The abc conjecture | `RH.AbcRow.conjecture` | OpenAI's proof, ported |
| abc over every number field, uniform in the discriminant: `ht x ≤ (1 + ε) logarithmicRadical x + A (1 + log \|disc F\|)` at every degree | `RH.AlpogeP05Bridge.uniformImpl` | Alpöge's proof (project 05), ported: all 2,254 modules |
| abc over every imaginary quadratic field by OpenAI's method, with `(1 + log \|disc F\|)^201` | `RH.NumberFieldAbc.relativeAbc_imagQuadratic_201`, `probesOnePlace_201` | this project, on OpenAI's abc proof carried over the field's integers |
| One `C` with at most `C^{1 + rank}` integral points on every scaling-minimal `y² = x³ + Ax + B` over ℚ, and `C^{1 + r}` with `r` the order of `L(E, s)` at 1 | `RH.FourRows.integralPoints_le_of_abc`, `RH.InputJoins.MordellWeilInput.integralPoints_le_order_bsd` | this project, on Alpöge's projects 10 and 05, OpenAI's abc and OpenAI's rank statement |
| Beal's conjecture, and with it Fermat's last theorem without modularity | `OAI.NumberTheory.Beal.conjecture`, `fermatLastTheorem` | OpenAI's proof, ported |
| Szpiro's, Hall's and Lang's conjectures for elliptic curves over ℚ, from abc | `RH.FourRows.szpiro_of_abc`, `hall_of_abc`, `lang_of_abc` | this project, on OpenAI's abc and Alpöge's implications, ported |
| Ogg's theorem: the supersingular `j`-invariants are all in `𝔽_p` exactly at the primes dividing the order of the Monster | `RH.OggTheorem.ogg` | this project |
| The even unimodular lattices of rank 8, 16 and 24: one, two and twenty-four classes (Mordell, Witt, Niemeier) | `RH.WittEight.mordellRank8`, `RH.WittSixteen.wittRank16`, `RH.NiemeierClasses.niemeier` | this project |
| The walk between `E8 ⊕ E8` and `D16⁺` has one vacuum and a positive gap at every prime | `RH.D16Rung.massGap_lattices_every_prime` | this project |
| `E8` and the Leech lattice are the densest packings in dimensions 8 and 24 | `RH.PackingJoins.spherePackingConstant_eight`, `spherePackingConstant_twentyFour` | Math Inc's proofs, joined to this project's lattices |
| From Einstein's equations to the Hecke waves, 45 clauses | `RH.GravityLaw.Root.RootI` | this project |
| No zero of a Hecke wave's `L`-function on the edge of its strip | `RH.GravityLaw.Root.waveEdge` | this project |
| Mode stability of the Kerr black hole below extremality for scalar waves at every real frequency other than `0` and `mΩ₊` | `RH.GravityLaw.Greybody.hole_noMode_all` | this project |
| A mass gap in two-dimensional lattice Yang–Mills at every coupling | `RH.TwoDTransfer.uniformGap2D` | this project |
| A mass gap in four-dimensional lattice Yang–Mills with Wilson's weight, uniform in the volume: SU(2) for `β ≤ 2/5`, every SU(N) for `β ≤ 1/14` | `RH.PatchGap.uniformGap_two_fifths`, `RH.SpectralWeight.uniformGap_fourteenth` | this project |
| The blocked four-dimensional SU(2) theory, from Wilson's weight at every coupling: a gap, an area law for the flux, and an area law between two static charges | `RH.WeakCoupling.mk_uniformGapW`, `blocked_flux_area`, `blocked_charges` | this project |
| The supersingular Hecke step at every prime level has a gap, in the transfer operator's definition | `RH.PictureJoins.brandt_hasRatio_every_level_supplied` | this project, on the row for Ramanujan's bound above |
| OpenAI's price and Alpöge's price charge the same width | `RH.PictureJoins.width_eq_w844658` | this project, on both ports |
| On every shell of `E8`, the eighth-power sum less its round value is `−(3/2)τ(n)` | `RH.LisiTriality.e8_defect_eq_tau_all` | this project |
| The path of one inversion: sheet swap, horizons, the bit, the codes, the Frey curve (44 parts) | `RH.InversionPath.inversion_path` | this project |
| Three copies of `E8` glued by the fivefold turn: even, unimodular, rank 24, no roots; four copies: rank 32, and so on to rank `8·4ⁿ` | `RH.InversionPath.leech_from_fivefold_turn`, `four_e8_lattice`, `e8_tower_min` | this project |
| An even unimodular lattice of rank `p + 1` for every prime `p ≡ 7 mod 8` | `RH.PrimeLadder.qr_evenUnimodular` | this project |
| The Leech lattice has 196560 shortest vectors | `leechMin_ncard` | this project, on Math Inc's Leech lattice |
| Odd Hecke–Maaß waves exist on the modular table | `RH.BilliardBound.exists_hecke_wave` | this project |
| No odd Hecke wave's `L`-function is a product of two shifted zeta functions | `RH.BilliardBound.HeckeWave.no_eisenstein` | this project |
| A de Sitter minimum of an eleven-field potential, by interval certificates | `exists_deSitter_minimum` | this project |
| The horizon equation of the anti-de Sitter black hole is a Hecke factor, in every dimension | `RH.HorizonHecke.horizon_is_hecke_factor` | this project |
| Cardy's entropy of a prime's hole is a quarter of its horizon area | `RH.FabricEntropy.cardy_eq_area` | this project |
| The first law of the Kerr horizon, every quantity taken from the metric | `RH.GravityLaw.Horizon.first_law_of_metric` | this project |
| The second law on every reversible walk, as an identity | `YangMills.Walk.hasDerivAt_R` | this project |
| The area law for Wilson loops of a class law on SU(2) | `RH.WilsonLoops.wilson_area_law` | this project |
| Wilson loops of the 4D lattice bounded by a power of the share the Penrose process can mine, at every coupling, for a gauge group whose centre contains `−1` | `RH.PenroseProcess.wilson_le_mined'` | this project, on the Tomboulis–Yaffe inequality |
| The numerator of Siegel's mass divides the product of the gaps of any reciprocal gluing | `RH.ShtukaMassLaw.mass_dvd_cuspDet` | this project |
| `Re s = ½` exactly when the mode at `p` is inside the light cone | `RH.LightCone.re_half_iff_confined` | this project |
| The Grassmann–Plücker relations for maximal minors, over any commutative ring | `RH.GrassmannJoin.grassmannPlucker` | this project |
| Turok's bang and Hartnoll–Yang's billiard exclude each other: read off `diag(−1, t^{2pᵢ})`, Turok's free boundary quantity is `K^i_i μ_t = pᵢ t^{∑p−1}`, so the free boundary condition holds for a power law exactly when `p = 0` or `∑ pᵢ > 1`; every epoch of every BKL history solves Einstein's vacuum equations with `∑ pᵢ = 1` and violates it | `RH.FreeBoundary.kasner_free_iff`, `RH.FreeBoundary.epoch_not_free`, `RH.FreeBoundary.history_not_free` | this project, on `RH.TurokRecent.kasner_not_free` and Tzanavaris–Boyle–Turok (2026) |
| The BKL map predicts a numerical table of Hartnoll and Zhiboedov's veiled singularity: for every epoch whose ratio `q_in/q_out = ((u+1)/(u−1))²` is their row M2 (`26.81432`) to its printed digits, the epochs four, six, …, twelve bounces later have the ratios of their rows M3–M7 to between four and six digits | `RH.VeiledTable.table_one`, `RH.VeiledTable.bkl_even` | this project, on Hartnoll–Zhiboedov (2026), Table 1 |
| Boyle and Turok's 2021 and 2022 moduli of one universe are one Landen step apart: the cross-ratio of the four roots `±α, ±β` of `λa⁴ − 3κa² + r` is `4t/(1 + t)²` at `t² = (α/β)²`, the ratio of the turning points; Legendre's curve at the first has the `j` of the `sn` time torus, at the second that of its quotient by `a ↦ −a`, and the two are 2-isogenous | `RH.LandenJoin.universe_landen`, `RH.LandenJoin.landen_isogenous` | this project, on Boyle–Turok (2021, 2022) |
| Boyle and Turok's universe over complex time, glued by `a ↦ −a`, is twisted exactly when `(3κ)² < 4λr`; for positive `Λ, K` and radiation, exactly when no solution of Einstein's equations with those constants turns. The scale factor over complex time exists, is unique, and has a lattice of periods | `RH.TwistedTime.IsComplexUniverse.twisted_iff`, `RH.TwistedTime.twisted_iff_never_turns`, `RH.TwistedTime.exists_complexUniverse` | this project, on Boyle–Turok (2021) |
| The periods of that universe are exactly the rectangle lattice whose sides are twice its conformal length and twice that of the universe of opposite curvature; the length is `√3 π / M(2(λr)^{1/4}, √(2√(λr) − 3κ))` if it never turns and `√3 π / M(√(3κ + 2√(λr)), √(3κ − 2√(λr)))` from bang to crunch if it recollapses, `M` Gauss's mean | `RH.TwistedTime.IsComplexUniverse.period_iff`, `RH.TwistedTime.conformalLength_eq_mean`, `RH.TwistedTime.conformalLength_eq_mean_of_gt` | this project; the integrals are Gauss's |
| Turok and Boyle's gravitational entropy, the action around the loop of imaginary time: the same on every loop, zero for the static universe, `(8/√3) K(½) V r^{3/4} λ^{−1/4}/L²` for flat space, de Sitter's without radiation, unbounded as a closed universe becomes flat | `RH.TwistedTime.exponent_eq`, `RH.TwistedTime.entropy_static`, `RH.TwistedTime.entropy_flat`, `RH.TwistedTime.tendsto_deSitter`, `RH.TwistedTime.tendsto_flat` | statements Turok–Boyle (2022); proofs this project |
| Its first law: the derivative in the radiation's energy is the length of the loop, so in gravity's own energy the temperature is negative for a universe that never turns and positive for one that recollapses; a closed universe with more entropy than de Sitter space never turns | `RH.TwistedTime.first_law`, `RH.TwistedTime.temperature_neg`, `RH.TwistedTime.temperature_pos`, `RH.TwistedTime.never_turns_of_deSitter_lt` | this project; the signs of the temperature are Boyle–Turok's (2022) |
| The entropy of the radiation on a closed universe, from the modes of the three-sphere: `dU = T dS` exactly; `S/(V T³) → (2π²/45)(g + ⅞f)`; the energy of a scalar's radiation is `E₄` on the imaginary axis, with the law `T⁴` and the lowest energy `½ζ(−3)` the same constant term | `RH.RadiationEntropy.gas_first_law`, `RH.RadiationEntropy.stefan_boltzmann`, `RH.RadiationEntropy.scalar_exact` | classical (Stefan, Boltzmann, Planck); the modular form is known in physics (Cardy 1991); proofs this project |
| A closed universe of radiation and dark energy never turns back exactly when `S_r⁴ > (π⁴g/720) S_Λ³`; its gravitational entropy is a strictly rising function of the radiation's; for flat space `S_g = (180/(π⁴g))^{1/4} K(½) S_r S_Λ^{1/4}`, and Turok and Boyle's `D` with their rounding | `RH.RadiationEntropy.never_turns_iff_radiation`, `RH.RadiationEntropy.entropy_lt_iff`, `RH.RadiationEntropy.entropy_flat_radiation`, `RH.RadiationEntropy.turok_D` | this project; `D` and the figure are Turok–Boyle's (2022) |
| Maxwell's equations on the three-sphere have `2(n² − 1)` modes at the frequency `n`, `n² − 1` for each hand, and no others; the lowest are Hopf's fibration | `RH.RadiationEntropy.light_count`, `RH.RadiationEntropy.light_count_hand`, `RH.RadiationEntropy.light_complete`, `RH.RadiationEntropy.hopf_circle` | known in physics; proofs this project |
| Any two circles of Hopf's fibration are linked exactly once: Gauss's linking integral of the two curves in space is `1` or `−1`, the hand of the fibration, and no circle can be shrunk to a point without crossing another; Gauss's integral does not change while closed curves move without touching; for the lowest light on the three-sphere `curl V = −2 L V`, `L` the linking number of its lines | `RH.HopfLink.hopf_gauss`, `RH.HopfLink.hopf_linked`, `RH.HopfLink.deform`, `RH.HopfLink.light_hand_is_linking` | classical (Gauss 1833, Hopf 1931); proofs this project |
| Gauss's linking integral of any two closed `C¹` curves in space that do not touch is a whole number; the potential of a magnetic pole changes its circulation round a closed curve by whole multiples of `4π` when Dirac's string is moved | `RH.HopfLink.gauss_whole`, `RH.HopfLink.dirac_string` | classical (Gauss 1833, Dirac 1931); proofs this project |
| When two closed `C²` curves pass cleanly through each other in one point their linking number changes by exactly one, by the sign of `c · (a × b)`; two rings have the linking number `0` before the one goes through the other and `−1` after | `RH.HopfLink.Crossing.jump`, `RH.HopfLink.two_wires`, `RH.HopfLink.rings_linked` | classical; proofs this project |
| The same for closed Lipschitz curves, with any number of sharp corners: Gauss's integral is a whole number, it does not change in a continuous motion without contact, and it jumps by one at a clean crossing; when a corner itself goes through, each of its two arms counts for a half, with its own sign | `RH.HopfLink.LPair.gauss_whole_corners`, `RH.HopfLink.link_homotopy`, `RH.HopfLink.CornerCrossing.corner_jump`, `RH.HopfLink.CornerPass.corner_half` | classical; proofs this project |
| Gauss's linking integral of two closed Lipschitz curves is half the sum of the signed crossings in their drawing from above, for finitely many clean crossings away from the corners; it is the sum over the crossings where the first curve is on top; two closed curves in the plane cross an even number of times | `RH.HopfLink.Drawing.crossing_count`, `RH.HopfLink.Drawing.over_count`, `RH.HopfLink.Drawing.even_crossings`, `RH.HopfLink.crossing_half` | classical; proofs this project |
| Along a closed cycle of the cosmological billiard with `2m` eras the modular discriminant of the lattice turns round zero exactly `a₀ − a₁ + a₂ − … − a_{2m−1}` times, `aᵢ` the number of Kasner epochs in era `i` (Rademacher's function of the cycle's class in the modular group) | `RH.EraKnot.era_knot`, `RH.EraKnot.Axis.cycle_winds`, `RH.EraKnot.turns_Pm`, `RH.EraKnot.logD_R` | the function classical (Dedekind, Rademacher, Ghys); the join with the billiard's eras and the proofs this project |
| Ghys's theorem for the cycles of the cosmological billiard: Gauss's linking integral of the cycle, as a closed curve `(g₄, g₆)` on the three-sphere laid out in space from any point on neither curve, with the trefoil `(e^{2iu}, e^{3iu})` is `a₀ − a₁ + a₂ − … − a_{2m−1}`, the number of turns of the discriminant | `RH.GhysLink.ghys`, `RH.GhysLink.turns_eq_linking`, `RH.GhysLink.F_shear`, `RH.GhysLink.I_view` | theorem of Ghys (2007) for closed geodesics of the modular surface; the proof by Gauss's integral and the reading by eras this project |
| Dedekind's reciprocity law for `s(h, k) = Σ ((r/k))((hr/k))`; for every matrix `(a b; c d)` in `SL₂(ℤ)` without negative entries, `c > 0`, `log Δ` changes by `12 log(cτ + d) + 2πi((a + d)/c − 12 s(d, c) − 3)`; the linking number of a cycle of the cosmological billiard with the trefoil is `(a + d)/c − 12 s(d, c) − 3` of its matrix | `RH.DedekindSum.reciprocity`, `RH.DedekindSum.dedekind_log`, `RH.DedekindSum.ghys_dedekind`, `RH.DedekindSum.pos_word` | classical (Dedekind 1892, Rademacher); the join with the billiard and the proofs this project |
| Weyl's equation on the three-sphere has `2(ν² − ¼)` modes at the half-integer frequency `ν`, half of them antiparticles, and no others; so the gas of radiation is the gas of the solutions of the field equations | `RH.RadiationEntropy.fermion_count`, `RH.RadiationEntropy.weyl_complete`, `RH.RadiationEntropy.gasEntropy_modes` | known in physics; proofs this project |
| Turok's perfect-square scalar is a two-component φ⁴ field with one component integrated out; its shift symmetry allows one quartic term, so the square survives with only the coupling moved; it has one ghost per mode; its Born rule adds up and is not negative under weak ghost symmetry (at a point, and in finite dimension) | `RH.GhostField.phi4_is_square`, `RH.GhostField.ward_protects_square`, `RH.GhostField.krein_index`, `RH.GhostField.born_total`, `RH.GhostField.born_weak` | the statements are Bateman–Turok's and Anderson–Bateman–Herzog–Turok's (2026) |
| Deuring's criterion for discriminant `−7`, both directions: over an algebraically closed field of characteristic `p ≠ 2, 7` a curve with `j = −3375` or `16581375` has no point of order `p` exactly when `−7` is not a square mod `p`; the square root of `−7` is `2ω − 1`, `ω` the 2-isogeny of `y² = x³ − 35x − 98` to itself, with `ω² − ω + 2 = 0` | `RH.OggShtuka.exists_cm7_omega`, `RH.OggShtuka.exists_cm7_sqrt_neg_seven`, `RH.OggShtuka.deuring_criterion_neg3375`, `RH.OggShtuka.deuring_criterion_16581375`, `RH.ClosedPolynomial.hasse_3375` | the criterion is Deuring's; the proof is this project's, on the Fermat tree's 2-isogenies, degree form and ordinarity criterion |

## Conjectures that are theorems here

- Every squarefree `n ≡ 5`, `6` or `7 mod 8` is a congruent number: the area of a right triangle with rational sides
  (`RH.CongruentNumber.isCongruent_of_mod_eight`). It follows from the rank statement, modularity and the parity of the rank.
- A positive integer `n` is a congruent number exactly when `L(y² = x³ − n²x, 1) = 0`
  (`RH.CongruentNumber.isCongruent_iff_curveL_eq_zero`).
- Szpiro's conjecture, Hall's conjecture and Lang's lower bound for the height, for elliptic curves over ℚ
  (`RH.FourRows.szpiro_of_abc`, `hall_of_abc`, `lang_of_abc`), from abc and Alpöge's implications.
- abc over every number field, uniform in the discriminant (`RH.AlpogeP05Bridge.uniformImpl`), Alpöge's proof; and with it
  one bound `C^{1 + rank}` on the integral points of every scaling-minimal `y² = x³ + Ax + B` over ℚ
  (`RH.FourRows.integralPoints_le_of_abc`).
- `L(E, 1) ≠ 0` exactly when `E(ℚ)` is finite; the sign of the functional equation is `(−1)^rank`; and the rank is a residue
  of the curve's densities at the primes (`RH.DensityFunctional.curveL_one_ne_zero_iff_finite`,
  `sign_eq_neg_one_pow_rank`, `rank_density_curve_unconditional`; with the densities named as the curve's own,
  `RH.DensityFabric.rank_density_curve_frobenius`).
- For every elliptic curve `E` over ℚ, the zeta function built from its point counts is `ζ(s) ζ(s − 1) / L(E, s)`, and
  right of `0` its zeros are on `Re s = ½` and `Re s = 3/2` and its poles on `Re s = 1`, of order `rank E(ℚ) + 1` at
  `s = 1`, except for one simple pole at `s = 2` (`RH.CurveZeta.zeros_on_lines`, `poles_on_line`, `pole_one`,
  `pole_two`): the consequence of reciprocity and the Grand Riemann hypothesis that John Baez states for varieties,
  for elliptic curves over ℚ.
