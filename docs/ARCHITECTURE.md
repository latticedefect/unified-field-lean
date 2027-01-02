# Architecture

Number theory and physics as one theory in kernel-checked Lean 4. The account in words is [the front page](../README.md), and as one live page [the whole story](https://latticedefect.github.io/unified-field-lean/story.html).
This file is the map under it: start with the picture, go to the subject, then to its folders.
All of it as one Lean proposition, number theory, physics and the bridges between them, proved with no hypothesis: `RH.OneTheory.theory`
([OneTheory/Theory.lean](../Vendor/Whole/Jan01/OneTheory/Theory.lean)); physics alone is [`Physics.lean`](../Physics.lean).

1. [The picture](#the-picture): what rests on what, and what is open.
2. [By subject](#by-subject): each subject's main theorems and every folder it lives in.
3. [What each folder of the repository is](#what-each-folder-of-the-repository-is), and how to build.

To find anything: `sh scripts/search_tree.sh @gap 'a form of your own'` searches everything on disk in about 4 seconds. It is probably here under another name:
[the list of what we have](SEARCH_VOCABULARY.md) gives each thing its formal name, its plain name and every other name. `sh scripts/search_tree.sh find 'a word'` looks one up.

## The picture

Blue is proved by others, green is proved here or claimed on them, red is open, gold is a target. A name on an arrow is the Lean theorem that is the arrow. An arrow with no name is the
order of the work, not a theorem. Dotted red is a join that [the record](record/open.md) lists as open.

```mermaid
flowchart TB
  subgraph IN["PROVED INPUTS, by others"]
    direction LR
    FLT["The Fermat tree<br/><i>Anthropic</i>"]
    GLN["GL(n) over number fields<br/><i>constantterm/gln</i>"]
    RH["RH, GRH, ERH<br/><i>OpenAI, Alpöge, grh-compact</i>"]
    BSD["Birch and Swinnerton-Dyer<br/><i>OpenAI</i>"]
    YMX["Yang–Mills exists on ℝ⁴<br/><i>OpenAI</i>"]
    WEIL["Weil conjectures<br/><i>AxiomMath</i>"]
    SP["Sphere packing, 8 and 24<br/><i>Math Inc</i>"]
  end

  NET["<b>Networks of curves</b><br/>Ramanujan's bound at every prime level"]
  WAV["<b>The billiard's waves</b><br/>Ramanujan's bound, zeros on the line"]
  SURF["<b>The modular surface</b><br/>its tones are the zeros of ζ, halved"]
  RANK["<b>Ranks</b><br/>congruent numbers, parity"]
  TAU["<b>Ramanujan's τ</b><br/>Deligne's bound"]
  LAT["<b>E₈ and Leech</b><br/>the densest packings"]
  EIN["Einstein's vacuum equations"]
  R1["<b>ROOT I</b><br/>quantum gravity at one point, 45 clauses"]
  GAP["<b>Lattice mass gap</b>, every large volume<br/>SU(2) β ≤ 11/25, SU(3) β < 9/40, SU(N ≥ 4) β < N²/40"]
  ONE{{"<b>ONE STATEMENT</b><br/>every state above the vacuum<br/>is past extremal"}}

  FLT -->|ramanujan_every_level| NET
  GLN -->|ramanujan_of_gln| WAV
  RH -->|symSqEntire| WAV
  RH -->|surface_spectrum_vertical| SURF
  BSD -->|isCongruent_of_mod_eight| RANK
  BSD -->|epoch_order_eq_rank| R1
  WEIL -->|ramanujan_tau_of_towerLefschetz| TAU
  SP -->|spherePackingConstant_eight| LAT
  YMX -->|wilsonAction_eq| GAP
  EIN -->|RootI| R1
  WAV -->|rootIInputs_iff_area| R1
  NET ----->|every_level_root| ONE
  WAV ----->|rp_iff_root| ONE
  GAP ----->|uniformGap_iff_root| ONE

  CORE["The circle of tables<br/>at small coupling:<br/>a free string"]
  GOW[/"OPEN<br/>GowdyCore'"/]
  NOZ[/"OPEN<br/>NoZeros, past the proved range"/]
  RUN[/"OPEN<br/>RunBound"/]
  CIRC["A circle of points,<br/>at one time"]
  ALL["A gap at every coupling"]
  QG(["<b>TARGET: quantum gravity</b><br/>Root II, as RootIIJoint:<br/><b>proved</b>"])
  OLD["Earlier form: RootIIRen,<br/>points first, at a fixed ħ"]
  YM(["<b>TARGET: the mass gap</b><br/>on ℝ⁴, SU(3)"])

  R1 --> CORE
  CORE -->|circleExistence| CIRC
  CIRC --> GOW
  GOW -->|rootIIRen_of_gowdyCore| OLD
  GAP --> NOZ
  NOZ -->|gap_of_noZeros| ALL
  ALL --> RUN
  RUN -->|start_to_finish_su3| YM

  NET -.->|"MISSING: a Hecke object in the weak-coupling lattice"| ALL
  QG -.-|"MISSING: quantum Yang–Mills on a dynamical metric<br/>(the classical field is there: isGaugeUniverse_iff)"| YM

  LIM["The quantum lattices of tables<br/>follow every Gowdy solution<br/>as ħ → 0, on ħ^(−1/49) points,<br/>with bounded energy"]
  BND["What they follow solves<br/>Einstein's field equations;<br/>with momentum zero and no ripples,<br/>all of the vacuum equations"]
  EIN -->|einstein_limit_rate| LIM
  LIM -->|onlySolutions_rate| BND
  BND -->|rootIIJoint| QG

  WGAP["<b>The Weil form in a box</b><br/>a gap in every box, closing<br/>like e^(−cx) as the box grows"]
  RH -->|weil_gap| WGAP

  MAT["<b>Matter, from the network at 167</b><br/>the thesis, chapters 4 to 12<br/>α⁻¹ = 137.0359991494… derived"]
  GRAM[/"OPEN<br/>the mass of a particle"/]
  NET -->|light_between| MAT
  MAT --> GRAM
  RANK ----->|curve_strictRoot| ONE

  SHA["<b>The shadow</b><br/>four dimensions in the ten of E₈ ⊕ U<br/>keep everything; light casts a mass;<br/>its points count the primes"]
  LAT -->|shadow_zeta| SHA
  RH -->|shadow_zeros| SHA
  EIN -->|leaf_kerr| SHA

  classDef input fill:#e8eef7,stroke:#4a6fa5,color:#111
  classDef proved fill:#e6f4ea,stroke:#2e7d32,color:#111
  classDef open fill:#fdecea,stroke:#c62828,color:#111
  classDef target fill:#fff8e1,stroke:#b26a00,color:#111,stroke-width:3px
  classDef one fill:#ede7f6,stroke:#5e35b1,color:#111,stroke-width:3px
  class FLT,GLN,RH,BSD,WEIL,SP,YMX input
  class NET,WAV,SURF,RANK,TAU,LAT,EIN,R1,GAP,CORE,CIRC,LIM,BND,WGAP,MAT,SHA proved
  class GOW,NOZ,RUN,ALL,OLD,GRAM open
  class QG,YM target
  class ONE one
  linkStyle 22,23 stroke:#c62828,stroke-width:2px
```

| from | to | the theorem | what it needs |
|---|---|---|---|
| The Fermat tree | networks of curves | `RH.FltInputs.ramanujan_every_level` |  |
| `GL_n` | the billiard's waves | `RH.GLnWaves.ramanujan_of_gln` | proved in accepted Lean, not built here; the zeros, `waveZerosOnLine_of_gln` |
| constantterm/gln's cusps | OpenAI's cusps, and so the Rankin–Selberg zeros of any two waves | `RH.CuspBridge.Irred.globalRep_cusp_of`, `RH.CuspBridge.SatakeUnique.satakeMatch_unique`, `RH.CuspBridge.WaveRS.wave_pair` | the first two proved, no hypothesis, for every rank `n ≥ 2` and number field: each of the first is one of the second, and its Satake parameters are unique. The zeros are on `Re s = ½` on OpenAI's grand Riemann hypothesis and constantterm/gln's statements, proved in accepted Lean and not built here |
| `GL_n`, reciprocity | the lattice theory in two dimensions | `RH.DistinctWaves.distinct_waves_area_law`, `area_law_from_the_billiard` | the same, for any odd waves no two of which are multiples of each other: they are independent plaquettes |
| the returns to a prime | the lattice theory in two dimensions | `RH.PrimePlaquette.returns_are_area`, `exact_tension`, `network_is_even_half` | with the normalised square of the prime's weight on each plaquette, going round the prime `n` times is a loop round `n` plaquettes, with string tension `½log q` and no coupling matched; the network of degree `q + 1` is the same law with the centre averaged out |
| `GL_3` | the `SU(3)` plaquette | `RH.SU3Form.loeffler_wilson` | the same, and Loeffler's published form |
| RH, ERH | the billiard's waves | `RH.GravityLaw.SymSqEntireProof.Shimura.symSqEntire` | the symmetric square of every wave is entire |
| RH | the modular surface | `RH.WaveSystem.surface_spectrum_vertical` | every tone dies at one rate; that the tones are the zeros, `surface_isEigen_iff_zeta`, needs no RH |
| RH | the Weil form in a box | `RH.WeilGap.weil_gap` | gapped in every box, massless in infinite volume; with Zeta23's count of distinct zeros; closes at least as fast as `e^{−cx}` (`bottom_le_exp`) |
| BSD | ranks | `RH.CongruentNumber.isCongruent_of_mod_eight` |  |
| BSD | Root I | `RH.PictureJoins.epoch_order_eq_rank` | each rational epoch of the billiard is a curve whose rank is an order of vanishing. `RootI` itself uses neither RH nor BSD |
| Weil conjectures | `τ` | `RH.RamanujanTau.ramanujan_tau_of_towerLefschetz` | with the tower, `RH.TowerShape.towerLefschetz` |
| sphere packing | E₈ and Leech | `RH.PackingJoins.spherePackingConstant_eight` |  |
| Yang–Mills on `ℝ⁴` | the lattice gap | `RH.OpenaiLawBridge.wilsonAction_eq` | the two lattices are one |
| Einstein's equations | Root I | `RH.GravityLaw.Root.RootI` | 45 clauses, no hypothesis |
| the covers of a Gowdy solution of Einstein's equations | the Hecke operators | `RH.GravityLaw.HoleLattice.cover_isGowdySolution`, `coverOp_eq_heckeOp` | proved, no hypothesis: every cover is again a Gowdy solution, earlier in time and on a longer circle, and the sum of a wave over the covers of degree `p` is `T_p`, at every prime |
| the waves | Root I | `RH.GravityLaw.FreeString.rootIInputs_iff_area` | what is left of Root I's inputs: Lindenstrauss's published theorem |
| networks | one statement | `RH.PastExtremal.every_level_root` | proved |
| the waves | one statement | `RH.PastExtremal.rp_iff_root` | an equivalence |
| the lattice gap | one statement | `RH.PastExtremal.uniformGap_iff_root` | an equivalence, with the strict form |
| Cheeger's inequality | the lattice gap | `RH.Bottleneck.uniformGap_iff_noBottleneck` | an equivalence, no hypothesis: the gap is that the vacuum has no bottleneck, with one constant for every large volume (join 987) |
| the error of primes in progressions (the tree's GRH) | Maynard and Tao's sieve | `RH.PrimeClusters.thetaBombieriVinogradov`, `maynard_tao` | proved, no hypothesis: the sieve asks for Bombieri–Vinogradov and nothing else (join 1020) |
| the curvature of `SU(N)` (`Γ₂ ≥ (N/2) Γ`) | the law of one link of the lattice | `RH.LogSobolev.logSobolev_link` | proved, no hypothesis: entropy bounded by slope with constant `e^(12β)/N` in every volume (join 1021) |
| Lerch's formula | the periods of the imaginary quadratic fields | `RH.GammaPeriods.prod_eta` | proved, no hypothesis: the product over the classes is Gamma at the fractions, through Hecke's equation (join 988) |
| the lattice at each volume | one statement | `RH.VolumeRoot.volume_root`, `exchange_fails` | proved at every coupling, no hypothesis, with a `q` for each volume; the gap is one `q` for all large volumes, and that does not follow from the statement at each (join 871) |
| ranks: every elliptic curve over ℚ | one statement | `RH.OneTheory.curve_strictRoot`, `four_instances` | proved, no hypothesis, strictly at every prime: Hasse's bound, with `4p` not a square; the band is `SU(2)` (`band_iff_link`), and every Frobenius is a Kerr hole with no horizon (`curve_no_horizon`) |
| Ramanujan's `Δ` | one statement | `RH.OneTheory.delta_root_iff`, `delta_strictRoot_gln` | a root at every prime exactly when Deligne's bound holds, then strictly (`τ(p)² < 4p¹¹`); on constantterm/gln's accepted statements |
| the free string | a circle of points | `RH.GravityLaw.FreeString.continuumCore`, `circleExistence` | proved, no hypothesis; what survives is light |
| Einstein's equations | the quantum lattices of tables | `RH.GravityLaw.EinsteinLimit.einstein_limit_rate` | proved, no hypothesis: the lattices follow every Gowdy solution in the table as `ħ → 0`, on `⌈ħ^(−1/49)⌉` points. The momentum constraint is a condition on the states (`follows_nonzero_flux`, `rootIIVacuum`) |
| the quantum lattices of tables | Root II, `RootIIJoint` | `RH.GravityLaw.EinsteinLimit.rootIIJoint` | proved, no hypothesis: enough points, every solution followed by states of bounded energy, and what such states follow solves the field equations for `P`, `P'` (`onlySolutions_rate`). Not in it: the momentum constraint (next row), a fixed `ħ`, metrics with no symmetry |
| the quantum lattices of tables | all of Einstein's vacuum equations, `RootIIVacuum` | `RH.GravityLaw.EinsteinLimit.rootIIVacuum` | proved, no hypothesis: unit states of bounded energy, whose energy above the lowest tends to that of the metric's waves and whose total momentum round the circle tends to zero (`FollowsVacuum`), follow every Gowdy vacuum metric in the table; and what such states follow is, with some periodic `λ`, a solution of all of Einstein's vacuum equations |
| the quantum lattices of tables | Einstein's equations with light as the source | `RH.RipplesLight.rootII_light` | proved, no hypothesis, no condition on the states but bounded energy: they follow every Gowdy metric in the table with streams of light round the circle, and only such metrics; the light has the momentum that the waves lack (`gowdy_light_iff`, `light_of_field`, `light_momentum`, `light_least`). Not proved: that it is the energy of the states' ripples |
| vacuum waves with fast ripples | Einstein's equations with light as the source | `RH.ExactRipple.ripples_become_light`, `forced_le` | proved, no hypothesis, classical: an exact family of vacuum waves converges to a metric with a stream of light, and the energy of the stream is the mean square of the ripples; small free ripples of every length have an energy that falls as that of light. For the states of the quantum lattice: between no fall and `e^(−2t)`, and no ripples at one time means none at any time (`Fw.ripple_between`, `Fw.no_ripple_iff`, no hypothesis); and exactly that of light when no energy escapes from the states at the first time (`Fw.ripple_light`, a condition on the states), which the evolution then keeps (`tight_later`, `Fw.transmission`); states with such ripples exist, with any energy, on a still universe (`ripples_exist`, no hypothesis), on one that moves in the field `P` (`ripples_exist_moving`), and at the spacing of the lattice (`ripples_exist_short`); energy that has escaped does not fade at all (`escape_exists`), so the condition is needed |
| a superposition of states that follow different universes | the mixture of those universes, weights `abs(a_i)²` | `RH.UniverseMix.superposition`, `rootII_mix` | proved, no hypothesis: different universes become orthogonal as `ħ → 0` (`orthogonal`), the phases are not seen, and such a state follows no single metric (`not_one_universe`) |
| a finite mixture of metrics that the quantum circle follows | Einstein's equations for each metric by itself | `RH.GravityLaw.MixConverse.only_mix`, `rootII_mixtures` | proved, no hypothesis: with bounded energy, and the fields of each time known together, every metric of positive weight is a solution; with `superposition_joint` the finite mixtures that are followed are those of solutions, with streams of light as the source. Not proved: that every limit is a mixture of metrics |
| Einstein's equations | the lattice whose points are relabelled together | `RH.GravityLaw.UnfoldedLimit.unfolded_follows` | proved, no hypothesis: the first half of Root II with no condition on the table: a Gowdy vacuum metric may cross the walls (`wavy_followed`), if no relabelling fixes all of it at one time |
| the lattice whose points are relabelled together | Root II across the walls, `RootIIUnfolded` | `RH.GravityLaw.UnfoldedOnly.rootIIUnfolded` | proved, no hypothesis: every such metric is followed by states of bounded energy, and what such states follow solves the field equations for `P`, `P'`, if no open piece of space and time lies on the walls (`onlySolutionsU`; `wavy_both`: a metric across a wall is in both halves). Not in it: metrics on a wall over an open piece of space and time, in the first half also one wholly on a wall at one moment, a fixed `ħ` |
| the lattice whose points are relabelled together | all of Einstein's vacuum equations across the walls, `RootIIVacuumUnfolded` | `RH.GravityLaw.UnfoldedOnly.rootIIVacuumUnfolded` | proved, no hypothesis (2027-01-01): with the energy of the metric's waves and momentum zero over every stretch of time the states follow every Gowdy vacuum metric that no relabelling fixes as a whole, and only vacuum metrics, `λ` included, for metrics that meet the walls in a null set of space and time (`wavy_vacuum_both`) |
| the lattice whose points are relabelled together | Root II on the walls too, `RootIIAllWalls` | `RH.GravityLaw.OnTheWall.rootIIAllWalls` | proved, no hypothesis (2027-01-01): what such states follow solves the field equations for `P`, `P'` with no condition on the walls (`onlySolutionsAll`); polarised metrics, on a wall or not, are followed if at no time `P` is the same all round the circle (`polarised_followed`) |
| a system and its own motion | its thermal state | `RH.ThermalFlow.kms_iff` | proved, no hypothesis, for any list of energies: heat balance with the flow fixes the state, and there is one iff `Z` is finite. The primon gas: `ζ(β)`, only for `β > 1` (`primes_kms`); the quantum lattice of gravity: at every temperature (`gravity_kms`) |
| `GowdyCore'` | the earlier form of Root II | `RH.GravityLaw.FreeString.rootIIRen_of_gowdyCore` | **open input** |
| light on the networks | the free string | `RH.GravityLaw.FreeString.light_on_tables` | the string's one massless wave is the network's light (`RH.ThesisDirac.only_light` on the ring of tables) |
| `E₈ ⊕ U` | the shadow | `RH.LightVortex.the_shadow` | proved, no hypothesis: space-time of four dimensions in the ten, with its metric; the lattice's step is a boost and a turn on it; one ray of light fixes every continuous function of the ten (`ray_knows_all`), the lattice is seen whole (`shade_injective`), what is light in the ten has a mass in the four (`light_casts_mass`). That it is our space-time is a proposal |
| the count of `E₈` | the shadow's points | `RH.LightVortex.shadow_zeta`, `shadow_euler`, `prime_iff_shell` | proved, no hypothesis: Euler's product twice over the points of four-dimensional space; `n` is prime exactly for `240(n³ + 1)` points |
| the light of `E₈ ⊕ U` | the primes, in real time | `RH.LightVortex.light_zeta`, `prime_iff_light`, `shadows_count_primes` | proved, no hypothesis: each vector of `E₈` is one ray of light; by energy their sum is `240 ζ(s) ζ(s − 3)`; in `3 + 1` their shadows are massive, all go one way in time, and `n` is prime exactly for `240(n³ + 1)` of them |
| what is asked of the charges | the shadow | `RH.LightVortex.perfect_split`, `ten_or_more`, `perfect_ten`, `forced_shadow` | proved, no hypothesis: whole and even, self-dual, one time, some light: the dimension is `2 (mod 8)`, at least ten past two, and in ten the lattice is `E₈ ⊕ U`, with the shadow. Open, and for experiment: that nature's charges are so |
| whole numbers of Lehmer's field | the masses of the shadow | `RH.LightVortex.Planes.five_shadows`, `mass_costs_energy`, `least_mass` | proved, no hypothesis: the five shadows of a charge multiply to a whole number times one constant, so below any energy there is a least mass |
| the step of `E₈` | eight masses, measured in a magnet | `RH.LightVortex.e8_masses`, `golden_mass` | proved, no hypothesis: the lengths of the roots' shadows on the plane it turns; that they are the masses of Zamolodchikov's theory is his theorem, cited |
| light on an even self-dual lattice of `8k` dimensions | the three colours | `RH.LightVortex.every_lattice_has_a_rung`, `reset`, `rung_is_colour` | proved, no hypothesis: one turn of its time is a third of a turn of the colours for each 8, so 24 closes and 32 is 8 again. That the electron, the muon and the tau are these three levels is a reading |
| a closed cycle near the bang | the three levels of light | `RH.LightVortex.light_round_eras`, `winding_is_character`, `light_blind_to_twist` | proved, no hypothesis: the winding of the discriminant, modulo three, is the phase of the light on a rung after the cycle; the central twist of the braid, which is the sign of a spinor, is not felt by it |
| light on a loop with half a twist | matter with spin ½ | `RH.LightVortex.mobius_spin`, `still_wave_iff`, `light_is_matter`, `electron_ring_is_mobius` | proved, no hypothesis: a loop has massless light exactly without a defect; with half a turn the least energy times the radius is ½; the electron's ring at 197 is a Möbius ring of five, twice. That the electron is such a loop is a reading; its overtones are not seen |
| Frobenius at a prime | the turning energy of light and of a hole | `RH.LightVortex.frobenius_shares`, `frobenius_is_half_round`, `hole_is_the_same`, `never_alone` | proved, no hypothesis: `p` is a running part and a turning part, squared; with trace 0 all of it turns and the square of Frobenius is the sign of the Möbius loop; such waves make light only in even numbers. That `√p` is an energy is a reading |
| the tennis racket | the Möbius loop, and Frobenius | `RH.LightVortex.racket_is_mobius`, `frobenius_is_stretch_and_flip` | proved, no hypothesis: off the level of its middle axis a body's spin is a wave that needs two rounds to close; with trace 0 a prime's return is light's stretch and one flip. That the electron is such a body is a reading |
| the triangle of the three colours, spinning | colour, spin ½ and mass | `RH.LightVortex.triangle_six`, `many_triangles`, `one_half` | proved, no hypothesis: thirds of a turn count colour modulo three and the spinor's sign modulo two; a crystal of them gives Dirac's equation with the rate for the mass; the spin matrix makes `p^{1/2}` of `log p` and `−1` of a turn by one halving. |
| the golden wave of the Möbius ring | the thesis's electron mass, and a ring of holes | `RH.LightVortex.electron_is_a_wave`, `ring_of_holes`, `vacuum_closes`, `leptons_miss` | proved, no hypothesis: 107 hops, a count of walks at 197, make the wave `−φ^{−107}` of itself, the mass over `5/√27`; the hop is the flux of a ring of holes; the golden wave closes at 167 and at none of 197, 263, 349. That the mass is this amplitude is a reading |
| the leak of an open network, any number of exits | the electron's wave at 197 | `RH.LightVortex.leak_many`, `mass_from_leak`, `three_leptons`, `electron_never_leaks` | proved, no hypothesis: the rate with any number of exits; at 197 the electron does not leak off its ring. The old chain's depths of the leptons, a whole rung less `k/B`, are a guide and not evidence: the formula takes `B` from the mass, and the networks at 263 and 349 do not show it |
| Lisi's triality on `E₈` | the three leptons, and the dimensions 8, 16, 24 | `RH.LightVortex.triality_turns`, `kept_iff`, `dimension_is_wave` | proved, no hypothesis: triality turns the root of the electron into the muon's, the tau's and back; masses that it keeps have waves over the three for their states; its three eigenvalues are the phases of light in 8, 16 and 24 dimensions. Open: the masses, and which wave is which lepton |
| the three waves of triality | the masses of the electron, the muon and the tau | `RH.LightVortex.mass_is_square`, `rises_with_dimension`, `tau_from_two`, `electron_closes` | proved, no hypothesis, of levels whose squares are the masses: they rise with the dimensions 8, 16, 24 for one hand; with Koide's rule two give the third (the tau at 1776.97 MeV, measured `1776.93 ± 0.09`). Open: the phase, the size, and the rule but for the reading of the contacts |
| the phase of a state: its thirds and its rest | confinement, and the masses | `RH.LightVortex.same_levels_iff`, `elec_is_centre`, `confined_iff`, `line_pays` | proved, no hypothesis: the masses see a phase up to thirds of a turn; the thirds are the centre of `SU(3)`, and in the step on the links, at every coupling, length is paid exactly for an electric phase that does not close. Open: with the plaquettes at weak coupling |
| the electron's missing cell | confinement, and the period of a twisted loop | `RH.LightVortex.only_thirds_are_held`, `defect_is_not_held`, `periods`, `longer_is_lighter` | proved, no hypothesis: colour holds only whole thirds of a turn, so a smaller defect closes only by going round, as often as its denominator: light 1, a colour 3, the electron 429. Put in: the 429 cells. Why the electron's spinor has half a turn is the row of the flip below |
| the twelve contacts of the close packing | the 143 cells of one colour, and light's 429 | `RH.LightVortex.twice_twelve_iff`, `two_hands`, `smallest_cell`, `pairs_are_one_colour`, `three_clocks` | proved, no hypothesis: a phase comes back after two twelvefold passes exactly if 143 of it close. Why two passes: the mirror in time, below |
| the flip in the 143 | the electron's half turn, 720° | `RH.LightVortex.exchange_squares`, `exchange_is_half_turn`, `sign_forced_iff`, `electron_forced`, `round_of_two_passes` | proved, no hypothesis: a turn that exchanges a phase with its twelvefold squares to `−1`; forced for the electron's 428 cells and not for light's 429. The rule of two passes is the next row. Open: a quark's spin |
| the mirror in time: the crystal's twin, the half-turns of the sky, `j ↦ j^p` | the rule of two passes, the 143, the electron's pair and its sign −1 | `RH.TwinNode.mirror_is_twin`, `twice_round`; `RH.HalfTurns.quaternion_relations`; `RH.RicciMirror.mirror_mirror`; `RH.LightVortex.mirror_is_half_turn`, `prime_mirror`, `node_is_twelvefold_iff`, `pair_is_light_and_return`, `electron_is_trapped_light`, `two_passes_back`, `stretch_is_pass` | proved, no hypothesis: the layer's mirror is a half-turn of the crystal, twice it is nothing and −1 on a spinor; the electron's two phases are light's and its return's. Put in: that a pass takes a phase twelvefold |
| Einstein's equations in eleven dimensions, near a singularity | the lattice of the shadow | `RH.LightVortex.walls_are_charges`, `volume_is_time` | proved, no hypothesis, on the walls of `RH.WallLattice`: they are the charges of `E₈ ⊕ U`, and the one time is the volume |
| RH | the shadow's heat | `RH.LightVortex.shadow_zeros` | its zeros in the strip are on `Re s = 1` and `Re s = 7` |
| Kerr's hole | the shadow, and every prime | `RH.LightVortex.leaf_kerr`, `curve_kerr` | proved, no hypothesis: the lattice's step on the leaf, and Frobenius at a prime, are horizons of Kerr holes, in a time that is put in |
| the primes, and the light of `E₈ ⊕ U` | vacuum black holes in higher dimensions | `RH.LightVortex.height_spacetime`, `ray_hole` | proved, no hypothesis: for any `n` primes there is a Myers–Perry hole in `2n + 2` dimensions whose horizon turns at the rates `κ log pᵢ`; there is one in 22 dimensions whose ten rates are those of a ray of light of the shadow. Both solve Einstein's vacuum equations, and both horizon flows fill their torus |
| `NoZeros` | a gap at every coupling | `RH.ZeroFree.gap_of_noZeros` | **open input**; it gives `SmallBox N β` at every `β` (`smallBox_of_noZeros`) |
| the network at 167 | `α⁻¹`, and the questions of the thesis | `RH.OneLagrangian.alpha_chain`, `light_between`, `RH.AlphaNetwork.alpha_from_network`; the level is the one prime where `6 tr B(2)² − 4h` is the number of roots of `E₈`, `RH.E8Level.e8_roots_fix_the_level`; the same algebra `(−1, −167)` turns the roots, `roots_on_both_sides`; α at the level the roots pick, `alpha_at_root_level` | the number is derived from the network, `137.0359991494…`, with its last term from matter's sea on the roots of `E₈`, on four premises that stand in the statement of `alpha_chain`; why they hold is open, and no particle's mass is derived yet. That nature is built on this network is the thesis's reading. One page to a chapter: [nine questions](https://latticedefect.github.io/unified-field-lean/story.html#mat-s) |
| `RunBound` | the mass gap | `RH.ZeroFree.start_to_finish_su3` | **open input**; with ym_gap's door, `RH.OneTorusChain.Door₃`, a theorem in that repository |

**What the picture says.**
- The two targets meet in one statement: the networks satisfy it, every elliptic curve satisfies it strictly at every prime (Hasse's bound), for the waves it is Ramanujan's bound, for the lattice it is the mass gap. The statement is that every state above the vacuum is `2√q` times the real part of a unit quaternion: an `SU(2)` link (`RH.OneTheory.band_iff_link`). On constantterm/gln the waves and `Δ` are instances too, the lattice is one at strong coupling, and the open gap at every coupling is exactly the last instance (`RH.OneTheory.everywhere`, `open_gap_iff`). At each volume the lattice is a strict root at every coupling (`RH.VolumeRoot.volume_root`, a bridge of `Theory`); what is open is one `q` for all volumes (`exchange_fails`). At a prime power a root is exactly the local Riemann hypothesis of every state above the vacuum (`RH.OneTheory.root_iff_local_rh`); every elliptic curve over `ℚ` has it at every prime (`curve_local_rh`).
- Two things are open on the two targets, both of Yang–Mills: the gap at weak coupling and its transport to `ℝ⁴`. Root II, with `ħ → 0` and ever more points together, is a theorem (`RH.GravityLaw.EinsteinLimit.rootIIJoint`). Link by link: [LIVE_PROOF.md](../LIVE_PROOF.md) §§1–4.
- Two joins are missing: a Hecke object in the lattice theory at weak coupling, and quantum Yang–Mills on a dynamical metric, where the two targets would be one. The classical field is there: the radiation of every closed universe is an `SU(2)` field (`RH.GaugeUniverse.every_universe_has_a_field`).
- The modular surface is Root I's own table: the billiard's waves are its odd half, and the even half is one theorem (`RH.WaveSystem.EvenSector.even_sector`). Its cusp part is
  infinite-dimensional, Selberg's even count `≥ cT² − C T log T` below `T` (`RH.WaveSystem.TrackL4.even_cusp_count`, `cusp_infinite`; `Dec30/WaveSystem/TrackL1`–`TrackL4`). Even Hecke–Maaß waves exist with no hypothesis (`RH.WaveSystem.Bump.even_waves`; `Dec30/WaveSystem/Bump`: the eigenwave chain for any bump, and the shrinking bumps as an approximate identity).
- Not found yet: a theorem that carries the ranks, `τ`, or E₈ and Leech to one of the open boxes. Search before believing it: it may be here under another name.

The statement graph, every theorem with what it uses, is `dag/graph.jsonl`, and [a page of the site](https://latticedefect.github.io/unified-field-lean/graph.html).

## By subject

Every folder of December's Lean is listed once, 389 with the few earlier ones that belong to a subject. A folder is `Vendor/Whole/<date>/<name>`. A new folder gets its line here when it is
made. The full account of each subject, with every result, is its page of [the record](record/README.md).

Each subject has its mathematics, its physics, and between them the joins: theorems in which an object of the one is an object of the other.

### Gravity and the waves

From Einstein's equations to the quantum waves near a singularity, black holes, Root I and Root II. [The record](record/gravity.md)

**Math**

| proved | Lean |
|---|---|
| Weyl's law for Root I's waves: for `T ≥ 1` their number up to height `T` is `T²/24`, within `23 T^{5/3}` | `RH.GravityLaw.WeylLaw.table_weyl_law` |
| no mass of the waves escapes up the cusp; their symmetric square is entire | `RH.GravityLaw.NoEscapeProof.noEscape` |
| Ramanujan's bound and the zeros on the line for the waves, from constantterm/gln | `RH.GLnWaves.ramanujan_of_gln` |
| at every odd node of the Frey curves of coprime sums and of the epoch curves, the `a_p` of the Euler factor (Mathlib's `localPolynomial`, OpenAI's `localFactor`) is the node's sign; the named root-number statements are equivalent to their form with `w_p = −a_p` | `RH.SpinningTop.frey_ap`, `epoch_ap`, `freyRootSignAp_iff`, `epochRootSignAp_iff` |
| at a prime dividing `Q` an even number of times the epoch curve, rescaled by `p^{v/2}`, is a Frey curve with a node, and its Euler factor's `a_p` is `(PQ'/p)`; the named statement with `w_p = −a_p` at every odd node is equivalent to `EpochRootSign` | `RH.SpinningTop.frey_localPolynomial_smul`, `epoch_rescaled`, `epoch_ap_even`, `epochRootSignNodes_iff` |

**The joins**

| proved | Lean |
|---|---|
| Carter's constant from the hole's twistor (Walker and Penrose); it enters the radial motion multiplied by Hecke's quadratic | `RH.DiracTwistor.carter_const_of_twistor`, `RH.CarterHecke.carter_frobenius` |
| there the two shapes of a gravitational wave run at `1 ± c q²`, with `c` the form of the eighth degree that Hurwitz's units keep | `RH.WaysJoins.waves_part`, `eighth_kept` |
| the units allow no other splitting at this order, for any balanced law of one strain on the cells; on the rung of norm `m` its number is a coefficient of `η(2z)¹²`, whose square is `Δ` | `RH.WaysJoins.forced`, `rung_split`, `rung_square` |
| that number is a trace of Frobenius at all but finitely many primes | `RH.WaysJoins.rung_eigenform`, `rung_galois`, `split_is_frobenius` |
| two bodies on Kepler's circle: one number on each of the 24 Hurwitz units, with the bodies as the source, is the wave equation, and its outgoing field is far away the wave at twice the orbit's rate | `RH.PairWaves.star_is_wave`, `quaternions_give_the_pair` |
| a wide pair's tone is a gravitational wave of the lattice, in two shapes; on the rung of `p` they part by a trace of Frobenius | `RH.PairWaves.tone_on_the_lattice`, `tone_on_the_rung`, `tone_is_frobenius` |
| with Kepler's pairs as the source the lattice's own equation is solved straight above the orbit: both shapes get the same, and the circular wave changes hand after `3π/(4Ω³)` layers | `RH.PairWaves.pair_on_lattice`, `both_alike`, `hand_length` |
| the lattice's own equation is solved for every load that is balanced at each site, over Cayley's cubic, which is the 24 Hurwitz units against the 96 quaternions of norm 3; so one pair alone has its field in every direction | `RH.PairWaves.solved`, `cubic_is_shells`, `every_kept_load`, `compact_load`, `one_pair_alone` |
| the Hecke operators act on the coupled points | `RH.HeckeUnfolded.exists_hecke_gowdyFlow` |
| a cycle of the billiard is a knot, and `Δ` counts its linking with the trefoil | `RH.EraKnot.era_knot` |
| a cycle `M = (a b; c d)` carries the quadratic form `F_M = c x² + (d − a) x y − b y²`, the same at every epoch up to conjugation; over every DVR of odd residue characteristic the epoch curve has a handle where `1 + u` vanishes, and there `F_M(1, −1) = a − b + c − d` vanishes: the holes of a cycle lie over primes that divide a value of its form | `RH.SpinningTop.epoch_handle_dvr`, `cycle_holes`, `cycForm_conj` |
| near the bang an epoch of the closed universe is a sum `P + Q + R = 0`, each bounce reverses the sign of one of them, and the row is Euclid's algorithm | `RH.SpinningTop.einstein_row`, `flip_is_sign`, `squares_fill` |
| every bounce is Penrose's half-turn of the epoch followed by a quadratic twist; one bounce changes the rank parity of the epoch's Frey curve by the signs of the nodes it closes and opens, `(−1/p)` at the primes of the number it keeps, and a factor at `2` | `RH.SpinningTop.bounce_crossover`, `penrose_j`, `bounce_nodes`, `bounce_parity` |
| the tree's own epoch curve `y² = x(x − 1)(x + u)` is the Frey curve of `Q² + PQ` in units of `Q`, additive at the primes of `Q`; inside an era a bounce changes its rank parity by `∏_{p∣P}(−1/p) · (−1)^{#p∣P+Q} · ∏_{p∣P−Q}(−(−1/p))` and a factor at `2`; `Q` drops out | `RH.SpinningTop.epoch_model`, `epoch_cusp`, `inside_era_signs`, `inside_era_parity`, `era_change_parity` |
| the rank parity of a rational epoch is the product of its row's bounce factors down to the Schwarzschild epoch; along an era it is a two-point correlation of multiplicative functions at the era's step; the twin Frey curve twisted by `−2` is the epoch at `u = n/2`, so eras of step `2` read the twin parity | `RH.SpinningTop.row_parity`, `era_sequence`, `integer_parity`, `twin_is_epoch`, `twin_parity_epoch` |
| the parity input of the twin prime problem holds exactly when the rank signs of the closed universe's epochs at `u = n/2` average to `0`; the twin Frey curve and its twist by `−2` have rank parities that multiply to a sign read off `n mod 32` | `RH.SpinningTop.twinParityZ_iff_epochs`, `moebius_eq_epochRankSign`, `twin_twist_parity` |
| with the factor at `2` read off its rule (`w₂(n, 2) = χ₄(n)`), the twin prime parity input is that the epochs at `u = n/2` have even rank as often as odd: `μ(m² − 1) = −(−1)^rank E_{(m−1)/2}`, and the twin Frey curve and that epoch differ in parity exactly by `χ₈′(n)` | `RH.SpinningTop.moebius_eq_rank`, `twinParityZ_iff_rank_parity`, `twin_twist_chi` |
| the hole that Frobenius glues at a prime is unstable in its size and in nothing else, in every even dimension; from six on a hole with one large enough spin flattens without limit | `RH.HoleSheet.frobenius_round`, `one_flattens` |

**Physics**

| proved | Lean |
|---|---|
| Root I: quantum gravity at one point of space, 45 clauses | `RH.GravityLaw.Root.RootI` |
| Einstein's tensor from symmetry: in four dimensions, a law that is a form in the frame and the curvature and turns with the Lorentz frame is `α(Ric − ½Rg) + λg`; that it is linear in the curvature is proved | `RH.FromSymmetry.natural_einstein` |
| the Kerr metric solves Einstein's vacuum equations | `RH.GravityLaw.KerrVacuum.kerr_isVacuum` |
| so does the Myers–Perry metric, in `2n + 2` dimensions, for every mass parameter and all spins | `RH.GravityLaw.MyersPerryVacuum.mpMetric_isVacuum` |
| Hawking's radiation, with `Ω` and `κ` read off the metric | `RH.GravityLaw.Bogoliubov.hawking_metric` |
| the same for massless quanta of spin ½: Fermi's law at the temperature `κ/2π` | `RH.Pauli.hole_spin_half` |
| the first law of Kerr's horizon, every quantity taken from the metric: `dA = (8π/κ)(dM − Ω dJ)` | `RH.GravityLaw.Horizon.first_law_of_metric` |
| the quadrupole formula from Einstein's first-order equations with Newton's bodies as the source; for Kepler's pair the strain `4m₀m₁/(rR)` at twice the orbit's rate | `RH.PairWaves.einstein_with_source`, `bodies_stress`, `pair_quadrupole` |
| what two bodies lose to their own wave is what crosses the whole sky, and it is the energy by which the wave bends space in the exact equations; for Kepler's pair `(32/5)(m₀m₁)²(m₀ + m₁)/r⁵`, and an orbit that pays it ends after `5r₀⁴/(256 m₀m₁(m₀ + m₁))` | `RH.PairWaves.given_sky`, `pair_loss`, `stress_in_field`, `wave_weighs`, `inspiral`, `chirp` |
| two bodies fall together by the tide of their own field: its half that is odd in time has no source, pulls on them by `(2/5)` of the fifth change of their second moment, and with Newton's force it leaves a wide circle a circle and shrinks it as the energy of the wave asks | `RH.PairWaves.ownOdd_vacuum`, `own_tide`, `own_pull`, `pull_pays`, `bodies_spiral` |
| every orbit round a hole that turns at two distances is back at its closest exactly after a whole turn over Gauss's mean of two numbers; two bodies, whatever their masses, drift by `6πM/p` as well, and with that correction in their law, or any that keeps an energy, they spiral together at the same rate | `RH.PairWaves.Drift.every_lap`, `lap_mean`, `RH.PairWaves.forced`, `bodies_drift`, `slow_nearU`, `two_bodies_spiral` |
| one order beyond Newton Einstein's vacuum equations are three linear equations, so the fields of bodies add; any number of bodies on any paths solve them, each body's weight is fixed by being a hole, and the action of two bodies follows with its five numbers `3/2, −7/2, −1/2, 0, 1/2` | `RH.PairWaves.ricci_second`, `beyond_newton`, `bodies_vacuum`, `hole_moved`, `mass_fixed`, `from_einstein` |
| a small body with a field of its own, a hole or anything else without spin and shape, falls freely in the field of the others, because Einstein's vacuum equations hold outside it: its momentum is a flux through a shell round it, and the equations are the law that the flux is kept; so each of two bodies moves by their one action | `RH.PairWaves.lin_small`, `balance`, `body_falls`, `body_geodesic`, `own_field_law` |
| a small body that spins keeps its spin as it falls, because Einstein's vacuum equations hold outside it: the spin is a flux through a shell, `16π S`, and it is the spin of Kerr's hole; a falling body that turns as one piece is Euler's top, all of them and no others, so it has the tennis racket theorem and the Frey curve of its moments, and with the trace 0 Frobenius is its turn-over times light's stretch | `RH.PairWaves.turn_change`, `spin_flux`, `spin_kept`, `spin_carried`, `kerr_spin`, `falls_iff`, `falling_racket`, `falling_read`, `frobenius_turns_over` |
| the spin of each of two bodies turns in the field of the other, by `3/2 v × ∇U` from the potential and by the curl of the drag, which for a spinning neighbour is the field of a magnet; that is `3πM/r` in one lap of a circle, half of what an ellipse turns, and comes from the vacuum equations outside the body | `RH.PairWaves.symbols_turn`, `arrow_length`, `spin_turns`, `body_rate`, `two_spins_turn`, `one_lap`, `gravity_probe` |
| twelve directions with coordinates in `ℤ[φ]` measure the whole loss of a wide pair | `RH.PairWaves.twelve_listen` |
| on the lattice with 24 neighbours Regge's equation of a link is, for weak fields, one sum over 29 lengths, Ricci's curvature | `RH.WaysJoins.regge_is_wayCurv` |
| on every odd rung whose number is not 0 both waves are there | `RH.WaysJoins.rung_waves`, `Law.wave_iff` |
| the third rung has every wave of the first, at the same wave numbers | `RH.WaysJoins.first_and_third`, `gravity_on_three` |
| every wave of the lattice that strains a cell spins in space and grows or decays in the lattice's time, at every wave number | `RH.WaysJoins.spins_and_grows` |
| the radiation of a closed universe is an `SU(2)` field: Yang–Mills on the metric and Einstein's equations with the field as source, solved together near every moment of every closed universe with radiation | `RH.GaugeUniverse.isGaugeUniverse_iff`, `every_universe_has_a_field`, `static_iff` |
| one number through gravity, heat and a field: a law of gravity that is a form and turns with the frame has one number `Λ`; an observer in its empty space is warm at `T` with `Λ = 12π²T²`; and, the field's stress being the law's source, an `SU(2)` field at rest holds up a universe at rest exactly if `e² = 64π³ G T²`. With `Λ = 0` the quantum lattice follows that law as `ħ → 0` | `RH.OneThread.one_thread`, `rest_is_heat`, `quantum_follows_law` |
| the one action and that law: the law has one strength and one number in real time and in the lattice's time; its number is the cost of volume in the action; for weak fields the action at rest against the lengths is the law with light's stress as source and strength `3κ/2a`; with that strength the universe at rest asks `Λκ = a` | `RH.OneThread.one_action_one_law`, `any_signs`, `lengths_with_number`, `action_is_law`, `rest_in_action` |
| matter falls freely because Einstein's equation holds, exactly and in any dimension: dust along geodesics, light along light rays, a fluid pushed by the slope of its pressure; and what trades energy weighs alike | `RH.MatterFalls.grain_geodesic`, `light_goes_straight`, `pressure_pushes`, `weigh_alike`, `law_falls` |
| a round star: Einstein's equations are three, its mass is what is inside it and less than its parts weigh, and without pressure none stands | `RH.MatterFalls.star_iff`, `balance`, `star_mass`, `lighter`, `no_dust_star` |
| a scalar field with a cost of its own can hold up every universe near each moment where light is drawn together | `RH.MatterFalls.carries_iff`, `every_universe` |
| the circle of tables has a continuum theory: at small coupling a free string, seen through its vertex operators | `RH.GravityLaw.FreeString.continuumCore` |
| what survives of it is light, the wave that is the same at every table; every solution loses its lattice gap | `RH.GravityLaw.FreeString.light_on_tables`, `grid_goes_massless` |
| every Gowdy solution of Einstein's vacuum equations in the table is a classical limit of the quantum lattices of tables (`ħ → 0`, on `⌈ħ^(−1/49)⌉` points) | `RH.GravityLaw.EinsteinLimit.einstein_limit_rate`, `wave_followed` |
| bodies at rest on a line: Einstein's vacuum equations are Laplace's equation for Newton's potential and a second function that follows from it; any number of black holes is such a solution, none rests by itself, and the force between two is `m₀m₁/(d² − (m₀ + m₁)²)`, Newton's far apart | `RH.ShrinkingPair.Weyl.weyl_vacuum_iff`, `RH.ShrinkingPair.TwoHoles.holes_empty`, `RH.ShrinkingPair.TwoHoles.nobody_rests`, `RH.ShrinkingPair.TwoHoles.two_push`, `RH.ShrinkingPair.TwoHoles.newton_far` |
| with charge: the force is `(m₀m₁ − q₀q₁)/(d² − (σ₀ + σ₁)²)`, `σ² = m² − q²`, for equal charge on each unit of mass; at charge equal to mass any number of bodies rest anywhere, an exact solution of Einstein's and Maxwell's equations | `RH.ShrinkingPair.ChargedHoles.charged_holes`, `charged_force`, `RH.ShrinkingPair.Balanced.balanced_iff`, `RH.ShrinkingPair.Balanced.balanced_bodies` |
| any number of bodies side by side at the speed of light is an exact vacuum solution, none pulls another, and space is empty exactly where the force across is holomorphic | `RH.ShrinkingPair.SideBySide.bodies_empty`, `side_by_side`, `empty_iff_holomorphic` |
| three or more equal bodies in a ring circle for ever under Newton's force and send no quadrupole wave in any direction | `RH.ShrinkingPair.Ring.silent_ring` |
| Newton's force with a speed limit: six bodies can fly to infinity in finite time exactly when two almost never fall together, that is, when there is no limit | `RH.ShrinkingPair.PairFalls.flight_or_fall`, `fall_iff_limit` |
| a charge run backward in time is the opposite charge, in every metric and field; near a charged hole a pair costs nothing somewhere outside exactly if the charge times the potential of the edge is more than one rest mass | `RH.ShrinkingPair.PairMaking.backward_is_anti`, `free_somewhere_iff` |
| Einstein's static universe: a closed universe at rest needs matter, and a change of its size runs away at `√Λ` for dust and `2√(Λ/3)` for radiation; with a fluid, Einstein's equations and the flow of space share one force | `RH.MatterFlow.static_iff`, `rest_needs_matter`, `dust_runs`, `radiation_runs`, `one_force_with_matter` |
| the bounces of a universe near its singularity are the mirrors of the crystal of coloured light: both are the lattice `A₁ ⊕ U`, the interval is four times the DeWitt form of the three sides, and every displacement not faster than light is carried by bounces to a path of light going forward in time (join 1027) | `RH.NightLight.BouncePaths.interval_is_dewitt`, `crystal_is_lattice`, `bounce_is_wall`, `causal_is_light_path` |
| every Hecke cover of a Gowdy universe has the universe's total momentum, so Hecke's sum at a prime multiplies it by `p + 1`, as light; and the momentum constraint holds for a cover exactly when it holds for the universe (join 1035) | `RH.NightSpace.CoverMomentum.cover_momentum`, `hecke_momentum`, `cover_closes` |
| `N` bodies side by side at the speed of light have exactly `N − 1` places where their pulls cancel, with multiplicity, when their whole energy is not zero (join 1036) | `RH.NightSpace.DarkPlaces.dark_exact`, `dark_fewer` |
| where an orbit round a Kerr hole is marginal, at every spin: `(r² − 6Mr − 3a²)² = 64Ma²r`, from the metric; at `a = M` the radii 1, 2, 4, 9 of chapter 4 are the horizon, the static limit on the equator, light's far circle and the marginal orbit against the spin (join 1040; marginal is a triple root of the radial equation) | `RH.NightSpace.KerrLandmarks.marginal_iff`, `landmarks` |
| a travelling plane wave of light solves the Navier–Stokes equation in space with no pressure, at every viscosity: it points across its way and so does not push itself; its energy is infinite (join 1045) | `RH.NightLight.TravellingPhoton.photon_flows`, `photon_is_light` |
| the octonions' `su(3)` acts on the eight-dimensional rotating hole with three equal spins by isometries: every turn that commutes with the spins is a Killing field, and the hole's own rotation is multiplication by `e₇` (join 1047; that this is QCD's colour is a reading) | `RH.NightMatter.ColourActs.colour_acts`, `spin_is_e7`, `planes_apart`; `RH.NightMatter.SpinIsometry.isKilling_turn` |
| how many turns a rotating hole has: one for each spin if they differ, the square of their number if they are equal; for three equal spins the octonions' eight and the hole's own rotation (join 1049; that the ninth is the photon is a reading) | `RH.NightMatter.TurnCount.different_spins`, `equal_spins`, `eight_and_one` |
| the octonions single out no direction of time: their derivations move `e₇` in every direction at right angles to it; on the equal-spin hole it is the hole's rotation that selects `e₇` (join 1051; corrects chapter 8) | `RH.NightMatter.TimeDirections.reach` |
| light is pulled twice as hard as a body at rest: in a weak field a body of velocity `v` falls across its motion `1 + abs(v)²` times as fast as Newton has it, and the pull along the straight line adds up to `4M/b` for light (join 1057; first order) | `RH.NightSpace.LightPull.moving_acceleration`, `light_twice`, `turn_light` |
| the balance of a star is that its matter is kept in its own metric: `∇·T = 0` is `P′ = −(ρ + P)ν′`, without Einstein's equations, and with a pressure across it has one more term (join 1058) | `RH.NightSpace.HeldStar.fluid_iff`, `held_iff`, `side_holds` |
| a source with a strength that changes from place to place is kept only if the source is a stream and the change is across it; for matter of full rank, and for a cosmological term, the strength is constant (join 1059) | `RH.NightSpace.ChangingStrength.full_iff`, `metric_iff`, `ray_iff` |
| the velocity spectrum of chapter 5: the speed `Ω_H √g_φφ` of the fastest hole's horizon is `sinθ/√(1 + cos²θ)`, and the roots of `E₈`, by the angle of their part in space, lie on five of its latitudes, 32, 6, 60, 96, 6 of them, with `Σv² = 114` (join 1067; that roots live on a horizon is a picture) | `RH.NightLight.HorizonLatitudes.extremal_speed`, `latitudes`, `speed_sum` |
| a braid of three strands moves no event of space-time exactly when it is a number of full twists, and a spinor keeps whether that number is odd (join 1068) | `RH.NightQuantum.BraidSpinor.braid_moves_nothing_iff`, `full_twist_sign`, `moves_nothing_iff` |
| a horizon is a viscous fluid with shear viscosity `1/16π`, and `η/s = 1/4π` with the entropy a quarter of the area | `RH.HorizonFluid.horizon_fluid`, `eta_over_s` |

**Folders**
- *Root I and Einstein's equations.* Dec24: `GravityLaw` · Dec26: `RootInputs`, `GeneratorSquare`
- *A gauge field on a metric that moves.* Dec31: `GaugeUniverse` · Jan01: `OneThread` (the law of gravity, its heat, the field, the quantum limit and the one action of `OneAction` on one number, join 916), `MatterFalls` (free fall, stars and scalar fields from Einstein's equation, join 951)
- *Physics by subject, in the order of CASCADE.* Dec31: `ThermalFlow` (the flow fixes the thermal state: primes and gravity), `CascadeBoxes` (third law, Lorentz force, gauge group, twenty numbers, sphere field and its one pole, de Sitter vacuum, only four dimensions, what one observer cannot know, the evolution of curvature)
- *Einstein's equation on a lattice.* Dec30: `ThesisDirac` (`FreeWays`, `WaysRicci`, `WaysTree`, `WaysEinstein`, `Protected`), `WaysJoins` · Jan01: `JitterbugSprings` (central springs: Poisson's ratio `1/3` on the FCC contacts, `1/(d + 1)` on every 4-design, never incompressible, join 894)
- *the waves' inputs.* Dec24: `PrimeLayer`, `WavePrimeDoor` · Dec25: `WaveEdge`, `NoEscape`, `SymSqEntire`, `LimitsAreArea`, `WaveDoors` · Dec26: `QUE`, `WaveExplicit` · Dec28: `TrialityJoin` · Dec29: `GLnWaves` · Dec30: `QueEisenstein`
- *many points and Root II.* Dec25: `CircleBox`, `RootIILimit` · Dec26: `LongWaveFricke` · Dec28: `CircleTime` · Dec29: `HeckeUnfolded` · Dec30: `FreeString`, `EinsteinLimit` · Dec31: `LatticeWork`, `UniverseMix` (superpositions are mixtures), `MixConverse` (each metric of a mixture is a solution), `RipplesLight` (Root II with light), `ExactRipple` (ripples that become light, exactly), `UnfoldedLimit`, `UnfoldedOnly` (Root II across the walls) · Jan01: `UnfoldedSharp`, `UnfoldedMomentum` (the momentum constraint and `λ` across the walls), `OnTheWall` (universes that lie on a wall), `LeadJoins` (twin levels of the lattice, a temperature for each prime, the entropy the first law forces, Einstein's equation as a duality), `CompressionJoin` (a hole's area and its Shannon entropy compress together; what points forget when they are folded), `EightReflection` (the mirror of the average as a root of `E₈`, on three colours and time with signs), `CascadeScout` (a closed world never settles; `ζ` right of 1 returns), `ClosedSums` (charge, colour and momentum sum to zero on a closed space; mass and spin from `Ψ₂`), `FromSymmetry` (Einstein's equation from a form that turns with the frame), `Pauli` (the exclusion principle: two kinds of particles, the electron's kind from the floor of its energy, packed electrons and the turn; Fermi's law, a hole's radiation of massless spin ½, the electron at the horizon; the thesis's electron mass joined), `TorsionForms` (torsion from spin: the bounce derived, with the spin of Dirac's electron, and no bounce for one Dirac wave; none without spin; Lovelock's list and why four, from symmetry), `OneConstant` (`Λ` is constant iff matter is conserved, and light reads it; the entropy of a universe's horizon), `TurningLambda` (the turning hole with `Λ`: an exact solution, its three horizons and laws), `FrictionJoin` (a walk's memory is a viscosity; Ramanujan's bound bounds it), `CurveFluid` (one elliptic curve is one fluid at every prime, at the levels with one wave), `SphereWaves` (waves on the three-sphere number `ν² − s²`, the graviton's with them; the gauge field from the lowest waves), `SchrodingerJoin` (Schrödinger's equation from hopping on the lattice, in any potential, and from Dirac's equation at low speed; the sum over paths, the fringes, and how a record or time takes them away), `LightStitch` (a prime's factor as a hole's last light; light round the holes of the network; the powers of a wave as gratings; join 919), `StringStitch` (the circle of tables, the lazy step of `BetterGauge` and the ripples of `ExactRipple`: only light is left, the string's waves fade as light, one virial law with stars; join 908), `InterferenceStitch` (a prime's density, a Hecke value and the Frobenius readout in that one law; join 873), `SphereField` (one observer's free field on the sphere is warm at `H/2π`, from the mirror; the closed universe as a world), `TwoWorlds` (worlds side by side: gravity's points are independent only at zero coupling; the integers are the gas of the primes), `FrontPage` (one definition of a quantum world and its laws; the page itself is [`Physics.lean`](../Physics.lean) at the root)
- *the billiard, Hartnoll and Yang.* Dec21: `BilliardBound` · Dec22: `HartnollAdelic` · Dec25: `ColeyProblems`, `HalphenFlow` · Jan01: `MatterFlow` (the closed universe with a fluid and `Λ`: gravity and the flow of space share one force, join 943; with a field along one side, join 950, which comes back to round exactly when the field is weak, join 959; from any three sides the two across the field always meet and one strength of the field decides the ending, join 978) · Dec28: `VeiledTable`, `HopfLink` · Dec29: `EraKnot`, `GhysLink`, `DedekindSum` · Dec31: `SpinningTop`
- *holes.* Dec14: `FabricEntropy`, `HorizonFreeEnergy`, `HorizonHecke`, `KerrCFT` · Dec22: `HolePlacement` · Dec23: `QueensKerr` · Dec24: `PenroseProcess`, `RapidityFreeze` · Dec25: `HoleComplexTime`, `HoleQuasicrystal`, `TorusJoins` · Dec27: `HoleDirections` · Dec28: `Hysteresis` · Dec29: `JacobiThroat`, `KerrPhase`, `TrappedLight` · Dec30: `ConfinedPeak`, `HalfBoost`, `HoleStretch`, `HotHole`, `ShannonGravity` · Dec31: `DeSitterHole` (Λ of either sign), `VacuumCensorship` (weak and strong cosmic censorship fail in vacuum: OpenAI's theorem, named, its curvature proved to be ours, against Kerr's `J ≤ M²`), `SixBodies` (Newtonian gravity: Simon's problem settled at six bodies) · Jan01: `PairWaves` (the gravitational waves of two circling bodies: they cancel at the orbit's rate and add at twice the rate), `ShrinkingPair` (Newton's bodies: every motion lasts, ends in a collision, or flies off to infinity; a flight is paid for by a pair that closes to zero, and a horizon or `ħ` stops it; almost every motion lasts exactly up to five bodies, and six fly off in less than a second, OpenAI's proof compiled here; any number of bodies side by side at the speed of light in Einstein's exact equations, and the holonomy of their force; two black holes at rest, exactly, and the force between them; the same with charge, and bodies with as much charge as mass that rest by themselves, and merge or pass when they drift, what a pair costs near them, and how often a field makes one, the hole's own too), `EchoRay` (an echo: finite length, curvature `d^(−b)` times a periodic function), `IslandJoins` (an echo of length `log p` ends after one Euler factor of `p`), `LateHorizon` (the last light of a Kerr hole gives its mass and spin), `EnergyTime` (spread times lifetime is at least `h/2`) · Jan01: `HorizonFluid` (a horizon is a viscous fluid, `η = 1/16π`, `ζ = −1/16π`, `η/s = 1/4π` with the area law's quarter, join 894), `HoleSheet` (a hole whose spins are at most its horizon radius is unstable only in its size; the hole Frobenius glues at every prime is never a flat sheet, one spin in six or more dimensions always makes one, four dimensions stop it, a charge takes a pair off Frobenius, join 898)
- *Penrose, Turok, universes.* Dec18: `TurokCmHartnollMp` · Dec21: `FrontierDeSitter` · Dec25: `AeonCurve`, `PenroseCollapse`, `PenroseFigures`, `PenroseFocusing`, `PenroseSky`, `PenroseTiles`, `PenroseTwistor` · Dec26: `HalfTurns` · Dec28: `FreeBoundary`, `GhostField`, `LandenJoin`, `RadiationEntropy`, `TwistedTime` · Dec29: `TorsionBounce` · Dec30: `LightTravel`
- *the field of a function, bodies at its zeros.* Jan02: `NightSpace` (`ZeroField`, `ZetaBodies`, `WholeNumbers`, `CoverMomentum`, `DarkPlaces`, `HopCurrent`, `KerrLandmarks`, `RadialField`, `LightPull`, `HeldStar`, `ChangingStrength`, `CrystalGrowth`, `CrystalBalls`, `SquareTwelve`, `OneShell`)
- *thesis chapter 12 (September text), cosmology and gravity.* Jan01: `ThesisCh12` (the time mirror `W` on the four levels, `N₋ = 2, 6, 5, 11` as Frobenius 2-cycles, `Σ tr(WT₂) = 30`; the resolvent as the log-derivative of the walk product and the occupation sign law; the effective bounce, whose regular floor satisfies Turok's free boundary condition of `Dec28/FreeBoundary`; joins record §785)

### Gauge theory and the mass gap

The four-dimensional lattice: where the gap is proved, what weak coupling needs, confinement. [The record](record/gauge-theory.md)

**Math**

| proved | Lean |
|---|---|
| one resolvent `(a − A)⁻¹`, `a = u + u⁻¹`: the trees' Green's function at `q = 1` is the line's propagator `u^{|n|}/(u⁻¹ − u)`, the circle's is its sum over images, the coincident propagator is the mass derivative of the one-loop determinant `log(tr T_aᵗ − 2)`, `u = e^{iθ}` is real time, at `a = 2` (the photon point) the circle's determinant vanishes | `RH.Propagator.line_green`, `tree_one_kernel`, `circ_green`, `jacobi`, `feynman_real_time`, `massless_edge` |
| the flux code of the four-dimensional lattice is a stabilizer code of distance `L²`, over every field | `RH.DensityStitch.face_code_distance` |

**The joins**

| proved | Lean |
|---|---|
| the network's propagator `((u⁻¹ + qu) − B)⁻¹` has Ihara's determinant, the photon massless and every other mode of the 2-isogeny network at mass `½ log 2` at every odd prime level; the line propagator is reflection positive, one Osterwalder–Schrader state of energy the rapidity | `RH.Propagator.network_det`, `mode_mass_every_level`, `line_reflection_positive`, `os_mass` |
| Boyle–Turok's universe `a'² = a⁴ − K a² + 1` is the characteristic polynomial of the transfer matrix, `det(a² − T_K)`: the twisted time torus (never turns) is a rotation, the recollapse a boost, the static universe the massless edge; every photon-free mode of the supersingular network at every odd prime level is a universe that never turns, the photon recollapses | `RH.Propagator.potential_det`, `twisted_iff_rotation`, `recollapse_iff_boost`, `modes_are_twisted_universes`, `photon_recollapses` |
| the vacuum (photon) recollapses at BoostRotation's rapidity `η = ½ log q`, which is the mass of every matter mode; a mode's Satake angle is the modulus `sec²(θ/2)` of its universe's time torus, its sheet swap a 2-isogeny; `landen(e^z) = sech²(z/2)` for the boost and the rotation | `RH.Propagator.rapidity_is_mass`, `satake_cross_ratio`, `satake_torus`, `mode_torus`, `landen_exp` |
| Ramanujan's `Δ` at every prime is a universe that never turns (strictly, since `τ(p)² ≠ 4p¹¹`), a rotation by the Satake angle with poles of mass `(11/2) log p`; `E₁₂` recollapses at that rapidity; the Satake angle is the modulus of `Δ`'s time torus | `RH.DeltaUniverse.K_sq_lt_four`, `delta_twisted`, `delta_mass`, `delta_rapidity_is_mass`, `delta_torus`, `delta_universes_gln` |
| Lehmer's conjecture `τ(p) ≠ 0` is that no universe of `Δ` is flat: flat is Satake angle `π/2` and the square time torus `j = 1728`; none below `396156469247999` is flat | `RH.DeltaUniverse.lehmer_iff_never_flat`, `flat_torus`, `never_flat_below` |
| a prime is a plaquette of SU(2): `n + 1` turns round it are an area of `n + 1`, with string tension `½ log q` for each half unit of spin; two dimensions | `RH.PrimePlaquette.returns_are_area`, `exact_tension` |

**Physics**

| proved | Lean |
|---|---|
| the gap in every large volume: SU(2) at `β ≤ 11/25` | `RH.PatchWide.uniformGap_wide` |
| SU(3) at `β < 9/40`; every SU(N), `N ≥ 4`, at `β < N²/40`: the curvature of the group beats the pull of the action | `RH.CurvatureGap.uniformGap_curvature`, `gap_ranges` |
| no zeros of the boxes' partition functions near the real couplings, as far as the gap | `RH.CurvatureGap.noZeros_ranges` |
| Poincaré's inequality with one share for every slab, `β < N²/40` | `RH.CurvatureGap.poincare_every_box` |
| the log-Sobolev inequality for one link, the others held: constant `e^(12β)/N`, every `β ≥ 0`, every volume; for Haar measure `1/N` (join 1021) | `RH.LogSobolev.logSobolev_link`, `poincare_link`, `poincare_haar` |
| the tree's lattice is OpenAI's | `RH.OpenaiLawBridge.wilsonAction_eq` |
| the area law for every SU(N), `N ≥ 2`, at `β < N²/24` (Cao, Nissim and Sheffield's theorem, here in Lean); before it `RH.ToricCode.wilson_area_strong_su` | `RH.CurvatureGap.wilson_loop_area` |
| no zeros near the real couplings gives the gap at every coupling | `RH.ZeroFree.gap_of_noZeros` |
| at weak coupling, one gap on a fixed twisted torus for every long side | `RH.TwistedTorus.twisted_torus_gap` |
| the twisted box's one-loop purity exactly: `(det lap t)²/det lap 2t = ∏ tanh²(tθᵢ/2)`, the volume cancelled; the two flux sectors have one one-loop limit, and their splitting is a tunnelling, at most `e^{−βδ}` | `RH.OneLoop.lap_purity_exact`, `det_purity_exact`, `tunnelling` |
| one transfer matrix `[[a, −1], [1, 0]]`: the racket's handle is its boost (`a > 2`), the moving body its rotation (`|a| ≤ 2`), each mode of the twisted box a boost (`det circ = tr Tᵗ − 2`), and the amplituhedron's lens row a chain of it | `RH.OneLoop.circ_det_trace`, `lens_chain`, `handle_boost`, `mode_rapidity` |
| the twisted box's one-loop mass lies between `log(1 + 2/l)` and `π/l`; its flux splitting is `Z1 ≤ e^{−βδ}`, and the swap count `artanh(Z1/Z0)` is at least `½ t e^{−2βl²}` | `RH.OneLoop.one_loop_mass`, `splitting_is_swaps`, `swaps_two_sided` |
| the clog floor on the twisted box: every field with both units of twist costs at least `2 t a l²/P²`, `P` the largest product of two sides (`2` on the cube), so the tunnelling amplitude `Z1 ≤ e^{−β·2tal²/P²}`, the rate `2l²/(ta)` explicit | `RH.ClogBox.fold`, `floor`, `box_action_floor`, `Z1_explicit` |
| scattering through a barrier on the lattice: the current is kept, `|r|² + |t|² = 1`; the barrier's amplitude exactly; above the band the transmission falls like `e^{−nθ}`, `θ` the rapidity of the barrier's boost, the OS mass: tunnelling is the boost of one step | `RH.Barrier.unitarity`, `barrier_amplitude`, `tunnel_rate`, `tunnelling`, `barrier_is_boost` |
| in two dimensions the gap at every coupling, for gauge fields and for rotors (`RH.RotorGap.rotorGap2D`) | `RH.TwoDTransfer.uniformGap2D` |
| an `SU(3)` field with a unit of flux has the levels of light on a box three times as wide, and Wilson's action is that light's at `β/9` with one changed product | `RH.FoldedLight.folded_light`, `wilson_folded` |
| time reflection takes `θ` to `−θ` in the Wilson law, so the angles it allows are `0` and `π` | `RH.StrongCP.wilson_theta_reflects`, `theta_cp_points` |

**Folders**
- *the lattice, its transfer operator, ym_gap.* Nov17: `YmGapNewer` · Dec23: `TransferOperator` · Dec24: `OSFields`, `OpenaiLawBridge`, `TransferCluster` · Dec25: `YmGapSupplied` · Jan01: `FixedNetwork` (no fixed network carries the 4D lattice: ym_gap's Hecke step equation is false for every `SU(N)`, join 842), `Bottleneck` (the gap is that the vacuum has no bottleneck; join 987)
- *the proved range.* Dec23: `OneBox` · Dec25: `PatchGap`, `SpectralWeight` · Dec29: `ColourMorph`, `PatchBox`, `PatchWide`, `SU3Floor` · Dec30: `FiveProved` · Dec31: `CurvatureGap`, `FluidBreakdown` (Navier–Stokes (A) is false at every viscosity, OpenAI's theorem) · Jan01: `LightVortex` (light of one hand is a steady fluid; a repeating collapse is a circle or a torus, and one Euler factor; every prime is a return, and one vacuum hole carries the returns of any finite set of primes on its horizon; why four dimensions: a return is one boost plane and one turning plane, one such space carries every prime, and the shadow: a leaf of four fills the ten of E₈ ⊕ U, keeps everything of it and counts the primes, `Shadow.lean`) · Jan02: `LogSobolev` (log-Sobolev for Haar measure on `SU(N)`, DeepMind's, and for one link in every volume; join 1021)
- *towards weak coupling.* Dec25: `FixedBox`, `MagneticPath`, `WeakCoupling`, `YmChainJoins` · Dec27: `Condensation`, `DefectClimb`, `OwnTorus`, `PurityStep`, `SameTable`, `WallDrop` · Dec28: `BoundedExcess`, `CarriedColour`, `CurvatureBite`, `FreeTurns`, `OneTorusChain` · Dec29: `ActionBound`, `GapStrip`, `GapToStrip`, `StateAction`, `TwistedTorus`, `TwoEnds`, `YMLight`, `ZeroFree` · Dec30: `SwapGrowth`, `ThesisCh9` · Dec31: `BetterGauge`, `OneLoop` · Jan01: `Barrier` (lattice scattering through a barrier, unitarity and tunnelling as the boost, join 794) · Jan01: `DeltaUniverse` (Δ at every prime as a universe that never turns, E₁₂ as its light, join 804) · Dec31: `ThesisCh9` (chapter 9's September text joined: the floor `(√q − 1)²` at 167 for `q = 2, 3, 5, 7` from the tree's four Ramanujan certificates, the composite Hecke steps `T₁₂, T₂₈, T₆₀, T₂₁₀` with shells and diameters, `T₂₈ = 1 + 2T₂` on the golden plane, the `A₂` harmonic count, Tom's `FourCondensates`/`SevenElevenHarmonicCap`/`QEDLoopCoefficients` under his names; join 722)
- *flux, colour, confinement, the glueball's mass.* Dec23: `CubeGlue` · Dec24: `CentreFlux`, `ColourLattice`, `FluxSpectrum` · Dec25: `IndexFlow`, `ToricCode`, `TwinObjects`, `VortexJoins` · Dec27: `ClosedLine`, `ColourClimb`, `ColourOrbits`, `PrimeOrbits` · Dec29: `CentreDuality`, `DiracHands`, `FabricDuality`, `FractalFabric`, `KerrClog` · Jan01: `QuarkFirst` (on an `SU(3)` link the quark is the slowest colour at every coupling, join 856), `CrystalStep` (time along (1,1,1,1), one point in a layer, `SU(3)` flux: a gap in each phase of the centre at every weak coupling, `phase_gap`, join 864), `CrystalMorph` (that crystal along the colour morph: its steps are half-turns of the Wick ladder, the rung `q = 3` at `SU(3)` and `q = 2` at `SU(2)`; the held colour lifts the centre at first order; at the `SU(2)` end `σ_y` is flat; join 932; on the shtuka its two ends are the Ihara circles of `T₃` and `T₂` and their tower floors, and the `SU(2)` end's step bounds the gap of `B₂(167)`, the network α is read from, `Shtuka.lean`, join 970; along the compression from rank 32 down to `E₈` the step gains `spd(p⁴)` by Einstein's rule, and the compression factor `Θ_E₈ = E₄` starts with the 240 roots α's derivation runs on, `Compression.lean`, join 977), `FoldedLight` (gluons with flux are light on a box three times as wide, folded; Wilson's action is the light's at `β/9` with one changed product, `wilson_folded`; `SU(3)` is four lights that drive each other, `four_lights`, `bracket_size`, join 892) · Jan01: `StrongCP` (time reflection preserves the Wilson law and sends `θ` to `−θ`; the symmetric `θ` are `0` and `π`, join 894)
- *two dimensions, rotors, Lee–Yang.* Dec14: `HeckeLeeYang` · Dec22: `YangMillsTheta` · Dec23: `RotorGap`, `RotorLeeYang` · Dec24: `FlatConnections`, `OneLinkSphere`, `TorusContinuum`, `TwoDTransfer`
- *Hecke objects as gauge weights.* Dec13: `ClassGaugeBridge` · Dec14: `HeckeAngleLaw`, `HeckeGauge` · Dec16: `WilsonBessel`, `WilsonHecke` · Dec18: `SethWilsonNotes` · Dec24: `HeckeCoupling` · Dec25: `HurwitzGauge` · Dec29: `LoefflerSU3` · Dec31: `GLnSatoTate`, `GLnLanglands`, `SU3Form` · Dec31: `PrimePlaquette` (a prime as a plaquette, tension `½log q`)

### Networks of curves, and Hecke waves

The supersingular networks, the one statement for both targets, the quaternion walks, the modular surface. [The record](record/networks-and-waves.md)

**Math**

| proved | Lean |
|---|---|
| Ramanujan's bound at every prime level | `RH.FltInputs.ramanujan_every_level` |
| Jacquet–Langlands at every prime level `p`: each eigenvalue of the step at a prime `ℓ ≠ p` on a vector of sum zero is an eigenvalue of `T_ℓ` on `S₂(Γ₀(p))` | `RH.Physics.brandt_hecke_exact_every_level` |
| Eichler's trace formula at every prime level `p ≥ 5`: the weighted count of returning steps of size `m` is the sum of class numbers `Σ H_p(4m − s²)` over `s² ≤ 4m` | `RH.EichlerTrace.eichler_trace_formula` |
| Serre's law for the networks | `RH.PastExtremal.EntryMult.serreMoments_supersingular` |
| one eigenform for all primes at every level | `RH.BrandtCommute.eigenform_every_level` |
| the tones of the modular surface are the zeros of `ζ`, halved | `RH.WaveSystem.surface_isEigen_iff_zeta` |
| the spanning trees of the network at 167 toward each class are `1089` times its mass, `90387 = 83 · 1089` in all: Mazur's 83 counts trees (Kirchhoff's theorem, any network with constant row sums) | `RH.NetworkTrees.Level167.trees_167`, `mazur_counts_trees`; `RH.NetworkTrees.matrix_tree` |
| `Tr B(64) = 144` at exactly two prime levels, 167 and 431; with genus 14, 167 alone among every prime | `RH.CavityPrimes.cavity_primes`, `gross_trace_144`, `cavity_and_genus` |
| Selberg's `λ ≥ ¼` for every Maass cusp form of weight 0 on `Γ₀(N)`, every level and character, on constantterm/gln | `RH.GLnGalois.Congruence.selberg_quarter` |
| the spanning trees of the `ℓ`-isogeny network of the `h` supersingular classes, summed over their roots, number between `(√ℓ − 1)^{2(h−1)}` and `(√ℓ + 1)^{2(h−1)}`, at every prime level | `RH.HoleNetwork.trees_every_level` |
| from a prime `p` to a prime `p + 4` there is one more supersingular curve; from `p` to `p + 2` as many for `p ≡ 5 (mod 12)`, one fewer for `p ≡ 11` | `RH.Frobenius163.cousin_places`, `twin_places` |

**The joins**

| proved | Lean |
|---|---|
| one statement for the networks, the waves (`rp_iff_root`) and the gap (`uniformGap_iff_root`) | `RH.PastExtremal.every_level_root` |
| the walk on SU(2) by the Hurwitz quaternions has the Hecke eigenvalues of level 2 | `RH.EichlerLink.eichler_link` |
| density functional theory on the network: the Kohn–Sham density of its modes at one radius fixes the share of every Satake root among them, its first moment is the trace, and each mode is an eigenvalue of `T_ℓ` on `S₂(Γ₀(p))` | `RH.DensityShtuka.hohenberg_kohn_family`, `first_moment`, `modes_are_cusp_forms_every_level` |

**Physics**

| proved | Lean |
|---|---|
| the twelve matter tones of the network at 167 are indivisible: whatever commutes with the step at 2 gives all twelve one rational number or tells all twelve apart, and no golden number is among its values (join 1031) | `RH.NightMatter.MatterTones.wave_value`, `tone_field_atom`, `no_sqrt_five` |
| the network's Dirac operator at 167 has KO-dimension 0 and can have no other: a mirror of square `−1` needs its states in pairs, and light is one wave; Tom's `J_B` reverses the whole flow (join 1033) | `RH.NightQuantum.NetworkKO.only_ko_zero`, `ko_zero_167`, `dirac_flow_reversed`; `RH.NightQuantum.Kramers.kramers_iff` |
| the golden plane and the golden curve: the walk on the network that never turns straight back has, on the golden plane, the determinant `N(1 + qu² − uz)` in `ℤ[φ]`, and at 2 and 3 that is the Frobenius polynomial of `y² + (x³ + x + 1)y = x⁵ − x² − x − 1`, from its points (join 1038) | `RH.NightMatter.GoldenFrobenius.frobenius_norm`, `carries`, `curve_at_two`, `only_the_step` |
| the determinant of a network is the product over its closed walks that are no repetition, as `ζ` is over the primes: `det(1 − zB) = ∏_d (1 − z^d)^(N_d/d)`, at 167 for `abs(z) < ⅓` (Bowen and Lanford; join 1042) | `RH.NightLight.PrimeWalks.walk_product`, `network_product`; the exponents counted, `RH.NightLight.PrimeWalkCount.prime_product`, `network_primes` (join 1054) |
| the golden Frobenius at 2: its polynomial `X⁴ + X³ + 3X² + 2X + 4` does not split, and it is a turn in both real places of `ℚ(√5)` (join 1053) | `RH.NightMatter.GoldenTurn.P_irreducible`, `both_turn` |
| with something inside each place of the network the squares add: a wave has the energy squared `(q − λ) + t`, and light has `t` alone (join 1055) | `RH.NightLight.ProductTriple.product_sq`, `network_mass`, `light_inside` |
| light has no partner at any prime level: the Hecke step has no grading and no mirror of square `−1`, and with three curves or more the network's Dirac operator has KO-dimension 0 only (join 1060) | `RH.NightQuantum.EveryLevelKO.no_grading_every_level`, `no_quaternion_every_level`, `only_ko_zero_every_level` |
| nothing that is done to the far half of a shared state is seen near, for any finite systems and any channel; on the network's golden pair reading the far half changes the pair and not the near half (join 1061) | `RH.NightQuantum.NoSignalling.near_channel`, `golden_far_reading`, `reading_changes_pair` |
| energy on the network is the rate of the flips that a wave misses: `e^(−t(q − B))` is a sum over flips at random times at the rate `q`, a wave of value `λ > 0` flips at the rate `λ`, and light is the only wave that misses none (join 1065) | `RH.NightLight.FlipRate.flips_at_random`, `flips_missing`, `light_misses_none` |
| particles on a network, no two in one place, are its prime walks: `Σ_S (−z)^#S det B[S, S] = det(1 − zB) = ∏_d (1 − z^d)^(prime walks of length d)` (join 1066) | `RH.NightLight.FullPlaces.full_places`, `full_is_primes`, `network_fermions` |
| on a network one charged boson times one charged fermion is `(2π)^k`, whatever the hopping: the boson's sum is the product over the prime walks of `1/(1 − z^d)`, the fermion's of `1 − z^d` (join 1074) | `RH.NightLight.BosonWalks.boson_times_fermion`, `boson_walks`, `network_bosons` |
| Bell's inequality on two copies of the golden plane of the network at 167: the CHSH value is `2√2`, the most quantum mechanics allows | `RH.ThesisCh11.Bell.chsh_golden` |

**Folders**
- *Ramanujan at every level, from the Fermat tree.* Nov19: `FltRamanujan` · Dec14: `MixedEichlerShimura` · Dec23: `FltInputs`, `KroneckerFill` · Dec24: `HeckeMatchLevelOne` · Dec25: `KroneckerSupplied` · Jan01: `FibreCount` (the supersingular Hecke column counts neighbours at every level, and the matrix is that of the Eichler order's ideal classes; a rational isomorphism of curves is a change of variables on points)
- *the one statement, Serre's law, the networks themselves.* Dec14: `TreeTrapping`, `VertexWalks` · Jan01: `NetworkTrees` (Kirchhoff's matrix-tree theorem; at 167 the trees toward each class are 1089 times its mass, join 889; the trees are the mass, the Markov chain tree theorem, and the mass numerator divides the trees at every prime level, Mazur's index at 167 is the trees per 1089, join 891), `CavityPrimes` (`Tr B(64) = 144` at exactly 167 and 431, and with the genus 167 alone, join 888; the α backbone's 144 is this sum of class numbers, join 891; the network at 431 as a certificate, with no golden sector, join 894) · Dec25: `GrassmannLevels` · Dec26: `TwinNode` · Dec27: `PastExtremal` · Jan01: `VolumeRoot` · Dec28: `SerreLaw` · Dec29: `RHPhysics`, `RicciMirror` · Dec30: `BrandtCommute`, `MeasurementFrobenius`, `ThesisCh5` · Jan01: `Snap` (measurement is snapping to integers: the phase's average over the circle is a measurement exactly when the windings are integers; the Frobenius readout is its `ℤ/2` case; Dirac's condition; join 770) · Dec31: `EdgeModes` (the edge modes of a network and the flip: old `2V − 1`, new `P − 2V + 1`, flip `+1` on `E − V`; at 167 the 42 level-2 points are the `Φ₂`-edges, `42 = 1 + 28 + 13`, `W₂` splits the 13 as `7 + 6`, join 731; at every prime `p` and `ℓ ≠ p` the supersingular network is connected and not bipartite, from Ramanujan's bound, and every edge model splits, `split_every_level`, join 740; `W_ℓ` on the supersingular points of `X₀(ℓ)` mod `p` from FLT's roof swap, and the split by it at every `(p, ℓ)`, `fricke_split`, join 754) · `JLEveryLevel` (Jacquet–Langlands for the Brandt step at every level `Lp`: the supersingular Hecke matrices of `X₀(L)` mod `p` carry the `T_ℓ`/`U_ℓ` eigenvalues of `S₂(Γ₀(Lp))`, `jl_every_level`; the Eichler order of level 2 at 167: 42 places, `dim S₂(Γ₀(334)) = 41`, join 724) · `JL167` (Jacquet–Langlands at 167: FLT's supersingular Hecke matrix at (167, 2) is `B₂(167)ᵀ`, and `charpoly(T₂ | S₂(Γ₀(167)))·(X − 3) = charpoly(B₂(167))`, `jl167_charpoly`, join 705; and for every prime `q ≠ 167`, `charpoly(T_q)·(X − (q + 1)) = charpoly(B_q(167))` with one eigenform per tone matched at every `q`, `jl167_every_prime`, join 715) · `ThesisCh5` (chapter 5: the network's Dirac operator, `d*d = 3I − B₂(167)` from detailed balance, a KO-dimension-0 real triple with the first-order condition; the Hecke sector table `tr T_{2^k}`; the chirality amplitude `f_RR = (A_k − B_k)/2`; E₁₉₇ and 163; the network connected, 25 zero modes; the genus of X₀(p) by Riemann–Hurwitz and Theorem 1.6.L at 167 against 163; prime flip-orbits; Tom's chapter-5 Lean under his names; the network's commutant is `ℤ[φ]` (real multiplication, `GoldenSurface.golden_commutant`), the prime orbits counted and the pencil over the fourteen newforms (`BowenLanford`), `det Q = 9` and the Connes distance (`DiracTriple`); join 779) · `DedekindGalois` (Dedekind's theorem: a Frobenius element acts on the roots of a monic integer polynomial as `y ↦ y^p` on their reductions, `dedekind_frobenius`; Rabin's irreducibility test mod `p`, `irreducible_of_frob`; polynomial arithmetic mod `(f, p)` computed by the kernel and proved correct, `ListPoly`; **`Gal(Q_b) = S₁₂`** for the twelve matter tones of `B₂(167)`, `Qb.galois_S12`, from an 11-cycle mod 11 and a transposition mod 13, condition C4 of Theorem 1.6.L; join 774) · Dec31: `OnePrimeDecides` (in the band at every prime or the vacuum at every prime), `ShortCounts` (the counts of one short step give every zero of `ζ`), `DatedLeg` (a leg's turn weighs `p − 1`; the mass is a twelfth of it) · Jan01: `EichlerTrace` (Eichler's trace formula at prime level proved on FLT's class set, `Tr B(m) = Σ_{s² ≤ 4m} H_p(4m − s²)`, with Eichler's embedding theorem for every order, Gauss's correspondence for every imaginary quadratic order, the mass formula at every `p ≥ 5`, `Tr B(ℓ)² = T(ℓ²) + ℓh`, and `Tr B₅² = 124, 178, 200` at 197, 263, 349; join 807) · Jan01: `GenusFourteen` (`g(X₀(p)) = 14` iff `p ∈ {167, 173, 181}`, join 894) · Jan01: `HoleNetwork` (the walk mixes at the photon hole's spin over mass, every other mode is a hole at or past extremality, the springs' stiffness is four times the photon hole's distance from extremality, and the trees lie between `(√ℓ ∓ 1)^{2(h−1)}` at every prime level, join 910) · Jan02: `FreshNuggets` (the network's clock: Kuramoto–Sakaguchi on a Hecke network beats as one and falls back at Ramanujan's gap `(√q − 1)²`; with fresh_start's other small nuggets: every split of E₈ gives `12k(8 − k)`, the Fano plane only in characteristic 2, no extremal hole with a spin off, the odd A₂ modes not blocked, Bose ± Fermi, join 1012; at every prime level the clocks fall back at least as fast as `(√ℓ − 1)²` and the matter sits in the ergoregion, and the seven colours of the plane have no straight drawing, join 1018)
- *the quaternion walks.* Dec25: `EichlerHurwitz`, `EichlerLink`, `EichlerNew`, `EichlerTheta`, `HurwitzWalk`, `SpinCharacters` · Dec26: `EichlerW2` · Dec28: `HurwitzWeil` · Dec29: `WeilWired`
- *the modular surface and open networks.* Dec30: `LatticeHP`, `OpenEnd`, `WaveSystem`
- *the two kinds of mirror.* Jan02: `NightQuantum` (`Kramers`, `NetworkKO`, `ZeroMirror`, `EveryLevelKO`, `NoSignalling`, `CrystalCommutator`, `ZetaMirror`, `PairSpinor`, `BraidSpinor`)
- *quantum mechanics on the network (thesis chapter 11, September text).* Jan01: `ThesisCh11` (the golden plane `ker(B² + B − I)` of `B₂(167)` carries the Bell algebra: `√5Z_g = 2A + I`, `X_gAX_g = −I − A`, the pair projector and Ward squares with the one ground ray, `S_CHSH = 2√2` on the golden operators and `|S| ≤ 2` for every local mixture; Tom's `born_conservation`, the Born square as the round trip and its forced exponent, `P = B/3` stochastic with detailed balance; the Ihara histories `Tr s_m` and the walk counts `Tr p_m` of one operator, `A_m = s_m + p_{m−2}`; the squared kernel's golden sector protected on the 12-core, covariance `→ 27/121`, the marginal variance `31100/3267`; `e^{−itB₂(167)}` unitary in the mass pairing, `Closes.flip_unitary`; the chapter's open field equations joined to Root I and Root II, `Gravity.quantum_gravity`; Tsirelson in every matrix algebra, so `2√ℓ` is a Bell value only at `ℓ = 2`, `Bounds.ell_not_chsh`; the golden Bell pair is `MeasurementFrobenius`'s; join 786)

### Primes and the zeta function

What the proved Riemann hypotheses give, the other forms of the statement, pairs of primes. [The record](record/primes-and-zeta.md)

**Math**

| proved | Lean |
|---|---|
| the Riemann hypothesis, Mathlib's statement | `RH.riemann_hypothesis` |
| the same for Dirichlet `L`-functions; for every number field, `RH.AlpogePortErh.erh` | `RH.generalized_riemann_hypothesis` |
| primes in every progression with square-root error, one constant for every modulus | `RH.PrimesInAP.psiAP_bound_uniform` |
| the same in every number field | `RH.NFExplicit.psiBoundK_all` |
| every Jensen polynomial of `Ξ` has only real zeros | `RH.JensenHyperbolic.jensen_hyperbolic` |
| two-point Chowla for quadratics over `𝔽_q[t]` | `RH.TwinPrime.chowla_quadratic` |
| two-point Chowla over `𝔽_q[t]` in every degree: `Σ μ(f) μ(f + h) = O_n(q^{n−1/2})`, so `→ 0` against `qⁿ` as `q → ∞` (Carmon–Rudnick; join 817) | `RH.ChowlaAll.chowla_two_point`, `chowla_two_point_limit` |
| Chowla over `𝔽_q[t]` at any number of points, every degree: `Σ μ(f + h₀) ⋯ μ(f + h_r) = O_{n,r}(q^{n−1/2})` for distinct shifts, so `→ 0` against `qⁿ` (Carmon–Rudnick at every `r`; three points: `chowla_three_point`); in degree 2 the three-point sum is exactly `−q χ(β₁ − β₀) a_q` of Legendre's curve, and the shifts permute as its anharmonic group; with Hasse `|Σ| ≤ 2q^{3/2}` (join 839) | `RH.ChowlaMany.chowla_many_point`, `chowla_many_point_limit`, `chowla_three_point`, `tripleQuad_legendre`, `shifts_fix_j`, `tripleQuad_sq_le` |
| the prime k-tuples conjecture over `𝔽_q[t]` for every odd `q` (Bary-Soroker): `|nᵐ N − qⁿ| ≤ C(n, m) q^{n−1}√q` in every odd characteristic; the lines run along a direction `v` of degree `n − 1`, so `∞` is unramified and the finite inertia generates `S_nᵐ` with no tameness (join 893) | `RH.PrimeTuples.prime_tuples_odd`, `dir_good_lines`, `dir_line_full`, `closure_stabilizers_eq_top_of_unramified` |
| the prime k-tuples conjecture over `𝔽_q[t]` in every degree (Bary-Soroker): `p > n ≥ 2`, distinct shifts of degree `< n`, `|nᵐ N − qⁿ| ≤ C(n, m) q^{n−1}√q`, every `q`; one cover of the line with Frobenius classes, tame Riemann–Hurwitz, monodromy `S_nᵐ` from ChowlaMany's discriminant conditions, and twisted Weil by descent (join 883) | `RH.PrimeTuples.prime_tuples_every_degree`, `frobenius_class_count`, `twisted_weil`, `closure_stabilizers_eq_top`, `line_full` |
| the prime k-tuples conjecture for monic quadratics over `𝔽_q`: for distinct shifts `αᵢX + βᵢ`, `|2ᵏ N − q²| ≤ 2ᵏ q (8k(⌊√q⌋+1) + k² + k)`, so `N ~ q²/2ᵏ` (Bary-Soroker at `n = 2`); constant shifts exactly `N = q · #{z : every z − βᵢ a non-square}`; three constant shifts exactly through Legendre's `a_q` (join 850) | `RH.PrimeTuples.prime_tuples_quadratic`, `prime_tuples_quadratic_limit`, `tupleCount_const`, `prime_triples_quadratic` |
| bounded gaps: past every `n₀` primes `p < q ≤ p + 246` (600: Maynard), from AxiomMath's accepted Lean and Bombieri–Vinogradov, which the tree's GRH gives (join 834) | `RH.BoundedGaps.prime_gap_le_246`, `bombieriVinogradov` |
| prime pairs at almost every gap with the Hardy–Littlewood constant, from the tree's GRH: all but `C x^{3/4} log¹⁶ x` even gaps `h ≤ x/2` occur among primes below `x`; the pair count is a harmonic of the primes' interference pattern, whose bright fringes are the clocks (join 928); on the shtuka of `ℤ` a pair at gap `h` is a Frey shtuka with exactly two simple legs off `h`, and the twin parity counts those legs mod 2 (join 967) | `RH.AlmostEveryGap.prime_pairs_almost_every_gap`, `almost_every_gap`, `harmonic_eq`, `bright_fringe`, `FreyLegs.pair_iff_two_simple_legs`, `FreyLegs.nodeSigns_eq_legs` |
| the twin parity input `TwinParityZ`: `Σ_{m < x} μ(m² − 1) = o(x)`, from OpenAI's two-point Chowla along affine forms (join 838) | `RH.TwinParity.twinParityZ`, `frey_ranks_average`, `epoch_ranks_average` |
| the twin prime theorem over `𝔽_q[t]`: infinitely many twin pairs `f`, `f + c` over every finite field with at least 7 elements, every constant `c`; prime tuples for constant shifts (join 848) | `RH.TwinFq.twinPrimeStatementFq`, `infinite_isTwinPairFq`, `tuples_of_odd_prime` |
| some even `h ≤ 246` is a difference of primes infinitely often; the twin prime statement is `h = 2` (open) (join 848) | `RH.BoundedGaps.exists_polignac_le_246`, `twinPrimeStatement_iff_polignac_two` |
| Maynard–Tao: `m` primes in every large admissible set, infinitely often, in any progression; infinitely many Polignac numbers, one divisible by any given `q` (join 1020) | `RH.PrimeClusters.maynard_tao`, `primes_together`, `polignac_infinite` |
| the Weil form has a gap in every box, `bottom x > 0` at every level, and the gap closes as the box grows, `bottom x → 0` | `RH.WeilGap.weil_gap` |
| the gap closes exponentially fast: `bottom x ≤ C x² e^{−πx/(2e⁶)}` for `x ≥ e¹²` | `RH.WeilGap.bottom_le_exp` |
| deep RH for `ζ` right of the line: the Euler products, renormalised by `e^{∫ t^{−s}(1−1/t)/log t}`, converge on `Re s > ½`; the primon gases have a thermodynamic limit there | `RH.PrimonGas.deepRHZeta`, `boson_gas`, `fermion_gas` |
| every nontrivial Dirichlet character right of the line: `θ(x, χ) = O(√x log² x)`, the prime series converges, and the Euler product tends to `L(s, χ)` with no counterterm | `RH.PrimonGas.thetaChi_bound`, `primeSeriesRight`, `charged_gas` |
| the truncated explicit formula for every primitive Dirichlet `χ`, one constant for all: `‖ψ₀(χ, x) + Σ_{|γ| ≤ T} x^ρ/ρ‖ ≤ C (x log²(qxT)/T + x^{1/4} log²(qxT))`, from the sharp truncated Perron formula and the contour at `Re s = ¼` | `RH.DeepLine.explicitFormulaQuarter`, `perron_sharp` |
| deep RH on the critical line for every primitive `χ`, proved from one cited input, Conrad's `ψ₀(χ, x) = o(√x log x)`, and equivalent to it, at one nonzero point as at all; the condition holds off a set of finite logarithmic measure, and smoothed over `[x, 2x]` at every height | `RH.DeepLine.DeepEquiv.deepRH_iff`, `AlmostDeep.deepRH_almost_every_primitive`, `TwistedPsi.avgPsiT_littleO_primitive` |
| Conrad's condition at every `x`, and deep RH on the whole line, from sub-Gaussian moments `∫_X^{X²} (|ψ₀|/√u)^{2k} du/u ≤ log X (Ck)^k` at `k = ⌊log X⌋` (named, open; proved at `k = 1`) | `RH.DeepLine.Moments.psiLittleO_of_subGaussian`, `CharJoin.deepRHChar_of_subGaussian`, `moment_one_le` |
| the comparator's deep RH for characters (`DRH_for_comparator`) is Conrad's condition for every primitive `χ ≠ 1`, zeros on the line included; it follows from the moments | `RH.DeepLine.CharJoin.deepRHChar_iff`, `deepRHChar_of_subGaussian`, `tail_tendsto` |
| prime tuples over `𝔽_q[t]` in characteristic 2, every degree `n ≥ 3` | `RH.PrimeTuples.prime_tuples_char_two` |
| no Landau–Siegel zero: `(1 − β) log q ≥ c` for every real zero of every real primitive character, from the tree's GRH, in the words of OpenAI's statement | `RH.ChallengeJoins.exists_absolute_real_zero_gap` |
| at least `X/4 − 3/4 − 2√(X + 2)` odd `n ≤ X` have `n(n + 2)` squarefree, so the twin Frey chain holds for infinitely many | `RH.TwinSquarefree.twin_squarefree_count`, `twin_nodes_infinite` |
| Erdős 978 (ii), (iii): power-free values of irreducible polynomials, and `n⁴ + 2` squarefree infinitely often, on OpenAI's power-free values | `RH.PowerFreeValues.Erdos978.erdos_978_parts_ii`, `erdos_978_parts_iii` |

**The joins**

| proved | Lean |
|---|---|
| the neutral gas's limit named: the counterterm is the pole, `exp ∫₁^∞ t^{−s}(1 − 1/t)/log t = s/(s − 1)`, and the renormalised gas tends to `(s − 1)ζ(s)/s` at every `Re s > ½` (to `1` at `s = 1`) (join 878) | `RH.GasCharge.counterterm_closed`, `neutral_gas`, `neutral_at_one`, `fermions_named` |
| **Hartnoll and Yang's waves are charged gases of the primes**: every odd Hecke wave of the billiard, its charges `e^{±iθ_p}` at each prime, has its Euler product converging to its `L`-function at every `Re u > ½`, with no counterterm; `λ_p = 2√p cosh(iθ_p)` is an imaginary potential; the glue's charges `p^{±iε}` need two counterterms (join 878) | `RH.GasCharge.wave_gas`, `every_wave_gas` (on constantterm/gln), `wave_gas_HY`, `wave_potential`, `glued_gas` |
| the mass of a Kerr hole and the colour of a crystal over all their times, between the walls `½ < Re s < 1`, are the neutral gas times a gas with the charge mod 4, and mod 3; the spin and a colour's share the same times `2^s − 1`, `(3^s − 1)/2`; the one-prime charged pair over all primes is `L(s, χ)L(s, ψ)` (join 878) | `RH.GasCharge.hole_mass_gases`, `crystal_gases`, `mass_over_time`, `spin_over_time`, `colour_over_time`, `pair_gas` |
| **every cyclotomic field is one neutral gas and `φ(N) − 1` charged gases**: at every `Re s > ½`, `s ≠ 1`, `s/(s − 1)` times the renormalised primon gas and the charged gases of the non-principal characters mod `N` tend to `ζ(s) ∏_{χ ≠ 1} L(χ, s)`; with the primes of `N` put back, to `∏_χ L(χ, s)`, which is every continuation of `ζ_{ℚ(ζ_N)}` times its finitely many factors over `N` (join 886) | `RH.GasCharge.cyclotomic_gases`, `all_characters_gases`, `cyclotomic_dedekind_gases`, `charged_count` |
| **every number field is a gas of the primes, and its value at the photon's pole is the class number formula**: the field's charge at `p` is `d₁(p) − 1`, the number of its places of degree one over `p` less one, and the degree-one primes are counted as the primes are, `|Σ_{p ≤ x}(d₁(p) − 1) log p| ≤ C √x log² x` (von Koch for `K` against `θ`); the charged quotient `∏_{p ≤ x} L_p(s)(1 − p^{−s})` tends with nothing taken off to an analytic `H`, nowhere zero, at every `Re s > ½`, `H = ζ_K/ζ` right of `1`; the renormalised gas of `K` tends to `bare(s)/s · H(s)`, to `(s − 1)ζ_K(s)/s` right of `1`, and at `s = 1` to `2^{r₁}(2π)^{r₂} R h/(w √|D|)`; `2 log φ/√5` for `ℚ(√5)` (join 906) | `RH.GasCharge.degree_one_primes`, `field_charge`, `field_gas`, `field_gas_at_one`, `field_gas_right`, `golden_field_gas`, `vonMangoldtK_prime`, `vonMangoldtK_le`, `localK_hasProd` |
| **the hole, the crystal and the `ℤ²` shtuka rung are number-field gases**: the places of degree one over `p` are the ideals of norm `p`, so when `ζ_K = ζ · L(χ)` the field's charge at every prime is `χ(p)`, its charged quotient tends to `L(χ, u)` at every `Re u > ½`, and `Res_{s=1} ζ_K = L(1, χ)`; the Kerr hole's mass `2E*(i, s)`, over all its times, is the gas of `ℚ(i)`; the crystal at `ρ` is the gas of `ℚ(ω)`, which at the photon's point tends to `π/(3√3) = L(1, χ₋₃)`, six times it the mean number of points on the hexagonal shells; the golden field's charge is `χ₅`; for `ℚ(i)`, `d₁(p)` is the trace of Frobenius on the rung `1 ⊕ χ₄`, and the rungs `⊕ⱼ ε^{e j}` are shifted neutral gases, one counterterm each (join 915) | `RH.GasCharge.charge_eq_char`, `field_charge_char`, `hole_is_gaussian_field`, `mass_is_gaussian_field`, `crystal_is_eisenstein_field`, `crystal_at_one`, `LFunction_chiNeg3_one`, `hexagonal_shells_are_the_crystal_gas`, `golden_charge_is_chi5`, `d1_is_frobenius_trace`, `rung_gas` |
| the mean charge `χ` in the warm gas of the primes is `L(β, χ)/ζ(β)`, it dies at the last temperature at the rate `L(1, χ)` (`2 log φ/√5` for `ℚ(√5)`), and for `½ < β ≤ 1` the cut-off mean goes to zero, the counterterm being `log log x + γ` (Mertens) (join 878) | `RH.GasCharge.charge_mean`, `charge_dies`, `golden_charge`, `counterterm_at_one`, `charge_washed_out` |
| the Weil form at level `x`, on windows with zero pole moment, is the window-averaged mean energy of the primon gas with cutoff `log x` on the critical line; the box `[−log x/2, log x/2]` sets that cutoff; right of the line the renormalised energy has its UV limit | `RH.PrimonGas.weilForm_eq_energy`, `box_sets_cutoff`, `renormalised_energy_limit` |
| the system with energies `log n` is in heat balance exactly for `β > 1`, in one state, with partition function `ζ(β)` | `RH.ThermalFlow.primes_kms` |
| the zeros of `ζ` as bodies side by side at the speed of light: space is empty off them in Einstein's exact equations, the force round a box is `−16πi N(T)`, everything off the critical line is pulled to it, and every zero of `ξ′` is on it (join 1024) | `RH.NightSpace.ZetaBodies.loop_reads_count`, `pull_law`, `falls_to_line`, `still_on_line`, `RH.NightSpace.ZeroField.empty_off_zeros` |
| which kind of mirror the zeros of an `L`-function have is decided at the centre: one of square `1` is always there, one of square `−1` exactly when the order at the centre is even (join 1039) | `RH.NightQuantum.ZeroMirror.real_always`, `quaternion_iff_even` |
| the zeros of `ζ` have a mirror of square `1` and one of square `−1`, because `ξ(½) ≠ 0`; the tree's quaternion on the zeros is of the second kind (join 1063) | `RH.NightQuantum.ZetaMirror.zeta_both`, `quat_is_mirror` |
| a zero of `ζ` and its mirror image are the two components of a spinor: the flow of the zeros turns space by `2γt`, and the mirror of square `−1` is conjugation with Penrose's crossover (join 1064; the algebra and a rate, no particle) | `RH.NightQuantum.PairSpinor.quat_pair`, `flow_pair`, `flow_turns_space` |
| an echo of period `log p`: the length still to run is one period times the Euler factor of `p` | `RH.IslandJoins.echo_is_prime` |

**Physics**

| proved | Lean |
|---|---|
| a clock with given energies has one thermal state at most, and one exactly if its partition function is finite | `RH.ThermalFlow.kms_iff` |

**Folders**
- *the roots, and the ports on the tree's statements.* Dec12: `OpenaiErh`, `ScratchPoincareEm` · Dec13: `AlpogeStatements`, `RhTieOut` · Dec14: `AlpogeVerified`, `ERHBridge`, `ProofStitch` · Dec16: `DedekindLine` · Dec23: `ErhFill`, `RootFill` · Dec24: `AlpogePortErh`, `AlpogePortTargets`, `CyclotomicStitch`, `HeckeEulerStitch`, `RankCircuitsRH`, `SorryFill`, `TieOutFill`
- *the ledger of `RH ⟺ X`, closed: every pre-port door stated with the root supplied.* Dec13: `TieOut` · Dec23: `RootFill` · Dec24: `TieOutFill` · Dec25: `PictureJoins` (`TieOutRest`) · Dec29: `RHPhysics` · Dec30: `TreeStitch` · Dec31: `LedgerClose` · Jan01: `Supplied` (Weil's and Li's criteria, `Ξ` Laguerre–Pólya, the Rankin–Selberg integral at the zeros)
- *primes with square-root error.* Dec12: `VonKoch` · Dec24: `PrimeErrors` · Dec26: `NFExplicit`, `PrimesInAP` · Jan01: `BoundaryPoisson` (the boundary term of Poisson summation, the height zeta of `P¹(ℚ)`), `Lerch` (`ζ(0, a) = ½ − a`, Lerch's even half, `L′(χ₅, 0) = log φ`), `LerchPort` (Lerch's formula whole, from OpenAI, and `L′(Φ, 0)` for every periodic `Φ`; join 981) · Jan02: `GammaPeriods` (the periods of an imaginary quadratic field are Gamma at the fractions, every discriminant below `−4`; join 988), `IslandJoins` (`L′(χ₅, 0) = (√5/2) L(χ₅, 1)`: the golden unit at both ends of the strip), `GasCharge` (the degree-one primes of every number field, with square-root error; join 906), `ChallengeJoins` (OpenAI's comparator statements in their words: RH for every `L(E, s)`, no Siegel zero, 7/8), `NumberFieldBSD` (OpenAI's strong BSD for every abelian variety over every number field, named), `PowerFreeValues` (Erdős 978 (ii), (iii): power-free polynomial values, squarefree `n⁴ + 2`), `TwinSquarefree` (half the odd `n` have `n(n + 2)` squarefree; the twin Frey chain holds there), `AbcErdos` (Erdős 145, 208 (i), 367 (i), 935 (i), (iii))
- *other forms of the statement.* Dec14: `ZetaLadder` · Dec19: `SelbergCounterexample` · Dec24: `DeBruijnStrip`, `FieldWeilLevels`, `JensenHyperbolic` · Dec25: `ZetaDirac` · Dec29: `ThesisCh14` · Dec30: `HeatPull`
- *pairs of primes.* Dec13: `TwinGoldFqt` · Dec30: `TwinLink`, `TwinPrime`, `WindowAverage` · Jan01: `ChowlaAll` (two-point Chowla over `𝔽_q[t]` in every degree, from Pellet and Stepanov; join 817), `ChowlaMany` (Chowla over `𝔽_q[t]` at any number of points, the triple, and the degree-2 triple as Legendre's curve; join 839), `PrimeTuples` (the prime k-tuples count for monic quadratics over `𝔽_q`, every k, Weil's error; triples exactly by Legendre's curve; join 850; every shifted generic polynomial has Galois group `S_n`, join 857, and distinct shifts together `S_nᵐ`, join 863; Chebotarev in twisted form on any Galois cover of the line, join 872; the count in every degree for `p > n`, with the cover's Frobenius lift and classes, tame Riemann–Hurwitz, monodromy `S_nᵐ` on good lines and twisted Weil at every `q`, join 883; every odd `q`, the lines along a direction `v` so that `∞` is unramified, join 893; characteristic 2 for `n ≥ 3`, join 927; routes `dag/plans/2027-01-01_prime_tuples_every_degree.md`), `AlmostEveryGap` (prime pairs at almost every gap with the Hardy–Littlewood constant, from the primes' interference pattern and the tree's GRH; join 928; on the shtuka of `ℤ`: a pair is a Frey shtuka with two simple legs off the gap, the twin parity the number of legs mod 2, join 967), `BoundedGaps` (Bombieri–Vinogradov from the tree's GRH; gaps ≤ 246, join 834; some even `h ≤ 246` a difference of primes infinitely often, join 848), `TwinParity` (`TwinParityZ` from two-point Chowla; join 838), `TwinFq` (the twin prime theorem over `𝔽_q[t]`, `q ≥ 7`: one Kummer tower `X^{ℓ^k} − β` carries infinitely many twin pairs, join 848; two twists decide the whole tower, the nodes of the twin Frey family carry them, the three shifts fix its fibres `j = 1728`, `j = 0`, join 859; a twin pair is one circle of `p + 1` points, compact at `p` and split at `p + 2`, and which of the points `x₂`, `x₃`, `x₅` of `ℤ_N` it shares, join 866; for every `N`, a twin pair is exactly a pair at which every quadratic field reads Frobenius as its symbol, join 877), `DegreeFour` (the number of twin prime pairs of degree 4 over `𝔽_q[t]` for `q ≡ 1 mod 4`, exactly: the `q ≡ 3 mod 4` count rerun over `K = 𝔽_q(√ν)`, `ν` any non-square; `DegreeFourCount` is a theorem and the count on the twin Frey family holds with no hypothesis, join 876), `ArrangementLemma1` (Jan02, in the AxiomWeil cone: Lichtman's Lemma 1, `#Hᵠ(U, ℤ/ℓ) ≤ ℓ^{C(M, q)}` for the complement `U` of `M` affine hyperplanes in `𝔸ᵗ` over an algebraically closed field, `card_H_hyperplanes`: the Gysin step from purity, `Hᵠ(𝔸ᵗ) = 0` for `q ≥ 1` by smooth base change and Leray, deletion–restriction along an affine change of coordinates), `KummerSheaf` (Jan02, in the AxiomWeil cone: the quadratic Kummer cover as a `ℤ/2`-torsor, its character, the Kummer sheaf `ℒ_c` as the port's representation sheaf, and the geometric Frobenius at `y` acting on its stalk by the quadratic character of `c(y)`, `trace_stalkFrobenius_kummerSheaf`), `TwinEveryDegree` (twin primes in every degree at a fixed `q`, Lichtman's route to Sawin–Shusterman: the statements, and the main term `mainTermBound` with the prime polynomial theorem, `φ` multiplicative and the singular series as a convergent Euler product, join 890; Theorem 1 from the two cohomological inequalities, `twinCount_of : ClassComparison F → ShortComplete F → TwinCountEveryDegree F`: Prop. 1, Prop. 2 by Pellet with the derivative, the count of the square classes, and Section 1, join 911; (I) and (II) open), `ClassComparison` (Jan02, (I): `S_a(1)` is the number of fixed points of `σ ∘ Fr` on the ordered-root cover, `Π_{i<n} (T − x^{q^i}) = (minpoly x)^{n/deg}`, join 1002; the cover as `Spec F[y]/I_a` with its points in the port's form, join 1003; its twisted form `Y_a` with `#Y_a(F) = S_a(1)` and `charpoly(x) = (minpoly x)^{[L:F]/deg}`, join 1006; in the AxiomWeil port, `S_a(1) = Σᵢ (−1)ⁱ Tr(Fr | Hⁱ_c(Y_a ⊗ F̄, ℚ_ℓ))`, join 1011; `dim X_a ≤ N − deg g`, join 1019; the family along `a(t)` has dimension `≤ D + 1` and `R^q f_* 𝓕 = 0` for `q > D + 1`, join 1022), `Frobenius163` (the pair `163, 167` is one Frobenius: `a₁₆₇ = −4` on the curve with complex multiplication by `ℚ(√−163)`, `+4` on its twist by `−1`, `π = −2 + √−163`, join 923; the shtuka's supersingular places, one more across every cousin pair `p, p + 4`, the same or one fewer across twins, five more per sixty along `q ≡ 11 mod 12`, join 935; by Deuring the place that enters across a cousin pair is the corner `j = 0`, and across twins `j = 0` leaves and `j = 1728` changes sides, join 938; the Frobenius at 167 satisfies `φ² + 4φ + 167 = 0`, so `φ = −2 + √−163` with `(φ + 2)² = −163`, and it lifts to characteristic zero by Deuring, join 971; the Frobenius fixes the 2-torsion, so `φ + 3` kills `Ē[2]`, join 994) · Jan02: `PrimeClusters` (Maynard–Tao in any progression, DeepMind's sieve on the tree's Bombieri–Vinogradov; join 1020)
- *the Weil form in a box: its gap and its massless limit.* Dec31: `WeilGap`
- *the primon gas: deep RH right of the line, the thermodynamic limit.* Dec31: `PrimonGas` · Jan01: `GasCharge` (the neutral gas's limit named; Hartnoll and Yang's waves as charged gases with no counterterm; the hole and the crystal as a neutral and a charged gas; the mean charge in the warm gas; every cyclotomic field as one neutral and `φ(N) − 1` charged gases; every number field as a gas, its value at `s = 1` the class number formula; the hole and the crystal as the gases of `ℚ(i)` and `ℚ(ω)`)
- *deep RH on the line: Conrad's condition, almost everywhere and smoothed; the truncated explicit formula.* Dec31: `DeepLine`

### Elliptic curves, abc and the arithmetic theorems

Rank, congruent numbers, abc and Beal, Ogg and Deuring, class numbers and `τ`. [The record](record/arithmetic.md)

**Math**

| proved | Lean |
|---|---|
| the order of `L(E, s)` at 1 is the rank, every curve over ℚ | `RH.DensityFunctional.weakBSD_rat` |
| the sign of the functional equation of `L(E, s)` is `(−1)^rank`, every curve over ℚ | `RH.DensityFunctional.sign_eq_neg_one_pow_rank` |
| the sharp explicit formula for every elliptic curve over ℚ; if `∏_{p≤x} N_p/p ~ C (log x)^r` then `r` is the rank (Goldfeld); the asymptotic is Kuo–Murty's `Σ Λ_E(n)/√n = o(√x log x)`, with nothing else assumed | `RH.DeepCentre.explicitFormula_curve`, `deepRHCentre_exponent`, `RH.CurveSatoTate.deepRHCentre_iff_conrad` |
| the Frobenius phases of every elliptic curve over ℚ are equidistributed in log windows for Haar measure on a full group (OpenAI's law, taken out of their rank proof); so the mean of `a_p²/p` is `1`, the prime number theorem for `Sym² E` | `RH.CurveSatoTate.curve_law`, `frobenius_law`, `second_moment`, `symSquarePNT` |
| every squarefree `n ≡ 5, 6, 7 mod 8` is a congruent number | `RH.CongruentNumber.isCongruent_of_mod_eight` |
| abc; over imaginary quadratic fields a second proof (`RH.NumberFieldAbc.relativeAbc_imagQuadratic_201`) | `RH.AbcRow.conjecture` |
| Ogg's theorem | `RH.OggTheorem.ogg` |
| `τ`'s tower over every `𝔽_{pⁿ}` | `RH.TowerShape.towerLefschetz` |
| the sign of the twin Frey curve is the parity of its rank | `RH.FreyChain.twinFrey_sign` |
| for odd `n` with `n(n + 2)` squarefree, `μ(n) μ(n + 2)` is the product of the twin Frey curve's local signs at its odd nodes | `RH.FreyChain.twin_parity_nodes` |
| at a prime dividing `Q` an odd number of times the epoch curve's Euler factor is `1`, additive reduction: rescaled by `ℓ^{k+1}` it is a Frey curve with all three roots `0` mod `ℓ` and `c₄ = ℓ²·unit`, so economical; at the end of an era these cusps become nodes and the primes of `P − Q` to an odd power become cusps | `RH.SpinningTop.epoch_ap_odd`, `economical_of_c₄`, `era_end_cusps` |
| the epoch curve at `2`, for `P`, `Q` odd: `a₂ = 1` if `32 ∣ P + Q` (split multiplicative), `−1` if `16 ∥ P + Q` (good, four points), `0` otherwise (additive); for `P` even with `16 ∤ P`, additive; the semistable model is `Y² + XY = X³ + 4βX² + βX`, `β = (P + Q)/(16Q)` | `RH.SpinningTop.two_odd`, `two_P_even`, `semistable_model` |
| the epoch curve at `2`, the rest: `16 ∣ P` and `Q = 2^v Q'` with `v` odd, `v = 2`, or `v ≥ 4` even and `PQ' ≡ 3 (mod 4)` are additive (`a₂ = 0`); `v = 4` with `PQ' = 4t + 1` is good, `a₂ = −1` or `1` by the parity of `t`; `v ≥ 6` even with `PQ' = 4t + 1` is multiplicative, split for `t` even; minimality from `Δ < 2¹²`, `c₄ = 64·unit` (no model has `c₄ ≡ 4 mod 8`), or Kraus's `c₆ ≡ 3 (mod 4)` | `RH.SpinningTop.two_P_16`, `two_Q_odd`, `two_Q_two`, `two_Q_even_add`, `two_Q_semistable`, `econ_kraus`, `econ_c4_64` |
| the factor at `2` of `EpochRootSign`: PARI's table `w₂E` is `−a₂` at every epoch multiplicative at `2` and `1` at every epoch good at `2`, proved from the Euler factors; `EpochRootSign` is equivalent to its form with `−a₂` and `1` there, so PARI's number is needed only where the reduction at `2` is additive | `RH.SpinningTop.w₂E_mult`, `w₂E_good`, `epochRootSignTwo_iff` |
| the factor at `2` at the additive classes as a rule in `v₂(P)`, `v₂(Q)`, `v₂(P + Q)` and the odd parts mod `8` (`χ = (−1/·)`): `P, Q` odd: `−1`, or `χ(P)χ((P + Q)')` at `4 ∥ P + Q`; `Q` odd, `P` even: `χ(P'Q)`, `1`, `1`, `−1` for `v₂(P) = 1, 2, 3, ≥ 4`; `Q` even: `χ(PQ')` for `v₂(Q)` odd, `−1` exactly at `PQ' ≡ 5 mod 8` for `v₂(Q) = 2`, `−1` for `v₂(Q) ≥ 4` even; proved equal to PARI's table; `EpochRootSign` restated with it | `RH.SpinningTop.w₂A`, `w₂E_add`, `w₂R`, `w₂R_eq`, `epochRootSignRule_iff` |
| `τ(p) ≠ 0` at every prime below `396156469247999` | `RH.LehmerClasses.lehmer_lt_396156469247999` |
| for every abelian variety over a number field the order of `L(A, s)` at `1` is the rank, and `Ш` is finite, on OpenAI's theorem | `RH.NumberFieldBSD.rank_eq_order`, `sha_finite` |

**The joins**

| proved | Lean |
|---|---|
| **every elliptic curve over ℚ is a charged gas of the primes right of its centre**: its two charges `e^{±iθ_p}` at a good prime and `t_p/√p, 0` at a bad one (Hasse), and `∏_{p≤x}(1 − t_p p^{−s} + d_p p^{−2s})^{−1} → L(E, s)` at every `Re s > 1`, with nothing taken off and no hypothesis; OpenAI's Euler product, stated for `Re s > 3/2`, converges down to the centre; any two charges of size at most one whose sum has square-root error do the same (join 881) | `RH.GasCharge.curve_gas`, `curve_euler_right`, `openai_euler_right`, `curve_charges`, `charged_euler` |
| **the density functional right of the line**: the product of the primes' densities at the angle `0`, in the order of the primes, tends for every odd Hecke wave with Ramanujan's bound and its zeros on the line to `L(ψ, σ)/ζ(2σ)` at every `σ > ½` (every wave, on constantterm/gln), and for every elliptic curve over ℚ to `L(E, σ + ½)/ζ(2σ)` times the bad primes' correction, nonzero, with no hypothesis; at `σ = ½` it is the centre's product `densityCentreProduct` (join 884) | `RH.GasCharge.wave_density_right`, `every_wave_density_right`, `curve_density_right`, `curveDensity_centre`, `density_eq` |
| **the photon's `+1` is the primon gas's counterterm**: the neutral condensate at the photon's point is the density of species at `s = 1`, `∏_{p ≤ x}(1 − 1/p) · e^{E_{x+1}(1)} → 1`, and the counterterm's pole `s/(s − 1)` is the photon's and the neutral channel's; for every elliptic curve over ℚ, with no hypothesis, the product of its densities at the centre is the counterterm over Birch and Swinnerton-Dyer's product, and under the deep form `∏ρ_p(½) (log x)^r e^{E(1)} → 1/C` (join 896) | `RH.GasCharge.photon_is_counterterm`, `mertens_is_counterterm`, `counterterm_is_photon_pole`, `centre_is_photon_over_bsd`, `rank_and_photon` |
| every angle group of a curve is full, with the Sato–Tate moment `1/4`; at every coupling the primes of every elliptic curve sample the one-link lattice law of its angle group | `RH.CurveSatoTate.angleGroup_full`, `curve_second_moment_join`, `curve_wilson` |
| a free spinning body is a Frey curve `A + B = C` with one term to each axis; Frobenius's sign tells the axis that flips (the tennis racket's) from the two that do not, at every prime `ℓ ≡ −1 (mod 4N)` | `RH.SpinningTop.on_curve`, `legs_add`, `frobenius_reads_stability` |
| a moving top with whole-number moments has an `L`-function; at a clear prime on the level of an axis its Euler factor is `1 − (reading·mo/p) X`: the racket's sign where the prime sees the spin as steady, the sign of the squared angular momentum where it sees the body move; off the levels a pure turn | `RH.SpinningTop.factor_mid`, `factor_mid_steady`, `factor_mid_moving`, `factor_turn`, `racket_in_factors` |
| the odd multiples of a rational spin's point, on the curve of its energy and angular momentum, are rational spins of the same level (Stoll's descent map); a spin whose point has infinite order has infinitely many partners, its odd multiples, and `L` of its curve vanishes at `1`; the point has infinite order when `2` divides `b y²` more often than `abc·en²·off a·off c`; the flip runs on the level `off b = 0` | `RH.SpinningTop.rational_spins`, `infinitely_many_spins`, `two_adic_racket`, `racket_level`, `top_123`, `flip_on_level`, `spins_on_motion` |
| for `0 < a < b < c` a motion off the middle level passes through every spin of its level or one of its two half-turns (the elliptic rotation of `HalfPeriod.lean`'s kept quantities reaches its whole ellipse); so a motion through a rational spin of infinite order passes through infinitely many rational spins | `RH.SpinningTop.motion_reaches`, `Motion.angle`, `motion_meets_partners`, `top_123_motion` |
| the circle and the handle: a moving body's Frobenius is on Ramanujan's circle `|α| = √p`; over `ℝ` the node of the middle axis is the line `ℝˣ` of boosts and the nodes of the two stable axes are circles in `ℂ`; at `ℓ ≡ −1 (mod 4N)` Frobenius's sign is `+1` at the line, `−1` at the circles | `RH.SpinningTop.circle_and_handle`, `real_node_circle` |
| the handle's gap is the tree's gap: a moving top's trace is `2√ℓ cos θ` (a turn), the handle's pair has trace `ℓ + 1 = 2√ℓ cosh η` (a boost), and `(ℓ + 1) − λ = 2√ℓ(cosh η − cos θ) ≥ (√ℓ − 1)²`, `RH.BoostRotation`'s gap at strong coupling | `RH.SpinningTop.handle_gap` |
| the handle is the Kerr hole of the prime: its pair is the horizons `ℓ/2`, `½` (ratio `ℓ`), the flip's rapidity is `½ log(r₊/r₋)`, and a moving body's gap to it is `4(M − a cos θ) ≥ 4(M − a) = (√ℓ − 1)²`, four times the mass above extremality | `RH.SpinningTop.handle_is_kerr` |
| the Bianchi II bounce moves the holes: on the epoch's curve `u ↦ u − 1` closes the handles (`a_ℓ = 1`) at the primes of `P + Q`, makes every prime of the kept number `P` a handle (out of a circle when `ℓ ≡ 3 mod 4`), and opens nodes `(−1/ℓ)` at the primes of `P − Q`; each handle is the Kerr hole of `ℓ` | `RH.SpinningTop.bounce_moves_holes` |
| the bounce at the end of an era, `P/Q ↦ Q/(P − Q)`: the holes of `P + Q` close and the primes of `P` become handles as inside an era, but the denominator changes, so the old cusps (primes of `Q`) become nodes `(−1/ℓ)` and the primes of `P − Q` become the new cusps | `RH.SpinningTop.era_end_moves_holes` |
| the tennis racket is a qubit: the body's three half-turns, the Pauli matrices up to phase and the epoch curve's three points of order `2` are one Klein group over the axes; the commutator is the tree's `sympForm`, the three Lagrangians are the stabilizer states; `S` is a shift of the curve over `ℚ`, `H` the twist by `−1`; the half-turns with the cycle of the axes generate the 24 Hurwitz units, the turns of the one node at `2`; the racket's `H` is the circuits' gate, OpenAI's code transform on every qubit | `RH.SpinningTop.Qubit.two_torsion_toPt`, `pauli_comm_symp`, `lagrangian_iff`, `hurwitz_from_racket`, `code_is_racket_hadamard` |
| OpenAI's rank circuits (`Spectral.Exterior.circuit`: integer vectors with a target and a diagonal Gram, filled by four squares) are turned into circuits by every integral turn of the racket's quaternions: the 8 Paulis on the left, the half-turns and the cycle of the axes by conjugation; four squares are the quaternion norm (Euler's identity) | `RH.SpinningTop.Qubit.circuit_turn`, `racket_turns_circuits`, `gram_turn`, `lmat_euler` |
| in the price of the RH proof (`RH.CircuitPrice`) one racket is free: its half-turns, Hadamard and phase gate are integral at every place, so a circuit of them costs nothing and never entangles two rackets; the circuits' controlled NOT is the controlled half-turn of two rackets, and it entangles them for exactly one wire | `RH.SpinningTop.Qubit.racket_circuit_free`, `racket_no_bell`, `cnot_is_controlled_halfTurn`, `two_rackets_bell` |

**Physics**

| proved | Lean |
|---|---|
| two spherical tops coupled spin to spin (`λ z z'`) turn each other about the third axis, the only motion; at `λ s t = π/2` the second top has made a quarter turn, its direction set by the first's spin, so the two outcomes are a half-turn apart: the controlled half-turn derived from mechanics; quantum mechanically `Z ⊗ Z` at a quarter turn, the controlled `Z` up to free gates, one wire; its Boltzmann operator `e^{βJ Z⊗Z}` gives the tree's Lee–Yang two-spin `isingZ`, zeros on `|z| = 1`, and at imaginary `β` the gate | `RH.SpinningTop.Qubit.coupled_unique`, `coupled_controlled_halfTurn`, `ising_quarter`, `cz_to_cnot`, `ising_two_spins`, `coupled_leeYang`, `boltzmann_imaginary` |
| two tops with any moments coupled by `λ L₃ M₃`: uncoupled they are the tree's `Motion`; energy and spin sizes conserved; the racket's flip of the first top (half-turn about its first axis) reverses the coupling; for tops symmetric about the coupled axis the controlled half-turn holds exactly at every moment | `RH.SpinningTop.Qubit.free_is_motion`, `energy_const`, `flip_reverses_coupling`, `axisym_unique`, `axisym_controlled_halfTurn` |
| two coupled rackets with all moments different: steady rotations about the coupled axis; held steady, the second racket makes the first a gyrostat (rotor `λ s' L₃`, energy and spin conserved); linearized, the middle-axis spin that flips alone (`αβ > 0`, growth) is stable past `λ s' > (p − r) s` (`αβ < 0`, an ellipse); two rackets past both thresholds stop each other's flip | `RH.SpinningTop.Qubit.partner_on_axis`, `gyrostat_energy`, `lin_bounded`, `lin_grows`, `free_flip_unstable`, `partner_stops_flip`, `mutual_stop` |
| the partner stops the flip nonlinearly: from the gyrostat's energy and Casimir, `V = ½(r+k−p)L₁² + ½(r+k−q)L₂² + ½k(L₃−s)²` is conserved, definite past `k > p − r` (the partner's `λ s' > (p − r) s`), so the steady spin about the middle axis is Lyapunov stable | `RH.SpinningTop.Qubit.lyapunov_conserved`, `casimir_stops_flip`, `casimir_stable`, `racket_in_field_stable` |

**Folders**
- *Birch and Swinnerton-Dyer, ranks, densities.* Dec19: `MordellWeil` · Dec20: `BsdRank` · Dec24: `DensityFunctional` · Dec25: `CurveZeta` · Dec26: `CurveExplicit` · Dec28: `DensityFabric` · Dec29: `StrongBSD` · Jan01: `TowerStitch` (thesis chapter 9 on the shtuka at every level: the gap is the photon hole's `4(M − a)`, `T_(q^m)` is a grating of `m + 1` slits, `|T_(q^m)| ≤ d(q^m)√(q^m)`; join 939), `DensityShtuka` (density functional theory on the shtuka: each cusp mode's density, Hohenberg–Kohn, and the Kohn–Sham density's first moment is the trace; join 934; `Family`: the density at one radius fixes the share of every Satake root of the cusp modes, with `ShortCounts`; join 954; `Forms`: every cusp mode is an eigenvalue of `T_ℓ` on `S₂(Γ₀(p))`, with `JLEveryLevel`; join 962; `ClassNumbers`: the first moment is `Σ_(s² ≤ 4ℓ) H_p(4ℓ − s²)` less the photon, by Čerednik–Drinfeld and Eichler's trace formula; join 975; `SecondMoment`: the second harmonic is Eichler's sum at `ℓ²` plus `ℓ h`; join 998), `DensityStitch` (the Kohn–Sham interaction of two primes read by the twin link; the primon gas's warm state on gravity's clock; the 4D flux code as a stabilizer code of distance `L²`; join 868), `DeepCentre`, `CurveSatoTate` (OpenAI's Frobenius law for every curve; the prime number theorem for `Sym² E`; join 843), `GasCharge` (every curve's Euler product right of the centre, as a charged gas; the density functional right of the line; the photon's `+1` as the counterterm; joins 881, 884, 896)
- *congruent numbers.* Dec25: `CongruentNumbers`, `GaussianFrobenius`, `TwoClassGenus` · Jan01: `EpochTwist` (21 by OpenAI's point on the Schwarzschild epoch; the twist a half-turn of Frobenius)
- *abc, Beal, Frey curves.* Dec14: `AbcEffective`, `AbcFormalConjectures`, `AbcRow`, `AbcSubspace`, `BealBridge`, `FreyCollapse`, `FreyStitch` · Dec24: `FourRows` · Dec25: `AlpogeP05Bridge`, `InputJoins`, `NumberFieldAbc` · Dec29: `FormalConjectures` · Dec30: `FreyChain` · Dec31: `SpinningTop` (the tennis racket; the Bianchi II bounce; Myers–Perry)
- *Ogg, Deuring, supersingular curves.* Dec14: `CMCorners`, `OggShtuka` · Dec23: `DeuringBridge` · Dec24: `EisensteinTorus`, `IcosianStitch`, `OggTheorem`, `TwistHasse` · Dec28: `SqrtNegSeven` · Dec29: `DeuringCount`, `DeuringQ`, `SupersingularQ`
- *class numbers, trace formulas, `τ`.* Dec24: `LehmerClasses` · Dec29: `EichlerSelberg`, `EichlerSelbergLevel`, `HurwitzP2`, `LehmerMahler`, `TowerShape`, `WeilES`

### Hodge classes, Frobenius and purity

The Weil conjectures and what they give, Hodge classes, synthetic cohomology, `GL_n`. [The record](record/hodge-and-frobenius.md)

**Math**

| proved | Lean |
|---|---|
| the Weil conjectures, every dimension | `RH.WeilDischarge.weilConjectures` |
| Lang–Weil with the Betti numbers as its constant | `RH.WeilRH.langWeil` |
| Deligne's bound for `τ` from Weil II and the tower | `RH.RamanujanTau.ramanujan_tau_of_towerLefschetz` |
| Deligne's bound for every eigenform, from constantterm/gln | `RH.GLnGalois.deligneBound_of_gln` |
| Langlands reciprocity for `GL_n`, every rank and number field, on constantterm/gln | `RH.GLnGalois.reciprocity` |
| every symmetric power of an elliptic curve is automorphic, over every number field, on the same | `RH.GLnGalois.curve_symPow_automorphic` |
| every symmetric power of every odd Hecke wave is one cusp form on `GL_{m+1}` over `ℚ`, unramified at every prime, on the same | `RH.WavePowers.wave_powers` |
| a character of `ℚ` of finite order, ramified nowhere, is trivial | `RH.DistinctWaves.rat_trivial` |
| the integers as a flow: closed orbits the primes, eigenvalues the tones of the modular surface | `RH.MeetIntegers.orbits_and_tones` |
| the length where two pieces of the integers cross is OpenAI's Euler characteristic, polarised | `RH.MeetIntegers.meetLen_eq_polar_unconditional` |
| the shtuka's degree is the total length of the closed orbits at its legs, and their prime measure | `RH.MeetIntegers.degree_eq_length`, `degree_eq_measure` |
| the scaling flow on the subgroups `x R` of `ℝ`: its closed orbits are exactly the primes, with lengths `log p`, and their product is `ζ` | `RH.MeetIntegers.closed_iff`, `scaling_product` |
| the map from the closed orbits of the integers to it, one to one and forced; a leg of the shtuka is one turn round the orbit | `RH.MeetIntegers.OrbitSystem.map_unique`, `leg_is_one_turn` |
| the Arakelov degree of lattices obeys constantterm/gln's `Degrees` (twist, exactness, the product formula); the shtuka's `degChange` is the change of Arakelov degree; the flow's time is minus the degree, and Riemann–Roch holds at every time | `RH.MeetIntegers.ArakelovDegrees.arDeg_twist`, `integral_order_nat`, `arDeg_modification`, `rr_flow`; `RH.MeetIntegers.ArakelovTime.degree_is_time` |
| Beal's flag, the rank's common quotient and abc's Frey lattice, the closing steps of three proofs, are changes of Arakelov degree of lattices of `ℝⁿ` | `RH.MeetIntegers.IntegerLegs.degChange_eq_arDeg`, `flag_arakelov`, `quot_arakelov`, `frey_arakelov` |
| the product formula of OpenAI's proof for the zeros, over `ℚ`: what a tensor loses at the primes is at most minus the Arakelov degree of its line; for a whole-number factor the two are equal (`Vendor/Whole/Jan01/ZerosBalance`) | `RH.ZerosBalance.zeros_arakelov`, `scalar_balance`, `four_arakelov` |
| the same over every number field `K`: the line `𝓞_K · T` is a lattice of the mixed space, stretched at each infinite place by the length of `T`; its Arakelov degree is `−[K : ℚ] · arch T`, and for `a ∈ Kˣ` the prices lost at all finite places are `log |N(a)| / [K : ℚ]`, the degree lost | `RH.ZerosBalance.Fields.lineDeg_eq`, `zeros_arakelov_field`, `field_balance`, `four_arakelov_field` |
| the shtuka's balance at `∞`, the zeros' price balance over every number field and the product formula are Gauss's law (`RH.ClosedSums.current_iff`) on the star of the legs and `∞`, with the same law for colour and the Gowdy momentum; the current on each leg is its change | `RH.ZerosBalance.Gauss.shtuka_gauss`, `shtuka_current`, `zeros_gauss`, `divisor_gauss`, `one_law` |
| on a Hecke network of lattice classes the degree is a potential: each step's change with `∞` is a difference of degrees (Kirchhoff, Gauss); without `∞` the finite changes round a loop add to the flux `(n/2) Σ log c`, zero for Kneser's steps and `−2 log q` for the Čerednik–Drinfeld shift, which has no finite potential | `RH.ZerosBalance.Hecke.voltage`, `kirchhoff`, `gauss`, `finite_flux`, `no_finite_potential`, `kneser_no_flux`, `supersingular_loops` |
| the supersingular network at `11` as lattices: the maximal order of `ℍ(−1, −11)` and a right ideal of norm `2` that is not principal, six ideal arrows at `2` (Brandt matrix `[[1, 2], [3, 0]]`); the degree is a potential with `∞`, and the finite changes have none on the two classes | `RH.ZerosBalance.Eleven.two_classes`, `brandt`, `deg_diff`, `eleven` |
| the six arrows at `2` are all the right ideals strictly between `2 I_x` and `I_x`, each once: the Brandt matrix counts them exactly | `RH.ZerosBalance.Eleven.classify`, `arrows_distinct`, `exhaustive` |
| the two classes at `11` are the supersingular curves `j = 1728`, `j = 0`: `Φ₂` mod `11`, FLT's supersingular Hecke matrix at `2` equal to the lattice arrows, the matching forced | `RH.ZerosBalance.Curves.fibre_sj`, `hecke_entry`, `classes_are_curves`, `matching_unique` |
| the same at `ℓ = 3`: eight ideal arrows of index `9`, all of them, Brandt matrix `[[2, 2], [3, 1]]`, FLT's `3`-isogenies through `Φ₃` mod `11`, with the matching found at `2` | `RH.ZerosBalance.Eleven.exhaustive3`, `three_no_potential`; `RH.ZerosBalance.Curves.classes_are_curves3` |
| `End(E) ≅ O` for every curve with `j = 1728` in characteristic `11`: FLT's Deuring and Čerednik–Drinfeld, the place fixed by the Brandt diagonal `4/4` from the counts of `O` | `RH.ZerosBalance.Deuring.diag_one`, `end_eq_O` |
| `End(E) ≅ O_L(I)` for every curve with `j = 0` in characteristic `11`, `I` the non-principal ideal of the network: `I = B ∩ x Ô`, its order of the class is its left order by maximality | `RH.ZerosBalance.Deuring.conj_eq_leftOrder`, `mk_ne_one`, `end_eq_leftOrder` |
| `O_L(I) = ⟨−½ + ¼i − ¼k, −1, −½ + i + ½j, 2i⟩` with exactly six units, the automorphisms of `j = 0`; both endomorphism theorems over the residue field of any place of `ℚ̄` over `11`, every instance derived | `RH.ZerosBalance.Deuring.leftOrder_eq_span`, `units_iff`, `end_1728`, `end_0`, `two_curves` |
| `End(E) ≅ Lam1 m` for every curve with `j = 1728` at every prime `p = 4m + 3 ≥ 7`: its quarter turn and Frobenius give `i`, `j` in the order, and a maximal order of `ℍ(−1, −p)` containing `i`, `j` is `Lam1 m` or its image under `j ↦ k` | `RH.ZerosBalance.Inert.classify`, `end_eq_Lam1` |
| the `ℓ`-Hecke network of the class set of every maximal order ramified at `p`, every `ℓ ≠ p`, on the lattices `B ∩ xΛ̂` and FLT's arrows: with `∞` a leg the degree is a potential, every arrow loses degree at its finite leg, and the finite changes have no potential | `RH.ZerosBalance.Network.net`, `no_finite_potential`, `ss_network` |
| the leg at infinity as the field of bodies in Einstein's exact equations: bodies at the roots of a whole polynomial, the difference of their field between two whole numbers is 8 times the change of degree at the primes, the energy between two constellations is paid at the primes of the resultant, and a ring of `N` bodies reads `Λ(N)` (join 1028) | `RH.NightSpace.WholeNumbers.field_difference`, `between_eq`, `free_iff`, `ring_reads_prime_powers` |
| the one quadratic `X² − λX + q` under its names: the two Frobenius roots of a curve are twice the two complex horizons of its Kerr hole, and the definitions of the holes, of Hecke's quadratic and of the Frobenius polynomial are joined (join 1032) | `RH.NightMatter.OneQuadratic.frobenius_is_horizon`, `curve_horizons` |
| the field of one body in space and on the tree of a prime is one family: `a + b/r^(n−2)` in every dimension from three up, `a + b/q^k` after `k` of Hecke's steps, and nothing else; a step is a factor `q` in distance in three dimensions and `√q` in four (join 1041) | `RH.NightSpace.RadialField.radial_space`, `radial_tree`, `tree_from_space`, `one_fall` |
| the four closing steps (zeros, rank, Beal, abc) as the position of one Arakelov change `Δ` against one leg height `ρ` on one object, a modification of `ℤⁿ` read at `∞`: abc below `(6 + ε)ρ`, perfect powers at or above `6ρ` and excluded, the rank and the flag on their exponents, the zeros' drop below `−Δ` | `RH.ZerosBalance.Closing.closing_steps` |
| OpenAI's and Alpöge's proofs run on one engine: OpenAI's `NoCrossing` gives Alpöge's crossing bound `w026558`, the theorem all 56 of his targets reach, and from it his model with his product formula `w626813`; OpenAI's cold price has its own product formula | `RH.ZerosBalance.Prices.w026558_openai`, `alpoge_model_of_openai`, `openai_feeds_alpoge` |
| every point of the scaling flow is a set of primes: none, a free line; one, a loop; more, an orbit that comes back without closing. The line of `ℤ` lies over every loop | `RH.MeetIntegers.subringEquiv`, `dense_iff`, `line_to_loop` |
| the line is equidistributed over the loops of two primes, and of any finite set on OpenAI's independence of the logarithms of the primes | `RH.MeetIntegers.two_loops`, `all_loops` |
| the zeros of `ζ` are the poles, less the infinite place, less the returns of the line to the loops | `RH.MeetIntegers.zeros_from_returns` |
| the trace formula of the line: constantterm/gln's flow, whose time is the line's, has the zeros as its notes with their multiplicities, and its notes are the poles less the infinite place less the returns | `RH.MeetIntegers.flow_trace`, `note_on_line`, `count_eq` |
| one space for both sides: on functions on the points of the scaling flow, the loops are the Euler factors of the line's function, and left of `1` the notes it loses are exactly the zeros of `ζ`; no hypothesis | `RH.MeetIntegers.one_space`, `notes_kill_iff`, `note_lineSum_all` |
| the zeros as eigenvalues: with RH the Weil form is the squared norm of a Hilbert space, positive definite on windows, and a unitary flow on it has exactly the zeros as eigenvalues | `RH.MeetIntegers.norm_sq_toH`, `weilForm_definite`, `eigen_iff` |
| the windows are dense in the mirror-symmetric part of that space, not in all of it, and with the flow in all of it: it is the flow-invariant completion of the Weil form | `RH.MeetIntegers.dense_even`, `not_dense`, `cyclic` |
| the flow is the translation of the line: on all test functions, translating by `t` is the flow for the time `t`; the form is translation invariant, and the translates of the windows are dense | `RH.MeetIntegers.toF_translate`, `norm_toF_translate`, `translates_dense` |
| the geometric side for every test function: its squared length is the Weil distribution of its overlap with itself | `RH.MeetIntegers.geometric_side`, `geometric_side_explicit`, `mult_eq_zeroMult` |
| the zeros of every Dirichlet `L`-function with `χ ≠ 1` as the eigenvalues of a unitary flow, and an antiunitary map from the space of `χ` to that of `χ̄` that takes `½ + il` to `½ − il` (one coordinate for each zero; multiplicities not yet) | `RH.MeetIntegers.DirichletZeros.eigen_iff`, `conjc_turnc`, `conjc_eigen` |
| the space of the zeros is quaternionic: `J² = −1`, commuting with the flow, pairing `γ` with `−γ` | `RH.MeetIntegers.Quaternion.quat_quat`, `quat_turn`, `quat_eigen` |
| one space carrying both sides: on the test functions of the line of `ℤ`, the translation's notes are the zeros, and one length is the sum over them and the poles less the returns of the line to its loops plus the infinite place | `RH.MeetIntegers.one_space_both`, `primeSum_eq_returns` |
| every rational Hodge class on the powers of an elliptic curve comes from divisors | `RH.CMTorus.HodgeRing.hodge_classes_generated_by_divisors_all` |
| a self-adjoint operator whose eigenvalues are the zeros of `ζ` | `RH.SyntheticRR.zeros_iff_eigenvalue_sac` |

**The joins**

| proved | Lean |
|---|---|
| two different odd waves have different `\|a_p\|` at infinitely many primes, so different waves are independent plaquettes, on the same | `RH.DistinctWaves.apart_of_not_proportional`, `distinct_waves_independent` |
| Loeffler's form over `ℚ(√−7)` has the whole of `SU(3)`, on the same and on his published form | `RH.SU3Form.loeffler_image` |
| the Frobenius angles of every odd Hecke wave, weighted by Wilson's weight, sample the one-link law of SU(2) at every coupling, on constantterm/gln | `RH.GLnGalois.wilson_of_wave` |

**Physics**

| proved | Lean |
|---|---|
| Wilson's area law for SU(2) in two dimensions, at every coupling, from the Hecke eigenvalues of distinct waves, on constantterm/gln | `RH.DistinctWaves.area_law_from_the_billiard` |

**Folders**
- *Hodge classes.* Dec27: `CMTorus`
- *the Weil conjectures and `τ`.* Dec27: `WeilCurves` · Dec28: `FrobeniusCount`, `OneFrobenius`, `PhaseJoin`, `TauSheaf`, `WeilDischarge`, `WeilRoots` · Dec29: `KleinCount`, `RamanujanTau`, `Sym10Weil`, `SymPower`, `TauWeilII`, `WeilFamily`, `WeilHodge`, `WeilModel`, `WeilRH`, `WeilShtuka`, `WeilSums`
- *synthetic cohomology and Hilbert–Pólya.* Dec27: `SyntheticRR`
- *`GL_n`.* Dec27: `GLnPolarized` · Dec29: `GLnGalois` · Dec31: `GLnSatoTate`, `GLnRoots`, `GLnLanglands`, `WavePowers` (every symmetric power of a wave is one cusp form, and so is every product of two different waves), `GLnHasseWeil`, `SU3Form`, `MeetIntegers`, `DistinctWaves`, `HeckeLine` (every unitary Hecke character, named), `VarietyZeros` (Hasse–Weil for every smooth proper variety, named) · Jan01: `HeckeLegs` (the Hecke polynomial as one area form, legs moved one at a time), `KummerPhoton` (the photon is the split Kummer extension), `OpenAILanglands` (OpenAI's grand RH, Langlands group, generalized Ramanujan, functoriality, strong Artin, named), `OpenAIBlochKato`, `OpenAIGalois` (Bloch–Kato, weight–monodromy, Fontaine–Mazur, Galois reciprocity, named), `SmallOpen`, `CuspBridge` (gln's cusps are OpenAI's; the Rankin–Selberg zeros of any two waves, `wave_pair`), `GLnSelberg` (Selberg's ¼ at every level, on gln)

### The step and the shtuka over ℚ

The one object: a lattice changed at a prime, its quadratic, its charge, and one object over all places. [The record](record/the-step.md)

**Math**

| proved | Lean |
|---|---|
| the candidate shtuka, met with nothing assumed up the doubling ladder | `RH.HurwitzShtuka.doubling_run` |
| the glue as one object over every prime and infinity, its unconditional part | `RH.GlobalShtuka.unconditional` |
| any finite set of primes as the legs of one modification; even unimodular at every rank, `E8` again at rank 8 | `RH.EveryLeg.e8Every`, `rungMany_evenUnimodular`, `rungMany_eight` |
| rank 16 from the neighbour count `CountCL` alone | `RH.GLnGalois.rank16_of_gln` |
| `CountCL` is the Hecke relation of one Siegel form | `RH.EichlerProof.countCL_iff_schottkyEigen` |
| the whole shtuka picture of the rank-16 lattices from their neighbour counts, on gln's Deligne bound | `RH.TreeStitch.LinksGlnCounts.shtuka_picture_of_counts` |
| `CountCL` is Chenevier–Lannes's Théorème V.2.2, published: the shtuka picture of rank 16 on gln, Chenevier–Lannes and Lehmer | `RH.TreeStitch.ChenevierLannes.shtuka_picture_of_published` |
| fifteen of the picture's sixteen fields at rank 16, with no Lehmer hypothesis; the picture is those and the phases | `RH.TreeStitch.PictureButPhases.picture_but_phases_of_published`, `shtukaPicture_iff` |
| rank 24: the Frobenius equation of the Niemeier genus on gln, Weissauer and Chenevier–Lannes's Théorème E; seven constituents built here | `RH.TreeStitch.Rank24Gln.globalHolonomy_rank24_of_published` |
| rank 32: every eigen-system a genus's theta series sees, on gln's representation of `E₄Δ`; the Siegel side is left | `RH.TreeStitch.Rank32Gln.rank32_visible_holonomy_of_gln`, `globalHolonomy_rank32_of_gln` |

**The joins**

| proved | Lean |
|---|---|
| the crystal grows in cuboctahedra of `(10n³ + 15n² + 11n + 3)/3` places, `10k² + 2` in layer `k`, for every size (join 1069) | `RH.NightSpace.CrystalGrowth.count`, `shell` |
| the balls of the crystal about a place hold 1, 13, 19, 43, 55, 79, 87, 135, 141, 177 places, and never 137 or 144 (join 1070; the derivation of `α` does not use the count of a ball) | `RH.NightSpace.CrystalBalls.first_balls`, `never` |
| each of the two shells of 120 roots in the four-dimensional shadow of `E₈` is by itself the same in every direction, to the fourth power (join 1072) | `RH.NightSpace.OneShell.second`, `fourth`, `no_direction` |
| for `λ² ≥ 4q` the roots of `X² − λX + q` are twice the horizon radii of the Kerr hole of mass `λ/4` and spin `√q/2` | `RH.RhoDelta.hole_frobenius` |
| two `p`-neighbouring even lattices are one lattice after a hyperbolic plane is added, where the step is a Lorentz boost | `RH.D16Rung.map_nbrIso` |
| every rational speed below light is one combination of prime boosts, the speeds `(p² − 1)/(p² + 1)` of all the primes multiply to `2/5`, and in `ℚ(√5)` the boosts are `φ` and the primes of `ℤ[φ]`, each speed in one way | `RH.PrimeSpeeds.rational_speed`, `prime_speeds`, `Golden.golden_speed` |
| the crystal's net flow of six forward and one back is `5/7`, the speed of 6; a walk with `q + 1` neighbours and no closed loop has the speed `(q − 1)/(q + 1)`, and the walk on the crystal's twelve steps comes to rest | `RH.PrimeSpeeds.Crystal.crystal_flow`, `walk_speed`, `crystal_stops` |
| Hecke's operator over `p + 1`, used `n` times, is a walk on the covers whose mean distance over `n` goes to `(p − 1)/(p + 1)`; Ramanujan's bound says that a step leaves of a wave at most `√(1 − v²)`, `v` that speed | `RH.PrimeSpeeds.Network.hecke_walk`, `hecke_speed`, `ramanujan_iff_dilation` |
| the speeds of `p^s` over all the primes multiply to the share of the whole numbers with an even number of prime factors less that with an odd one, at the weight `n^(−s)`: `7/10` and `3/10` at `1/n²`, even at the pole of `ζ` | `RH.PrimeSpeeds.Parity.speeds_are_parity`, `seven_tenths`, `balance` |
| the readings of the speed as theorems: the prime's Kerr hole, the Wick angle, Kramers–Wannier, the covers of a Gowdy universe as Hecke's walk, and at every prime level the supersingular walk's time dilation `1 − spd(ℓ)²` with no hypothesis | `RH.PrimeSpeeds.Joins.kerr_speed`, `wick_speed`, `duality_speed`, `universe_step`, `supersingular_dilation` |
| even less odd up to `N`, with no weight, is at most `C N^(½+ε)`, from the tree's Mertens bound; half the whole numbers have an even number of prime factors | `RH.PrimeSpeeds.Count.count_sqrt`, `half` |
| the crystal has no diode: along every axis as many of its twelve neighbours lie ahead as behind, so none splits them six to one; along `[111]` it is three, a hexagon of six, three; six to one is forced only with seven neighbours and no closed loop, where the walk goes out at `5/7` | `RH.PrimeSpeeds.Diode.no_diode`, `time_axis`, `first_shell`, `second_shell`, `six_one_on_a_tree` |
| a spin does not make the diode: it is unchanged by the crystal's inversion, so any rule it keeps has no drift, and the Kerr metric is the same at both poles; a push along the axis drifts, and six to one is the push with Doppler factor six, net flow `5/7 = spd 6` | `RH.PrimeSpeeds.Diode.spin_even`, `no_drift`, `push_drifts`, `six_one_push`, `kerr_up_down`, `push_is_boost` |
| the amplituhedron of a segment with its ends at the two light rays is the space of speeds: its brackets are `1 ± v`, positivity is `|v| < 1`, its canonical form is `2 dη`, and the primes sit at `log p` | `RH.PrimeSpeeds.Segment.brackets`, `positive_iff`, `canonical_form`, `prime_coordinates` |
| in the Taylor expansion of a hop over an `n`-fold star, below the order `n` the star is a circle; an even star (square, hexagon) never has an odd term, so never tells ahead from behind; an odd star first has one at its order, the pentagon `(5/16) cos 5θ` at the fifth | `RH.PrimeSpeeds.Star.mom_eq`, `even_circle`, `odd_vanish`, `odd_first`, `pentagon` |
| the product of the primes' speeds over a finite set `S` is `(E − O)/(E + O)`, the speed of the Grassmannian's even levels over its odd ones, and at `s = 2` it tends to `2/5` | `RH.PrimeSpeeds.Levels.speeds_levels`, `speeds_levels_spd`, `levels_two_fifths` |
| the colour morph on the shtuka: under the Cayley map the crystal's transfer equation `f + 1/f = 8/s` is the Ihara circle `c(f)² = 1/q` of `T_q`, `q = (4 + s)/(4 − s)`, and as a boost it is Einstein's addition `spd √q ⊕ spd √q = spd q`; the step times `q − 1` is the Ramanujan floor, so the supersingular tower's `T₃` floor is twice the slow step of the `SU(3)` crystal and its `T₂` floor the step of the `SU(2)` end; at 167 every cusp eigenvalue of `B₂(167)`, the network α is read from, lies at least that step below the photon | `RH.CrystalMorph.recursion_iff_circle`, `step_is_speed`, `step_floor`, `tower_floor_is_step`, `slow_links_are_T3_floor`, `su2_end_is_T2_floor`, `alpha_spectrum_crystal`, `morph_ends_on_shtuka` |
| the compression from rank 32 down to `E₈`: going up eight ranks the photon is boosted by `ε⁴`, the theta series is multiplied by `Θ_E₈ = E₄`, and from 24 to 32 the extremal series is `Θ_E₈ Θ_Λ` less the 240 roots; the crystal's step at the photon's outer rung is the speed of its centre mode and gains `spd(p⁴)` at each step; the 240 roots are the root set of α's derivation and the base `6σ₂ − 4H` of its digits; Ramanujan's band `|λ| ≤ 2√q` is `(q − 1) f ≤ q + 1 − λ ≤ (q − 1)/f`, `f` the crystal's step; at rank 8 only the photon | `RH.CrystalMorph.photon_step`, `step_compress`, `alpha_base_is_compression_roots`, `band_is_crystal_roots`, `alpha_network_band`, `compression_to_e8` |

**Physics**

| proved | Lean |
|---|---|
| gravity as the double copy of electromagnetism (the double copy is cited): the rapidity doubles, which on the step at `q` is `T_{q²} − q`; gravity's step decays faster, and its gap is at least `(q − 1)²` | `RH.DoubleCopy.gravity_eq_hecke`, `gravity_decays_faster`, `gravity_gap_ge` |

**Folders**
- *the shtuka.* Dec13: `RhoDelta`, `ShtukaRungs` · Dec14: `AbsoluteShtuka`, `CdBalance`, `GaussianShtuka`, `MassCongruence`, `ShtukaMassLaw`, `ShtukaThree` · Dec15: `CdData`, `FamilyNodes`, `GlobalShtuka`, `HurwitzShtuka` · Dec16: `OctavianLift`, `ShtukaRH` · Dec17: `GaussianLadder` · Dec24: `SpectralShtuka` · Dec25: `IcosianEveryLevel`, `RungPrice` · Dec31: `EveryLeg` · Jan01: `PlaneSeven` (at the `−7` cell the kernel ideal of the Frobenius at 167 is `π O`, generated by the Frobenius itself, `shtuka_ideal`, `frobenius_is_pi`; conjugation by it is the Frobenius of `O/πO = 𝔽_{167²}`, `residue_frobenius`), `GasCharge` (the `ℤ²` rung is the gas of `ℚ(i)`, `d₁(p)` its Frobenius trace; the rungs `⊕ ε^{e j}` are shifted neutral gases; join 915)
- *rank 16: holonomy, shells.* Dec13: `Rank16Holonomy` · Dec14: `ShellDoor` · Dec15: `ShellInertia` · Dec25: `ShellTwoAdic`
- *boost, charge, the quadratic, joins across subjects.* Dec13: `BoostRotation`, `ExchangeCoupling`, `PhaseIndependence` · Dec14: `DoubleCopy`, `Exchange167`, `FrobeniusCouplings`, `LucasDiophantine`, `PrimonAverage`, `TensorPhysics` · Dec19: `HeckeDimension` · Dec23: `ChemicalPotential` · Dec24: `FieldLines`, `InversionPath`, `PlaneJoins`, `SixteenEuler` · Dec25: `BoostCyclotomic`, `PictureJoins`, `ThresholdJoins` · Dec26: `DoublingJulia` · Dec27: `HalfBalance` · Dec28: `PotentialJoin` · Dec30: `OneRule`, `TreeStitch` (copies tied to the proofs of their inputs, one object across folders; `dag/plans/2026-12-30_tree_stitch.md`)
- *the primes as boosts.* Jan01: `PrimeSpeeds` (the speed `(n − 1)/(n + 1)` of a number: rational speeds, the product `2/5`, the recoil of light, `φ` beside the primes, the crystal's net flow `5/7` and the walk's speed, Hecke's operator as that walk, the product of the speeds as even less odd, the joins, and the count up to `N` from the Mertens bound, the crystal without a diode, and the push it would need)

### Lattices, codes and sphere packing

Even unimodular lattices, their neighbours, codes, E₈ and Leech, icosians. [The record](record/lattices-and-codes.md)

**Math**

| proved | Lean |
|---|---|
| the even unimodular lattices of rank 24; rank 8 `RH.WittEight.mordellRank8`, rank 16 `RH.WittSixteen.wittRank16` | `RH.NiemeierClasses.niemeier` |
| binary codes strictly below the McEliece–Rodemich–Rumsey–Welch bound at every `δ`; kissing numbers at most `2^(0.39661 n)` (OpenAI's proof, compiled whole) | `MetricCodes.Johnson.main_binary_theorem`, `MetricCodes.Spherical.HigherHierarchy.NumericalMaximum.eventually_kissingNumber_lt_published` |
| the densest packings in dimensions 8 and 24 (`spherePackingConstant_twentyFour`) | `RH.PackingJoins.spherePackingConstant_eight` |
| E₈ is the only extremal lattice in `ℝ⁸`, Leech in `ℝ²⁴` (`min_two_iff_leech`) | `RH.HermiteJoin.e8_extremal_iff` |
| `ℤ²`, `D₄`, `E₈` and Barnes–Wall 16, 32 are one lattice doubled four times | `RH.DoublingLadder.doubling_ladder` |
| the rank-16 walk has a gap at every prime | `RH.D16Rung.massGap_lattices_every_prime` |
| `120 σ_K(ν)` icosians of norm `ν` | `RH.GoldenLadder.count_tp` |
| the primes at rank 8 are `2, 3, 5` (`240`), at rank 24 `2, 3, 5, 7, 13` (`65520`); E₈'s exponents are `1` and seven primes | `RH.RootTriangle.eight`, `twentyfour`, `eight_sets_primes` |
| the primes at rank 24, `2, 3, 5, 7, 13`, are the levels whose supersingular network has one node and no cusp form of weight 2; at every prime, waves + 1 = nodes; the first wave is at `11` | `RH.RootTriangle.one_node_tfae`, `waves_add_one`, `first_wave` |
| light and the waves at `p` are tied modulo Mazur's number `n(p) = num((p − 1)/12)`, `1` exactly at the silent primes; `5 ∣ n(p)` iff `𝔽_p` has a fifth turn; at `11` the one wave is light modulo `5` | `RH.RootTriangle.silent_iff_eisen_one`, `fifth_turn_iff`, `first_wave_is_light_mod_five`, `golden_congruence` |
| at the silent levels the one node is `j = 0` at `5` (third turn), `j = 1728` at `7` (quarter turn), and a plain point at `13` | `RH.RootTriangle.node_five`, `node_seven`, `node_thirteen` |
| E₈ is a lattice over `ℤ[ζ_p]` for `p = 2, 3, 5` (turns `C^(30/p)` of the Coxeter element fix no vector); at `13` the node is `j = 5`; the silent primes lie in Ogg's list | `RH.RootTriangle.e8_cyclotomic`, `e8_fixes_nothing`, `node_thirteen_j`, `silent_in_ogg` |
| Lisi's triality is `(1, 1, ω, ω)` on four hexagonal planes `A₂⁴` of E₈: it fixes two and turns two with no fixed vector | `RH.RootTriangle.four_planes`, `triality_on_planes` |
| the derivation chain's `Z_B + 1 = 7` and `Z_A + 1 = 13` are the silent levels above `5`; round `6` both twins silent, round `12` the upper silent and `11` the first wave; the mass `(p − 1)/12` is `(1 − p) ζ(−1)` | `RH.RootTriangle.silent_above_five`, `twins_round_twelve`, `mass_is_zeta` |
| the silent primes `2, 3, 5, 7, 13` are exactly the prime Coxeter numbers of the Niemeier lattices, each the lattice `A_{p−1}^{24/(p−1)}` | `RH.RootTriangle.prime_coxeter`, `prime_coxeter_classes`, `niemeier_silent` |
| the one node's turns are counted by quaternion units: `24` (Hurwitz), `12` (`Lam1 0`), `4` (`Lam1 1`) at `2, 3, 7`, each `24/(p − 1)` | `RH.RootTriangle.units_three`, `units_seven`, `turns_match` |
| at all five silent levels the node's turns are `24, 12, 6, 4, 2 = 24/(p − 1)` quaternion units, in the tree's maximal orders of the five class-number-one algebras | `RH.RootTriangle.units_five`, `units_thirteen`, `all_turns` |
| with Deuring proved (the FLT tree's theorem), the five orders are endomorphism rings of supersingular curves, at `5, 7, 13` of the one node itself, with `6, 4, 2` endomorphisms of norm `1` | `RH.RootTriangle.deuring_five`, `deuring_seven`, `deuring_thirteen` |
| at `2` and `3` every supersingular curve is `j = 0`, with ring the Hurwitz order and `Lam1 0` | `RH.RootTriangle.ss_j_zero_two`, `deuring_two_j`, `deuring_three_j` |
| the derivation chain's Casimir `240 = 2⁴·3·5` is `2/ζ(−3)`, the roots of E₈, the coefficient of `E₄`, and the largest number dividing `p⁴ − 1` for `p ∉ {2, 3, 5}` | `RH.RootTriangle.casimir_is_zeta`, `casimir_is_e8`, `casimir_is_two_three_five` |
| the kissing law: Poisson summation for dilation | `RH.KissingSlope.euler_poisson` |
| no theta series of an even unimodular lattice of rank 24 is an eigenform of `T₂` | `RH.ThetaNotEigen.not_eigen_rank24` |

**The joins**

| proved | Lean |
|---|---|
| the triangle `2² + (√5)² = 3²` is the pair `φ²`, `φ⁻²` (sum `3`, product `1`), the hole of `λ = 3`, `q = 1`; Frobenius swaps it at `2` and `3`, the two meet at `5`, and `φ^p = F(p) φ + F(p − 1)` mod `p`; every odd prime splits over `−1`, `−2` or `2` | `RH.RootTriangle.triangle`, `triangle_hole`, `frobenius_is_fib`, `splits_and_adds` |
| the tree's two colour readings of E₈ are one picture: triality's fixed planes are `ColourTime`'s time, its turned planes the colour charge; carried onto `ColourGlue`'s planes it fixes two, turns two by `ω`, and keeps every tetracode charge | `RH.RootTriangle.fixed_planes_are_time`, `frame_map`, `triC_colours`, `triC_keeps_charge` |
| at every prime the neighbours of an even self-dual lattice of dimension `n` are counted by a Frobenius whose eigenvalues pair off as the horizon radii of `n/2` rotating holes, one extremal: dimension 8, and 16, 24 and 32 | `RH.GlobalHoles.global_holes`, `RH.LadderHoles.ladder_holes` |
| Minkowski space of four dimensions in the ten of `E₈ ⊕ U`, with its metric: the lattice's step is a boost and a turn on it | `RH.LightVortex.the_shadow` |

**Physics**

| proved | Lean |
|---|---|
| the smaller the mass of a shadow of light, the greater its energy; below any energy there is a least mass | `RH.LightVortex.mass_costs_energy`, `least_mass` |

**Folders**
- *classification.* Dec14: `Rank24Ladder` · Dec24: `NiemeierClasses`, `RungCount`, `ThetaEveryRank`, `WittEight`, `WittRoots`, `WittSixteen` · Jan01: `LevelTheta` (level-`N` theta: theta with characteristics, `S`- and `T`-laws in every rank; the fifteen maximal orders of `B(167, ∞)` as lattices, reproducing the tree's Eichler weights and the diagonals of `B₂`, `B₃`, and the weight-4 Brandt traces `−2, −2, 8, −2`; Schoeneberg's law at level `N ∣ c` up to the phase of `G_c(a, 0)`, `theta_level`, with `|G_c(a, 0)|² = c^r|L*/L|`, join 823; reciprocity `G^L_c(a, 0) ∝ (ic²/a)^k G^{√c L*}_a(−1, 0)`, join 833; Schoeneberg's theorem, `theta_multiplier`: `Θ_L(γτ) = ((−1)^k|L*/L|/p)(cτ + d)^k Θ_L(τ)` on `Γ₀(N)` in every even rank, join 837; harmonic weight `k + ν` (`theta_multiplierP`) and the eleven weight-3 thetas of discriminant `−167` on `Γ₀(167)` with `(−167/·)` (`weight_three_167`), join 841, linearly independent (`independent_167`), join 845; the weight-4 split `41 = 26 + 15` under the Fricke involution with traces `5, 11, 34, 83` on the 26, the 26 being `(41 + h(−167))/2`, `FrickeSplit`, join 887; `h(−167) = 11` in five places and the `W = −1` parts at weights 2 and 4, `Eleven`, join 891; plan `dag/plans/2027-01-01_level_N_theta_plan.md`) · Jan01: `FanoFrames` (the Fano plane's 168 automorphisms are the octonions' 168 non-associating triples, join 894), `ThetaNotEigen` (no rank-24 theta series is a `T₂` eigenform, join 894)
- *neighbours, ranks 16 and 32.* Dec21: `EichlerRelation` · Dec22: `QuaternionRung` · Dec24: `D16Rung` · Dec25: `Rank16Joins`, `RapidityPause` · Dec27: `EichlerProof`, `Rank32Node`
- *sphere packing and Leech.* Nov02: `SpherePackingMathinc` · Dec14: `LeechLattice` · Dec24: `LeechIsometry`, `MetricCodes` ([codes below MRRW](../dag/viewer/codebound.html)), `PackingJoins` · Dec30: `EnergyLP`, `HermiteJoin`, `KissingSlope`, `LeechDesigns`
- *colouring the plane (Hadwiger–Nelson).* Jan01: `PlaneSeven` (seven colours suffice, and they are the residue field of `ℤ[ω]` at 7; the corners of the tiling are two Fano planes, `corners_are_fano`; six round one is flat and goes on for ever, five round one closes up, `sign_law`, with OpenAI's `Curvature.finite_orbit` ported; any `R⁵ = S² = (RS)³ = 1` generate a finite group, `group_five_finite`; the lattice made from the corners is `E₈`, the first rung of `PrimeLadder`, `corners_give_e8`; the 7 of chapter 6's `144 − 7` is the discriminant of the polynomial whose roots are the corner waves, `golden_is_corner`, `backbone`, and the degree-2 loop of the `−7` curve goes round a corner, `loop_turns_corner`; cell 12 of `B₂(167)` is the `−7` curve, its lattice the full endomorphism ring of `cm7` in characteristic 167, `cell_twelve_is_cm7`, and its two loops are the golden Frobenius, `loops_are_golden`, which modulo 7 is the sixth of a turn of the colouring, `golden_root_is_turn`; the network's loops as turns in `SU(2)` with their Wilson values, and the vacuum alone at their cells, `wilson_values`, `vacuum_at_loops`; 7 and 14 as the shadows of the 3-cube and the 4-cube, `each_colour_once`; a corner as Penrose's staircase, `three_steps_iff`, `corner_stairs`; round a loop of cell 12 the colours come back and the Wilson loop never does, `never_round`, `wind_defect`; the first holonomies that do not commute, the loop and a walk of length 6 through `j = 0`, `turns_dont_commute`, `short_walks_commute`; the two Frobenii of the `−7` curve in one ring, at 2 the loop and at 167 the element that turns it round, the non-commuting part of the walk, `unique_frobenius`, `long_walk_split`; the curve's Frobenius at 167 is `±π`, and the kernel ideal of Frobenius, the Čerednik–Drinfeld shtuka's, is `π O`, `frobenius_is_pi`, `shtuka_ideal`; the loop is the curve's complex multiplication, and on 49a1 the Frobenius at 2 satisfies its equation `X² − X + 2 = 0`, `omega_is_loop`, `frobenius_two`; and the reduction of `ω` at the prime `(2, α)` is the Frobenius: its formula on 49a1 has coefficients in `ℤ[α]` and becomes `(x², y²)`, `reduction_is_frobenius`, and its sign is `+1`, `ω² − ω + 2 = 0`, from the point `(√−7, y₀)` where `ω = −1`, `omega_formula`; at the other prime `(2, ᾱ)` it reduces to the Verschiebung `V = 1 − π`, `Vπ = 2`, `reduction_is_verschiebung`; and `π` acts on the residue field `O/πO = 𝔽_{167²}` of the shtuka's ideal as the Frobenius `z ↦ z¹⁶⁷`, `reduction_is_shtuka_frobenius`; the normalised Frobenius `π/√167` is the tree's half-turn `−crossM`, with `√−7/√7 = sheetM`, and it makes the electron's pass of `FlipTurn`, `the_pass_is_frobenius`; at the electron's level 197 the `√−2` cell of `(−2, −197)` is a maximal order, `π/√197` is exactly `crossM` and makes the pass, and on `y² = x³ + 4x² + 2x` the Frobenius anticommutes with `√−2` and squares to `−197`, `#E(𝔽₁₉₇) = 198`, `the_pass_at_197`, `electron_level_frobenius`; the endomorphism ring of that curve in characteristic 197 is the cell, and its Frobenius is `±π`, `cm8_is_cell197`, `frobenius197_is_pi`; the same at the muon's level 263, where `j = 1728` is supersingular too and is ruled out by its quarter turn, as `O263` has no square root of `−1`, `cm8_is_cell263`, `frobenius263_is_pi`, `the_pass_at_263`; and at the tau's level 349, where `j = −3375` is supersingular and is ruled out by its `ω`, `cm8_is_cell349`, `frobenius349_is_pi`, `the_pass_at_349`; and at 167, where the same curve's ring is cell 14 of `B₂(167)` and both other curves are ruled out, `cm8_is_cell_fourteen`, `is_cell_fourteen`, `frobenius_cell_fourteen_is_pi`: one curve over `ℚ` with its ring a cell of every level of the tower; that six colours fail is OpenAI's theorem of 2026-12-09, cited as `HadwigerNelson`)
- *codes, and the throat over them.* Dec14: `CodeDescent`, `CodeLadder`, `DeltaStep`, `PrimeLadder`, `Turyn`, `TwistLadder` · Dec20: `SlotCycle` · Dec24: `GolayTheta` · Dec27: `BW32Clifford`, `DoublingLadder` · Dec29: `CircuitPrice`, `ThroatLattice`, `ThroatNodes` · Jan01: `DensityStitch` (`FaceStabilizer`)
- *E₈, its shells and colours.* Nov18: `H4Fold` · Dec14: `E8Anisotropy`, `Jitterbug` · Dec20: `LisiTriality` · Dec25: `AbcStacking` · Dec27: `ColourTime`, `SeedShell` · Dec29: `DimensionVelocity`, `DrumWalls`, `PentagonFour` · Jan01: `ExceptionalSplits` (the `E6` split 72 + 6 + 162 of `E8`'s roots, by triality)
- *icosians and the golden ladder.* Dec30: `FibSquares`, `GoldenLadder`, `IcosianPrimes` · Dec31: `RootTriangle`, `WholeCounts` (why `φ` is not a multiplicity)

### Positive geometry

The amplituhedron, the cosmohedron, the positive Grassmannian. [The record](record/positive-geometry.md)

**Math**

| proved | Lean |
|---|---|
| the cluster algebra of the Grassmannian `Gr(3, 8)` is of type `E₈` | `RH.GrassmannCluster.gr38_typeE8` |

**The joins**

| proved | Lean |
|---|---|
| its binary code is tiled by the Hamming code; at 24 by the Golay code (`twentyfour_signs`) | `RH.AmplituhedronCodes.eight_signs` |

**Physics**

| proved | Lean |
|---|---|
| a point of the amplituhedron has exactly `k` sign flips, `m = 4`; `m = 2` is `flips_two` | `RH.ArkaniHamedJoin.flips_four` |

**Folders**
- *all of it.* Dec25: `AmplituhedronABL`, `PositiveGeometry` · Dec26: `GrassmannCluster` · Dec28: `ArkaniHamed`, `CellDefect`, `CellGap` · Dec29: `AmplituhedronCodes`, `AmplituhedronParity`, `CodeSeam`, `DefectJoin`, `PositroidBoundary`, `SymplecticCodes`

### The Collatz map

Loops and escaping orbits. The conjecture is open in both halves. [The record](record/collatz.md)

**Math**

| proved | Lean |
|---|---|
| no second loop with one run of odd steps; with two, `tworun_simons` | `RH.Collatz.steiner` |

**The joins**

| proved | Lean |
|---|---|
| a Collatz cycle's triple `3^m + g = 2^K` is the epoch `u = g/3^m` with `1 + u = e^Λ`; for `K ≥ 5` it is split multiplicative at `2` (the Kerr hole of `2`), a node `(−1/ℓ)` at each odd `ℓ ∣ g`, and at `3` a node `(g/3)` or additive as `m` is even or odd; with `EpochRootSign` its rank parity is `epochSign(g, 3^m)`, nothing left at `2` | `RH.SpinningTop.collatz_two`, `collatz_gap`, `collatz_three`, `collatz_parity`, `collatz_heat` |
| a Collatz cycle of `K` steps, `m` of them odd, is a closed orbit of the billiard, and as a knot it links the trefoil `2m − K` times | `RH.CollatzKnot.collatz_cycle_link`, `collatz_cycle_ghys` |

**Physics**

| proved | Lean |
|---|---|
| a closed orbit of the BKL billiard, as a knot in the three-sphere, links the trefoil by the alternating sum of its era lengths (Ghys) | `RH.GhysLink.ghys` |

**Folders**
- *all of it.* Dec27: `Collatz`, `TwoLogs` · Dec28: `CollatzTable` · Dec29: `CollatzKnot`, `CollatzWindow`

### Dirac's operator, the electron, the strength of light

Dirac's matrices on the golden plane at 167, masses, colour. **`α⁻¹ = 137.0359991494…` is derived** (Tom 2027-01-01, "my number is in between"): `RH.OneLagrangian.light_between`, one solution, no hypothesis, between CODATA's values of 2018 and 2022, with the last term `δ` a hop among the roots of `E₈` times a step of matter's filled sea (`RH.CuspDressing.rule_is_sea`, `delta_from_roots`). From its premises to the number it is one theorem, `RH.OneLagrangian.alpha_chain` (join 965). **The premises, all open:** a site has the network inside, where a step costs light what a way out does; matter goes by the roots of `E₈`, with its sea that of the operator on `D₄`'s ways; its hop comes with one step of the whole sea, on one walk; `δ` stands beside the 137. The form of `δ` was found by a search with the needed size known, so only a new measurement tests it. **With the thesis's table of corners for `δ`**, on the value of 2018: `RH.AlphaNetwork.alpha_from_network` builds the α map from the matrix alone (the base `6σ₂ − 4σ₀ = 240`, `S` the golden discriminant, `Z_A² = N_{B₆}`) and puts its unique fixed point in `(137.035999083999997850019, …020)`, no hypothesis. Open: which invariant sits at which corner functional (§6.4.2), and that this is the measured `α⁻¹`: the table was chosen with the value of 2018 in view, so its agreement with that value is no test. The other routes to `α` (the sea's running, defect angles, the cell corner, gravity's pull, ray counts; Dec26, Dec29 `SpinSlip`) did not reach the value and stay speculative (Tom 2026-12-29). [The record](record/gravity.md)

**Math**

| proved | Lean |
|---|---|
| the turns of the octonions that hold one unit still are exactly `su(3)` | `RH.ThesisCh8.Sept.stab_eq_su3` |

**The joins**

| proved | Lean |
|---|---|
| The octonions' `SU(3)` in `E₈`: the symmetries of the octonions have the roots of the `G₂` that `E₈` shows; its `SU(3)` is at the families' place, a symmetry of `E₈` exchanges that place with the colour's, and the electric charge tells them apart | `RH.WhichColour.octonion_roots`, `octonion_weights`, `long_is_family`, `exchange_frame`, `branching_either`, `charge_tells`, `no_exchange` | `Vendor/Whole/Jan01/WhichColour/` |
| Dirac's equation separated round Kerr's hole; the electron's constant is the root of Carter's, its values without spin the exponents of the forms of odd weight | `RH.DiracTwistor.dirac_separation`, `holeSymb_sq`, `RH.CarterHecke.electron_values_eq_exponents` |
| one family of the Standard Model in the roots of `E₈`, each member once with its charges, three times over | `RH.ThesisCh8.gen16_roots`, `one_generation` |
| light has no mass exactly if what fills empty space has no charge; the masses of `W` and `Z` for any number of Higgs pairs; `E₈`'s ten has exactly two states that can fill it | `RH.WeakMasses.light_free_iff`, `masses`, `ratio_one_coupling`, `e8_neutral` |
| the gauge group and hypercharge read from a warm state, at every temperature | `RH.WeakMasses.warm_group`, `charge_from_warmth` |
| the weight `1/240` of the Hecke tower in the last term of the equation for `α` is the chance of one root of `E₈` | `RH.TowerStitch.weight_is_root_chance` |
| the equal-mass sunrise diagram is the curve of `X₁(6)`, singular exactly at `p² = 0, m², 9m²`; Laporta's four-loop curve is its quotient by a 2-isogeny | `RH.Sunrise.sunrise_is_X1_6` |

**Physics**

| proved | Lean |
|---|---|
| an elliptic curve over `𝔽_p` in the crystal of coloured light: the degrees of two endomorphisms are a displacement never faster than light, and light exactly when the two depend on each other; for `1` and `−`Frobenius it is `(#E, 1, p)`, with interval `4p − a² > 0`, so Hasse's bound is the speed limit, and Dirac's mass of the turn by Frobenius is `¾` of it (join 1026) | `RH.NightLight.CurveBody.never_faster`, `light_iff_dependent`, `curve_body`, `hasse_iff_causal`, `one_mass` |
| two families have no hand, three do: Jarlskog's number is zero for every unitary `2 × 2` mixing and `1/(6√3)` for the three colour waves, and his determinant is the phase of one round through the colours (join 1029) | `RH.NightMatter.Jarlskog.two_none`, `three_do`, `commutator_det`, `no_hand_iff` |
| Koide's `2/3` and the diagonal's `2/3` are each one third over one half, one fixed by the contacts that stay in the layer and the other by those that leave; they agree because the crystal has six of each (join 1030; corrects chapter 7) | `RH.NightMatter.TwoThirds.two_thirds`, `agree_iff` |
| a prime's step on the crystal of light: each of Hecke's `p + 1` matrices is a Lorentz boost by `log p`, a shear and a scale `p`; Frobenius is a turn by `2θ` with the scale `p`, about its curve's own displacement `(#E, 1, p)` (join 1034) | `RH.NightLight.HeckeBoost.hecke_is_boost`, `hecke_rapidity`; `RH.NightLight.FrobeniusTurns.frobenius_fixes_body`, `trace_is_turn` |
| Schrödinger's hop on the crystal under Gauss's law: the probability at a place changes by the outflow of a current on its twelve links, in any real potential (join 1037) | `RH.NightSpace.HopCurrent.hop_current`, `hop_balanced` |
| light on a lattice: the angles round a closed cell add up to zero, or to `2π` times a whole number if they are known only up to turns, and Wilson's cost of a face over `a⁴` tends to `½F²` as the lattice gets fine, at one place and for a smooth potential (join 1043) | `RH.NightLight.LatticeLight.cube_closed`, `cell_charge`, `plaquette`, `wilson_limit` |
| a chain of two hops `σ` and `1 − σ` obeys `E² = m² + p²` with the mass `abs(1 − 2σ)`, zero exactly at `½`; there the golden momentum has the energy `φ/2` (join 1044) | `RH.NightLight.HalfPoint.chain_is_dirac`, `massless_iff`, `golden_loop` |
| three strings in balance at 120° have the least length, and the crystal's red, green and blue, seen along time, are in that balance for any numbers of steps (join 1046; that strings cost their length is put in) | `RH.NightLight.Junction.junction_least`, `colours_at_120`, `colours_meet` |
| the electron's clock: a wave at rest on a network moves in time by half a root of Frobenius at 2, a complex horizon of the hole of its value; the electron's step `(−1 + i)/2` is that of its own curve 197 (join 1050) | `RH.NightMatter.ElectronClock.step_is_half_frobenius`, `step_is_horizon`, `electron_clock` |
| Heisenberg's rule on the crystal, exactly: `[xᵢ, pⱼ]` is `iħ` times a mean of the wave over its twelve neighbours, and among plane waves it is `iħδᵢⱼ` for light only; on finitely many states it never holds (join 1062) | `RH.NightQuantum.CrystalCommutator.crystal_commutator`, `heisenberg_iff_light`, `no_finite_heisenberg` |
| the speed of a curve over `𝔽_p` is `a/(2√p)`, below light's by Hasse's bound; for the waves of a network Ramanujan's bound is the speed of light, and the constant wave is a boost of rapidity `½ log q` (join 1073) | `RH.NightLight.CurveSpeed.curve_speed`, `wave_speed`, `constant_wave` |
| Dirac's operator is a hop between twelve neighbours | `RH.ThesisDirac.hop_is_dirac` |
| his equation in a field, as the lattice gets fine | `RH.ThesisDirac.minimal_coupling` |
| Maxwell's equation with the electron's current, the charge kept and the Lorentz force, from one action on the 24 ways | `RH.OneLagrangian.maxwell_of_action`, `maxwell`, `charge_kept`, `lorentz` |
| and Dirac's equation from the same action: it is at rest against every change of the one field exactly when the other solves his equation on the lattice | `RH.OneLagrangian.dirac_of_action` |
| Dirac's, Maxwell's and Einstein's weak equations from one action on the 24 ways; charge and load are kept at every site | `RH.OneAction.sites_of_whole`, `angles_of_whole`, `lengths_of_whole`, `charge_kept_in`, `load_kept_in`, `light_curves` |
| `α` is what each standing wave of that light holds and the strength of the force between two charges; a cell whose open waves hold one unit has `1/α = 137.0359991494…`, between the values of 2018 and 2022 | `RH.OneLagrangian.wave_costs`, `holds_eq`, `coulomb`, `light_between`, `alpha_of_waves` |
| of the 144 patterns on pairs of a cell's contacts that light can carry 137; seven are dark to it | `RH.OneLagrangian.light_137`, `dark_iff`, `carried`, `walls_carried` |
| no light is lost in a cell, so the chances of the 137 ways add up to one; in the state of one photon with the most room each still way has the chance `1/β` of the equation for `α` | `RH.OneLagrangian.chances_add_to_one`, `alpha_most_room` |
| the network at 167 is inside the cell and not among its ways; `1/α` is the number of ways out and the mean number of steps inside | `RH.OneLagrangian.not_among_the_ways`, `out_or_inside`, `ways_and_steps` |
| the value of `α` at rest does not follow from the sea and light | `RH.SpinSlip.no_value_follows` |

**Folders**
- *one relativistic form: the crystal, a curve's degrees, the sides of space.* Jan02: `NightLight` (`CurveBody`, `BouncePaths`, `CrystalMotion`, `HeckeBoost`, `FrobeniusTurns`, `PrimeWalks`, `LatticeLight`, `HalfPoint`, `TravellingPhoton`, `Junction`, `PrimeWalkCount`, `ProductTriple`, `DiracNorm`, `FlipRate`, `FullPlaces`, `HorizonLatitudes`, `CurveSpeed`, `BosonWalks`)
- *families, Koide, the twelve tones, the quadratic's names.* Jan02: `NightMatter` (`Jarlskog`, `TwoThirds`, `MatterTones`, `OneQuadratic`, `GoldenFrobenius`, `SpinIsometry`, `ColourActs`, `GoldenNumbers`, `TurnCount`, `ElectronClock`, `TimeDirections`, `GoldenNorms`, `GoldenTurn`)
- *Dirac, masses, colour.* Dec25: `HiggsTorus` · Dec26: `DiracTwistor` · Dec30: `MassRule`, `ThesisCh7`, `ThesisCh8`, `ThesisDirac` · Jan01: `WeakMasses` (the masses of `W` and `Z`, the gauge group of a warm state, join 951), `OneLagrangian` (light, charge and force from the action on the ways), `OneAction` (the same with the curvature of the ways), `WhichColour` (the octonions' `SU(3)` among the four of `E₈`, and what tells colour from family) · Dec31: `CarterHecke` ([Carter's constant](../dag/viewer/carter.html)) · Dec31: `ThesisCh4` (chapter 4's eigenvalues: no eigenvalue of `B₂(167)` on `|λ| = 2`, the orbit-b 4 + 8, the golden sector in the core; Arkani-Hamed: the cosmohedron's Catalan numbers as vertex counts and Hecke moments at `q = 1`, finite-spin exponentiation, join 717), `FamilyCoupling` · Jan01: `FourColours` (`E₈`'s four colours are family, colour, left and right; why quarks have thirds), `Leptons` (the electron is the down quark's fourth colour: one set of masses) · Dec31: `ThesisCh7` (chapter 7's September text joined, speculative mass readings: every particle's digits through chapter 6's `A`, golden closure `X² + X − 1` at 167/197/263/349 by one 2 × 2 evaluation, the colour-plane matrix and its spectrum `11, −4, −6`, the photon the only kernel of the Hecke transition, Tom's `MassBackbones`/`PMNSAngle`/`WeakMixingAngles`/`QuarkSector` under his names; second pass: the lepton levels' orbit-b factors, `#E₁₉₇(𝔽₂₆₃), #E₁₉₇(𝔽₃₄₉)`, the Ollivier curvatures certified, `ℤ[φ]` a PID, `B₃ ↠ SL₂(ℤ)`, the lepton potential; joins §700, §714; the `E₈` root graph from the second moment, 56-regular, `AX = 28X`, the 15 frames with `CX = 0`, `RootGraph`, `RootGraph2`; Moxness's fold normalised, `FoldShells`; the Q-matrices, `QMatrix`; join 778) · Dec31: `ThesisCh8` (chapter 8's September text joined: the twelve FCC neighbours are `8 ⊕ 4` under the `[111]` rotation, not `8 + 3 + 1`; `dim su(3) = n² − 1` and the Gell-Mann basis, Casimir `4/3`, the ninth gluon as the trace; `|O_h| = 48 = |Φ(F₄)|`; `|GL(3,2)| = 168`, the tree's Fano plane is `PG(2,2)` and its lines the Hamming code's weight-3 words; the E₈ structure factor, tight frame and Gram spectrum `60⁸0²³²` from the 7-design; `240 = 72 + 6 + 162` and the sectors `40, 96, 66, 38` counted; the orbit-b Hecke power sums of §8.5.4 and the golden collapse at `q = 5, 11, 47`; Tom's gauge files under his names; join 721; open items 01-01: `dim Der(𝕆) = 14` and its `e₇`-stabiliser 8, the characteristic polynomials of `B₃, B₅, B₇` and `Q₅(2) = 7168`, the sector tables exact, the photon `ℓ + 1` at every level, join 760; `Stab_{G₂}(e₇) = su(3)` as matrix Lie algebras, `T₁₃`, Euler's pentagonal theorem, join 790; no even unimodular lattice in ℝ²⁶ (Tom's `rank_dvd_eight`), `E₈ ⊃ F₄ × G₂` at the level of characters, join 798) · Jan01: `Dec31/ThesisCh10` (chapter 10's effective action: its saddle is ch. 6's Banach equation and unique on `z > 3`, the Gamma integral, Bass–Hashimoto and the Ramanujan circle, the colours `R/G/B_c` of `B₂(167)`, the chiral blocks and Tom's gammas; join 781)
- *the strength of light: derived from the network* (Dec14 `AlphaDigits`, `GapSurvival`; Dec26 `LightCoupling`; Dec29 `DrumWalls`; Dec31 `ThesisCh6`, `AlphaNetwork`; Jan01 `CuspDressing`, `OneLagrangian`; Jan02 `E8Level`: by Eichler's trace formula at every prime level, `6 tr B(2)² − 4h` is at least `7(p − 1)/6` and equals 240, the roots of `E₈`, only at `p = 167`, so the roots fix the level of α's network, join 990; `Roots.lean`: the algebra `(−1, −167)` is on both sides, its ring `ℤ⟨ι, π⟩` of `y² = x³ − x` acts on `E₈` and its quarter turn permutes the roots, and its maximal orders' network counts them, join 992; `Readings.lean`: over all prime levels chapter 9's `tr B(5)² + 1 = 137` holds at 167 and 191, chapter 8's `tr B(3)² = 72` at 167 and 179, so only the `E₈` count selects 167, join 1001; `Alpha.lean`: α's chain at the level whose network has `E₈`'s root count, the level an output of the roots, join 1007); *other routes, which do not reach the number* (Dec26 `RunningElectron`, `JitterbugPhase`, `ScratchAlpha`; Dec29 `SpinSlip`). Dec14: `AlphaDigits`, `GapSurvival` · Dec26: `JitterbugPhase`, `LightCoupling`, `RunningElectron`, `ScratchAlpha` · Dec29: `LightMass`, `SpinSlip` · Jan01: `TowerStitch` (`AlphaTower`: the rule's determinant is the Hecke tower at 2 of the 14 cusp modes, `Σ_m (1/240)^m T_(2^m)`, inverted, `delta_is_tower`; join 947; `Saddle`: the coupling is the one minimum of the free energy and the zero of the action's slope with that last term, `saddle_is_tower`; join 949), `CuspDressing` (`CuspForms`: the equation on the cusp forms of level 167, `delta_is_forms`, `alpha_on_forms`, join 983; `CurveOnRoots`: the quaternions of a supersingular curve at 167 act on the lattice of the roots, `curve_and_roots`, join 984; `NetworkOnE8`: every step of `B₂(167)` carries `E₈` to `E₈`, `network_walks`, join 991; Jan02 `StepE8`: so does every step of every degree at every prime, `step_is_E8`, join 1010; `RestCell`: the cell of the 137 is the jitterbug at rest, `alpha_cell_is_rest`, join 1016; `Degree`: the number is algebraic of degree 16, join 986; a rule for the equation's last term with no digits typed in, `α⁻¹ = 137.0359991494`, between CODATA 2018 and 2022; its determinant is a step of matter's filled sea, by Pauli's exclusion, `rule_is_sea`; each step costs the chance of one way in `E₈`, `delta_from_roots`; the chain from its four premises to the number is `OneLagrangian/Derivation`, `alpha_chain`) · Dec31: `ThesisCh6` (chapter 6 joined: Tom's `Framework/Alpha` under his names on `AlphaDigits`; the cavity `144 = 127 + 4 + 13` and the resolvent by sector; `α⁻¹` a root of a degree-16 polynomial, the geometry-only value an algebraic integer; the corner kernel and depth closure of the digits; the mod-3 rows as characters, rational Satake phases by Niven; the degree-16 polynomial irreducible, so the geometry-only value has degree exactly 16, `Degree16.geometry_degree`; the Smith form of `A` and the 7,645 balanced digit vectors, `DigitStructure`, join 774; the rows of `A` as the characters of `SL₂(ℤ)^ab ≅ ℤ/12` = the character of `η²`, `EtaCharacter.abelianization_SL2Z`, `etaAb_injective`; the Weil representation of `(ℤ/12, x²/24) = disc A₃ ⊕ disc A₂(−1)`, `Weil`; `det A` from the six resultants, `Resultants`; `α⁻¹` irrational and `δ` no rational multiple of an occupation, `Occupation`; the slot placements, Pfaffians, mod-`n` rows, `Quick`; join 777; the golden energies pick `c*` and the slots of the depth digits, `GoldenEnergies`; `α⁻¹` of degree exactly 16, `DegreeAlpha.alpha_degree`; join 778) · `AlphaNetwork` (**α⁻¹ from `B₂(167)` alone**: `S` the golden discriminant, `Z_A² = N_{B₆}`, the base `D₄(167) = 6σ₂ − 4σ₀ = 240`, so every integer of the α map is an invariant of the matrix; one fixed point above the photon, in the 21-digit window, `alpha_from_network`, no hypothesis; join 775)
- *QED's Feynman integrals.* Jan01: `Sunrise` (the equal-mass sunrise's cubic maps to `E_t`, singular exactly at the Landau points `p² = 0, m², 9m²`, three lines on the electron's shell; a point of order 6 makes `(E_t, P)` a point of the FLT tree's level-6 moduli, `X₁(6)`; Laporta's four-loop curve is its 2-isogenous quotient, with the `j` of `E_{(t−9)/(t−1)}`, join 917), `BubbleChain` (the graph with `n` vacuum-polarisation bubbles on the tree's loop: it converges, is Schwinger's `½` at `n = 0`, in `u = e^{−η}` is `∫₀¹ u (A + B log u)ⁿ`; `∫₀¹ (−log u)ᵏ/(1 − u) = k! ζ(k + 1)`; the one-bubble graph is `119/36 − π²/3`, Petermann's term of `C₂`; the loop with its poles cancelled is `rest + weight · R₁₃`, the moments `∫R₁₃ᵏ(1 − u)ᵃ` go by parts to the row below and `ζ(k + 1)` enters only at `a = 3k − 1`, so `chain 2, …, chain 6` are in closed form, `chain 3` Laporta's set 17; the chain is the `n`-th power of the running `π(a − 1/α(η))`, through Dirac's sea (`chain_sea`), and grows between `e^{−10/3}` and `1` times `n!/(2·6ⁿ)`, so the family has no sum in `α`, and `chain n · 2·6ⁿ/n! → e^{−10/3}`, the weight at the kick where the running's line starts; the zeta value of each power of the logarithm is Planck's integral `∫xᵏ/(eˣ − 1) = k! ζ(k + 1)`, the tree's heat gas (`π²/6`) and radiation (`π⁴/15`) its cases `k = 1, 3`, joins 946, 955, 964, 976, 996, 997)

### The road to the Riemann hypothesis, October and November

The project's own attack on RH, before it was closed in December: the Weil form and its levels, the widening step, Lee–Yang, the Brandt towers, kernel certificates, and what was ruled out.
Nothing waits for it, and much of it is used by the subjects above. It is everything dated from `Oct29` to `Nov22`, in `Vendor/Whole/` and directly under `Vendor/`, and `Vendor/Dec12`,
`Vendor/Dec13` and `Vendor/Dec17`, except the few November folders listed above. Its statements are in `Theorems/`, one file each. The routes: [dag/ROUTES.md](../dag/ROUTES.md); the history: `dag/STATE.md` §§1, 3, 4, 7–10.

**Math**

| proved | Lean |
|---|---|
| infinitely many zeros of `ζ` on the critical line (Hardy) | `RH.Hardy.hardy_zeta` |

**The joins**

| proved | Lean |
|---|---|
| the term of a prime in the explicit formula is the Kerr hole of mass `(p + 1)/4` and spin `√p/2` | `RH.Bootstrap.Kerr.euler_term_kerr` |

**Physics**

| proved | Lean |
|---|---|
| that hole has its horizons at `p/2` and `½`, in the ratio `p` | `RH.Bootstrap.Kerr.rung_horizons` |

## What each folder of the repository is

One repository, one tree. Everything on disk in this folder is the tree. No folder is "outside" it and none is second class.

| Path | What is in it |
|---|---|
| `Theorems/`, `Solutions/`, `Definitions/` | statements, their proofs, definitions. Edit them like any file: a header that says `Generator: scripts/pipeline/…` names the script that first wrote it, removed on 2026-12-30 (`git show f7537e8a0:scripts/pipeline/gen.py`) |
| `Vendor/` | Lean of the work; new Lean is written to `Vendor/Whole/<MonDD>/<Folder>/` so that `lake build` compiles it |
| `Ports/` | whole proofs carried to this pin: GrhCompact, OpenaiErh, OpenaiYm, AlpogeZeros, AlpogeP05, AlpogeRow0b, AxiomWeil |
| `intake/` | Lean, papers, Sage, notes and readings, by date |
| `.lake/alpoge_dl`, `.lake/ym_gap`, `.lake/flt_fetch` | Alpöge's release, the `ym_gap` repository, the Fermat tree |
| `LIVE_PROOF.md` | the two targets link by link; statuses are in §§1–4, §5 is a dated record |
| `dag/` | the maps: `STATE.md`, `YM_MAP.md` §8, the joins record `dag/plans/2026-12-23_missing_joins.md`, the statement graph, the viewer. `ROUTES.md` is the closed path to RH |
| `compute/`, `paper/`, `docs/`, `literature/` | Sage and receipts, write-ups, documents, references |

Lean `v4.33.1`, Mathlib `0df444a`. One module is built with
`sh scripts/memguard.sh 1500 0 3600 sh scripts/lean_queue.sh <Module>`; the module `FinalCheck` prints the axioms of the two roots.

Proved means `#print axioms` shows only `propext`, `Classical.choice`, `Quot.sound`. Docstrings, notes and this page are
text; the Lean is what was proved.

Work is committed on `main`. There are no branches, gates, seals or locks.
