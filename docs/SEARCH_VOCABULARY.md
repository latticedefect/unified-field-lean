# Search vocabulary

What each idea is called in this tree. The same statement has a different name in number theory, in gravity, in gauge theory, in ym_gap and in the thesis, and the
names below are the ones the files really use. Tom, 2026-12-30: "make sure things are called dfiferently", "you should be giving a good serach vocabulatory that would help".

**How to use it.** One command searches every form of an idea, over everything on disk:

```sh
sh scripts/search_tree.sh @gap                       # every form of one idea
sh scripts/search_tree.sh @gap @running 'your form'  # several ideas, and your own words with them
sh scripts/search_tree.sh @                          # the list of ideas
```

Every form in backticks is a search pattern (case ignored). An idea with no entry here: search its formula, its types and its numbers, then add the entry.

**To find a statement's other names,** ask the Lean. Its equivalences are theorems with `iff` in the name, 1,145 of them on 30 December:

```sh
rg --no-ignore -n 'theorem \S*_iff_\S*' Vendor/Whole .lake/ym_gap/YMGap -g '*.lean' | rg -i 'ramanujan'
```

**When you meet a new name for an old thing, add it to its entry here the same day.**

## First ask which shape it is

Tom, 2026-12-30: "most unlocks is recognitzing hey that is the same thing". Say in one plain sentence what the object does, with no formal names, and write its formula. Then ask which of these it is.
Nearly everything in the tree is one of them, and each has already been joined across subjects by the theorem named here.

| the shape | how you recognise it | what it already is here | ideas to search |
|---|---|---|---|
| **Two numbers with a fixed product** | a quadratic with constant term `q`; `x + q/x`; a pair that an inversion swaps; a discriminant whose sign matters | Frobenius roots are a hole's two horizons (`RH.HorizonHecke.horizon_is_hecke_factor`) | @quadratic @ramanujan @horizon |
| **A swap with something it leaves fixed** | `s ↦ 1 − s`, `r ↦ a²/r`, `α ↦ q/α`, a duality, two sheets, two ends | they are one inversion (`RH.InversionPath.kerr_inversion`, `turok_swap_is_inversion`) | @flip @boost |
| **A step that leaves one state alone** | a symmetric matrix or operator, a top eigenvalue, a question of how much the rest shrinks | Ramanujan's bound for waves and the mass gap for the lattice (`RH.PastExtremal.rp_iff_root`, `uniformGap_iff_root`) | @gap @ramanujan @photon |
| **A sum over neighbours** | covers of degree `p`, sublattices of index `p`, isogenies, `p + 1` of something | the Hecke operator is a sum over covers of a space-time (`RH.GravityLaw.HoleLattice.coverOp_eq_heckeOp`) | @step @network |
| **A doubling** | `t ↦ t² − 2`, a box of side `2L` against `L`, `q` against `q²`, one scale against the next | one box before and after a blocking step (`RH.SameTable.purer_iff`) | @block @running |
| **A count: a main term and an error** | points on a curve, vectors of a length, neighbours, primes, windows | the main term is the photon, the error is matter, and `τ` is the error (`RH.ThroatNodes.shell_tau`) | @tau @photon @satotate |
| **Changes that add up to zero** | a product formula, a degree, a charge kept at a vertex, detailed balance, Gauss's law | the closing step of the zeros, the rank, abc and Beal is one theorem (`RH.FiveProved.one_balance`) | @step @flux @weil |
| **A sum over states of `e^(−tE)`** | a theta series, a partition function, a trace, closed walks; its Mellin transform | Yang–Mills on a torus becomes `Γ(s)ζ(2s)` (`RH.YangMillsTheta.mellin_ymTorus`); `E₈`'s partition function is its theta series | @heat @e8 @weil |
| **Two turns that do not commute** | a commutator, a curvature, a frame that comes back turned; zero for light | what a twist costs is that commutator (`RH.CarriedColour.swap_price`) | @colour @flux |
| **A sign or a parity** | `(−1)` to a count, a root number, a Möbius sign, an index, a number of flips, a linking number | the sign of `L(E, s)` is the parity of the rank (`RH.DensityFunctional.sign_eq_neg_one_pow_rank`); a cycle's turns are a linking number (`RH.EraKnot.era_knot`) | @rank @flip @amplituhedron |

If it is none of these, say so and why. That is rare, and worth a line to Tom.

## The two targets

### @gap: the mass gap
- Lean: `UniformGap` `StrictRoot` `SmallBox` `HasRatio` `CircleUniformGap` `physGap` `boxDefect` `cubeDefect` `SmallExcess` `WeakExcess` `BoundedExcess` `FarSlices` `ChainOpen` `uniformGapW` `massGap`
- ym_gap: `SliceRatio` `RatioBaseAt` `PeriodRate` `OwnStart` `HasMassGap` `WordLossContraction` `CompressionAt` `DoublingBoundAt`
- in words: `spectral ratio` `no negative plane` `condensate` `clustering` `one box` `past extremal` `slow hole` `strip beside the vacuum`

### @block: one doubling of scale
- Lean: `Purer` `PurityStep` `MKPurity` `mkStep` `mkIter` `OneStepAbove` `MoveRateAbove` `DoublingStep` `RunStep` `twLoss` `decimation` `blockW` `defB`
- ym_gap: `CompressionAt` `bond.?moving` `D_sandwich` `ShellDrop`
- in words: `Migdal` `Kadanoff` `blocking` `renormali[sz]ation` `coarse box` `same table`

### @running: the coupling runs with the scale
- Lean: `RunBound` `core_window` `Z_zero` `hatBeta` `twoLoop` `coupling_ricciFlow` `drop_lt_running` `coreAt_tendsto_zero` `steps_sharp` `CurvatureBite`
- formulas: `11 ?/ ?\(?24` `51 ?/ ?121` `11 log 2`
- in words: `asymptotic(ally)? free` `beta.?function` `Ricci flow` `running coupling` `dimensional transmutation` `Friedan`

### @flux: flux, twist, the centre
- Lean: `fluxZ` `fluxFrac` `noFluxZ` `oddWrap` `boxWTw` `chargedFrac` `wordZ` `twistRatio` `CentreFlux` `faceCode` `clog` `seam`
- formulas: `n 0 \* n 5` `n₀n₅` `Fin 6 → ZMod 2`
- in words: `'t Hooft` `hard twist` `vortex` `toric code` `centre flip` `electric flux` `Pfaffian`

### @arealaw: confinement, the string
- Lean: `wilson_area` `pairStiff` `stiffness` `stringTension` `tension_` `vortexArea` `blocked_flux_area` `cusp_below_wilson` `mined`
- in words: `area law` `string tension` `Wilson loop` `Polyakov` `confine` `Tomboulis` `static charge`

### @points: many points of space, their continuum
- Lean: `ContinuumCore` `ContinuumExistence` `CircleExistence` `RootII` `GowdyCore` `CoreAt` `SpeedOne` `Interacting` `FreeSpectrum` `UniformTime` `UniformSpeed` `LatticeCausal` `many_points` `hamU` `CircleSmallBox`
- in words: `circle of tables` `Gowdy` `wave map` `sigma model` `harmonic map` `coupled points` `light cone` `Lieb.Robinson` `trivial field` `rotor`
- see also: @running, @gap (the circle has its own box and gap), @billiard (one point)

### @billiard: a universe near its singularity
- Lean: `RootI\b` `bianchiNine` `billiard` `Kasner` `returnMap` `wallForce` `quantum_walls` `wheelerDeWitt` `generator_sq` `kasner_cubic`
- in words: `Mixmaster` `BKL` `Bianchi` `modular table` `Wheeler.DeWitt` `Hartnoll` `epoch` `AE₃` `PGL₂\(ℤ\)`

## One statement, many names

### @ramanujan: Ramanujan's bound
- Lean: `RamanujanPetersson` `RamanujanAt` `ramanujan_iff` `rp_iff` `every_level_root` `Band\b` `SymPowBorn` `symTrivial` `HalfStepFamily` `paysHeat` `boundedOrbit` `dilationRamanujan` `StrictRoot`
- formulas: `\^ ?2 ≤ 4 ?\* ?[qpℓ]` `≤ 2 ?\* ?√` `≤ 2 \* Real.sqrt` `2√[qpℓ]`
- in number theory: `Deligne.s bound` `Hasse.s bound` `Weil bound` `tempered` `Satake`
- in gravity: `no two horizons` `past extremal` `no_bulk_time` `sky_turns` `inner_omega` `inner_horizon` `photonOrbit` `light cone` `no_trapped`
- in gauge theory: `bound_magnon` `imaginary chemical` `cusp_below_wilson` `couplingStar`

### @rh: the Riemann hypothesis
- Lean: `RiemannHypothesis` `rh_iff` `thesisRH` `photonFree` `widen_core` `weilPositive` `realRooted` `ghost_free` `WeilHodgeIndex` `jensen_hyperbolic` `spectrum_vertical` `isEigenvalue_iff_xiLine` `RankinDivisible`
- formulas: `re = 1 ?/ ?2` `Re s = ½`
- in words: `critical line` `Hilbert.P[óo]lya` `Lee.Yang` `Li.s criterion` `Nyman` `cold hole` `zeros_confined` `de ?Bruijn`

### @wavezeros: the waves' own zeros and L-functions
- Lean: `WaveZerosOnLine` `WavePrimeSum` `WaveEdge` `SymSqEntire` `wave_L_inputs` `EigenformSource` `DedekindFactor` `WaveFirstLayerSum` `primeSum_bound`
- in words: `square.root cancellation` `symmetric square` `symmetric cube` `Rankin.Selberg` `Shimura.s integral` `triality`

### @que: the classical limit of the waves
- Lean: `LimitsAreArea` `QuantumUniqueErgodicity` `NoEscape` `cusp_integral_le` `HeckeRecurrent` `MeasureRigidity` `twisted_pretrace` `EisensteinPart`
- in words: `Lindenstrauss` `Soundararajan` `equidistribut` `quantum unique ergodicity` `escape of mass` `microlocal` `amplifier`

### @weil: the Weil form and the explicit formula
- Lean: `weilForm` `explicit_formula` `archKernel` `poleMoment` `primeEnergy` `weil_nonneg` `rh_iff_network` `LevinsonStep`
- formulas: `Λ\(n\) ?/ ?√n` `Λ n / `
- in words: `Weil positivity` `Guinand` `Connes` `prolate` `photon.free window` `trace formula`

## The one object

### @quadratic: X² − λX + q
- Lean: `ihPow` `dk\b` `lucasV` `heckeSeq` `frobPair` `kerrDelta` `ihara` `euler_pole_iff_horizon` `horizon_is_hecke` `horizon_iff_root` `companion`
- formulas: `1 - .{1,12} \* u \+ ` `X ?\^ ?2 - ` `X² − λX` `1 − λu`
- in words: `Frobenius root` `Euler factor` `Ihara` `Satake` `Lucas sequence` `Chebyshev` `non.backtracking`

### @step: the step at a prime
- Lean: `nbSet` `nbrIso` `LegModification` `coverOp` `heckeOp` `heckeU` `waveStep` `spStep` `kneserCount` `ssHeckeMatrix` `classSetHeckeMatrix` `Step\.Root`
- in words: `Kneser` `neighbour` `Hecke correspondence` `isogen` `covers? of (the )?(symmetry )?torus` `modification` `shtuka` `two legs`

### @network: the supersingular networks
- Lean: `ssPlaces` `ssHeckeMatrix` `B₂\(167\)` `brandt` `HalfStepFamily` `serreMoments` `networkVals` `NetworkDense` `ihara_rh` `eigenform_every_level` `modular polynomial`
- in words: `supersingular` `Brandt` `isogeny graph` `quaternion` `Eichler` `Serre.s law` `Jacquet.Langlands` `Deuring`

### @boost: rapidity, the boost, the touch
- Lean: `rapidity` `touch_heat` `photon_temps` `couplingStar` `sech` `boost_` `map_nbrIso` `swap_cosh` `flip_dilation` `complex_surface_gravity`
- formulas: `½ log [qpℓ]` `Real.log [qpℓ] / 2` `2√q/\(q \+ 1\)` `\(q ?\+ ?1\) ?/ ?\(2`
- in words: `Lorentz` `rapidity` `Wick` `touch` `ergosphere` `wedge`

### @horizon: black holes
- Lean: `kerr_isVacuum` `surfaceGravity` `kerrBL` `hawking_` `horizon_radius` `mpMetric` `first_law` `kp M a` `omp M a` `rp M a` `ergo_`
- formulas: `M ?\^ ?2 - a ?\^ ?2` `√\(M² − a²\)`
- in words: `Kerr` `Myers.Perry` `ergosurface` `extremal` `Hawking.Page` `BTZ` `Penrose process` `throat` `superradian`

### @heat: temperature, entropy, flips
- Lean: `flipRate` `heat_eq_occ` `flipEntropy` `gowdy_first_law` `HeatStep` `thermZ` `horizon_entropy` `paysHeat` `occ_planck` `entropy_of_action`
- in words: `Bogoliubov` `Gibbs` `detailed balance` `Planck` `first law` `KMS` `Cardy` `Hagedorn` `Shannon` `von Neumann`

### @photon: the vacuum, the trivial eigenvalue
- Lean: `photonFree` `photonLine` `photonCount` `vacuum_excluded` `PhotonPole` `vacuum_two_horizons` `ssMass`
- formulas: `\(p : ℝ\) \+ 1`
- in words: `trivial eigenvalue` `Perron` `constant function` `Eisenstein` `pole of ζ` `ample class` `uniform state` `all.ones`

### @flip: the involution
- Lean: `fricke` `sheet_swap|SheetSwap` `kerr_inversion` `turok_swap` `W₂` `uniformiser` `hecke_exchange` `sign_eq_neg_one_pow` `rootNumber|root number`
- formulas: `1 - s\b` `s ↦ 1 − s` `r ↦ a²/r` `q ?/ ?α`
- in words: `Atkin.Lehner` `functional equation` `inversion` `crossover` `CPT` `mirror` `half.?turn` `duality`

### @hysteresis: the band between the bounds
- Lean: `band_eq` `window_is_strip` `hawkingPage_is_vacuum` `latent` `ladder_loop` `condensed_of`
- in words: `hysteresis` `Hawking.Page` `two wells` `supercool` `Bose condens` `latent heat` `spinodal`

## Arithmetic

### @rank: ranks and Birch and Swinnerton-Dyer
- Lean: `weakBSD` `StrongBSD` `order_curveL` `sign_eq_neg_one_pow_rank` `isCongruent` `density_product` `rank_residue` `twinFrey` `sha_finite|sha_eq`
- formulas: `n ?\^ ?2 ?\* ?x` `n²x`
- in words: `Mordell` `congruent number` `parity of the rank` `Tate.Shafarevich` `Cassels` `regulator` `Tunnell` `Hohenberg.Kohn` `excess of its densities`

### @frey: Frey curves and abc
- Lean: `frey` `abcRow|AbcRow` `Beal` `szpiro` `radical` `relativeAbc` `legendre` `epoch_order` `frey_is_sheet_quotient`
- formulas: `x ?\* ?\(x ?- ?` `x\(x − `
- in words: `abc conjecture` `Szpiro` `Fermat` `Hall.s conjecture` `Legendre curve` `level lowering` `Fermat.Catalan`

### @tau: Ramanujan's τ
- Lean: `tau p` `ramanujan_tau` `lehmer` `towerLefschetz` `deligneBound` `Sym10` `tau_level` `eichlerSelberg` `hurwitzH` `no_design`
- formulas: `p ?\^ ?11` `2p\^\{11/2\}|2p¹¹` `h₁₀`
- in numbers: `4147200` `396156469247999`
- in words: `Eichler.Selberg` `spherical design` `quarter turn` `Kronecker.Hurwitz` `class number` `Kuga.Sato`

### @satotate: how the angles are spread
- Lean: `SatoTateLaw` `serreMoments` `jointLaw` `plancherel` `NetworkDense` `wilson_of_wave` `tiltedMean`
- in words: `Sato.Tate` `Plancherel` `equidistribut` `Weyl.s law` `pair correlation` `class angle`

## Lattices, codes, geometry

### @e8: E₈
- Lean: `thetaE8|E8Lattice` `octavian` `mordellRank8` `e8_shell` `e8_extremal` `H4Fold` `e8_glue`
- in numbers: `696729600` `\b2160\b` `\b240\b`
- in words: `octonion` `Hamming` `E₈` `Gosset` `Viazovska` `Coxeter` `triality`

### @leech: Leech and the rank-24 lattices
- Lean: `leechMin` `niemeier` `leech_` `thetaLeech` `golay` `isIsoDesign` `Turyn`
- in numbers: `196560` `196884` `\b759\b`
- in words: `Leech` `Niemeier` `Golay` `Conway` `Monster` `moonshine` `kissing number`

### @rank16: E₈ ⊕ E₈ and D₁₆⁺
- Lean: `CountCL` `SchottkyEigen` `genusNbr` `massGap16` `CLSpectrum` `wittRank16` `WardBalanced16` `rank16_of_gln` `D16`
- in numbers: `\b691\b` `\b405\b` `18225` `14670`
- in words: `Schottky` `Ikeda` `Siegel` `Chenevier` `rank 16` `mass formula`

### @packing: sphere packing and the magic function
- Lean: `spherePackingConstant` `kissingNumber` `euler_poisson` `leech_euler` `energy_ge` `hermite_` `CohnElkies` `twinZ` `CKMRV`
- in words: `magic function` `linear programming` `Poisson summation` `dilation` `universal optimality` `modular bootstrap` `Hermite.s constant`

### @golden: the golden ratio
- Lean: `goldenRatio` `golden_` `icosian` `count_tp` `pentagon` `fib_isSquare` `penroseTil|PenroseTiles`
- formulas: `φ ?\^ ?2|φ² = φ \+ 1` `X² \+ X − 1` `√5` `ℤ\[φ\]`
- in numbers: `\b167\b` `\b144\b`
- in words: `Lucas` `Fibonacci` `icosahedr` `quasi.?crystal` `fifth.?turn` `Hagedorn`

### @codes: codes and their duality
- Lean: `Doubly.?even|DoublyEven` `weightEnum` `rm_dual` `golay_from_tensor` `faceCode` `ConstructionA|Construction A` `code_descent|CodeDescent`
- in words: `MacWilliams` `Reed.Muller` `self.dual code` `Barnes.Wall` `toric code` `stabili[sz]er` `qubit` `weight enumerator`

### @amplituhedron: positive geometry
- Lean: `flips_two|flips_four` `Amplituhedron` `canonical4` `plucker` `Cosmo` `positroid` `boundary measurement`
- in words: `positive Grassmannian` `sign flip` `cosmohedron` `associahedron` `on.shell diagram` `triangulation` `Arkani.Hamed`

## Matter and light

### @colour: light against gluons
- Lean: `light_balanced` `light_stays` `swap_price` `free_iff` `colour_sum` `baryon` `CarriedColour` `two_turns` `suGauge`
- formulas: `U ?\* ?V ?\* ?U⁻¹` `\[A, B\]`
- in words: `commutator` `abelian` `U\(1\)` `gluon` `non.?abelian` `colour frame`

### @dirac: Dirac, the electron, its strength
- Lean: `hop_is_dirac` `dirac_iff` `minimal_coupling` `QuarkPair` `twistor` `wilsonTerm|WilsonGap` `goldenDirac|GoldenDirac` `every_coupling`
- in numbers: `137\.03` `\b197\b`
- in words: `spinor` `chirality` `Dirac` `Wilson term` `zitterbewegung` `anomalous magnetic` `face.centred cubic` `fine.structure`
