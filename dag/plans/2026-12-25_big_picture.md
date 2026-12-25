# The big picture: what the tree holds, and how it is one thing (2026-12-25)

Written for Tom's "we have a bunch of new or near new big math and big picture what we are doing here" and "keep reading
there is much more". It follows `2026-12-23_physics_maths_diagnostic.md` and does not repeat it: that file reads the dag
row by row; this one reads the tree by **body of work** and says what the bodies are together.

How it was made. Ten readers, one per body of work, each read the Lean and the notes of its body and wrote down the
headline theorems, the central objects, the method, where the body meets the others in Lean, and where the same object is
on disk on both sides with no Lean between them. The ten reports are 5,178 lines. Nothing was built for the reading.
"Proved" means what the files and their `Axioms/` outputs record. Every "not joined" in §5 says how it was checked. The
joins written in Lean since are in §5's last list. Short forms: `VW/` = `Vendor/Whole/`.

---

## 1. The picture on one page

Every body of work in the tree is about one of three things, or is a meeting of two of them.

**1. One hole (local).** At each prime `q`, one quadratic `X² − λX + q`. Its two roots are the two horizons of a Kerr hole
(`M = λ/4`, `a = √q/2`), the two Frobenius roots at `q`, and the two sides `q^s`, `q^(1−s)` of an Euler factor. One map,
`r ↦ a²/r`, exchanges them. `λ² ≤ 4q` is at once: Ramanujan's bound, Hasse's bound, "no real horizon", "inside the light
cone", and `Re s = ½`. This is proved in a dozen readings (diagnostic §1).

**2. The glue (global object).** The holes at all primes are tied into one object: a finite set of classes (lattices, or
supersingular curves), each with a weight `1/|Aut|`, and at every prime a step operator that sends a class to its
neighbours. The step has a vacuum, the constant vector, which Tom calls the photon. Everything else is matter. **The one
number that matters is how much the step shrinks matter relative to the vacuum.** That number is Ramanujan's bound on a
Brandt walk, the mass gap of a transfer operator, the gap `691·t(p)` between `E8 ⊕ E8` and `D16⁺`, and (for `ζ` itself)
the zeros being on the line.

**3. The balance (how global theorems close).** Each of the big global proofs on disk ends with the same move: an
arithmetic object (a number, a tensor, a lattice) is changed at finitely many primes, the changes are measured at every
place including `∞`, and the measurements add up to zero or to something of one sign. That is the product formula. The
tree's own name for it is a lattice modification with legs, `∞` among them, whose total change of degree is zero: a shtuka.

**The largest single fact the reading found.** OpenAI's proofs (ERH, abc, Beal, BSD rank) and Alpöge's proofs (ERH, Artin,
and all 41 of his statements: abc, Szpiro, Vojta, Mordell, Bombieri–Lang, Zilber–Pink and the rest) were written
independently, and they run on the same new object: **a price on tensors placed at points of the plane**. It adds under
tensor product, can only drop under a local contraction, scales with the positions, and charges a shared tensor the mean
width of its points times its number of bits. On both sides one product-formula inequality for that price, over all primes
and `∞`, closes every theorem. On Alpöge's side one lemma, a lower bound for two crossing copies of the identity on the
diagonals of a square, sits under all 56 of his target theorems. The tree's own objects are this object's smallest case:
Tom's hole is its one-bit tensor (`code_eq_tpow`), and the balanced lattice with `∞` as a leg is the case of equality of
its product formula. In Lean so far: the two prices charge the same width and the same cost for a shared tensor
(`RH.PictureJoins.width_eq_w844658`, `w830936_shared_eq_label_cost`, written from this reading). No Lean map between the
two structures, and no statement joining their two product formulas, yet (§3.3, §5 A).

Where each big result sits:

| result | Lean | kind | how it closes |
|---|---|---|---|
| RH, and ERH for every number field | `OAI…dedekindZeta_criticalLine`, `RH.riemann_hypothesis` | glue | balance: the product formula for priced tensors, `ColdPrice.exists_pf` |
| ERH again; Artin holomorphy; Artin GRH; Dedekind's conjecture | Alpöge `w697485`, `w897157`, `w934547` (`RH.AlpogePortErh.erh`, `RH.AlpogePortTargets.*`) | glue | balance: product-formula inequality `w626813` on a lattice of subspaces with structure at every prime |
| Alpöge's 41 statements: abc and Szpiro over number fields, Vojta, effective Mordell, Bombieri–Lang, torsion, Shafarevich, Roth, Zilber–Pink and the rest | 56 target theorems in `.lake/alpoge_dl`; statements in `VW/Dec13/AlpogeStatements/` | glue | the same balance and the same tensor bound as his ERH; Zilber–Pink takes ERH for Dedekind zetas as an input |
| GRH for Dirichlet `L` | `New.grh` (`RH.generalized_riemann_hypothesis`) | glue | balance: covolume of a chain of theta lifts bounded both ways, closed by `HeightLe` over all `ℓ` |
| abc, with an explicit constant | `OAI…ABC.abc`, `explicit_abc_bound` | glue | balance: the same priced-tensor product formula as RH |
| Beal, hence Fermat | `OAI…Beal.conjecture`, `fermatLastTheorem` | glue | balance: `Spectral.inequality`, flags at the places of a CM field |
| BSD rank over `ℚ`; modularity; RH for `L(E,s)` | `weakBSD`, `LT.modularity`, `RH.DensityFunctional.weakBSD_rat` | glue | balance: savings `k log p` of a common quotient mod `p^k`; Haar law of Frobenius rotations |
| Yang–Mills exists in 4D, every compact simple group | OpenAI `JointExistence` | step with a vacuum | the gap of that step at their coupling is not in it |
| Ramanujan at every prime level | `RH.FltInputs.ramanujan_every_level` | step with a vacuum | Eichler–Shimura and Weil, from the Fermat tree |
| Ogg's theorem | `RH.OggTheorem.ogg`, `oggCurves`, `oggRings` | glue (its Frobenius) | Deuring both ways, class-number bound, certificates |
| Even unimodular lattices at ranks 8, 16, 24 | `mordellRank8`, `wittRank16`, `niemeier` | glue made actual | theta series plus root systems |
| Rank-16 gap `691·t(p)`; Lehmer below 5970239999 | `massGap_lattices_every_prime`, `RH.LehmerClasses` | step with a vacuum | Kneser's count, reciprocity |
| `E8` and Leech are the densest packings | `spherePackingConstant_eight`, `_twentyFour` | the hole's packing | Math Inc's proofs, joined to the tree's lattices |
| Einstein's equations to Hecke waves (Root I, 45 clauses) | `RH.GravityLaw.Root.RootI` | hole and step, from the metric | theorems, with named choices of quantisation |
| Kerr: vacuum, mode stability, Penrose process | `kerr_isVacuum`, `hole_noMode_all`, `mined_eq_stiffness` | one hole | from the metric |
| The four transcendence statements | `OAISchanuel` and three more | independence of the holes' clocks | statements only; their proofs are not on disk |

What the tree is doing, in one sentence: it takes the global theorems of arithmetic that now have Lean proofs and the
physics that can be derived in Lean from Einstein's equations, and shows they are statements about one object, a family
of holes, one per prime, glued into a lattice whose changes balance over all places.

---

## 2. The bodies of work

Each is on disk in full. Folder names say where, nothing more.

| # | body | where | what it proves | size read |
|---|---|---|---|---|
| 1 | OpenAI's ERH and its library | `Ports/OpenaiErh` (14,697 modules compile on our pin) | ERH for every Dedekind zeta; RH; every Hecke and Artin `L`-function regular off the line; Chebotarev; class field theory; Tate's functional equation for every number field (`Test.Z_fe`) | report 390 lines |
| 2 | OpenAI's abc and Beal | same port, `ABC/` 306 files, `Beal/` 655 files | abc; effective abc with constant `cutoff δ` (the tree evaluates `cutoff 1 = 3^2^2^(3·2^9600000)`); Beal for all exponents ≥ 3; FLT without modularity | 573 |
| 3 | OpenAI's BSD rank | same port, `BSD/`, `RankCircuits/`, `EllipticRank/` | rank = order of vanishing for every `E/ℚ`; modularity of every `E/ℚ`; RH for `L(E,s)`; effective prime number theorem; a Sato–Tate-type Haar law for Frobenius rotations. Sha finite is not stated in the 105 Sha files | 379 |
| 4 | OpenAI's transcendence statements | `Definitions/Def_U64_OAIStatements.lean` | four Props (Schanuel, log independence, `π` with `log p`, `e` with `π`); the tree proves Schanuel gives the other three (`RH.FourRows.schanuel_root`). Their proofs are not on disk; the tensor-height obstruction they share with ERH is (`HeightObstruction.of_estimates`) | in 2 |
| 5 | OpenAI's Yang–Mills | `intake/raw/yangmills_ym`, `Ports/OpenaiYm` | existence of the 4D theory with trace law and asymptotic freedom | 728 |
| 6 | Alpöge's project-zeros | `Ports/AlpogeZeros` | ERH for every Dedekind zeta, Artin holomorphy, GRH for every Artin `L`, Dedekind's conjecture | 553 |
| 7 | grh-compact | `Ports/GrhCompact` | GRH for Dirichlet `L`; a library with the Weil representation, Siegel–Weil, Rallis, Galois representations of definite unitary eigenforms, pseudocharacters, Chebotarev, Artin reciprocity | in 6 |
| 8 | Alpöge's other fourteen projects | `.lake/alpoge_dl/tar` (100,481 Lean files, 39,600 distinct, 15 projects); statements in `VW/Dec13/AlpogeStatements/`; project 10's implications ported in `VW/Dec19/MordellWeil/` | 41 statements, 56 target theorems (see below) | report 673 lines; all files parsed by script, about 140 read |
| 9 | The Fermat tree | `Vendor/FLT` (3,971 statements), `.lake/flt_fetch` | modular curves, Eichler–Shimura, Weil, Deuring, Čerednik–Drinfeld; wired here as `RH.FltInputs` | 586 |
| 10 | ym_gap | `.lake/ym_gap` (511 files), `VW/Nov17/YmGapNewer` | the gap reduced to a contraction on one word at a time; proved in 2D and on Brandt walks; one open statement in 4D | in 5 |
| 11 | Math Inc's sphere packing | `VW/Dec14/LeechLattice/SP` | `E8` and Leech optimal, in the build at our pin | in 14 |
| 12 | Stoll's Mordell–Weil | `VW/Dec19/MordellWeil` | `E(ℚ)` finitely generated on Mathlib's curves | in 3 |
| 13 | The tree: shtuka line | `VW/Dec13`–`Dec25` (`ShtukaRungs`, `AbsoluteShtuka`, `GlobalShtuka`, `OggTheorem`, `FltInputs`, `DeuringBridge`, `SpectralShtuka`) | the glue as a definition with theorems; Ogg; Deuring both ways; Ramanujan and Ihara at every prime level | 586 |
| 14 | The tree: lattices and codes | `VW/Dec24` (`WittEight`, `WittSixteen`, `NiemeierClasses`, `D16Rung`, `PlaneJoins`, `PackingJoins`), `VW/Dec25/ToricCode` | the classifications; rank divisible by 8; Kneser's count; Hecke's theorem at every rank; every Kneser step is shear, boost by `p`, shear; codes from one hole | 663 |
| 15 | The tree: physics | `VW/Dec24/GravityLaw` (583 files with its neighbours) | Root I; Kerr path; covers are Hecke operators; the hole of a prime; Penrose process is stiffness; many points | 354 |
| 16 | The tree: Yang–Mills | `VW/Dec23/TransferOperator`, `OneBox`, `VW/Dec24/OpenaiLawBridge`, `TwoDTransfer`, `HeckeCoupling` | the 4D transfer step; the gap at small `β` and at matched coupling of large Hecke degree; one-box criterion; 2D at every coupling; this lattice is OpenAI's | in 5 |
| 17 | The tree: the RH era | `Theorems/`, `Vendor/Oct31`–`Nov21` | Weil's form on windows, the rung function `ζ(w)ζ(w − D/2 + 1)`, the exponent ladder `l^ρ + l^(1−ρ)`, the Leech lock; each an equivalence with RH, now all tied out | in 14 |
| 18 | The tree: after BSD | `VW/Dec24/DensityFunctional`, `VW/Dec25/CongruentNumbers`, `VW/Dec24/FourRows` | rank as a residue of the densities at the primes; every squarefree `n ≡ 5, 7 mod 8` is congruent; Szpiro, Hall, Lang and integral-point bounds from abc with Alpöge's implications ported | in 3 |
| 19 | The origin document and the thesis | `docs/DERIVATION_CHAIN_CLEAN.md`, `intake/raw/thesis_*` | Tom's framework from January 2026 on; mapped seed by seed to Lean names in the reader's report (43 January seeds, 106 hints) | 279 |

**Alpöge's 41 statements** (from `intake/raw/plans_2026-12-14/alpoge_verified/NOTES.md`): abc over `ℚ`, over number
fields and relative; Szpiro three ways; Vojta; Bombieri–Lang; effective and sharp Mordell; uniform Mordell counts; the
torsion conjecture; Lang–Silverman; Shafarevich; effective Faltings; Bogomolov–Miyaoka–Yau; effective Roth, Ridout and
the subspace theorem; the height conjecture; Erdős–Szemerédi; Skolem's problem and positivity; Fueter–Pólya; Serre
uniformity; polynomial values; the four-term equation; class groups and fields; Zilber–Pink; ERH; Artin holomorphy;
Dedekind's conjecture.

What the tenth reader found in them:

- **One engine under all of it.** 1,733 modules lie in the import cone of every one of the 56 target theorems, and every
  target reaches one theorem, `w357961.v810778.w423685 : w026558`: two crossing copies of the identity on the diagonals
  of a square cannot be approximated by fewer than `2^(δN)` cycle-shaped tensor networks.
- **The chain.** That bound gives a price on tensors at points in which the diagonals of a square are longer than its
  sides (`v412880`, `w219943`); then a flat model on the plane (`Flat`, `w039973`, with a Liouville inequality:
  archimedean size against `p`-adic divisibility); then a measured lattice over `ℚ` (`v827334`: a continuous dimension
  function with a Gaussian law for how subspaces meet, a degree `Δ ℓ` at every prime and `J` at `∞`, tied by
  `star : Σ log ℓ · (J − Δ ℓ) ≤ height`); then two polynomial-method hubs, where the lattice is the large-dimension limit
  of dimension counts of polynomial spaces (the counting behind Roth's lemma). Most of the 41 statements come straight
  off the hubs. Project-zeros' core `v746865` is the same lattice with an `ℓ`-adic structure added.
- **The order among the statements**, each arrow found by name in the proof: abc over `ℚ` → Szpiro over `ℚ` (also the
  sharp form) → Serre uniformity above `2^2^161`; abc over fields → sharp Szpiro over fields; torsion → Lang–Silverman;
  effective Mordell and Shafarevich → sharp Mordell, Shafarevich → Bogomolov–Miyaoka–Yau; Lang–Vojta finiteness →
  Bombieri–Lang heights and Shafarevich for varieties; **ERH for every Dedekind zeta → Zilber–Pink**. Vojta is used by no
  other target: Mordell, Bombieri–Lang and abc are siblings of it on the same hubs, not consequences.
- **In the build.** All 1,733 engine modules are in `Ports/AlpogeZeros` by name (the tensor bound, the price, the flat
  model, the lattice). The hub files are not (`P/M14770`, `M56484`, `M44363`, `M95433`, `M51623`). Project 10's
  abc ⇒ Szpiro, Hall, Lang and integral points are ported and used (commit `729707e8a`). What is left to port, by
  project: from 1,331 modules (project 13) to 11,284 (project 01); single targets with the smallest cones are abc over
  `ℚ` (2,511 modules, 1,844 names already in the port), Roth (2,564), Mordell for plane curves (2,696); his qualitative
  abc needs 275 modules beyond the port.

---

## 3. The three objects, with what is new on each since 12-23

### 3.1 One hole

Unchanged as algebra (diagnostic §1). What Dec 24–25 added is that the hole is now a solution of Einstein's equations
with the arithmetic read off the metric, not only a closed formula:

- Between its horizons a Kerr hole is a Gowdy space-time. The shape of its symmetry torus moves on the modular table from
  the boundary point `−Ω₊` to `−Ω₋` (`kerr_interior_torus`, `inner_horizon_cover_rung`).
- For the hole of a prime `Ω₋ = pΩ₊`: the inner end is the degree-`p` cover of the outer end; the ratio of horizons is `p`
  and the time between them is `log p`.
- The covers of degree `p` of the torus are again vacuum solutions, `log p` earlier, and their sum is the Hecke operator
  (`coverOp_eq_heckeOp`). The sum over all covers is the wave times its `L`-function (`wave_cover_sum`).
- What can be mined from the hole (Penrose) is the stiffness of a gauge lattice and the one-plaquette Wilson factor
  (`mined_eq_stiffness`, `wilson_factor_eq_spin`).
- A Kneser step at `p` on any even lattice is shear, boost of rapidity `log p`, shear, after one hyperbolic plane is
  added (`RH.D16Rung.nbrIso`, `RH.PlaneJoins`). The boost is the Wick angle at `q = p²`, the photon's hole with horizons
  `p/2` and `1/(2p)`, OpenAI's Minkowski shift (`boostU_shift`) and grh-compact's Levi element (`SplittingPlane`).

That the hole of a prime "is" the prime stays a definition (`M = (p+1)/4`, `a = √p/2`); everything after it is a theorem.

### 3.2 One step with a vacuum

The same object in each dress. A symmetric positive step `T`, a fixed vector `Ω` with `TΩ = Ω` up to a scalar, and the
ratio by which `T` shrinks the complement of `Ω`.

| dress | the step | the vacuum | the ratio | status |
|---|---|---|---|---|
| supersingular curves mod `p` | Hecke `T_ℓ`, as `YangMills.HalfStepFamily` | constants, eigenvalue `ℓ + 1` | `2√ℓ/(ℓ+1)` | proved at every prime level (`ramanujan_every_level`, `icosian_every_level`) |
| even unimodular lattices, rank 8 | Kneser neighbours | the one class | none: one class | proved (`mordellRank8`, `d4_class_one`) |
| rank 16 | Kneser neighbours on `{E8⊕E8, D16⁺}` | `(1,1)` | gap `691·t(p)`, eigenvector `(405, −286)` | proved for the lattices themselves (`massGap_lattices_every_prime`); that `t(p)` is `τ(p)`'s formula is `CountCL` |
| rank 24 | Kneser neighbours on 24 classes | constants | `Δ` again | classes proved (`niemeier`); the genus record at 24 not yet a theorem |
| 2D Yang–Mills | slice kernel | spin 0 | exact, `ĉ^L` | proved at every coupling (`uniformGap2D`) |
| 4D Yang–Mills, the tree's lattice | `transfer N L β` | top eigenvector | `HasRatio`, `UniformGap N β` | proved for `β ≤ 1/160` and at matched coupling of large degree; from one box in general (`uniformGap_of_box`) |
| 4D Yang–Mills, OpenAI's continuum | `e^(−tH)` | `V.omega` | `ContractsAt V ℓ w` | existence proved; the ratio at their coupling open |
| quantum gravity at one point | Laplacian on the table; Hecke operators as covers | none in the odd sector | `λ_p² ≤ 4p` is `RamanujanPetersson` | waves, line `Re s = ½`, Weyl law proved; the bound is an open input |
| many points on a circle | coupled tables | ground state | gap at each `N` (`many_points_vacuum`) | uniform in `N` is `ContinuumCore` |
| `ζ` itself | the pairs `l^ρ + l^(1−ρ)` | the pole | `F.Ramanujan ↔ F.OnLine` | `rh_iff_ramanujan_pairs`; RH supplies it |

Two things follow from reading them side by side. First, the Brandt walk and the lattice walk already share a type
(`GluedGenus`; `ssGenus` is `brandtGenus` transposed), and `ramanujan_every_level` already concludes in ym_gap's type. So
"mass gap" is a theorem at every prime level of the arithmetic dress and at rank 16 of the lattice dress; it is open only
in the two physical dresses at weak coupling. Second, the four definitions of "shrinks off the vacuum" (`Walk.Contracts`,
`VacuumStep.Contracts`, `ContractsAt`, `HasRatio`) had no Lean statement with two of them as instances. The first is now
written: `RH.PictureJoins.halfStep_hasRatio`, a Brandt walk with Ramanujan's bound satisfies the transfer operator's
`HasRatio` with ratio `2√q/(q+1)`, and `brandt_hasRatio_every_level_supplied`, at every prime level with no hypothesis
left, the ratio being less than 1 (§5, B1). One caution it records: the Brandt step is symmetric with a vacuum but not
positive (at level 11, `q = 2`, it has the eigenvalue `−2/3`); `HasRatio` asks only that the vacuum's eigenvalue be
positive.

### 3.3 One balance

| proof | its object | its balance | already written on the tree's `LegModification`? |
|---|---|---|---|
| OpenAI, ERH | a tensor laid out at points of the plane, with a price | `ProductFormulaAt`, `ColdPrice.exists_pf` | at one site and at many sites for integers: `total_drop_le`, `levelZ_price`, `levelZ_manySite` (`VW/Dec12/OpenaiErh`). The general statement is named in no tree file |
| OpenAI, abc | the same price with a menu | `HeightPrice.HasPrice`, `pf_restrict` | the Frey modification: `frey_szpiro_legs`, `legWeight_eq_logarithmicRadical` (`VW/Dec14/AbsoluteShtuka`) |
| OpenAI, Beal | flags at the places of a CM field | `Spectral.inequality` | yes: `flagMod_degChange`, `sum_delta_rat`, `flagsInf_balancedInf_iff_j` (`VW/Dec24/SpectralShtuka`) |
| OpenAI, BSD rank | common quotient of sections mod `p^k` | the saving `k log p` | yes: `quotMod_degChange_eq_sum`, `quotShtuka`, `frobShtuka` (`VW/Dec20/BsdRank`) |
| Alpöge, ERH, Artin and the 41 statements | a price on tensors at points of the plane (`v412880`, `Flat`), then a measured lattice over `ℚ` with a degree at every prime and at `∞` (`v827334`; with `ℓ`-adic structure, `v746865`) | `w988133.star`, `w626813`, and the Liouville inequality of `w039973` | no |
| grh-compact, GRH | covolume of a chain of about `√x` theta lifts between a definite and an indefinite unitary group | `HeightLe` (`Ports/GrhCompact/New/Heights/Heights.lean:22`) | no; its Eichler map and Levi element are the Kneser step (`RH.PlaneJoins`) |
| the tree | `LegModification`, `AbsShtuka`, `AbsShtukaInf` | `AbsShtuka.balanced_legs : degChange = 0`; `log_down`, `log_up`; real lattices at `∞` | the type itself |

Four of the six global proofs have had their closing step written as the degree balance of a lattice modification. The
two left are Alpöge's and grh-compact's. No single theorem has the six as instances.

**OpenAI's price and Alpöge's price are the same object**, definition against definition:

| | OpenAI (`Ports/OpenaiErh`, `ERH/Price/Defs.lean`, `Transcendence/Tensor/Flat/Defs.lean`) | Alpöge (`Ports/AlpogeZeros`, `P/M64375`, `P/M82827`, `P/M11015`) |
|---|---|---|
| what is priced | a tensor laid out on sites that are points of `EuclideanSpace ℝ (Fin 2)` | a rational tensor with legs at points of `EuclideanSpace ℝ (Fin 2)` |
| tensor product | `val_tmul`: prices add | `mul`: prices add |
| local contraction | `mono_kernel`: the price does not rise | `v949032`: the price does not rise |
| scaling the positions by `t` | `ColdPrice.hom`: the price scales by `t` | `w735106`: the price scales by `t` |
| the width charged | `Flat.width S = √(2π) · E_g[max_{x∈S} ⟨g, x⟩]`, `g` a standard Gaussian | `w844658 y = ½ ∫₀^{2π} max_v ⟨u_θ, y_v⟩ dθ`, half the perimeter of the convex hull |
| a shared tensor of alphabet `M` at those points | `Label.cost = width · log₂ M` | `w383758 : price = w844658 · log M` |
| sums | LogSumExp at width `W s` | `max` plus the shared tensor's price |
| the balance | `ProductFormulaAt` | the Liouville inequality of `w039973`, then `w988133.star` |

The two widths are one number: a standard Gaussian in the plane is a Rayleigh radius of mean `√(π/2)` times a uniform
direction, so `√(2π) · E_g[max ⟨g, x⟩] = ½ ∫₀^{2π} max ⟨u_θ, x⟩ dθ`. **This is now a Lean theorem**,
`RH.PictureJoins.width_eq_w844658 : Flat.width (Finset.univ.image y) = w844658 y`
(`VW/Dec25/PictureJoins/PlaneWidth.lean`), and so is the shared tensor's cost,
`w830936_shared_eq_label_cost`: in every flat model Alpöge's price of the shared tensor of alphabet `M` at the points `y`
is `log 2` times OpenAI's `Label.cost` (natural logarithm against bits). OpenAI's own files already carried the radial
half: `width_eq_angular` (`ERH/Angular/Width.lean`) writes their width as an integral against half the arc length on the
unit circle; Alpöge's definition is that integral in the angle. The sum laws differ, and no Lean maps one structure to
the other yet.

Alpöge's crossing tensor, `[x₀ = x₂ ∧ x₁ = x₃]` on `(Fin 2^N)⁴`, is the `N`-th tensor power of a one-bit tensor, as the
tree's code is the `n`-th tensor power of the hole `(−1)^(ax)`; the hole is the one-bit identity followed by a Hadamard
on one leg. And his lattice's degree at `ℓ` is unchanged when a column is scaled by `ℓ` and its shift raised by one, so
scaling moves it by `v_ℓ · log ℓ`, against a degree at `∞`: the tree's `LegModification.localChange = v_p(index) · log p`
with `Balanced`, and `RH.CdBalance`'s `BalancedInf`, are the case of equality on an honest `ℤ`-lattice with one or two
legs; his is the inequality on a limiting lattice where every prime is a leg.

Inside OpenAI's code the sharing is literal: abc's `HeightPrice.exists_price`, ERH's `Price.Height.exists_price` and the
Schanuel library's `HeightObstruction.of_estimates` are one call chain. RH, abc and the transcendence work rest on one
lemma, "there is a cold tensor price with the product formula on every number field". The tree's own code tensor (one
hole, `(−1)^(ax)`, tensored up to Hamming, `E8`, Golay, Leech) lives in that price: `RH.OpenAIERH.Tensor.code_eq_tpow`.
That is the place where Tom's "one hole is one bit, glue them and you get the codes and lattices" and OpenAI's proof
object are the same Lean term.

### 3.4 The line

`½` is where 3.1 and 3.3 meet. For one hole it is `λ² ≤ 4q`. Where it is derived and where it is put in is in the
diagnostic §2.2; the additions:

- For the Hecke waves it comes from the Laplacian being self-adjoint on the table (`wave_on_half_line`), and the edge of
  their strip has no zero (`RH.GravityLaw.Root.waveEdge`, 12-25).
- For supersingular curves it is Weil's theorem through Eichler–Shimura, at every prime level.
- For `ζ`, Dedekind, Hecke, Artin and Dirichlet it is the balance of 3.3, three times over.
- For `L(E,s)` it falls out of the same inequality that gives rank ≤ order (`Radial.ellipticRH`).
- For the rank-16 lattices, Deligne at `p` is "the gap `691·t(p)` lies in the Ramanujan window" and Lehmer is "the gap is
  off its centre" (`VW/Dec24/SpectralShtuka/SpectralWitt.lean`).

---

## 4. Where the bodies already meet in Lean

One or two names per pair; the readers' reports have the full tables.

| pair | the join |
|---|---|
| OpenAI ERH ↔ Alpöge | `RH.AlpogeStatements.alpoge_iff`; `RH.AlpogePortErh.criticalLine` (Alpöge's port proves OpenAI's statement); `RH.DedekindLine.alpoge_erh` (and the reverse) |
| OpenAI ERH ↔ grh-compact | `RH.ProofStitch.dirichletCriticalLine_of_alpoge`; `RH.HeckeEulerStitch.algHeckeCharEquiv`; `lambdaClass_eq_mass` |
| all three RH proofs ↔ the shtuka | `RH.ProofStitch.shtuka_picture_proved`; `innerHorizon` (every strip zero has real part `r₋ = ½` of every rung); `gaussSum_on_spin_circle` |
| OpenAI's tensor ↔ codes and lattices | `code_eq_tpow`; `RH.Turyn.golay_from_tensor`; `RH.ToricCode.codeOn_eq_tpow` |
| BSD rank ↔ the shtuka | `ramanujan_iff_graphPositive`; `quotShtuka`; `frobShtuka` |
| BSD rank ↔ physics | `rank_residue`, `wave_rank_residue`: the rank of `E(ℚ)` and the central order of a Hecke wave are one residue of the densities at the primes |
| abc ↔ Frey ↔ the Fermat tree ↔ Alpöge's heights | `abc_iff_freySzpiro`; `conductor_freyCurve`; `abc_iff_height_rat`; `RH.FourRows.szpiro_of_abc` with `oneBound_152` supplied |
| Beal ↔ the completed Dedekind zeta ↔ Deligne and Lehmer | `beal_constant_eq_alpoge`; `conj_inv_ratio_iff_local_rh`; `lehmerTau_iff_admissible` |
| Fermat tree ↔ ym_gap | `ramanujan_every_level` concludes in `YangMills.HalfStepFamily`; `RH.IcosianEveryLevel.icosian_every_level` |
| grh-compact ↔ the Fermat tree | its Frobenius places supply the Brandt and Eichler–Shimura inputs (`RH.FltInputs.valuationSubring_exists_liesOverPrime_isFrobeniusAt_ratAlgClosure`) |
| grh-compact ↔ lattices | `shear_eichler`; `spaceE8`, `spaceE8E8`, `spaceLeech` as its hermitian spaces; `RH.EichlerHurwitz` |
| lattices ↔ packing ↔ colour | `kissingNumber_eight_eq_colour_states` (`240 = 24 + 8·27`); `niemeier_optimal_iff` |
| lattices ↔ physics | `kneser_walls` (the M-theory walls are the `E8 ⊕ U` of the step); `ae3_in_star`; `boost_horizons` |
| Yang–Mills: tree ↔ OpenAI ↔ ym_gap | `RH.OpenaiLawBridge` (`wilsonAction_eq`, `periodZ_eq_boxZ`); `RH.GrassmannLevels` (ym_gap's G3, G4 proved here) |
| Yang–Mills ↔ RH | `riemannHypothesis_iff_ymTorus`; `rh_iff_gram_gt_seven_halves` (OpenAI's positivity notion on the Weil kernel) |
| Yang–Mills ↔ Hecke | `hecke_ratio_le_weight`, `matched_uniformGap`: at one coupling per `q` the Wilson link average is Ramanujan's ratio |
| Yang–Mills ↔ the hole | `mined_eq_stiffness`; `wilson_le_mined`; `planeFlux_term_bridge` |
| physics ↔ OpenAI ERH | `lag_is_potential` (the clock lag of a prime is OpenAI's Bose potential); `holeBand_fundamental` |
| physics ↔ supersingular curves | `schwarzschild_quaternion_algClosed`, `flux_quaternion_algClosed`; `coverAll_eq_sum_primCover` |
| transcendence ↔ the holes | `prime_touches_of_piPrimeLogs` (conditional); `heckeAngles_linearIndependent` (no hypothesis) |
| modular forms: OpenAI ↔ the tree | Ramanujan's equations for `E₂, E₄, E₆` used by name in `VW/Dec24/LehmerClasses/EisensteinTheta.lean` |

Pairs with no meeting found by the readers: BSD ↔ Yang–Mills; abc and Beal ↔ Yang–Mills; Ogg's Monster primes ↔ the
Leech lattice (a shared list of numbers, no statement).

---

## 5. The same object on disk on both sides, no Lean between them

Each line: the two names, then what the identification is. "Checked" means that on 12-25 no `.lean` file under `Vendor`,
`Theorems` or `Definitions` names both sides (`rg --no-ignore`, lists in the session's notes); "reader" means it rests on
the reader's own search only. Search again by name before building any of them.

### A. The balance as one statement

- **A0. The two prices are one.** The width and the shared tensor's cost are done (see the list of joins written, below).
  Left: a map between the structures `ColdPrice` and `Flat`, whose sum laws differ (LogSumExp at a width against `max`
  plus the shared tensor's price); then the balance, `ProductFormulaAt` against the Liouville inequality and
  `w988133.star`. The cost theorem equates Alpöge's price with OpenAI's defined number `Label.cost`; that `Label.cost`
  is OpenAI's operational price (`FTP`, `TP`) is in their files and is not restated.
- **A1. Alpöge's product formula on the shtuka.** `w988133.star` (`P/M64137`) and `w626813`
  (`Ports/AlpogeZeros/AlpogeZeros/P/M32461.lean:46`) against `RH.AbsoluteShtuka.LegModification.localChange` and
  `RH.CdBalance`'s `BalancedInf` (§3.3). Checked: no tree file names `w626813` or `v746865`.
- **A1′. The crossing tensor and the code tensor.** `w747749` against `code_eq_tpow`: both are tensor powers of a
  one-bit tensor, equal in price up to a Hadamard on one leg. Reader.
- **A2. grh-compact's heights on the shtuka.** `HeightLe` and its closing lemma against the same. Checked: the only
  `HeightLe` in `Vendor` is Alpöge's project-10 name, a different object.
- **A3. One price.** `HeightPrice.HasPrice → Price.LocalProductFormula` (abc's price is ERH's with the menu forgotten),
  and `ColdPrice.exists_pf` stated on `LegModification` beyond one site. Checked: `ProductFormulaAt`,
  `LocalProductFormula` and `heightObstruction` occur in no tree file.
- **A4. abc's saving as a degree.** abc's `Gauge.mean f ≤ −ζh` against Beal's `delta` and `sum_delta_rat`. Reader.
- **A5. Frobenius twice.** Alpöge's `w347031` (the measure on the reduction mod `P` is unchanged by the `P`-th power)
  against the Frobenius of `ssGenus`. Reader.
- **A6. grh-compact's definite unitary forms are glued genera.** `(stdSpace E n).forms` against `GluedGenus`,
  `brandtGenus`, `Shtuka k`: all are finite class sets with weights `1/|Aut|` and Hecke matrices. The class map
  `L ↦ L ⊗ 𝓞_E` and the comparison of Kneser neighbours with its Hecke operator at a split place are not written.
  `bridge_rank_two'` is the rank-2 trace side, done. Reader.
- **A7. Siegel–Weil.** grh-compact's `siegel_weil` (genus average of theta is an Eisenstein series) against the rank-16
  genus and its `691`. The tree has its own coefficientwise form at rank 24 (`RH.ShtukaThree.siegel_weil`), and
  `VW/Dec24/PlaneJoins/SplittingSpace.lean` imports grh-compact's and notes it needs a complete splitting.

### B. The step with a vacuum as one type

- **B1. A Brandt walk as a `HasRatio`.** Done for the Brandt walk (see the list of joins written, below), with
  `hasRatio_cluster` applied to it. Left: the same for the rank-16 walk, with ratio `1 − 691·t(p)/N`;
  `contracts_iff_area` and `Spectral.double` on the Brandt step. The Brandt mass gap (`RH.YMDictionary.finite_massGap`, on a `BrandtTower`) and the rank-16 one
  (`ham16`, `VW/Dec13/Rank16Holonomy/Rank16MassGap.lean`, on `heckeAt (rank16 …)`) are written in parallel; one theorem on
  `heckeAt` of a connected glued genus would have both, and `ssGenus`, as instances.
- **B2. The gap ym_gap needs is the gap the tree defines.** ym_gap's `SliceRatio G β n r` against
  `HasRatio (transfer (n+1) L β) r`; the partition functions already agree (`periodZ_eq_boxZ`). With it `UniformGap`
  gives ym_gap's `RatioBaseAt`, so `SmallBox` at OpenAI's coupling would feed their theory. Checked: `SliceRatio` is in
  one tree file, with neither `HasRatio` nor `UniformGap`.
- **B3. The one-box criterion is a bound on a hole's spin.** ym_gap's `spinSqAt` and the tree's `boxDefect` are both
  `1 − Z(2T)/Z(T)²`; with `double_ratio_share`, `boxDefect < 1/80` reads `(a/M)² < 1/40` for the thermal hole of one
  box. Reader.
- **B4. The Krein pencil.** `4ℓ‖u‖² − ‖T_ℓ u‖²` on the Brandt tower (`pen`) against `w²‖u‖² − ‖e^(−ℓH)u‖²` on
  Yang–Mills (`contractsAt_iff_no_negPlane`). "At most one negative square" is a theorem for the tower and the open
  statement for Yang–Mills; the match is in prose. Also ym_gap's `gapAbove_iff_foldHorizon` (the open inequality is "the
  horizon function of the hole of `q` is nonnegative on the step") is cut from the build copy, so the Kerr files do not
  see it. Reader.
- **B5. ym_gap's levels as supersingular places.** For the supersingular places this is done
  (`RH.IcosianEveryLevel.hecke_eq_step`). Left: ym_gap's `TwoIsogenyLevel` allows any 2-isogeny-closed set of
  `j`-invariants; the 23 certified tables at level 167 (`brandt167q<q>`) and the 58 certified levels of `Vendor/Nov03/FillM8.lean`
  are not identified with `ssHeckeMatrixC` (the files say the identification is Sage's). Reader.
- **B6. Two uniform gaps of one shape.** `ContinuumCore` (many points, uniform in `N`) against `UniformGap N β`
  (uniform in the side). The one-box method is not applied to the circle of tables. Reader.
- **B7. The count at 3.** `genusNbr 3 0 1 = 4147200` (`count_three_vendored` is the model's value); it is `CountCL` at
  `p = 3`. The route on disk is Eichler's relation one line at a time (`e8e8_eichler_line`). Reader.
- **B8. Rank 24.** `IsGenusOfLattices` for the 24 Niemeier classes, as ranks 8 and 16 have. Reader.

### C. The hole and the space-time

- **C1. The symmetry torus carries the Eisenstein theta lattice.** `quad (gowdy P Q λ) p v = e^(−τ) · latQ z (m, n)` at
  `z = Q + i e^(−P)`. Then `latTheta` is the theta series of the torus's own period lattice, `E*(z,s)` its Epstein zeta,
  and the Rankin–Selberg integral averages `ψ̄ψ` against it. The SU(3) Yang–Mills torus is the corner `z = ρ`
  (`su3Torus_eq_eisStar`). Checked: no file names both `latQ` and `gowdy`.
- **C2. The inner horizon's angular velocity is the Wilson factor.** `Ω₋ = 2√p/(p+1) = W₁(β*(p))`, so the string tension
  at the bridge coupling is `−log Ω₋`. Checked: no file names both `inner_horizon_cover_rung`/`rung_omp` and
  `wilson_factor_eq_spin`/`couplingStar`.
- **C3. Covers and isogenies are one count under reduction.** The `ℓ + 1` covers of a torus of shape `z` against the
  `ℓ + 1` neighbours in the Brandt graph of level `q` where `z`'s curve is supersingular. The combinatorial half is
  joined (`primCover`); reduction is not. Reader.
- **C4. The closed path of a prime's hole is a factor of the Selberg product.** `period hp = 2 arcosh x` with
  `x² − 4p(p+1)²y² = 1` against `classLen`. Checked: no file names both.
- **C5. The Schwarzschild epoch's curve is the congruent-number curve, and OpenAI's auxiliary curve.**
  `freyAB 1 1 = cn 1 = Curve.aux`: all three are `y² = x³ − x`. So the Schwarzschild epoch has rank 0
  (`finrank_cn_one`), its twists are the congruent-number curves, and the CM curve OpenAI carries beside every `E` in the
  rank proof is that epoch. Checked: no file names both the epoch and `cn`.
- **C6. A rank for every rational epoch.** `kasner_cubic` gives each `u` a curve; `weakBSD_rat` gives its rank as an
  order of vanishing. Checked: no file names both.
- **C7. The waves under the gauge weight.** `RamanujanPetersson` with `hecke_ratio_le_weight`: a wave's
  `|Re λ_p|/(p+1)` is at most the Wilson link weight at the matched coupling. Checked: no file names both.
- **C8. The step's gap is a rotation energy.** ym_gap's `rotEnergy` at the scalar quaternion `p` is `(p−1)²`, the left
  side of `step_gap`. Checked: no file names both.

### D. `L`-functions and zeta

- **D1. The functional equation of the completed Dedekind zeta for every number field.** It is on disk twice (Alpöge
  `w797686`; OpenAI's `Test.Z_fe`) and the tree's `completedDedekind` has it only for `ℚ(i)` and `ℚ(ζ_p)`. Checked: no
  file names `completedDedekind` with either. With it, `ZeroData (Λ_K)` and so Weil positivity at every level for every
  number field (`weil_nonneg_of_line`), now three quadratic fields.
- **D2. Every rank-8 and rank-16 lattice's Epstein zeta is the rung function.** `Z_L(s) = c_n 2^(−s) rungM n s`, so
  `RungDefinite 8` and `16` are statements about every such lattice. And the Leech lock at each Niemeier class:
  `Z_i = Z_Leech + 24h_i · L(Δ)` from `lattice_theta`, so RH is equivalent to the lock with constant `c − 24h_i` at each
  of the 24. `lattice_theta` is in Lean; the lock at a class is not stated.
- **D3. An Artin rung.** Alpöge's Artin Euler factor `1 − (α+β)z + αβz²` against the rung's Satake pair: an Artin
  representation is a rung whose phase is a rational multiple of `2π` and which has no photon. And `DedekindFactor ψ`
  for a wave is what Artin holomorphy gives for an Artin `L`-function; a level-1 wave cannot be one, so the meeting is on
  the covers of the table. Checked: no file names both `IsEulerFactor` and `satake`.
- **D4. Modularity.** OpenAI's `LT.modularity` against the Fermat side's stated `SemistableModularity`. With it
  `no_freyPackage_of_modularity` keeps `MazurRibet` alone. Checked: no file names both.
- **D5. OpenAI's Artin input to modularity is a case of Alpöge's theorem.** `XL.Seed.Might` against
  `ArtinHolomorphy.Statement` at `K = ℚ`, octahedral. Checked: `XL.Seed` is named in no tree file.
- **D6. The Sato–Tate moment.** OpenAI's `moment G ≤ 1/4` and `RankinBound` against the tree's `stMoment_two` and
  `mean_coeff_sq`: `(re g)² = (χ₂ + 1)/4`. Checked: no file names both.
- **D7. Dwork and the Gauss sums.** OpenAI's tag datum with `π^(p−1) = −p` against the Gauss sums on the spin circle;
  the statement is Gross–Koblitz. The archimedean half is joined. Reader.
- **D8. Three class field theories.** project-zeros' cyclic one, grh-compact's `artin_reciprocity`, OpenAI's. The last
  two are joined on Hecke characters; project-zeros' ray characters are joined to neither. Reader.
- **D9. Chebotarev twice.** OpenAI's band form against grh-compact's `chebotarev`; only `auxPrime` is used. Reader.
- **D10. Beal's shapes are the two CM corners.** `Shape.Root` square and hex against the quarter turn on `y² = x³ − x`
  and the third turn on `y² = x³ + 1`. Reader.
- **D11. The photon count on the exponent ladder.** `photonCount (2m+2) p = p^m Σ_j pw p p⁻¹ j`. Reader.

### E. Alpöge's statements against the tree's curves

- **E1. Szpiro for Frey curves with no hypothesis.** `RH.FreyStitch.szpiro_frey_of_overRationals` takes
  `Alpoge.SzpiroConjecture.OverRationals`; project 10 proves it (`w266767.w765667`, with his explicit abc `w398142`).
  It needs that cone ported (4,074 modules, 1,844 names in the port).
- **E2. The two abc statements.** Alpöge's qualitative abc (`w860328`, 275 modules beyond the port) against
  `OAI.NumberTheory.ABC.Conjecture`: the same statement up to which `radical` is used. Both proofs run on a plane price.
- **E3. Rational points by height and the order of vanishing.** His `LangSilvermanConjecture.HeightGap` with
  `order_curveL_eq_finrank` would bound the points of canonical height at most `T` on `E/ℚ` by
  `B(√(BT) + 1)^(ord_{s=1} L(E,s))`. The integral-point form is in Lean (`integralPoints_le_order`). Blocked by one
  missing map: a Weierstrass curve as one of his `AbelianVariety`s; the torsion statement is blocked by the same.
- **E4. Serre uniformity and the Frey curve.** `SerreUniformityRatAbove (2^2^161)` gives the full mod-`p` image on
  Mathlib's `WeierstrassCurve`, the type of `P.freyCurve`; the tree lists the Frey curve's Galois image as open.
- **E5. Zilber–Pink's analytic input is already a theorem here.** Its proof takes a bundle `v724991` whose field
  `w535623` is ERH for Dedekind zetas; the tree has that as `RH.AlpogePortErh.erh` and `RH.DedekindLine.alpoge_erh`.
- **E6. Mordell–Weil supplies his hypothesis.** His statements take a finitely generated subgroup as given;
  `WeierstrassCurve.Affine.fg_point_of_numberField` (Stoll) gives `E(K)`.

### Written in Lean since the reading (`Vendor/Whole/Dec25/PictureJoins/`, namespace `RH.PictureJoins`)

All built as modules through the queue; `Axioms/PictureJoins.lean` prints only the three standard axioms for each.

- **A0, first two steps**, `PlaneWidth.lean`: `width_eq_w844658`, OpenAI's Gaussian mean width of finitely many points
  of the plane is Alpöge's half perimeter of their convex hull; `w830936_shared_eq_label_cost`, the shared tensor costs
  the same on both sides up to `log 2`. On OpenAI's `width_eq_angular`, `lintegral_polar`, `ae_norm_angular`, Alpöge's
  `w383758`, and Mathlib's polar coordinates; new there: `angular_eq_map_circlePt`, `integral_angular_eq` (the angular
  measure is half of `dθ` carried to the circle).
- **B1**, `WalkRatio.lean`: `halfStep_hasRatio : HasRatio (halfStepCLM F) F.r` for every `HalfStepFamily` with
  `Ramanujan`, where `halfStepCLM F` is the Brandt matrix conjugated by the square roots of the masses, on
  `EuclideanSpace ℝ ι` (`halfStepCLM_apply`, `halfStepCLM_frame`, `inner_frame`); `halfStep_cluster`, the transfer
  operator's decay of correlations (`RH.TransferCluster.hasRatio_cluster`) on the same step;
  **`brandt_hasRatio_every_level_supplied`** and `brandt_cluster_every_level_supplied`: at every prime `p`, every place
  of `ℚ̄` over `p` and every prime `ℓ ≠ p`, the supersingular Hecke step has ratio `2√ℓ/(ℓ+1) < 1` and its correlations
  decay at that rate, with the integrality hypotheses of `ramanujan_every_level` supplied by
  `modularCurve_heckeAlphaCIntegral_unconditional` and its `Beta` twin. The core of the argument was in ym_gap
  (`.lake/ym_gap/YMGap/ClassCount.lean`: `symR`, `sym_contracts_real`), which is a separate Lean project at another
  toolchain; its lemmas are carried over and credited in the file.
- **C2**, `InnerHorizon.lean`: `inner_omega_eq_wilson : omm ((q + 1) / 4) (√q / 2) = decayRatio 1 (couplingStar q)`. The
  boundary point of the modular table where the torus of the hole of `q` ends is minus the one-plaquette Wilson factor at
  the bridge coupling of `q`. With it `tension_eq_neg_log_inner_omega` (the string tension there is `−log Ω₋`) and
  `outer_omega_eq_wilson_div` (the torus begins at `−W/q`).
- **C5 and C6**, `EpochCurve.lean`: `schwarzschild_epoch_eq_cn_one`, `aux_weier_eq_cn_one`: the Schwarzschild epoch's
  curve, the congruent-number curve of 1 and the curve OpenAI carries beside every `E` in the rank proof are one curve,
  `y² = x³ − x`; `freyAB_self_eq_cn` (the congruent-number curve of `d` is the Frey curve `E_{d,d}`);
  `schwarzschild_epoch_rank_zero`, `schwarzschild_epoch_order_zero`; and `epoch_order_eq_rank`: for every rational epoch
  `u ≠ 0, −1` the order at 1 of the `L`-function of the epoch's curve is the rank of its rational points.

### Found joined, though a reader listed them as open

- OpenAI's `diff_E2`, `diff_E4`, `diff_E6` are used by name in `VW/Dec24/LehmerClasses/EisensteinTheta.lean`.
- ym_gap's every-level bound, on the supersingular places: `VW/Dec25/IcosianEveryLevel`.
- `RH.FourRows`' five hypotheses from Alpöge: supplied by commit `729707e8a`.
- grh-compact's symmetric powers and the Hurwitz order: `VW/Dec25/EichlerHurwitz`.

---

## 6. What the picture has as a definition or a statement, not yet a theorem

Listed so that the picture is not read as more than it is. Each is a named Prop or structure.

- **The global glue.** `GlobalShtuka` is a candidate definition, proved at rank 8. Above it `shtuka_picture_genus` keeps
  two hypotheses, `CountCL` and `DeligneDelta`; `Mend` is an open input of `Fabric`.
- **The waves.** Seven fields of `RH.GravityLaw.Root.OpenInputs`: `RamanujanPetersson`, `WaveZerosOnLine`, `SymSqEntire`,
  `LimitsAreArea`, `NoEscape`, `ContinuumCore`, `RootII`. (`edge` is a theorem since 12-25; the structure still lists it.)
- **Yang–Mills.** `SmallBox N β` at OpenAI's coupling, and B2 above to carry it to their theory.
- **Transcendence.** Four Props; 21 theorems take `OAISchanuel` as a hypothesis.
- **Fermat's route.** `SemistableModularity` (D4 would supply it) and `MazurRibet`; `hasse_3375` has a `sorry` in its
  split half (`VW/Nov21/ClosedPolynomial/ClosedPolynomial.lean:326`).
- **Not stated anywhere read.** Sha finite; Sato–Tate with the density `(2/π) sin²θ` for a curve; a Hecke object carried
  into a 4D theory (LIVE_PROOF C7); the holes placed on the sites of a lattice.

---

## 7. What changed since the diagnostic of 12-23

- BSD rank is proved in this tree; rank is a residue of the prime densities for curves and waves alike.
- The lattice data became theorems: Mordell, Witt, Niemeier; rank divisible by 8; Kneser's count at every prime; the
  rank-16 genus is the genus of the actual lattices; Siegel's mass at rank 16; Lehmer below 5970239999.
- Ogg's theorem on the curves, in the rings and on the shtuka, with no hypothesis, and 28 theorems that had assumed it.
- Root I is a theorem of 45 clauses; the Kerr path, mode stability, the Penrose process, covers as Hecke operators, the
  closed path of a prime's hole; `WaveEdge`.
- Every Kneser step is a boost after a hyperbolic plane is added; ranks 10, 18, 26.
- The 4D flux code is the tensor square of the toric code; a flat sheet of flux costs the string tension per face, and
  at the bridge coupling of `q` the spin of the hole of `q`.
- The tree's 4D lattice is OpenAI's; ym_gap's G3 and G4 are proved here.
- Alpöge's ERH, Artin holomorphy and Artin GRH are ported and joined to OpenAI's statements; his abc ⇒ Szpiro, Hall,
  Lang and integral points are ported and used.
- Sphere packing in dimensions 8 and 24 is in the build and joined to the tree's lattices and to colour.
- Every squarefree `n ≡ 5 or 7 mod 8` is a congruent number.

---

## 8. Corrections to the maps

- `dag/YM_MAP.md` §8.8 said the bridge from the tree's lattice law to OpenAI's was left to do. It is done
  (`RH.OpenaiLawBridge`, 12-24). Corrected there.
- `LIVE_PROOF.md` cited `intake/raw/plans_2026-12-24/quantum_gravity_needs/NEEDS.md`; the file is
  `Vendor/Whole/Dec24/GravityLaw/notes/needs/NEEDS.md`. Corrected there.
- `CLAUDE.md` names `.lake/alpo`; that folder is not on disk. The port is `Ports/AlpogeZeros` and the release is
  `.lake/alpoge_dl`. Not changed here.
- ym_gap's `IcosianEveryLevel` calls `WeilEveryLevel` open; for the supersingular places it is `ramanujan_every_level`.
- `scripts/overviewview.py` (9 areas, 4 hubs) carries none of the Dec 24–25 work: gravity's Root I, BSD rank, Ogg, the
  classifications, the covers, packing.
- "Horizons met" (`horizons_meet_iff`, `zero_holes_met`) and "no real horizon" (`photon_hole`) are one regime in two
  conventions: Lean's real square root is 0 on negatives. Only `λ² = 4q` is extremal in the metric's sense.

---

## 9. Not read

- Proofs. The readers read statements, docstrings and notes; proofs only where their reports say so.
- OpenAI's Yang–Mills below its statements: about 25 of 9,455 modules.
- ym_gap: about 72 of 511 files.
- The Fermat tree: 4 of its 3,971 statement files, none of its 748 solutions, none of `.lake/flt_fetch`.
- Alpöge's fourteen other projects: all 100,481 files were parsed by script for imports and names; about 140 were read.
  The arrows of §2 come from a walk by name over the proof text; an arrow it missed is "not found", not "absent". The
  one-line statements of several targets (Bogomolov–Miyaoka–Yau, class groups, the height conjecture, polynomial values,
  Roth, Ridout, the subspace theorem) come from the tree's notes and their top-level definitions, not a full read.
- The origin document outside the ranges its reader lists (most of its 36,514 lines); thesis chapters other than 4.
- `Vendor/P2M`; `intake/raw/thesis_lean_framework`; `~/Downloads/geometric-lepton-framework`.
