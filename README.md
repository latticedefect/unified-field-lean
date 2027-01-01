# Unified Field Lean

**One small equation, `x² − λx + q = 0`, decides whether a spinning black hole has a horizon, how many points a curve can have, and whether a zero stands on Riemann's line. We followed it through number theory and physics in Lean 4. Einstein's equations come out of a quantum lattice, `1/137` comes out of a network of fifteen curves, and the zeros of `ζ` are the notes of a surface.**

**Start with [the whole story](https://latticedefect.github.io/unified-field-lean/story.html)**: one page, one dial, and everything hangs on it.
**In Lean, it is one theorem**: [Physics.lean](Physics.lean) states what a world is, the law of gravity, black holes, quantum gravity at one point and on a circle, the mass gap, confinement and the zeros of `ζ` on a single page, and proves every line with no hypothesis (`RH.FrontPage.physics`). What is open stands under it.

Everything here that is called proved has been checked by Lean, down to its three standard axioms, and every result says whose proof it is. It is not finished. Four things are missing, and they are [named below](#what-is-open).

**See it:** [the whole story](https://latticedefect.github.io/unified-field-lean/story.html) ·
[the overview](https://latticedefect.github.io/unified-field-lean/overview.html) ·
[the film](https://latticedefect.github.io/unified-field-lean/film.html) ·
[the gallery](https://latticedefect.github.io/unified-field-lean/gallery.html) ·
[the notebook](https://latticedefect.github.io/unified-field-lean/notebook.html) · [every page](docs/record/pages.md)

**On this page:** [What we have](#what-we-have) · [Where the rest is](#where-the-rest-is) · [Check it yourself](#check-it-yourself) · [Where things are](#where-things-are) · [Built on](#built-on)

## What we have

### One equation

At a prime `q` take `X² − λX + q = 0`. Everything turns on whether it has real roots. When `λ² ≤ 4q` its two roots have the same size, `√q`, and that one inequality is Ramanujan's bound for a network, Hasse's bound for an elliptic curve, a zero on the line `Re s = ½`, and a hole that
does not have two horizons. Each of these readings is a theorem ([the step](docs/record/the-step.md)). They show one algebra under several subjects. They do not say that a lattice is a black hole.

There is also one step at each prime. It sends a lattice to its neighbours, or a curve to the curves next to it. One state is left alone by every step, the one that is the same everywhere. All the others shrink, and the question is always how fast. For networks of curves the answer is Ramanujan's bound. For
the forces it is the mass gap. For the zeta function it is the Riemann hypothesis.

### Numbers

- **The zeros of `ζ` are the tones of a surface.** Send a wave into the space of two-dimensional lattices and listen to it die away: its tones are exactly the zeros of `ζ`, halved (`RH.WaveSystem.surface_isEigen_iff_zeta`). Lax and Phillips' theorem, here in Lean. The Riemann hypothesis says that they all fade at
  one rate, and it is proved. [Hear it](https://latticedefect.github.io/unified-field-lean/surfacewave.html)
- **The primes and the zeros on one space.** The integers make a flow whose closed loops are the primes, each of length `log p`. One length on its space is two sums, one over the zeros and one over the primes (`RH.MeetIntegers.one_space_both`). [See it](https://latticedefect.github.io/unified-field-lean/themap.html)
- **The networks of supersingular curves are solved at every prime level**: Ramanujan's bound (`RH.PastExtremal.every_level_root`), how they spread (`RH.PastExtremal.EntryMult.serreMoments_supersingular`), and at 167 a match, one to one, between fourteen patterns on fifteen curves and fourteen modular forms, at every other prime at once
  (`RH.JL167.jl167_joint`). [Play them](https://latticedefect.github.io/unified-field-lean/jl167.html)
- **A network can be counted without looking at it.** The steps that bring a curve back to itself are a sum of class numbers: Eichler's trace formula, at every prime level from 5 on (`RH.EichlerTrace.eichler_trace_formula`).
- **The sign that hides twin primes is the parity of a rank.** `μ(n) μ(n + 2)` is the product of the local signs of one elliptic curve, `y² = x(x − n)(x + 2)` (`RH.FreyChain.twin_parity_nodes`), whose `L`-function has sign `(−1)^rank` (`RH.FreyChain.twinFrey_sign`).
- **Old questions closed on the new proofs**: every squarefree `n ≡ 5, 6, 7 mod 8` is a congruent number (`RH.CongruentNumber.isCongruent_of_mod_eight`); abc over every imaginary quadratic field by a second proof (`RH.NumberFieldAbc.relativeAbc_imagQuadratic_201`); Ogg's theorem on the Monster's primes (`RH.OggTheorem.ogg`);
  infinitely many even waves on the modular surface, Selberg's theorem (`RH.WaveSystem.TrackL4.even_cusp_count`).

**What it stands on, proved by others**: the Riemann hypothesis and its generalisations (`RH.riemann_hypothesis`, `RH.generalized_riemann_hypothesis`, `RH.AlpogePortErh.erh`); Birch and Swinnerton-Dyer, the rank for every elliptic curve over ℚ (`RH.DensityFunctional.weakBSD_rat`) and the leading coefficient; abc, Beal and Fermat; the Weil conjectures in
every dimension; Ramanujan's bound and the Galois representations for GL(n); Schanuel's conjecture; the densest packings in dimensions 8 and 24; the existence of Yang–Mills theory on ℝ⁴; the breakdown of Navier–Stokes; the failure of cosmic censorship. By OpenAI, Levent Alpöge, AxiomMath, constantterm/gln, grh-compact, Math Inc and Anthropic.
Most are compiled here; for the rest the statement is copied word for word and [the build is deferred](docs/record/standing.md#proved-conditional-and-to-be-compiled).

### Gravity

- **There was no choice about the law.** Ask that it turn with the frame as special relativity says, and that it read the curvature. Then it is Einstein's (`RH.FromSymmetry.natural_einstein`, `natural_empty`).
- **At one point of space, gravity is quantum number theory.** Near a singularity a universe moves like a ball on a billiard table, and the table is the space of lattices. From Einstein's equations to the complete set of its quantum waves is one theorem of 45 clauses, with no hypothesis (`RH.GravityLaw.Root.RootI`).
- **On a circle of points, Einstein's equations come out of a quantum lattice.** As Planck's constant goes to zero, the lattice follows every Gowdy universe that stays inside the table, and whatever it follows obeys Einstein's equations for the two gravitational waves (`RH.GravityLaw.EinsteinLimit.rootIIJoint`).
  Ask that the states carry no spare energy and no net momentum, and they follow all of the vacuum universes and nothing else (`RH.GravityLaw.EinsteinLimit.rootIIVacuum`). The same holds for universes that cross the table's walls (`RH.GravityLaw.UnfoldedOnly.rootIIVacuumUnfolded`).
- **Ask nothing of the states, and light appears.** What the lattice follows is then exactly Einstein's equations with light as the source (`RH.RipplesLight.rootII_light`). [Close the ring](https://latticedefect.github.io/unified-field-lean/universelight.html)
- **Black holes**: the Kerr metric solves Einstein's equations (`RH.GravityLaw.KerrVacuum.kerr_isVacuum`), Hawking's radiation follows from it with nothing assumed (`RH.GravityLaw.Bogoliubov.hawking_metric`), and the last light of a body falling in tells the hole's mass and spin (`RH.LateHorizon.last_light`).

### The forces

- **A mass gap on the four-dimensional lattice, the same in every large volume**, with its range written out: SU(2) for `β ≤ 11/25`, SU(3) for `β < 9/40`, and every SU(N) with `N ≥ 4` for `β < N²/40` (`RH.PatchWide.uniformGap_wide`, `RH.CurvatureGap.gap_ranges`). [The page](https://latticedefect.github.io/unified-field-lean/yangmills.html)
- **Confinement**: Wilson's area law for every SU(N) at `β < N²/24` (`RH.CurvatureGap.wilson_loop_area`).
- **In two dimensions, no range is needed**: rotors with three or more components have a gap at every coupling (`RH.RotorGap.rotorGap2D`).

### Matter, out of one network

The thesis behind this project says that the world is a crystal, and that in each of its cells sits one small network: the fifteen supersingular curves at the prime 167. Each chapter asks one question. The mathematics in the middle column is proved. That nature is made this way is the thesis's reading of it, and no theorem says so.

| The question | What is proved | What it still owes |
|---|---|---|
| 4. [What is space made of?](https://latticedefect.github.io/unified-field-lean/thesis4.html) | the golden ratio is in the cell before anyone puts it there: eight dimensions is where a hole spinning equally in every plane is golden (`RH.ThesisCh4.Substrate.golden_extremality_iff`) | one law of motion for cell and network |
| 5. [Why does anything move?](https://latticedefect.github.io/unified-field-lean/chapter5.html) | things move because neighbours differ; of the fifteen notes one is still and two are golden, and that law has a square root of Dirac's kind (`RH.ThesisCh5.Triple.brandt_dirac_sq_vertex`) | the way from that root to the electron |
| 6. [Why 137?](https://latticedefect.github.io/unified-field-lean/thesis6.html) | `α⁻¹ = 137.035999083999997850…`, derived from the table of the network (`RH.AlphaNetwork.alpha_from_network`) | why each number stands at its corner of the table |
| 7. [What makes things heavy?](https://latticedefect.github.io/unified-field-lean/chapter7.html) | only light comes back exactly as it was (`RH.ThesisCh7.Spectral.kernel_is_photon`); round trips number `34 × 54 = 1836` (`RH.ThesisCh7.proton_backbone`) | a rule that gives each particle its number before looking |
| 8. [Why these forces?](https://latticedefect.github.io/unified-field-lean/chapter8.html) | hold one octonion unit still and what is left is SU(3) (`RH.ThesisCh8.Sept.stab_eq_su3`); `E₈` holds one family of matter three times (`RH.ThesisCh8.gen16_roots`) | the map between its two copies of colour |
| 9. [How strong is strong?](https://latticedefect.github.io/unified-field-lean/chapter9.html) | each tile of glue costs the same share, so a pulled pair of quarks costs by the length (`RH.CurvatureGap.wilson_loop_area`); the exact floor under all the networks, and the black hole that has the same one (`RH.ThesisCh9.floor_is_window`) | the gap at weak coupling; the electron's fourth number from its 891 graphs |
| 10. [Where does the line on the mug come from?](https://latticedefect.github.io/unified-field-lean/chapter10.html) | a hop between twelve neighbours is Dirac's equation (`RH.ThesisDirac.hop_is_dirac`); round trips give Maxwell's energy; the crystal hides itself (`RH.ThesisCh10.Continuum.symbol_rate`) | the masses, the weak force, the Higgs field's own piece |
| 11. [What happens when you look?](https://latticedefect.github.io/unified-field-lean/chapter11.html) | a look leaves half a thing and half its flip, and a witness is enough (`RH.OneConstant.record_is_readout`); no hidden list explains the answers, and two golden bits reach `2√2` (`RH.ThesisCh11.Bell.chsh_golden`) | which answer comes; why amplitudes turn |
| 12. [What is gravity?](https://latticedefect.github.io/unified-field-lean/thesis12.html) | the cell is soft to a twist and stiff to a squeeze, by a power of `φ` (`RH.ThesisCh12.Stiffness.rung_stiffness`); a universe that turns back (`RH.ThesisCh12.Bounce.bianchi_threshold`) | the push that turns it, got from the network |

### What is open

1. **The mass gap at weak coupling**, and with it the continuum, which is what the Millennium problem asks for. It comes down to one inequality on one box (`RH.OneBox.SmallBox`).
2. **Quantum gravity with no symmetry**, and the circle at a fixed Planck's constant.
3. **One object over all the primes at every rank**, a shtuka over ℚ. Ranks 2, 4 and 8 are done. Rank 16 waits on Lehmer's question whether `τ(n)` is ever zero, and on nothing else.
4. **Why this network.** The thesis derives `α` from its table. It does not yet derive a mass.

[Every open statement, by its Lean name](docs/record/open.md)

## Where the rest is

| Page | What it holds |
|---|---|
| [The whole story](https://latticedefect.github.io/unified-field-lean/story.html) | the one page to read first, live |
| [Milestones](docs/record/milestones.md) | the thirty-one major results in full, and the minor ones by subject |
| [Where it stands](docs/record/standing.md) | each theorem with its Lean name and whose proof it is; what rests on a published theorem; whose build is deferred |
| [Every page of the site](docs/record/pages.md) | each live page, with what it proves and what it does not |
| [The record](docs/record/README.md) | everything, subject by subject |
| [The architecture](docs/ARCHITECTURE.md) | what rests on what, in one picture, and the folders of each subject |

## Check it yourself

You need [elan](https://github.com/leanprover/elan), Lean's version manager. The repository is large, so take a shallow clone:

```bash
git clone --depth 1 https://github.com/latticedefect/unified-field-lean.git
cd unified-field-lean
lake exe cache get
lake build +FinalCheck
```

[FinalCheck.lean](FinalCheck.lean) compiles only if both Riemann hypothesis theorems rest on the three standard axioms and nothing else. The first build
compiles about 2,100 modules besides Mathlib.

To check another result, build its module and run `#print axioms` on its name. For Birch and Swinnerton-Dyer, build
`Vendor.Whole.Dec24.DensityFunctional.Axioms.WeakBSDProof`, which prints the axioms of the rank statement. It compiles OpenAI's whole rank proof, 14,697
modules, with what it rests on, and one Lean process needs about 15 GB of memory.

Lean and Mathlib are pinned in [lean-toolchain](lean-toolchain) and [lakefile.lean](lakefile.lean).

## Where things are

| Path | What it holds |
|---|---|
| [Physics.lean](Physics.lean) | physics on one page: what a world is, the headline theorems as one statement, and what is open |
| [docs/record/](docs/record/README.md) | the record: every result by subject, the dictionary, the claims, the theorems with their Lean names, the open list. New results are written there |
| [docs/notes/](docs/notes/README.md) | seven notes, each one place in the picture, written out |
| [dag/viewer/](dag/viewer/) | the site, live at [latticedefect.github.io/unified-field-lean](https://latticedefect.github.io/unified-field-lean/overview.html); the overview lists every page |
| [LIVE_PROOF.md](LIVE_PROOF.md), [dag/STATE.md](dag/STATE.md) | the two targets link by link, gravity and Yang–Mills, and the project's working map |
| [dag/plans/2026-12-25_big_picture.md](dag/plans/2026-12-25_big_picture.md) | the long account, body of work by body of work |
| `Vendor/Whole/` | the working Lean, by date and subject |
| `Theorems/`, `Solutions/`, `Definitions/` | the statements of the first phase, both roots among them, their proofs, and the definitions they use |
| `Ports/` | proofs by others, repaired for this project's Lean and Mathlib versions |
| `compute/`, `Certificates/` | computations, and the data the kernel checks |
| `intake/` | working notes and copies of outside sources |

## Built on

- [openai/math](https://github.com/openai/math): the extended Riemann hypothesis, abc, Beal, and Birch and Swinnerton-Dyer; and, as statements, cosmic censorship, the N-body problem, Navier–Stokes and the Hecke characters
- [yang-mills-group/YM](https://github.com/yang-mills-group/YM): the package of OpenAI's Yang–Mills submission
- [grh-compact](https://github.com/lsernau/grh-lean): the generalised Riemann hypothesis
- Levent Alpöge's proofs, in the [edition published with Andrew Sutherland's report](https://math.mit.edu/~drew/alpoge-anon-claude/)
- [Fermat's Last Theorem](https://github.com/anthropics/fermats-last-theorem) by Anthropic
- [AxiomMath/Weil](https://github.com/AxiomMath/Weil) and [AxiomMath/Stacks](https://github.com/AxiomMath/Stacks): the Weil conjectures, compiled here (`Ports/AxiomWeil`, 19,587 modules)
- [Prove2me](https://github.com/prove2me/prove2me_workspace): the workspace layout (`Theorems/`, `Solutions/`, `Definitions/`)
- [Mathlib](https://github.com/leanprover-community/mathlib4) and the Lean community

[ATTRIBUTION.md](ATTRIBUTION.md) gives the commit, licence and location of each, and names the other libraries used.
