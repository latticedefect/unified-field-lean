# Unified Field Lean

This project works toward one theory of number theory and physics, written in Lean 4 and checked by its kernel.

There is new mathematics here, checked by Lean's kernel. Some of it is theorems that were conjectures until their
inputs were proved, and are derived here. Some is this project's own: Hecke operators derived from Einstein's equations, the
black hole of a prime, a mass gap at every prime level, and the finding that two independent families of proofs run on one
object. Some is classical theorems that had no Lean proof. It is built on Lean proofs by others of the Riemann hypothesis and
its extensions, the abc conjecture, Beal's conjecture, the rank statement of Birch and Swinnerton-Dyer and the existence of
four-dimensional Yang–Mills theory; these are ported here and their authors are named below.

"Proved" on this page means that Lean's `#print axioms` shows only `propext`, `Classical.choice` and `Quot.sound`.

## What is new here

**Conjectures that are theorems here.**

- Every squarefree `n ≡ 5`, `6` or `7 mod 8` is a congruent number: the area of a right triangle with rational sides
  (`RH.CongruentNumber.isCongruent_of_mod_eight`). It follows from the rank statement, modularity and the parity of the rank.
- Szpiro's conjecture, Hall's conjecture and Lang's lower bound for the height, for elliptic curves over ℚ
  (`RH.FourRows.szpiro_of_abc`, `hall_of_abc`, `lang_of_abc`), from abc and Alpöge's implications.
- `L(E, 1) ≠ 0` exactly when `E(ℚ)` is finite; the sign of the functional equation is `(−1)^rank`; and the rank is a residue
  of the curve's densities at the primes (`RH.DensityFunctional.curveL_one_ne_zero_iff_finite`,
  `sign_eq_neg_one_pow_rank`, `rank_density_curve_unconditional`).

**This project's own.**

- **Hecke operators from Einstein's equations.** A space-time with two commuting symmetries carries a torus. Its covers of
  degree `p` are again solutions of Einstein's equations, `log p` earlier in time, and the sum of a wave over them is the Hecke
  operator at `p`. The sum over all covers is the wave times its `L`-function (`coverOp_eq_heckeOp`, `wave_cover_sum` in
  [GravityLaw](Vendor/Whole/Dec24/GravityLaw/)). The whole chain from the vacuum equations to the Hecke waves is one theorem
  of 45 clauses (`RH.GravityLaw.Root.RootI`).
- **The black hole of a prime.** Between its horizons a Kerr black hole is such a space-time, and the shape of its torus
  traces a path on the modular table (`RH.GravityLaw.KerrTorus.kerr_interior_torus`). For the hole whose horizons are in the
  ratio `p`, the inner end of the path is the degree-`p` cover of the outer end (`inner_horizon_cover_rung`), and the path
  closes up on a geodesic given by a Pell equation (`RH.GravityLaw.HoleBilliard.period_eq_arcosh`). Its inner horizon turns at
  the Wilson factor of the gauge theory at the coupling matched to `p` (`RH.PictureJoins.inner_omega_eq_wilson`), and what can
  be mined from it is the stiffness of the gauge lattice (`RH.PenroseProcess.mined_eq_stiffness`).
- **A mass gap at every prime level.** The walk on the supersingular elliptic curves modulo `p` has a vacuum and a gap,
  `2√ℓ/(ℓ+1) < 1`, in the definition the Yang–Mills transfer operator uses, for every prime `p` and every prime `ℓ ≠ p`
  (`RH.PictureJoins.brandt_hasRatio_every_level_supplied`). Between the two even unimodular lattices of rank 16 the gap is
  `691·t(p)`, proved for the lattices themselves (`RH.D16Rung.massGap_lattices_every_prime`).
- **One engine under two families of proofs.** OpenAI's proofs and Alpöge's run on the same object, a price on tensors
  placed at points of the plane, and the two prices charge the same width (`RH.PictureJoins.width_eq_w844658`). More on this
  below.

**Classical theorems that had no Lean proof.**

- Ogg's theorem on the primes of the Monster (`RH.OggTheorem.ogg`).
- The classification of the even unimodular lattices of rank 8, 16 and 24, by Mordell, Witt and Niemeier
  (`RH.WittEight.mordellRank8`, `RH.WittSixteen.wittRank16`, `RH.NiemeierClasses.niemeier`).
- Ramanujan's bound for the supersingular Hecke family at every prime level (`RH.FltInputs.ramanujan_every_level`).
- Mode stability of the Kerr black hole for scalar waves at real frequency (`RH.GravityLaw.Greybody.hole_noMode_all`), and
  Weyl's law on the modular table (`RH.GravityLaw.WeylLaw.table_weyl_law`).

## The mathematics

**One hole at each prime.** At a prime `q` take the quadratic `X² − λX + q`. Its two roots are read in several ways, and each
reading is a theorem here. They are the two Frobenius roots at `q`. They are the two sides, `q^s` and `q^(1−s)`, of an Euler
factor. And they are twice the two horizons of a rotating black hole of mass `λ/4` and spin `√q/2`. One map, `r ↦ (q/4)/r`,
exchanges the horizons. The inequality `λ² ≤ 4q` is Ramanujan's bound, Hasse's bound, "the hole has no real horizon" and
"the zero lies on `Re s = ½`", all at once.

**The glue.** The holes at the different primes are tied together in a finite set of classes: lattices of one kind, or
supersingular elliptic curves modulo a prime. At each prime there is a step that sends a class to its neighbours. One state
is left alone by every step, the uniform one; it plays the part of the vacuum, and of light. Everything else is matter, and
the one number that matters is how much a step shrinks it. That number is Ramanujan's bound on the supersingular curves, the
gap `691·t(p)` between the two even unimodular lattices of rank 16, the mass gap of a lattice gauge theory, and, for the zeta
function itself, the zeros lying on the line.

**The balance.** Each of the global theorems above is closed in the same way. An object is changed at finitely many primes,
the change is measured at every prime and at infinity, and the measurements add up to zero or keep one sign. This is the
product formula. Here its form is a lattice changed at finitely many places, infinity among them, whose total change of degree
is zero.

**Physics comes in by derivation.** Starting from Einstein's vacuum equations, written in Lean: near a singularity the
universe moves as a billiard on the modular table. With a named choice of quantisation its states are the Hecke waves, all
on `Re s = ½`. Between its horizons a Kerr black hole is such a universe. The torus of its two symmetries has covers of degree
`p` that are again solutions, `log p` earlier in time, and summing a wave over them is the Hecke operator at `p`. For the hole
of a prime the inner end of the torus is the degree-`p` cover of the outer end.

**One engine under two sets of proofs.** OpenAI's proofs (the extended Riemann hypothesis, abc, Beal, the rank statement)
and Levent Alpöge's were written independently. Alpöge's are the extended Riemann hypothesis and Artin's conjecture, ported
here, and the rest of his forty-one statements, among them abc over number fields, effective Mordell and Zilber–Pink, read in
the edition published with Andrew Sutherland's report. Read side by side, the two sets run on the same new object: a price on
tensors placed at points of the plane. It adds under tensor product, never rises under a local operation, scales with the
positions, and obeys a product formula over all primes and infinity. In Lean so far: the two prices charge the same width and
the same cost for a shared tensor (`RH.PictureJoins.width_eq_w844658`, `w830936_shared_eq_label_cost`). The map between the
two structures, and between their two product formulas, is being written.

The full account, with every body of work, where each pair already meets in Lean, and the places where the same object is on
disk twice with no Lean between, is [dag/plans/2026-12-25_big_picture.md](dag/plans/2026-12-25_big_picture.md).

## What we are proving

- **That the theorems are one.** Each join is a Lean theorem saying that an object of one proof is an object of another.
  Among those written: the walk on supersingular curves has a gap in the Yang–Mills transfer operator's own definition, at
  every prime level (`RH.PictureJoins.brandt_hasRatio_every_level_supplied`); the inner horizon of a prime's hole turns at the
  Wilson factor of that prime's coupling (`inner_omega_eq_wilson`); the curve of the Schwarzschild epoch, the congruent-number
  curve and the auxiliary curve of OpenAI's rank proof are one curve (`schwarzschild_epoch_eq_cn_one`, `aux_weier_eq_cn_one`);
  the rank of an elliptic curve, and the central order of a Hecke wave that satisfies Ramanujan's bound, are the same residue
  of the densities at the primes (`RH.DensityFunctional.rank_residue`, `wave_rank_residue`).
- **Quantum gravity at one point of space.** The chain from Einstein's equations to the Hecke waves is a theorem of 45
  clauses (`RH.GravityLaw.Root.RootI`). Left: Ramanujan's bound and the zeros for the waves, the symmetric square, and the
  classical limit wave by wave.
- **The Yang–Mills mass gap.** OpenAI proved existence. Proved here: a gap at strong coupling, uniform in the volume
  (`RH.TransferOperator.uniformGap_small`), and at every coupling in two dimensions. Open: the gap at weak coupling, where
  OpenAI's theory lives.
- **Quantum gravity for the whole metric.** A Lean statement (`RH.GravityLaw.Root.RootII`), not yet proved.

[LIVE_PROOF.md](LIVE_PROOF.md) lists every link of the gravity and Yang–Mills chains, with its Lean name if it is proved and
what it needs if it is open.

## What is proved

| Statement | Lean name | Where the proof comes from |
|---|---|---|
| Riemann hypothesis (Mathlib's `RiemannHypothesis`) | `RH.riemann_hypothesis` | OpenAI's proof of the extended Riemann hypothesis, ported |
| Generalised Riemann hypothesis: no zeros of Dirichlet `L`-functions with real part above ½ | `RH.generalized_riemann_hypothesis` | grh-compact, a rewriting of Levent Alpöge's proof, ported |
| Extended Riemann hypothesis for number fields | `RH.AlpogePortErh.erh` | Alpöge's proof, ported and matched to this project's statements |
| Ramanujan bound for the supersingular Hecke family at every prime level | `RH.FltInputs.ramanujan_every_level` | this project, on Anthropic's Fermat's Last Theorem library |
| The Kerr metric solves Einstein's vacuum equations | `RH.GravityLaw.KerrVacuum.kerr_isVacuum` | this project |
| The Laplacian on the modular billiard table has a complete basis of Hecke waves with `Re s = ½` | `RH.GravityLaw.WaveBasis.exists_waveBasis` | this project |
| The 4D lattice gauge theory used here is OpenAI's Wilson lattice theory | `RH.OpenaiLawBridge` | this project, on OpenAI's Yang–Mills submission |
| Birch and Swinnerton-Dyer, the rank statement: for every elliptic curve `E` over ℚ, the order of `L(E, s)` at `s = 1` is the rank of `E(ℚ)` | `RH.DensityFunctional.weakBSD_rat` | OpenAI's proof (`WeierstrassCurve.Affine.Rat.weakBSD`), ported: its whole import cone, 14,697 modules, compiled here |
| `L(E, 1) ≠ 0` exactly when `E(ℚ)` is finite, for every elliptic curve over ℚ | `RH.DensityFunctional.curveL_one_ne_zero_iff_finite` | this project, on OpenAI's proof and Michael Stoll's Mordell–Weil theorem |
| Riemann hypothesis for elliptic curves over ℚ: every zero of `L(E, s)` with `Re s > 0` is on `Re s = 1` | `RH.DensityFunctional.curveL_zero_re_eq_one` | OpenAI's `EllipticRank.arithmetic`, ported |
| Parity of the rank: the sign of the functional equation of `L(E, s)` is `(−1)^rank E(ℚ)` | `RH.DensityFunctional.sign_eq_neg_one_pow_rank` | this project, on OpenAI's proof and modularity |
| Every squarefree `n ≡ 5`, `6` or `7 mod 8` is a congruent number: the area of a right triangle with rational sides | `RH.CongruentNumber.isCongruent_of_mod_eight` (from `isCongruent_of_mod_eight_eq_five`, `_six`, `_seven`) | this project, on the rows above, OpenAI's modularity, and Fermat's and Genocchi's descents (`1`, `2`, `3` and `10` are not congruent) |

The theorems that took the rank statement as a hypothesis are restated without it in
[WeakBSDApplied.lean](Vendor/Whole/Dec24/DensityFunctional/WeakBSDApplied.lean).

Further results, by subject:

| Statement | Lean name | Where the proof comes from |
|---|---|---|
| Artin's conjecture: every nontrivial irreducible Artin `L`-function is entire; and its zeros in the strip are on the line | `RH.AlpogePortTargets.artinHolomorphy`, `artinGRH` | Alpöge's proof, ported |
| The abc conjecture | `RH.AbcRow.conjecture` | OpenAI's proof, ported |
| Beal's conjecture, and with it Fermat's last theorem without modularity | `OAI.NumberTheory.Beal.conjecture`, `fermatLastTheorem` | OpenAI's proof, ported |
| Szpiro's, Hall's and Lang's conjectures for elliptic curves over ℚ, from abc | `RH.FourRows.szpiro_of_abc`, `hall_of_abc`, `lang_of_abc` | this project, on OpenAI's abc and Alpöge's implications, ported |
| Ogg's theorem: the supersingular `j`-invariants are all in `𝔽_p` exactly at the primes dividing the order of the Monster | `RH.OggTheorem.ogg` | this project |
| The even unimodular lattices of rank 8, 16 and 24: one, two and twenty-four classes (Mordell, Witt, Niemeier) | `RH.WittEight.mordellRank8`, `RH.WittSixteen.wittRank16`, `RH.NiemeierClasses.niemeier` | this project |
| The walk between `E8 ⊕ E8` and `D16⁺` has one vacuum and a positive gap at every prime | `RH.D16Rung.massGap_lattices_every_prime` | this project |
| `E8` and the Leech lattice are the densest packings in dimensions 8 and 24 | `RH.PackingJoins.spherePackingConstant_eight`, `spherePackingConstant_twentyFour` | Math Inc's proofs, joined to this project's lattices |
| From Einstein's equations to the Hecke waves, 45 clauses | `RH.GravityLaw.Root.RootI` | this project |
| No zero of a Hecke wave's `L`-function on the edge of its strip | `RH.GravityLaw.Root.waveEdge` | this project |
| Mode stability of the Kerr black hole for scalar waves at real frequency | `RH.GravityLaw.Greybody.hole_noMode_all` | this project |
| A mass gap in two-dimensional lattice Yang–Mills at every coupling | `RH.TwoDTransfer.uniformGap2D` | this project |
| The supersingular Hecke step at every prime level has a gap, in the transfer operator's definition | `RH.PictureJoins.brandt_hasRatio_every_level_supplied` | this project, on the row for Ramanujan's bound above |
| OpenAI's price and Alpöge's price charge the same width | `RH.PictureJoins.width_eq_w844658` | this project, on both ports |

## What is open

Each is a named Lean statement, not yet a theorem.

- The mass gap of four-dimensional Yang–Mills at weak coupling (`RH.OneBox.SmallBox` at OpenAI's coupling).
- For the Hecke waves: Ramanujan's bound, the zeros on the line, the symmetric square (`RamanujanPetersson`,
  `WaveZerosOnLine`, `SymSqEntire` in `RH.GravityLaw.Root.OpenInputs`), and the classical limit wave by wave.
- Quantum gravity for the whole metric (`RH.GravityLaw.Root.RootII`).
- The glue above rank 8 as one object over all primes and infinity (`RH.GlobalShtuka.GlobalShtuka`, a candidate definition;
  two hypotheses, `CountCL` and `DeligneDelta`, remain in its rank-16 picture).
- OpenAI's price and Alpöge's price as one structure, and their two product formulas as one statement.
- Four statements of transcendence (Schanuel's conjecture and three consequences) are here as statements only; their proofs
  are not in the repository.

## Check it yourself

You need [elan](https://github.com/leanprover/elan), Lean's version manager. The repository is large, so take a shallow clone:

```bash
git clone --depth 1 https://github.com/latticedefect/unified-field-lean.git
cd unified-field-lean
lake exe cache get
lake build +FinalCheck
```

[FinalCheck.lean](FinalCheck.lean) compiles only if both Riemann hypothesis theorems rest on the three standard axioms and
nothing else. The first build compiles about 2,100 modules besides Mathlib. To check another result, build its module and run
`#print axioms` on its name. For Birch and Swinnerton-Dyer, `lake build Vendor.Whole.Dec24.DensityFunctional.Axioms.WeakBSDApplied`
prints the axioms of the rows above; it compiles OpenAI's whole rank proof, about 15,000 modules, and one Lean process needs about
15 GB of memory.

Lean and Mathlib are pinned in [lean-toolchain](lean-toolchain) and [lakefile.lean](lakefile.lean).

## Where things are

| Path | What it holds |
|---|---|
| [dag/plans/2026-12-25_big_picture.md](dag/plans/2026-12-25_big_picture.md) | the big picture: every body of work and how they are one |
| [LIVE_PROOF.md](LIVE_PROOF.md) | the two targets, link by link |
| [dag/STATE.md](dag/STATE.md) | the state of the whole project |
| [dag/YM_MAP.md](dag/YM_MAP.md), [dag/ROUTES.md](dag/ROUTES.md) | the Yang–Mills map; the routes to the Riemann hypothesis, read off Lean |
| `Theorems/`, `Solutions/`, `Definitions/` | frozen statements, their proofs, and the definitions they use |
| `Vendor/Whole/` | the working Lean, by date and subject |
| `Ports/` | proofs by others, repaired for this project's Lean and Mathlib versions |
| `compute/`, `Certificates/` | computations, and the data the kernel checks |
| `intake/` | working notes and copies of outside sources |
| `paper/`, `docs/`, `blueprint/` | write-ups, working rules and the blueprint |

## Built on

- [openai/math](https://github.com/openai/math): the extended Riemann hypothesis, abc, Beal, and Birch and Swinnerton-Dyer
- [yang-mills-group/YM](https://github.com/yang-mills-group/YM): the package of OpenAI's Yang–Mills submission
- [grh-compact](https://github.com/lsernau/grh-lean): the generalised Riemann hypothesis
- Levent Alpöge's proofs, in the [edition published with Andrew Sutherland's report](https://math.mit.edu/~drew/alpoge-anon-claude/)
- [Fermat's Last Theorem](https://github.com/anthropics/fermats-last-theorem) by Anthropic
- [Prove2me](https://github.com/prove2me/prove2me_workspace): the workspace layout, `SKILL.md` and `references/`
- [Mathlib](https://github.com/leanprover-community/mathlib4) and the Lean community

[ATTRIBUTION.md](ATTRIBUTION.md) gives the commit, licence and location of each, and names the other libraries used.
