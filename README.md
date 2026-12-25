# Unified Field Lean

This project works toward one theory of number theory and physics, written in Lean 4 and checked by its kernel.

The Riemann hypothesis and its generalisation to Dirichlet `L`-functions are proved here, through proofs ported from OpenAI
and from grh-compact. So is the rank statement of Birch and Swinnerton-Dyer, through OpenAI's proof. They are now inputs. The two targets being worked on are quantum gravity near a singularity and the
Yang–Mills mass gap. Both are open.

"Proved" on this page means that Lean's `#print axioms` shows only `propext`, `Classical.choice` and `Quot.sound`.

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

## What is being proved now

[LIVE_PROOF.md](LIVE_PROOF.md) lists every link of both chains, with its Lean name if it is proved and what it needs if it is
open.

- **Quantum gravity at one point of space.** Near a spacelike singularity, the quantum states of Einstein's equations should be
  the Hecke waves of the modular billiard table. Proved so far: the equations in Lean, the wave basis, Weyl's law for it, and the
  table's walls as a limit of the real potential. Open: the target as one Lean statement, and the classical limit.
- **The Yang–Mills mass gap.** OpenAI proved existence. Proved here: a gap at strong coupling, uniform in the volume
  (`RH.TransferOperator.uniformGap_small`). Open: a gap at weak coupling, and carrying it to the continuum.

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
