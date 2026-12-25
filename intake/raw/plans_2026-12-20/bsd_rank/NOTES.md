# The rank conjecture of Birch and Swinnerton-Dyer: OpenAI's release of 19 December 2026

Tom pasted `https://www.alphaxiv.org/pdf/2612.birch-and-swinnerton-dyer-rank-conjecture` and said "sovled".

**The goal (Tom, 2026-12-20: "port it").** Port OpenAI's proof of `weakBSD` (rank `E(ℚ)` = order of `L(E,s)` at `1`, every
`E/ℚ`) into this tree so it is a theorem here on our pin, and use it to discharge `WeakBSD` in `RH.BsdRank`: the
arithmetic side (Alpöge's canonical height, Stoll's Mordell–Weil, `RH.MordellWeil.rank`) and OpenAI's analytic side
become one proved statement, and the Frobenius-graph and quotient-shtuka joins sit on a proved theorem. Run it to the
end; do not re-ask why.

Where the Lean went: `Vendor/Whole/Dec20/BsdRank/{RankEquality, FrobeniusGraphs, QuotientShtuka, FrobeniusModuli}.lean`,
modules `Vendor.Whole.Dec20.BsdRank.*`, namespace `RH.BsdRank`. Axioms: `Axioms.lean`, `AxiomsGraphs.lean`,
`AxiomsQuotient.lean`, `AxiomsModuli.lean`, outputs `axioms.out`, `axioms_graphs.out`, `axioms_quotient.out`,
`axioms_moduli.out`.

## What the source is

- The alphaXiv page is a viewer over OpenAI's own files. Paper: `openai/math` at commit
  `82134501e62799757b9ca899d24403885c3dd1bf`, folder
  `preprints/The-rank-conjecture-of-Birch-and-Swinnerton-Dyer-for-elliptic-curves-over-Q-December-19-2026/`
  (`paper.pdf`, 4,730,510 bytes; LaTeX `build/main.tex`, 3,615,930 bytes, 62,020 lines, sha256
  `33437e01115c5b6f81786e65a67433ca1b64ab059ff4c67d4d86c719ce9594be`). The LaTeX was fetched, read in part (below) and
  removed again; it is not in this repository. Author: "OpenAI", no person named.
- Kept in `upstream/`, byte-identical: `BSD.lean` (the statement OpenAI's proof is checked against, Apache 2.0, from
  Formal Conjectures, "modified"), `BSD.json` (the comparator configuration), `386.md` (OpenAI's guide to what the Lean
  covers).

## What is claimed

Paper, Theorem 1.1: for every elliptic curve `E/ℚ`, `rank E(ℚ) = ord_{s=1} L(E,s)`. Proved as two separate
inequalities:

- Theorem 1.2 ("vanishing from points"): `m` independent points force `c_j = 0` for `j < m`, so `rank ≤ ord`.
- Theorem 1.3 ("points from vanishing"): `c_j = 0` for `j < m` gives `m` independent points, so `ord ≤ rank`.

Not claimed: the leading coefficient. The paper says "We do not determine `c_r` in general"; the formula is in their
October paper for Selmer corank at most one only.

The paper says neither inequality uses finiteness of Sha. Its inputs are four other OpenAI papers, none read here:
[I] the Riemann hypothesis for `L(E,s)` and symmetric powers (19 Dec), [II] finiteness of Sha for abelian varieties
over number fields (19 Dec), [ERH] the Dedekind zeta theorem (11 Dec; its Lean is in this tree,
`Ports/OpenaiErh`), [ATG] arithmetic tensor geometry.

Lean (`386.md`): the comparator statement is `WeierstrassCurve.Affine.Rat.weakBSD : NumberField.WeakBSD E` for
`E : Affine ℚ` with `[E.IsElliptic]`, permitted axioms `propext`, `Classical.choice`, `Quot.sound`, solution module
`OAI.NumberTheory.BSD.WeakBSD`, Lean `v4.34.1`. The guide also lists as proved in Lean: Sha finite for every abelian
variety over a number field, `p`-Selmer corank = rank for every `p`, every zero of the completed `L(E,s)` on the
line, and the full formula over global function fields. The solution file `WeakBSD.lean` (read, 110 lines) takes the
rank equality from `OAI.NumberTheory.BSD.RADCOM.main` and modularity from `RankCircuits.LT.modularity`, so their
library contains a Lean proof of modularity too.

**Not checked here.** Nothing of OpenAI's proof was compiled. Size of what stands behind the one theorem, from the
repository's file listing: `OAI/NumberTheory/BSD` 11,816 files (81.9 MB), `Transcendence` (holds the modularity
files) 12,033 files (100.5 MB), `RankCircuits` 4,691, `EllipticRank` 2,124, `ShaFiniteness` 1,155; all of
`OAI/NumberTheory` is 65,141 Lean files, 395 MB. The Beal port into this tree was 667 files. The import closure of
`weakBSD` was not walked, so the exact count is unknown.

## How the proof runs (from the introduction and sketch, lines 191–1090, and chapter 16)

1. `L'/L(E, 1+z) = ord/z + O(1)`, and for `re z > 1/2` it is the prime-power sum with terms
   `−A(p^j) log p / p^j · e^{−zj log p}`, `A(p^j) = p^j + 1 − #E(𝔽_{p^j})`. The explicit formula reads the residue off
   weighted sums of these.
2. Function-field picture: on `E × E` over `𝔽_p` the graphs `Γ_i` of Frobenius powers, with fibres removed, have
   normalised intersection `−p^{−j/2} A(p^j)` depending only on the difference `j`. Over `ℤ` the analogue of an
   intersection is a congruence between two restrictions of sections at "frequencies" `s` and `p^j s`.
3. `rank ≤ ord`: an orthonormal basis for the canonical height pairing on `E(ℚ) ⊗ ℝ`; translating vanishing
   conditions by these points and estimating the same change in height two ways (rows: `2·rank`; columns:
   `rank + 𝒬`) gives `𝒬 ≥ rank − o(1)` for a normalised prime sum `𝒬`. The "velocities" at frequencies `p^i s`
   satisfy `U_{i+2} − 2cos θ_p · U_{i+1} + U_i = 0` with `a_p = 2√p cos θ_p`, the mean product at distance `j` is
   `2cos(jθ_p) = p^{−j/2} A(p^j)`, and the layout average of `𝒬` tends to `ord`.
4. `ord ≤ rank`: each frequency carries a unit quaternion "phase"; a step `s → ps` rotates it by a unit quaternion
   of real part `a_p / (2√p)`. The order of the zero is the coefficient of `|q|²` in a loss of dimension of joint
   kernels; Gram matrices of rank `4·ord` with commuting quaternion actions (`ℍ ⊗ ℍᵒᵖ ≅ M₄(ℝ)`) give `ord`
   orthonormal directions; a return at one prime and a comparison at a second (`u(Z) = u(Z)^ℓ`) pin a single point;
   rationality by counting ideals of norm `ℓ`; independence by a joint degree estimate.
5. Chapter 16: `−Σ_{p^j<e^T} A(p^j) log p / p^j · (T − j log p) = (rank/2) T² + (log(2π/√N) + γ) T + O(1)`;
   ranks of sign components over Galois `K/ℚ` and of `E(K)` for multiquadratic `K`; with [II], Selmer corank = rank
   for every `ℓ`; Tunnell's criterion for congruent numbers in both directions; a terminating algorithm for a basis
   of `E(ℚ)` modulo torsion.

Not read: chapters 2 to 15 (about 60,000 lines), the four input papers, any Lean beyond `WeakBSD.lean`,
`BSD.lean`, `BSD.json`, `386.md`.

## What was tested in Lean

- OpenAI's statement file `upstream/BSD.lean` compiles unchanged on this pin (Lean `v4.33.1`, Mathlib `0df444a3`):
  Mathlib here already has `WeierstrassCurve.LSeries` (`Mathlib/AlgebraicGeometry/EllipticCurve/LFunction.lean`).
  So the statement needs no port; only the proof does.
- `RH.BsdRank` restates its two definitions (`HasMeromorphicContinuation`, `WeakBSD`) and joins them to the tree's
  arithmetic side, `RH.MordellWeil.rank` and `canon` (`plans_2026-12-19/mordell_weil/`). `WeakBSD` is a hypothesis
  in every theorem that needs it. (Proved since 2026-12-25, `RH.DensityFunctional.weakBSD_rat`; these theorems without it are
  in `Vendor/Whole/Dec24/DensityFunctional/WeakBSDProof.lean` and `WeakBSDApplied.lean`, see the section below.) Six theorems, all on `[propext, Classical.choice, Quot.sound]`:
  - `order_unique`: two meromorphic continuations of one `L`-series have the same order at `1` (no hypothesis). The
    statement asks for some `L`; this says the order of every `L` is then fixed.
  - `order_eq_rank`: under `WeakBSD`, the order of any continuation is `rank A B`.
  - `card_le_order_of_linearIndependent`: under `WeakBSD`, `m` independent points give order at least `m`. Uses
    Stoll's Mordell–Weil theorem in the tree (`fg_shortWeierstrass`), since `Module.finrank` is `0` on a module that
    is not finitely generated.
  - `rank_eq_zero_iff_forall_canon_eq_zero` (no hypothesis): rank zero iff the canonical height is zero everywhere.
  - `order_eq_zero_iff_forall_canon_eq_zero`, `order_pos_iff_exists_canon_pos`: under `WeakBSD`, `L(E,1) ≠ 0` iff
    the height is identically zero; `L(E,1) = 0` iff some rational point has positive canonical height.

## Where it meets the record

- The earlier note (`plans_2026-12-19/mordell_weil/NOTES.md`) named the gap as two inequalities, `s_p ≤ ord` and
  `ord ≤ rank`. The paper's split is different: `rank ≤ ord` and `ord ≤ rank` directly, with no Selmer group and no
  Euler system in either; Selmer coranks come afterwards from [II].
- The paper's recurrence `U_{i+2} − 2cos θ_p U_{i+1} + U_i = 0` and its unit quaternion of real part `a_p/(2√p)`
  are the record's Hecke polynomial with `a_p² ≤ 4p` (`RH.LeeYangHurwitz.stage`, `heckePoly`), the Hecke angles of
  `RH.PhaseIndependence` (`heckeAngles_linearIndependent`), and the spin circle. No Lean joins them yet.
- Corollary 16.1 is the weighted form of the quick test in `mordell_weil/scratch/stage_centre.sage` (slopes of
  `log ∏ N_p/p` against `log log x` by rank). Not rerun in the weighted form.
- The canonical height pairing the proof starts from is `RH.MordellWeil.pair`; its positive definiteness modulo
  torsion (used in step 3) is still on that folder's to-do list.

## The shtuka side of the proof (`FrobeniusGraphs.lean`; Tom: "are we going to learn something from it stuha")

The paper's local model is the function-field shtuka picture: graphs of Frobenius powers on `C × C`, intersected
after removing fibres, normalized by `√(pⁱ p^{i+j})`. Over `ℤ` it replaces each intersection by a common quotient of
two restrictions mod `pᵏ`. Three pieces of it are now Lean on the record's objects
(`Vendor/Whole/Dec20/BsdRank/FrobeniusGraphs.lean`, standard axioms, `axioms_graphs.out`):

1. **The graph numbers are the exponent ladder on the light cone.** `graphNum t j` (`2, t, …`, with the paper's
   velocity recurrence `T_{j+2} = t T_{j+1} − T_j`) equals `RH.ExponentLadder.pw a b j / rʲ` whenever `r² = ab`
   (`graphNum_eq_pw`); at `αβ = p`, `r = √p` these are the paper's `p^{−j/2} A(pʲ)` (`graphNum_frobenius`); at
   `t = 2cos θ` they are `2cos(jθ)` (`graphNum_two_cos`). The normalization the paper builds into its thicknesses
   (`∝ 1/√s`, weight `√s √s'/s' = p^{−j/2}`) is the record's light cone `|a| = √p`.
2. **Weil positivity on the graphs is the Ramanujan bound.** `GraphPositive t` (the form `Σ c_i c_k T_{|i−k|}` is
   non-negative for any number of graphs) holds exactly when `t² ≤ 4` (`graphPositive_iff`; two graphs already
   force it, and at `t = 2cos θ` the form is `2((Σ cᵢ cos iθ)² + (Σ cᵢ sin iθ)²)`). So `a² ≤ 4p ↔ GraphPositive (a/√p)`
   (`ramanujan_iff_graphPositive`), and the hypothesis `ha` of the record's Lee–Yang door
   `riemannHypothesis_of_leeYang_stages` is graph positivity at every prime (`leeYang_ha_iff`).
3. **The common quotient is a leg modification at `p`.** The joint image of `(u, v) ↦ (u, u + pᵏ v)` in `ℤ²`
   (`commonQuotient`, `mem_commonQuotient_iff`) has index `pᵏ` (`index_commonQuotient`); as an
   `RH.AbsoluteShtuka.LegModification` with the one leg `p` it steps down by `pᵏ` and up by `1`, change of degree
   `−k log p` (`commonQuotientMod_degChange`): the paper's logarithmic index `k log p`.

What this says about the proof: its saving at a pair of frequencies `s, pʲ s` is a leg modification at `p` (3),
weighted by the exponent ladder on the light cone (1); the rank inequality is a lower bound `𝒬 ≥ rank` on the sum
of these over all legs, and the positivity that makes each local term behave is (2). The paper's quaternion phase (`a_p/(2√p)` as
the real part of a unit quaternion, the `SU(2)` Frobenius) is not yet compared with the record's Hecke angles.

## All the primes as one modification, balanced with `∞` as a leg (`QuotientShtuka.lean`; Tom: "Build it")

`Vendor/Whole/Dec20/BsdRank/QuotientShtuka.lean`, standard axioms (`axioms_quotient.out`). For any modulus `N ≥ 1`:

- `quotN N`: the pairs of `ℤ²` that agree mod `N`, the joint image of `(u, v) ↦ (u, u + N v)` (`mem_quotN_iff_image`),
  index `N` (`index_quotN`).
- `quotMod`: one `LegModification` whose legs are the primes of `N`, down `N`, up `1`. Each leg saves
  `−v_p(N) log p` (`quotMod_localChange`) and the change of degree is their sum, `−log N` (`quotMod_degChange_eq_sum`,
  `quotMod_degChange`): the paper's sum of savings over primes is the product formula of one modification.
- `quotInf N c`: the same in `ℝ²` as a `RH.CdBalance.InfModification (Fin 2)`, form at `∞` scaled by `c`; balanced with
  `∞` as a leg exactly at `c = 1/N` (`quotInf_balancedInf_iff`), as the Čerednik–Drinfeld shift is at `1/q`
  (`cdMod_balancedInf_iff`).
- The length factor at `∞` at the balanced scale is `√(1/N) = ∏_{p ∣ N} p^{−v_p(N)/2}` (`sqrt_inv_eq_prod`): one
  paper weight per leg. At `N = pʲ` it turns the exponent ladder into the Frobenius graph numbers,
  `√(1/pʲ)(αʲ + βʲ) = graphNum ((α + β)/√p) j` (`balanced_weight_pw`).
- `quotShtuka`: at `N = pᵏ`, `k ≥ 1`, the balanced modification is a `RH.CdBalance.AbsShtukaInf (Fin 2)` with leg `p`,
  given a moduli (`LegModuli`) in which `L'` is a counted `p`-step of `L` and which satisfies the Frobenius equation
  (`quotShtuka_balanced`).

The moduli is built in `FrobeniusModuli.lean` (next section). Pairing `quotInf` with the `E8` moduli would
type-check and mean nothing, so it was not done. An `AbsShtukaInf` has one leg; for `N` with several primes
`quotInf` is an `InfModification` with all of them as legs, not an `AbsShtukaInf`.



## The moduli: points of the reduced curve, glued by the graph of Frobenius (`FrobeniusModuli.lean`; Tom: "Build the moduli")

`Vendor/Whole/Dec20/BsdRank/FrobeniusModuli.lean`, standard axioms (`axioms_moduli.out`). The paper: "at a coincidence
over a good prime of the comparison, the two reduced coordinates lie on the graph `(π_p^j Q, Q)` of Frobenius". For a
Weierstrass curve `W` over `𝔽_p` (the reduction of `E` at `p`) and a finite field `L ⊇ 𝔽_p`:

- `frobPt W L`: `(x, y) ↦ (x^p, y^p)` on `W(L)`, Mathlib's `Point.map` of `FiniteField.frobeniusAlgHom`; injective,
  `W(L)` finite (`finite_point`), so a permutation (`frobPt_bijective`); `πʲ` raises both coordinates to the
  `pʲ`-th power (`frobPt_iterate_some`).
- `frobModuli W L`: the `LegModuli` with classes `W(L)`, rank `2`, one-leg step at `p` the graph of Frobenius,
  `hecke p Q Q' = [π Q = Q']` (`frobModuli_hecke`).
- `frobModuli_pointFrobeniusAt`: its Frobenius equation at `p` in the record's point form
  (`LegModuli.PointFrobeniusAt`), `Φ = π`, the form the Čerednik–Drinfeld shtuka on the supersingular genus uses
  (`RH.CdBalance.cdSSShtuka`).
- `trace_heckeOp_pow`: the trace of the `j`-th power of the one-leg operator is the number of points fixed by `πʲ`,
  i.e. the intersection `Γ₀ · Γ_j` of the paper's two-graph example (via `permMatrix_pow`, `(P_τ)ʲ = P_{τʲ}`).
- `frobShtuka W L hk`: the common quotient mod `pᵏ` of `QuotientShtuka`, balanced with `∞` as a leg at `p^{−k}`, with
  this moduli, is a `RH.CdBalance.AbsShtukaInfPt (Fin 2)` with leg `p` and `Φ = π`; `frobShtuka_spec`: leg `p`, down
  `pᵏ`, up `1`, `degChangeInf = 0`. Both lattices go to the origin, which `π` fixes; the class map is constant.

What this does not have: the count of `πʲ`-fixed points of `W(L)` as Mathlib's `Nat.card` of the points over the
subfield of size `pʲ` (`frobPt_iterate_some` gives the coordinate form), and from there `p^j + 1 − A(pʲ)`; the link
from `W` to the reduction of an `E/ℚ` (Mathlib's `reduction` in `LFunction.lean`); a class map that sends the two
lattices to different points (the lattices of `ℤ²` carry no point of `E`); the global Frobenius equation
(`FrobeniusEquation`, Galois representations), which the point form does not give; the restrictions of sections, which
the paper's argument varies and this moduli does not see.

## The port of OpenAI's proof (Tom: "port it", "you don't need all of it", "just copy and past", "and figureing it out")

- **The closure, walked.** `walk_closure.py` follows the imports of `OAI.NumberTheory.BSD.WeakBSD` at openai/math
  `82134501` file by file (raw.githubusercontent.com; the first pass used the API and hit its limit of 5,000 requests an
  hour, so 1,188 files showed as not found until the second pass). Result, `upstream/oai/closure.tsv`: **14,694 modules,
  2.09 million lines, 80 MB**, importing only Mathlib, Lean core and Std (none of their ~60 other packages). By
  `weakBSD`'s four direct imports: `BSD.RADCOM` 14,599 modules (13,231 only its own), `RankCircuits.LT.Coda` 1,367,
  `Transcendence.Modularity.GalEC.EulerProof` 97, `RankCircuits.XL.Classic.Song` 5. Against `Ports/OpenaiErh`: 203
  identical, 113 differing only by our `-- PORT:` repairs, 24 whose upstream text changed since our copy (all in
  `Transcendence/Tensor/Diagonal` and `Tensor/WireGeometry/Crossing`), 14,354 new.
- **Same Mathlib** as the Beal port (`d13f23b7`), Lean v4.34.1.
- **Copied** into `Ports/OpenaiErh/OAI/` with paths kept: the 14,354 new files and the new upstream text of the 24
  (`MANIFEST.sha256`, sha256 of each as copied, before repairs). The 113 were left with our repairs.
- **Repairs.** `../../plans_2026-12-12/openai_erh/port/port_edits.py` (shim imports, `Mathlib.Basic.X`, tensor zero
  cases, its file edits) changed 1,586 files; `bsd_port_edits.py` (this folder) maps five Mathlib modules absent here:
  `Analysis.Matrix.MeasurableSpace` → `OAI.PortMatrixMeasurable` (their file stated verbatim in the port, one proof
  line for `Measurable.of_eval`), `Topology.Algebra.Group.Order` and `.ContinuousDiv` → `Group.Basic` (every name
  checked present), `Measure.Dirac.Basic` → `Measure.Dirac`, `ConvexSpace.CompactSpaceStdSimplex` →
  `Analysis.Convex.StdSimplex`, with `isCompact_finiteSimplex` proved by Mathlib's `isCompact_stdSimplex` (their set
  is `stdSimplex ℝ I`). Build failures are repaired as they come, each marked `-- PORT:`, no statement changed.
- **Scan.** No `sorry`, `admit`, `axiom`, `native_decide`, `implemented_by`, `unsafe`, `ofReduceBool`, `#eval` or
  `debug.skipKernelTC` in code. `extern` occurs only as a theorem name (`Batch/Extern.lean`). `partial def`: 207, in 94
  files, every one inside a `meta section` (tactic code; `Ports/OpenaiErh` already held 36 from the ERH and abc ports).
  88 files (610 KB) contain metaprogramming (tactics, `elab`, `macro`, attributes); they build proof terms that the
  kernel checks. They were scanned, not read end to end, as in the earlier ports.
- **Build.** First pass `../../plans_2026-12-12/openai_erh/port/lake_cone.py` (logs moved here as `bsd_status_pass1.txt`,
  `bsd_failures_pass1.log`), then `bsd_cone.py` (this folder: the same driver, retrying a failed module once its file
  is edited; `bsd_status.txt`, `bsd_failures.log`). `lake build` four modules at a time in import order.
- **Where it stopped (2026-12-20, build stopped by Tom).** 6,049 of 14,688 modules built (the cone plus
  `OAI.PortGCongr`); 37 modules failed on the way and 36 were repaired and built; the last, `RankCircuits.Spectral.Sale`,
  failed and was not looked at; `OAI.NumberTheory.BSD.WeakBSD` is not built. `BSD/RADCOM` (13,231 modules of its own)
  is mostly unbuilt.
- **The Euler product part, compiled 2026-12-24.** Built with `scripts/oai_cone.py` (one module per call through
  `scripts/lean_queue.sh`, pool `o`): the whole cone of `Transcendence.Modularity.GalEC.EulerProof` (98 modules, 94 new), of
  `RankCircuits.XL.Reef.Pier` (92, 15 new) and of `RankCircuits.XL.Classic.Song` (6, 5 new). Two repairs, both proof lines:
  `Geo/QC/BaseChange.lean` (the tensor zero case is `smul 0 0`, not `simp`) and `Modularity/EC/Rigidity.lean`
  (`local_hom_TFAE`: their `.out 1 5` is our `.out 0 4`). So `EC.LFunction_eq`, `Pier.exists_atlas` and `Atlas.euler` are
  theorems here, and `RH.DensityFunctional.hasProd_localFactor_lSeries`
  (`Vendor/Whole/Dec24/DensityFunctional/EulerLSeries.lean`) is `lSeries_eq` of their `WeakBSD.lean` without
  `RankCircuits.LT.modularity`: `exists_atlas` gives the same atlas from Hasse's bound at every prime.
- **Repairs made during the build** (each `-- PORT:` with their text): `Measure.map_smul` without side goal;
  `TensorProduct.induction_on`; `LinearMapClass.linearMap` for `LinearMap.ofClass`; `MvPolynomial.coeff_*` for
  `AddMonoidAlgebra.coeff_*`; `IsNonarchimedean.apply_{nat,int}Cast_le_one`, `add_eq_*` and `apply_sum_eq_of_lt` without
  their side arguments (applied to every use in the cone at once); `Finset.prod_le_prod`/`prod_le_one` with the
  nonnegativity argument; extra `Real.instLE` goals from `convert` closed by `rfl`; `Subsingleton.elim` for an
  `Algebra ℚ` goal; `Finset.sum_apply` for an ambiguous `sum_apply`; `if_false`/`↓reduceIte` where `ite_false` no longer
  fires; `gcongr` side goals. `OAI.PortGCongr` restates `Nat.pow_le_pow_right` with `0 < n` and tags it
  `@[gcongr high]`, as their Mathlib tags it; 548 unbuilt files that use `gcongr` import it.
- **Two changes beyond proofs.** (1) `Zeta/Lattice.lean` (`lat_apply`) and `Zeta/Point.lean` (`meas_mk`,
  `meas_of_mk`, `meas_shift`): their `omit [NumberField K] in` cannot be kept at our pin (the definitions use the
  instance), so these lemmas take `[NumberField K]`. (2) `Measure.map`: at their pin it is a probability measure for
  every `f` (their definition sends a non-measurable `f` to a Dirac mass); at ours only for measurable `f`. Two
  instances (`Window/Heat/Pair.lean`, `Window/Lap/Law.lean`) now prove measurability; any statement of theirs about
  `μ.map f` for a non-measurable `f` would mean something else here.
- **Diff.** `port_diff.txt` is the full diff of `Ports/OpenaiErh` against the upstream text for the 2,195 files that
  differ. The fetched upstream copies are committed as fetched in `upstream/oai/files/` (105 MB, Tom: "commit everything");
  `MANIFEST.sha256` and `upstream/oai/closure.tsv` give each file's hash.
- **Tom's rule this port went against** (memory, "outside proof = spec"): their statements are the specification and
  the proof is re-done on our objects; their tree is not imported. `Skeleton.lean` (this folder) is that start: their top
  layer (`MainStatement`, `Upper`, `Lower`, `Arithmetic` = `RankBound ∧ EllipticRH ∧ Radial`, `CompletionExistence`)
  word for word, `of_bounds` proved, the rest named `sorry` nodes (`tendsto_mul_logDeriv`, `rankBound_of_radial`,
  `completionExistence`, `radial`, `ellipticRH`, `lower`, `upper_of_nodes`). It compiles.

## The whole cone compiled, and `WeakBSD` proved here (2026-12-24 to 25; Tom: "now do WeakBSD", "Keep building")

- **Compiled.** Every module of `OAI.NumberTheory.BSD.WeakBSD`'s import cone, 14,697 of 14,697, in `lean_lib OAIPort`. The cone of
  `Transcendence.Modularity.GalEC.EulerProof` (98) was built first, then the modularity cone of `RankCircuits.LT.Coda` and
  `XL.Modularity` (1,369), then the rest. `WeierstrassCurve.Affine.Rat.weakBSD` and `OAI.NumberTheory.BSD.RADCOM.main` depend on axioms
  `[propext, Classical.choice, Quot.sound]` (`Vendor/Whole/Dec24/DensityFunctional/Axioms/WeakBSDProof.lean`). The join to the tree
  is `Vendor/Whole/Dec24/DensityFunctional/WeakBSDProof.lean`: `RH.DensityFunctional.weakBSD_rat : RH.BsdRank.WeakBSD E.toAffine` for
  every elliptic curve over `ℚ` (the definitions match word for word), and the rank theorems without it.
- **Tools.** `scripts/oai_cone.py` builds a cone through `scripts/lean_queue.sh` (pool `o`), at most 2 modules per lake call, each
  inside `scripts/memguard.sh` (a call it stops is retried, not failed). At 4 per call, with other sessions building, the Mac ran out
  of memory on 2026-12-25 at 8,300 modules; the run resumed from there. A file importing the whole cone (`WeakBSDProof.lean`) needs
  about 15 GB in one Lean process: build it with `MEMCAP=26000`. `scripts/oai_transparency.py` adds the option below to named files;
  `scripts/oai_autorepair.py` read the build log and applied it to a failing file of `BSD.RADCOM` (or any file whose error carries the
  note "not type-correct under the `implicit` transparency level"), passing every other failure on.
- **Repairs.** 377 files changed under `Ports/OpenaiErh` since `481ec884f`, with 449 `-- PORT:` lines; no statement or definition was
  edited (one instance body, `Win/Defs` `WellFoundedLT`, is a `Prop`).
  - 305 files: `set_option backward.isDefEq.respectTransparency false`. At their pin `simp` discharges side goals such as
    `(X.incl U).src = X.sub U` by `rfl` lemmas, and `rw` accepts motives that are type-correct only up to unfolding; at ours both check
    at instance transparency. This was the cause of most failures in `BSD/RADCOM` (the `Cat` layer's `comp_id`, `id_comp`,
    `comap_full`, `id_apply_apply` all carry such side goals).
  - Names their pin has and ours spells otherwise: `Measurable.of_eval` → `measurable_pi_lambda _` (14 module files, whose plain
    `import OAI.PortShim2` the module system refuses, was removed); `Filter.EventuallyEqSet.*` → `Filter.EventuallyEq.*`,
    `eventuallyEqSet_univ`/`_iff` → `eventuallyEq_univ`/`eventuallyEq_set`; `.lipschitzWith` → `.lipschitz` (21 lines);
    `isTopologicalGroup` → `topologicalGroup`; `Completion.isometry_mapRingHom` → `Isometry.isometry_mapRingHom`;
    `order_zero_of_isUnit` → `order_zero_of_unit`; `Set.equivOfEq` → `Equiv.setCongr`; `WellFoundedLT.min_le` →
    `wellFounded_lt.min_le`; `Ideal.eq_bot_of_under_eq_bot` → `eq_bot_of_comap_eq_bot`; `exists_sq_mul_squarefree` →
    `Nat.sq_mul_squarefree`; `apply_eq_iff_eq_symm` → `apply_eq_iff_eq_symm_apply`; `prod_le_prod_of_subset_of_one_le₀` → unprimed;
    `Finset.one_le_prod`/`prod_le_prod` (ordered monoid) → primed; `MemLp.fun_mul` → `MemLp.mul'` and `MemLp.smul` with the factors
    swapped; `AddMonoidAlgebra.coeff_add` → `MvPolynomial.coeff_add`; ambiguous `sum_apply`, `coeff_add`, `coeff_zero`, `slope` qualified.
  - Signatures: `PowerSeries.derivative` takes the ring; `serreDerivative_add`/`_smul` take the functions; `isIntegral_algebraMap_iff`
    takes the injectivity; `tendstoInMeasure_of_tendsto_eLpNorm` and `ProbabilityMeasure.map` take measurability; `Measure.map_smul`
    takes none and leaves no goal; `mgf_gaussianReal` takes the law's `map_eq`; `eLpNorm_one_eq_lintegral_enorm` takes no argument;
    `Algebra.isMulCommutative_adjoin` has no `≠` hypothesis; `local_hom_TFAE` counts from 0; `HasGaussianLaw` has no `aemeasurable`
    field; `WellFoundedLT` is a structure; a pushed-forward probability measure needs measurability (`ST/QGroup`, `C04/Search/Plane`).
  - Tactic drift: our `filter_upwards` leaves `{ω | …} ω` (`Tiles`, `TileScore`, `SumCut`: a `change` or `replace`); our `convert`
    leaves an `LE` instance or a function-equality goal (`Panorama`, `Truncated`, `Sep/Stack`: `rfl`); our `simp` does not use
    `iSup_of_empty` unasked (`Clouds`) or prove `‖(z : Circle)‖ = 1` (`Paint`, `MCurveTorsion`); our `dsimp` reduces `bif` (`Sep/Stack`);
    `positivity` hits the recursion limit after `rw` on a `let` (`Sampler`); dependent types meet only up to unfolding (`Calib/Proof`:
    `erw`).

## What `WeakBSD` proves (2026-12-25; Tom: "what else can we prove now that BSD is in", "Prove them now")

`Vendor/Whole/Dec24/DensityFunctional/WeakBSDApplied.lean`, 12 theorems, standard axioms (`Axioms/WeakBSDApplied.lean`), commit
`fcc208a35`. For every elliptic curve `E` over `ℚ`:
- `curveL_one_ne_zero_iff_finite`, `curveL_one_eq_zero_iff`: `L(E, 1) ≠ 0` exactly when `E(ℚ)` is finite; `L(E, 1) = 0` exactly when it
  has a point of infinite order. Through Stoll's Mordell–Weil theorem (`WeierstrassCurve.Affine.fg_point_of_numberField`), for every `E`.
- `curveL_zero_re_eq_one`, `completion_zero_re_eq_one`: every zero of `L(E, s)` with `Re s > 0`, and every zero of its completion, is on
  `Re s = 1`. OpenAI's `OAI.NumberTheory.EllipticRank.arithmetic` (`HW.EllipticRH`), joined to `curveL_completion`.
- `sign_eq_neg_one_pow_rank`, `exists_sign`, `rank_odd_of_sign`, `rank_even_of_sign`, `exists_infinite_order_of_sign`: the sign `w` of
  `Λ(2 − s) = w Λ(s)` is `(−1)^rank E(ℚ)`. The analytic step is `sign_eq_neg_one_pow_order`: with `Λ(z) = (z − 1)^m g(z)`, `g(1) ≠ 0`,
  the functional equation gives `(−1)^m g(2 − z) = w g(z)` near `1`, so `w = (−1)^m`; the factor `N^{s/2} (2π)^{−s} Γ(s)` is analytic
  and not zero at `1` (`completionFactor_analyticAt`, `completionFactor_ne_zero`), so `Λ` and `L` have the same order there.
- On `y² = x³ + Ax + B`, `4A³ + 27B² ≠ 0`, without `WeakBSD`: `card_le_order_unconditional`, `order_eq_zero_iff_unconditional`,
  `order_pos_iff_unconditional` (of `RankEquality.lean`), `rank_eq_residue_unconditional`, `rank_density_unconditional` (of
  `RankJoins.lean`); `curveL_fermatCubic_one_ne_zero`, `L(E, 1) ≠ 0` for `y² = x³ − 432`, from Fermat for cubes.

Not reached: the congruent numbers `n ≡ 5, 6, 7 mod 8` need the sign of `y² = x³ − n²x`, which no file computes (searched the Lean for
root numbers of elliptic curves: only Dirichlet and Hecke ones); the leading coefficient, Sha and Selmer are not in OpenAI's statement,
and the 105 compiled `ShaFiniteness` modules have no top theorem.

## Open

- (Done 2026-12-25, see the section above: `RH.DensityFunctional.weakBSD_rat`.) `WeakBSD` itself, in this tree. OpenAI reports it proved in Lean; it is a hypothesis here until their proof
  compiles here. That is a port of tens of thousands of files and was not started.
- The same join for a general Weierstrass equation over `ℚ` (here only `y² = x³ + Ax + B`, where `canon` lives).
